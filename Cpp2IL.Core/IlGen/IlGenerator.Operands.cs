using System.Collections.Generic;
using System.Linq;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils.AsmResolver;
using LibCpp2IL.BinaryStructures;

namespace Cpp2IL.Core;

public static partial class IlGenerator
{
    private static void LoadOperand(IOperand operand, MethodDefinition method,
        Dictionary<LocalVariable, CilLocalVariable> locals, IMethodDescriptor writeLine,
        TypeAnalysisContext? expectedType = null)
    {
        var instructions = method.CilMethodBody!.Instructions;

        // A by-value value type arrives natively as the address of a copy, so the operand names
        // storage rather than a value and has to be dereferenced exactly as the signature says.
        if (expectedType is { IsValueType: true } and not ByRefTypeAnalysisContext
            && TryLoadValueTypeValue(operand, expectedType, method, locals, writeLine))
            return;

        var loadedType = LoadOperandValue(operand, method, locals, writeLine, expectedType);

        // Crossing between a value and a reference needs the box/unbox pair; the IL stack has no
        // implicit conversion there, and the recovered types disagree with the signature otherwise.
        if (ValueReferenceConversion(loadedType, expectedType) is { } valueConversion)
            instructions.Add(valueConversion);
        else if (ConstantBoxConversion(operand, method, expectedType) is { } constantConversion)
            instructions.Add(constantConversion);
        else if (IntegerWidthConversion(loadedType, expectedType) is { } conversion)
            instructions.Add(conversion);
    }

    private static TypeAnalysisContext? LoadOperandValue(IOperand operand, MethodDefinition method,
        Dictionary<LocalVariable, CilLocalVariable> locals, IMethodDescriptor writeLine,
        TypeAnalysisContext? expectedType)
    {
        var instructions = method.CilMethodBody!.Instructions;

        var module = method.DeclaringModule!;

        // A null reference reaches us as an integer zero, which would otherwise be emitted as a literal 0
        // and read back as a cast from a number.
        if (IsReferenceLike(expectedType) && IsZeroConstant(operand))
        {
            instructions.Add(CilOpCodes.Ldnull);
            return null;
        }

        switch (operand)
        {
            // Zero's bit pattern is the same as an integer and as a floating point value, so a zero
            // constant reaching a float consumer is emitted in the consumer's own form.
            case Immediate { Value: 0 } when expectedType?.FullName == "System.Single":
                instructions.Add(CilOpCodes.Ldc_R4, 0f);
                return null;
            case Immediate { Value: 0 } when expectedType?.FullName == "System.Double":
                instructions.Add(CilOpCodes.Ldc_R8, 0d);
                return null;

            case Immediate immediate when expectedType?.FullName is "System.Int64" or "System.UInt64":
                instructions.Add(CilOpCodes.Ldc_I8, immediate.Value);
                return null;

            // A 32-bit destination holds the low half of the constant even when the lifter produced it
            // from a wider register, and ldc.i4 is the only form the verifier accepts there.
            case Immediate immediate when IntegerShape(expectedType, allowNative: false) is { Width: < 8 }:
                instructions.Add(CilOpCodes.Ldc_I4, unchecked((int)immediate.Value));
                return null;
            case Immediate { Value: >= int.MinValue and <= int.MaxValue } immediate:
                instructions.Add(CilOpCodes.Ldc_I4, (int)immediate.Value);
                return null;
            case Immediate immediate:
                instructions.Add(CilOpCodes.Ldc_I8, immediate.Value);
                return null;
            case FloatLiteral f:
                instructions.Add(CilOpCodes.Ldc_R4, f.Value);
                return null;
            case DoubleLiteral d:
                instructions.Add(CilOpCodes.Ldc_R8, d.Value);
                return null;
            case StringLiteral s:
                instructions.Add(CilOpCodes.Ldstr, s.Value);
                return null;
            case LocalVariable local:
                if (TryLoadLeadingScalarField(local, expectedType, method, locals) is { } leadingFieldType)
                    return leadingFieldType;

                LoadLocal(local, method, locals);
                return local.Type;
            case ArrayLength arrayLength:
                LoadLocal(arrayLength.Array, method, locals);
                instructions.Add(CilOpCodes.Ldlen);
                instructions.Add(CilOpCodes.Conv_I4);
                return null;
            case AddressOf { Target: LocalVariable addressed }:
                LoadLocalAddress(addressed, method, locals);
                return null;
            case AddressOf { Target: ArrayAccess elementAddress }:
                LoadLocal(elementAddress.Array, method, locals);
                LoadArrayIndex(elementAddress, method, locals, writeLine);
                instructions.Add(CilOpCodes.Ldelema,
                    ((SzArrayTypeAnalysisContext)elementAddress.Array.Type!).ElementType.ToTypeSignature().ToTypeDefOrRef());
                return null;
            case ArrayAccess arrayAccess:
                LoadLocal(arrayAccess.Array, method, locals);
                LoadArrayIndex(arrayAccess, method, locals, writeLine);
                var elementType = ((SzArrayTypeAnalysisContext)arrayAccess.Array.Type!).ElementType;
                instructions.Add(CilOpCodes.Ldelem, elementType.ToTypeSignature().ToTypeDefOrRef());
                return elementType;
            case FieldReference field:
                if (TryLoadLeadingScalarField(field, expectedType, method, locals) is { } fieldScalarType)
                    return fieldScalarType;

                LoadFieldReceiver(field, method, locals);
                instructions.Add(field.Field.IsStatic ? CilOpCodes.Ldsfld : CilOpCodes.Ldfld, field.Field.ToFieldDescriptor());
                return field.Field.FieldType;
            case MemoryOperand memory:
                if (memory.Index == null && memory.Addend == 0 && memory.Scale == 0
                    && memory.Base is LocalVariable local2)
                {
                    LoadLocal(local2, method, locals);

                    // A load through a managed pointer (byref) dereferences it to yield the referent.
                    if (local2.Type is ByRefTypeAnalysisContext { ElementType: { } referent })
                    {
                        instructions.Add(NeedsTypedIndirectAccess(referent)
                            ? new CilInstruction(CilOpCodes.Ldobj, referent.ToTypeSignature().ToTypeDefOrRef())
                            : new CilInstruction(CilOpCodes.Ldind_Ref));
                        return referent;
                    }

                    return null;
                }
                instructions.Add(CilOpCodes.Ldstr, Diagnostic("Unmanaged memory load: " + operand));
                instructions.Add(CilOpCodes.Call, writeLine);
                PushPlaceholder(expectedType, instructions);
                return null;
            case RuntimeMethodInfoAnalysisContext runtimeMethod:
                // A delegate constructor takes its target as a native pointer, which is exactly ldftn.
                if (expectedType?.FullName == "System.IntPtr")
                {
                    instructions.Add(CilOpCodes.Ldftn, runtimeMethod.RepresentedMethod.ToMethodDescriptor());
                    return null;
                }

                //Not fully implemented, these basically shouldn't actually ever exist in the final IL.
                PushPlaceholder(expectedType, instructions);
                return null;
            case RuntimeFieldInfoAnalysisContext runtimeField:
                // fieldof(F), e.g. the handle InitializeArray takes.
                if (expectedType?.FullName == "System.RuntimeFieldHandle")
                {
                    instructions.Add(CilOpCodes.Ldtoken, runtimeField.RepresentedField.ToFieldDescriptor());
                    return null;
                }

                PushPlaceholder(expectedType, instructions);
                return null;
            case RuntimeClassTypeAnalysisContext or RuntimeTypeAnalysisContext or RgctxTableTypeAnalysisContext
                or MethodRgctxTableTypeAnalysisContext or StaticFieldStorageTypeAnalysisContext:
                PushPlaceholder(expectedType, instructions);
                return null;
            case TypeAnalysisContext type:
                //typeof(T)
                var corLibScope = module.CorLibTypeFactory.CorLibScope;
                var typeFromHandle = corLibScope
                    .CreateTypeReference("System", "Type")
                    .CreateMemberReference("GetTypeFromHandle", MethodSignature.CreateStatic(
                        corLibScope.CreateTypeReference("System", "Type").ToTypeSignature(false),
                        [corLibScope.CreateTypeReference("System", "RuntimeTypeHandle").ToTypeSignature(true)]));

                instructions.Add(CilOpCodes.Ldtoken, type.ToTypeSignature().ToTypeDefOrRef());
                instructions.Add(CilOpCodes.Call, typeFromHandle);
                return null;
            default:
                instructions.Add(CilOpCodes.Ldstr, Diagnostic("Unknown operand: " + operand));
                instructions.Add(CilOpCodes.Call, writeLine);
                PushPlaceholder(expectedType, instructions);
                return null;
        }
    }

    // A value type that Win64 does not fit into one of the argument slots reaches the generator as the
    // address of the caller's copy, even though the managed parameter is by value. The address has to
    // be turned back into the value: read the local, load the array element, dereference the byref, or
    // treat a zeroed slot as the default value.
    private static bool TryLoadValueTypeValue(IOperand operand, TypeAnalysisContext expectedType,
        MethodDefinition method, Dictionary<LocalVariable, CilLocalVariable> locals, IMethodDescriptor writeLine)
    {
        var instructions = method.CilMethodBody!.Instructions;

        switch (operand)
        {
            // 'this' of a value type method is itself a managed pointer to the value.
            case AddressOf { Target: LocalVariable { IsThis: true } self } when IsSameType(self.Type, expectedType):
                LoadLocal(self, method, locals);
                instructions.Add(CilOpCodes.Ldobj, expectedType.ToTypeSignature().ToTypeDefOrRef());
                return true;

            case AddressOf { Target: LocalVariable addressed } when IsSameType(addressed.Type, expectedType):
                LoadLocal(addressed, method, locals);
                return true;

            case AddressOf { Target: ArrayAccess element }
                when element.Array.Type is SzArrayTypeAnalysisContext { ElementType: { } elementType }
                     && IsSameType(elementType, expectedType):
                LoadLocal(element.Array, method, locals);
                LoadArrayIndex(element, method, locals, writeLine);
                instructions.Add(CilOpCodes.Ldelem, elementType.ToTypeSignature().ToTypeDefOrRef());
                return true;

            case LocalVariable { Type: ByRefTypeAnalysisContext { ElementType: { } referent } } pointer
                when IsSameType(referent, expectedType):
                LoadLocal(pointer, method, locals);
                instructions.Add(CilOpCodes.Ldobj, referent.ToTypeSignature().ToTypeDefOrRef());
                return true;

            case Immediate { Value: 0 } when !expectedType.IsEnumType && !expectedType.Type.IsIl2CppPrimitive():
                var zero = new CilLocalVariable(expectedType.ToTypeSignature());
                method.CilMethodBody.LocalVariables.Add(zero);
                instructions.Add(CilOpCodes.Ldloca, zero);
                instructions.Add(CilOpCodes.Initobj, expectedType.ToTypeSignature().ToTypeDefOrRef());
                instructions.Add(CilOpCodes.Ldloc, zero);
                return true;

            default:
                return false;
        }
    }

    private static bool IsSameType(TypeAnalysisContext? candidate, TypeAnalysisContext expected) =>
        candidate != null && candidate.FullName == expected.FullName;

    // Offset 0 of a struct shares its address with its first field, so a scalar read of struct
    // storage is a read of that field (Vector3.x, Color.r, ...). The native code reads the lane the
    // scalar arithmetic works on; pushing the whole struct instead would put a value type on the
    // stack where a primitive is expected.
    private static TypeAnalysisContext? TryLoadLeadingScalarField(IOperand operand, TypeAnalysisContext? expectedType,
        MethodDefinition method, Dictionary<LocalVariable, CilLocalVariable> locals)
    {
        // A single scalar lane is what the native code reads, so a float, an integer, a boolean or an
        // enum the caller expects is that field; a struct the caller expects must stay a whole struct.
        if (expectedType is not { } expected
            || !(expected.FullName is "System.Single" or "System.Double"
                 || expected is { IsValueType: true } && (expected.Type.IsIl2CppPrimitive() || expected.IsEnumType)))
            return null;

        var structType = operand switch
        {
            LocalVariable local => local.Type,
            FieldReference field => field.Field.FieldType,
            _ => null,
        };

        if (structType is not { IsValueType: true } || structType.IsEnumType || structType.Type.IsIl2CppPrimitive()
            || structType.FullName == expected.FullName
            || MetadataResolver.FindFieldChainForAccess(structType, 0, expected) is not { Count: > 0 } chain)
            return null;

        var instructions = method.CilMethodBody!.Instructions;
        switch (operand)
        {
            case LocalVariable local:
                LoadLocalAddress(local, method, locals);
                break;
            case FieldReference field:
                LoadFieldReceiver(field, method, locals);
                instructions.Add(field.Field.IsStatic ? CilOpCodes.Ldsflda : CilOpCodes.Ldflda, field.Field.ToFieldDescriptor());
                break;
        }

        for (var i = 0; i < chain.Count - 1; i++)
            instructions.Add(CilOpCodes.Ldflda, chain[i].ToFieldDescriptor());
        instructions.Add(CilOpCodes.Ldfld, chain[^1].ToFieldDescriptor());

        return chain[^1].FieldType;
    }

    // Whether a value of this type reaches the stack as a reference. A native int has no definition to
    // report its kind, so it is excluded by name alongside the shapes that are pointers on the stack,
    // and a runtime handle is named by a class but is a native int on the stack.
    private static bool IsReferenceLike(TypeAnalysisContext? type) =>
        type is { IsValueType: false, FullName: not ("System.IntPtr" or "System.UIntPtr") }
        && type is not (ByRefTypeAnalysisContext or PointerTypeAnalysisContext or GenericParameterTypeAnalysisContext
            or RuntimeClassTypeAnalysisContext or RuntimeTypeAnalysisContext or RuntimeMethodInfoAnalysisContext
            or RuntimeFieldInfoAnalysisContext or StaticFieldStorageTypeAnalysisContext
            or RgctxTableTypeAnalysisContext or MethodRgctxTableTypeAnalysisContext);

    // The evaluation stack only knows 32-bit and 64-bit integers, so a value loaded at one width and
    // consumed at the other needs an explicit conversion to match the consumer's signature.
    private static CilOpCode? IntegerWidthConversion(TypeAnalysisContext? loadedType, TypeAnalysisContext? expectedType)
    {
        if (IntegerShape(loadedType, allowNative: true) is not { } source
            || IntegerShape(expectedType, allowNative: false) is not { } target)
            return null;

        if (target.Width == 8 && source.Width < 8)
            return source.Unsigned ? CilOpCodes.Conv_U8 : CilOpCodes.Conv_I8;

        if (target.Width < 8 && source.Width == 8)
            return expectedType!.FullName == "System.UInt32" ? CilOpCodes.Conv_U4 : CilOpCodes.Conv_I4;

        return null;
    }

    // A constant stored straight into a slot that can hold a boxed value; the operand carries no type of
    // its own for the generic conversion above to key on.
    private static CilInstruction? ConstantBoxConversion(IOperand operand, MethodDefinition method, TypeAnalysisContext? expectedType)
    {
        // A constant is never an enum, so System.Enum cannot hold it.
        if (!CanHoldBoxedValue(expectedType, valueIsEnum: false))
            return null;

        var factory = method.DeclaringModule!.CorLibTypeFactory;

        return operand switch
        {
            Immediate { Value: not 0 and >= int.MinValue and <= int.MaxValue } =>
                new CilInstruction(CilOpCodes.Box, factory.Int32.ToTypeDefOrRef()),
            Immediate { Value: not 0 } => new CilInstruction(CilOpCodes.Box, factory.Int64.ToTypeDefOrRef()),
            FloatLiteral => new CilInstruction(CilOpCodes.Box, factory.Single.ToTypeDefOrRef()),
            DoubleLiteral => new CilInstruction(CilOpCodes.Box, factory.Double.ToTypeDefOrRef()),
            _ => null,
        };
    }

    // `box` produces a reference the destination has to be able to hold: System.Object and
    // System.ValueType always can, System.Enum only holds a boxed enum, and an interface holds the boxed
    // value because the value implements it. An unrelated class such as UnityEngine.Transform cannot.
    private static bool CanHoldBoxedValue(TypeAnalysisContext? type, bool valueIsEnum) =>
        type != null
        && (type.FullName is "System.Object" or "System.ValueType"
            || type.FullName == "System.Enum" && valueIsEnum
            || type.IsInterface);

    // `unbox.any` reads a value back out of a genuine box carrier.
    private static bool IsBoxCarrier(TypeAnalysisContext? type) =>
        type != null && (type.FullName is "System.Object" or "System.ValueType" or "System.Enum" || type.IsInterface);

    // The IL stack does not convert between a value and a reference by itself, so a value flowing into a
    // box-holding slot is boxed and a boxed value consumed as a value is unboxed. Both sides are recovered
    // types: the disagreement is what the original `box`/`unbox.any` left behind. A disagreement that is
    // not a box at all stays a visible mismatch instead of becoming a conversion the runtime rejects.
    private static CilInstruction? ValueReferenceConversion(TypeAnalysisContext? loadedType, TypeAnalysisContext? expectedType)
    {
        if (loadedType == null || expectedType == null || ReferenceEquals(loadedType, expectedType))
            return null;

        // A native int is a value on the stack but carries no definition to ask, so compare the
        // shapes explicitly rather than going through IsValueType alone.
        var loadedIsValue = !IsReferenceLike(loadedType) && loadedType is not (ByRefTypeAnalysisContext or PointerTypeAnalysisContext);
        var expectedIsValue = !IsReferenceLike(expectedType) && expectedType is not (ByRefTypeAnalysisContext or PointerTypeAnalysisContext);

        if (loadedIsValue == expectedIsValue)
            return null;

        // An open generic has no layout to box, and the caller's instantiation decides the form.
        if (loadedType is GenericParameterTypeAnalysisContext || expectedType is GenericParameterTypeAnalysisContext)
            return null;

        if (loadedIsValue)
        {
            if (!CanHoldBoxedValue(expectedType, loadedType.IsEnumType))
                return null;

            return new CilInstruction(CilOpCodes.Box, loadedType.ToTypeSignature().ToTypeDefOrRef());
        }

        if (!IsBoxCarrier(loadedType))
            return null;

        return new CilInstruction(CilOpCodes.Unbox_Any, expectedType.ToTypeSignature().ToTypeDefOrRef());
    }

    // The width and signedness a value of this type has once it is a plain integer on the stack, or null
    // when it is not one. A native-sized integer converts like a 64-bit value but can never be an
    // expected type: an IL native int is a distinct stack type, not an Int64.
    private static (int Width, bool Unsigned)? IntegerShape(TypeAnalysisContext? type, bool allowNative)
    {
        if (type == null)
            return null;

        var name = (type.IsEnumType ? type.EnumUnderlyingType : type)?.FullName;

        return name switch
        {
            "System.SByte" => (1, false),
            "System.Byte" or "System.Boolean" => (1, true),
            "System.Int16" => (2, false),
            "System.UInt16" or "System.Char" => (2, true),
            "System.Int32" => (4, false),
            "System.UInt32" => (4, true),
            "System.Int64" => (8, false),
            "System.UInt64" => (8, true),
            "System.UIntPtr" when allowNative => (8, true),
            "System.IntPtr" when allowNative => (8, false),
            _ => null,
        };
    }

    private static void EmitDefaultReturn(MethodAnalysisContext context, MethodDefinition method)
    {
        var body = method.CilMethodBody!;
        if (!context.IsVoid)
        {
            if (context.ReturnType.IsValueType
                || context.ReturnType is GenericParameterTypeAnalysisContext or ByRefTypeAnalysisContext or PointerTypeAnalysisContext)
            {
                var defaultValue = new CilLocalVariable(method.Signature!.ReturnType);
                body.LocalVariables.Add(defaultValue);
                body.Instructions.Add(CilOpCodes.Ldloc, defaultValue);
            }
            else
            {
                body.Instructions.Add(CilOpCodes.Ldnull);
            }
        }

        body.Instructions.Add(CilOpCodes.Ret);
    }

    // An operand the generator cannot express still has to leave the stack holding what the consumer
    // expects, or the method stops verifying.
    private static void PushPlaceholder(TypeAnalysisContext? expectedType, CilInstructionCollection instructions)
    {
        if (IsReferenceLike(expectedType))
        {
            instructions.Add(CilOpCodes.Ldnull);
            return;
        }

        switch (expectedType?.FullName)
        {
            case "System.Int64" or "System.UInt64": instructions.Add(CilOpCodes.Ldc_I8, 0L); return;
            case "System.Single": instructions.Add(CilOpCodes.Ldc_R4, 0f); return;
            case "System.Double": instructions.Add(CilOpCodes.Ldc_R8, 0d); return;
        }

        instructions.Add(CilOpCodes.Ldc_I4_0);
        instructions.Add(CilOpCodes.Conv_I);
    }

    private static void PushDefaultOf(TypeAnalysisContext type, CilInstructionCollection instructions)
    {
        //TODO Remove this, we should be handling arguments correctly in ISIL resolution, this is a hack to emit balanced stacks.
        //TODO At the *very* least we should emit a console.writeline saying that we did this.
        if (IsReferenceLike(type) || type is GenericParameterTypeAnalysisContext)
        {
            instructions.Add(CilOpCodes.Ldnull);
            return;
        }

        switch (type.FullName)
        {
            case "System.Single": instructions.Add(CilOpCodes.Ldc_R4, 0f); break;
            case "System.Double": instructions.Add(CilOpCodes.Ldc_R8, 0d); break;
            case "System.Int64" or "System.UInt64": instructions.Add(CilOpCodes.Ldc_I8, 0L); break;
            default: instructions.Add(CilOpCodes.Ldc_I4_0); break;
        }
    }

    private static bool IsBoolean(IOperand operand, MethodAnalysisContext context) =>
        operand is LocalVariable { Type: { } type } && type == context.AppContext.SystemTypes.SystemBooleanType;

    private static bool IsZeroConstant(IOperand operand) => operand is Immediate { Value: 0 };

    private static TypeAnalysisContext? DestinationType(IOperand destination) =>
        destination switch
        {
            LocalVariable local => local.Type,
            FieldReference field => field.Field.FieldType,
            ArrayAccess { Array.Type: SzArrayTypeAnalysisContext array } => array.ElementType,
            _ => null
        };

    private static void LoadArrayIndex(ArrayAccess access, MethodDefinition method,
        Dictionary<LocalVariable, CilLocalVariable> locals, IMethodDescriptor writeLine)
    {
        LoadOperand(access.Index, method, locals, writeLine);
        var instructions = method.CilMethodBody!.Instructions;
        if (access is ArrayRecovery.ByteOffsetAccess translated)
        {
            instructions.Add(translated.Index is LocalVariable { Type.FullName: "System.UInt32" or "System.UInt64" or "System.UIntPtr" }
                ? CilOpCodes.Conv_U8
                : CilOpCodes.Conv_I8);
            if (translated.Bias != 0)
            {
                instructions.Add(CilOpCodes.Ldc_I8, translated.Bias);
                instructions.Add(CilOpCodes.Add);
            }
            instructions.Add(CilOpCodes.Ldc_I8, translated.Stride);
            instructions.Add(CilOpCodes.Div);
            instructions.Add(CilOpCodes.Conv_I);
        }
        else if (access.Index is Immediate { Value: < int.MinValue or > int.MaxValue }
                 or LocalVariable { Type.FullName: "System.Int64" or "System.UInt64" })
        {
            instructions.Add(CilOpCodes.Conv_I);
        }
    }

    private static void LoadLocal(LocalVariable local, MethodDefinition method, Dictionary<LocalVariable, CilLocalVariable> locals)
    {
        var instructions = method.CilMethodBody!.Instructions;

        if (local.IsThis)
        {
            instructions.Add(CilOpCodes.Ldarg_0);
            return;
        }

        var parameter = method.Parameters.FirstOrDefault(p => p.Name == local.Name);

        if (parameter != null)
            instructions.Add(CilOpCodes.Ldarg, parameter);
        else
            instructions.Add(CilOpCodes.Ldloc, locals[local]);
    }

    private static void LoadLocalAddress(LocalVariable local, MethodDefinition method,
        Dictionary<LocalVariable, CilLocalVariable> locals)
    {
        var instructions = method.CilMethodBody!.Instructions;
        if (local.IsThis)
        {
            // On a value-type instance method, arg 0 is already a managed pointer to 'this'.
            if (local.Type?.IsValueType == true)
                instructions.Add(CilOpCodes.Ldarg_0);
            else if (method.Parameters.ThisParameter is { } thisParameter)
                instructions.Add(CilOpCodes.Ldarga, thisParameter);
            else
                instructions.Add(CilOpCodes.Ldloca, locals[local]);
            return;
        }

        var parameter = method.Parameters.FirstOrDefault(p => p.Name == local.Name);
        if (parameter != null)
            instructions.Add(CilOpCodes.Ldarga, parameter);
        else
            instructions.Add(CilOpCodes.Ldloca, locals[local]);
    }

    private static void LoadFieldReceiver(FieldReference field, MethodDefinition method,
        Dictionary<LocalVariable, CilLocalVariable> locals)
    {
        if (!field.RootField.IsStatic)
        {
            // Value-type this and explicit ref parameters already arrive as managed pointers.
            if (field.Local is { IsThis: false, Type.IsValueType: true })
                LoadLocalAddress(field.Local, method, locals);
            else
                LoadLocal(field.Local, method, locals);
        }

        var instructions = method.CilMethodBody!.Instructions;
        for (var i = 0; i < field.Chain.Count - 1; i++)
        {
            var parent = field.Chain[i];
            instructions.Add(parent.IsStatic ? CilOpCodes.Ldsflda : CilOpCodes.Ldflda, parent.ToFieldDescriptor());
        }
    }

    private static void StoreToOperand(IOperand operand, MethodDefinition method,
        Dictionary<LocalVariable, CilLocalVariable> locals, IMethodDescriptor writeLine)
    {
        var instructions = method.CilMethodBody!.Instructions;

        switch (operand)
        {
            case LocalVariable local:
                if (local.IsThis && method.Parameters.ThisParameter is { } thisParam)
                {
                    instructions.Add(CilOpCodes.Starg, thisParam);
                    break;
                }

                var parameter = method.Parameters.FirstOrDefault(p => p.Name == local.Name);
                if (parameter != null)
                    instructions.Add(CilOpCodes.Starg, parameter);
                else
                    instructions.Add(CilOpCodes.Stloc, locals[local]);
                break;

            case FieldReference field:
                var fieldDescriptor = field.Field.ToFieldDescriptor();

                if (field.Field.IsStatic)
                {
                    instructions.Add(CilOpCodes.Stsfld, fieldDescriptor);
                    break;
                }

                // stfld wants the object underneath the value, but the value is already on the stack, so
                // park it in a temporary while we load the object.
                var scratch = new CilLocalVariable(field.Field.FieldType.ToTypeSignature());
                method.CilMethodBody!.LocalVariables.Add(scratch);

                instructions.Add(CilOpCodes.Stloc, scratch);
                LoadFieldReceiver(field, method, locals);
                instructions.Add(CilOpCodes.Ldloc, scratch);
                instructions.Add(CilOpCodes.Stfld, fieldDescriptor);
                break;

            case ArrayAccess arrayAccess:
                // stelem needs array and index before the value, so the same trick as stfld
                var elementType = ((SzArrayTypeAnalysisContext)arrayAccess.Array.Type!).ElementType;
                var elementScratch = new CilLocalVariable(elementType.ToTypeSignature());
                method.CilMethodBody!.LocalVariables.Add(elementScratch);

                instructions.Add(CilOpCodes.Stloc, elementScratch);
                LoadLocal(arrayAccess.Array, method, locals);
                LoadArrayIndex(arrayAccess, method, locals, writeLine);
                instructions.Add(CilOpCodes.Ldloc, elementScratch);
                instructions.Add(CilOpCodes.Stelem, elementType.ToTypeSignature().ToTypeDefOrRef());
                break;

            case MemoryOperand { Index: null, Addend: 0, Scale: 0,
                    Base: LocalVariable { Type: ByRefTypeAnalysisContext byRefType } byRefTarget }:
                var pointeeType = byRefType.ElementType;
                var pointeeScratch = new CilLocalVariable(pointeeType.ToTypeSignature());
                method.CilMethodBody!.LocalVariables.Add(pointeeScratch);

                instructions.Add(CilOpCodes.Stloc, pointeeScratch);
                LoadLocal(byRefTarget, method, locals);
                instructions.Add(CilOpCodes.Ldloc, pointeeScratch);
                StorePointee(pointeeType, instructions);
                break;

            case MemoryOperand:
                instructions.Add(CilOpCodes.Ldstr, Diagnostic("Unmanaged memory store: " + operand));
                instructions.Add(CilOpCodes.Call, writeLine);
                instructions.Add(CilOpCodes.Pop);
                break;

            default:
                instructions.Add(CilOpCodes.Ldstr, Diagnostic($"Store into unknown operand: {operand}"));
                instructions.Add(CilOpCodes.Call, writeLine);
                instructions.Add(CilOpCodes.Pop);
                break;
        }
    }

    private static bool NeedsTypedIndirectAccess(TypeAnalysisContext referent) =>
        referent.IsValueType || referent is GenericParameterTypeAnalysisContext or PointerTypeAnalysisContext;

    private static void StorePointee(TypeAnalysisContext referent, CilInstructionCollection instructions)
    {
        if (NeedsTypedIndirectAccess(referent))
            instructions.Add(CilOpCodes.Stobj, referent.ToTypeSignature().ToTypeDefOrRef());
        else
            instructions.Add(CilOpCodes.Stind_Ref);
    }
}
