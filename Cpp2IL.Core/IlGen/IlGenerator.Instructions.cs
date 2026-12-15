using System.Collections.Generic;
using System.Linq;
using System.Reflection;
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
    private static void GenerateInstructions(Instruction instruction, MethodAnalysisContext context,
        MethodDefinition method, Dictionary<LocalVariable, CilLocalVariable> locals, IMethodDescriptor writeLine,
        List<Graphs.Block> orderedBlocks)
    {
        var body = method.CilMethodBody!;
        var instructions = body.Instructions;
        var module = method.DeclaringModule!;

        switch (instruction.OpCode)
        {
            case OpCode.Invalid:
                instructions.Add(CilOpCodes.Ldstr, Diagnostic($"Invalid instruction: {instruction}"));
                instructions.Add(CilOpCodes.Call, writeLine);
                break;

            case OpCode.NotImplemented:
                instructions.Add(CilOpCodes.Ldstr, Diagnostic($"Not implemented instruction: {instruction.Operands[0]}"));
                instructions.Add(CilOpCodes.Call, writeLine);
                break;

            case OpCode.Interrupt:
            case OpCode.Nop:
                instructions.Add(CilOpCodes.Nop);
                break;

            case OpCode.Move:
                if (instruction.Operands[0] is FieldReference field) // stfld takes instance before value so LoadOperand StoreToOperand doesn't work
                {
                    LoadFieldReceiver(field, method, locals);
                    LoadOperand(instruction.Operands[1], method, locals, writeLine, field.Field.FieldType);
                    instructions.Add(field.Field.IsStatic ? CilOpCodes.Stsfld : CilOpCodes.Stfld, field.Field.ToFieldDescriptor());
                    break;
                }

                // A caller's copy of a by-value struct is built one field at a time, and the first field
                // shares its address with the value itself, so the store reaches us as a write of a
                // single field's type into the whole slot. Put the value in the matching field instead
                // of overwriting the slot with a scalar.
                if (TryEmitStructFieldStore(instruction, context, method, locals, writeLine))
                    break;

                // stelem needs array and index before the value, so like stfld it can't go through LoadOperand/StoreToOperand.
                // This also lets ILSpy handle it as a proper array initializer
                if (instruction.Operands[0] is ArrayAccess { Array.Type: SzArrayTypeAnalysisContext { ElementType: { } stored } } target)
                {
                    LoadLocal(target.Array, method, locals);
                    LoadArrayIndex(target, method, locals, writeLine);
                    LoadOperand(instruction.Operands[1], method, locals, writeLine, stored);
                    instructions.Add(CilOpCodes.Stelem, stored.ToTypeSignature().ToTypeDefOrRef());
                    break;
                }

                if (instruction.Operands[0] is MemoryOperand { Index: null, Addend: 0, Scale: 0,
                        Base: LocalVariable { Type: ByRefTypeAnalysisContext byRefType } byRefTarget })
                {
                    LoadLocal(byRefTarget, method, locals);
                    LoadOperand(instruction.Operands[1], method, locals, writeLine, byRefType.ElementType);
                    StorePointee(byRefType.ElementType, instructions);
                    break;
                }

                LoadOperand(instruction.Operands[1], method, locals, writeLine, DestinationType(instruction.Operands[0]));
                StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                break;

            case OpCode.NewArr:
            {
                var newArrayElement = (instruction.Operands.Count > 1 ? AllocatedType(instruction.Operands[1]) : null) is SzArrayTypeAnalysisContext sz
                    ? sz.ElementType
                    : instruction.Operands[0] is LocalVariable { Type: SzArrayTypeAnalysisContext destSz }
                        ? destSz.ElementType
                        : null;
                if (newArrayElement != null && instruction.Operands.Count > 2)
                {
                    LoadOperand(instruction.Operands[2], method, locals, writeLine);
                    instructions.Add(CilOpCodes.Newarr, newArrayElement.ToTypeSignature().ToTypeDefOrRef());
                }
                else
                {
                    NoteUnresolved(instructions, writeLine, $"Unresolved NewArr: {(instruction.Operands.Count > 1 ? instruction.Operands[1] : instruction)}");
                    instructions.Add(CilOpCodes.Ldnull);
                }

                StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                break;
            }

            case OpCode.Newobj:
                // Try explicit constructor-and-args Newobj first, then fuse Newobj + follow up .ctor,
                // then parameterless .ctor, then a bare allocation, else report and fall back.
                if (instruction.Operands is [_, MethodAnalysisContext directCtor, ..])
                {
                    var directArgs = instruction.Operands.Skip(2).Take(directCtor.Parameters.Count).ToList();
                    for (var i = 0; i < directArgs.Count; i++)
                        LoadOperand(directArgs[i], method, locals, writeLine, directCtor.Parameters[i].ParameterType);

                    instructions.Add(CilOpCodes.Newobj, directCtor.ToMethodDescriptor());
                    StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                }
                else if (TryMatchConstructorCall(context, instruction, orderedBlocks, out var constructorCall, out var canHoist, out var canSink)
                         && constructorCall.Operands is [MethodAnalysisContext constructor, _, ..]
                         && ResolveMatchedConstructor(instruction, constructor, out var constructed, out var emitUninitializedForObjectCtor))
                {
                    if (emitUninitializedForObjectCtor is { } uninitSubtype)
                    {
                        // Base System.Object::.ctor() was inlined/called for a concrete subtype with no
                        // matching 0-arg constructor (e.g. compiler-generated iterator state machine).
                        // Never emit `new System.Object()` into a subtype local.
                        EmitUninitializedObject(uninitSubtype, module.CorLibTypeFactory, instructions);
                        StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                        constructorCall.OpCode = OpCode.Nop;
                        constructorCall.SetOperands();
                    }
                    else
                    {
                        // Operands run [ctor, newObject, arguments..., methodInfo], so take only as many as
                        // the constructor declares (i.e. drop methodInfo)
                        var constructorArgs = constructorCall.Operands.Skip(ConstructorReceiverIndex(constructorCall) + 1).Take(constructed!.Parameters.Count).ToList();
                        if (canHoist)
                        {
                            for (var i = 0; i < constructorArgs.Count; i++)
                                LoadOperand(constructorArgs[i], method, locals, writeLine, constructed.Parameters[i].ParameterType);

                            instructions.Add(CilOpCodes.Newobj, constructed.ToMethodDescriptor());
                            StoreToOperand(instruction.Operands[0], method, locals, writeLine);

                            constructorCall.OpCode = OpCode.Nop;
                            constructorCall.SetOperands();
                        }
                        else if (canSink)
                        {
                            // Intervening instructions compute or may clobber constructor arguments.
                            // Sink the allocation down to the constructor call site instead of hoisting
                            // `.ctor` above its argument computations.
                            constructorCall.OpCode = OpCode.Newobj;
                            constructorCall.SetOperands([instruction.Operands[0], constructed, .. constructorArgs]);
                            instructions.Add(CilOpCodes.Nop);
                        }
                    }
                }
                else if (instruction.Operands.Count > 1 && AllocatedType(instruction.Operands[1]) is { } allocatedType
                         && FindParameterlessConstructor(allocatedType) is { } parameterlessCtor)
                {
                    // Nothing to fuse with, so the allocation was self-contained. The type is still right, so construct it bare.
                    instructions.Add(CilOpCodes.Newobj, parameterlessCtor.ToMethodDescriptor());
                    StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                }
                else if (instruction.Operands.Count > 1 && AllocatedType(instruction.Operands[1]) is { } uninitializedType
                         && CanAllocateUninitialized(uninitializedType))
                {
                    // il2cpp_object_new allocates the instance without running a constructor, and
                    // the constructor body was inlined into the field stores that follow. There is
                    // no managed constructor call to fold in, so allocate the same empty instance.
                    EmitUninitializedObject(uninitializedType, module.CorLibTypeFactory, instructions);
                    StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                }
                else if (instruction.Operands.Count > 1 && AllocatedType(instruction.Operands[1]) is { } allocatedValueType
                         && IsAllocatableValueType(allocatedValueType))
                {
                    // il2cpp_object_new on a value type's class hands back a zeroed box, which is
                    // default(T): a constructor would only write its fields again.
                    var value = new CilLocalVariable(allocatedValueType.ToTypeSignature());
                    body.LocalVariables.Add(value);
                    instructions.Add(CilOpCodes.Ldloca, value);
                    instructions.Add(CilOpCodes.Initobj, allocatedValueType.ToTypeSignature().ToTypeDefOrRef());
                    instructions.Add(CilOpCodes.Ldloc, value);
                    if (instruction.Operands[0] is not LocalVariable { Type: { } destinationType }
                        || !IsSameType(destinationType, allocatedValueType))
                        instructions.Add(CilOpCodes.Box, allocatedValueType.ToTypeSignature().ToTypeDefOrRef());
                    StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                }
                else
                {
                    if (instruction.Operands.Count > 1)
                        NoteUnresolved(instructions, writeLine, $"Unresolved Newobj: {instruction.Operands[1]}");
                    instructions.Add(CilOpCodes.Ldnull);
                    StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                }
                break;

            case OpCode.Box:
                if (instruction.Operands is [_, TypeAnalysisContext boxedType, var boxedValue])
                {
                    // il2cpp_value_box takes the value by address, but IL boxes it by value
                    LoadOperand(boxedValue is AddressOf { Target: LocalVariable byRef } ? byRef : boxedValue, method, locals, writeLine, boxedType);
                    instructions.Add(CilOpCodes.Box, boxedType.ToTypeSignature().ToTypeDefOrRef());
                }
                else
                {
                    if (instruction.Operands.Count > 1)
                        NoteUnresolved(instructions, writeLine, $"Unresolved Box: {instruction.Operands[1]}");
                    instructions.Add(CilOpCodes.Ldnull);
                }

                StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                break;

            case OpCode.IsInst:
                if (instruction.Operands is [_, TypeAnalysisContext isInstType, var isInstValue])
                {
                    LoadOperand(isInstValue, method, locals, writeLine, context.AppContext.SystemTypes.SystemObjectType);
                    instructions.Add(CilOpCodes.Isinst, isInstType.ToTypeSignature().ToTypeDefOrRef());
                }
                else
                    instructions.Add(CilOpCodes.Ldnull);

                StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                break;

            case OpCode.Unbox:
                if (instruction.Operands is [LocalVariable unboxed, TypeAnalysisContext unboxedType, var box])
                {
                    LoadOperand(box, method, locals, writeLine, context.AppContext.SystemTypes.SystemObjectType);
                    var unbox = new CilInstruction(CilOpCodes.Unbox_Any, unboxedType.ToTypeSignature().ToTypeDefOrRef());
                    if (unboxedType is GenericParameterTypeAnalysisContext)
                    {
                        // The native class check dereferences the box, even though unbox.any
                        // on a generic parameter instantiated with a reference type accepts null.
                        instructions.Add(CilOpCodes.Dup);
                        instructions.Add(CilOpCodes.Brtrue, new CilInstructionLabel(unbox));
                        instructions.Add(CilOpCodes.Pop);
                        instructions.Add(CilOpCodes.Ldnull);
                        instructions.Add(CilOpCodes.Throw);
                    }
                    instructions.Add(unbox);
                    StoreToOperand(unboxed, method, locals, writeLine);
                }
                break;

            case OpCode.NumericConvert:
                if (instruction.Operands is [_, TypeAnalysisContext convertedType, var convertedValue])
                {
                    var sourceType = StoredType(convertedValue, context);
                    var sourceExpected = sourceType is { IsValueType: true, IsEnumType: false }
                        && !sourceType.Type.IsIl2CppPrimitive()
                        && MetadataResolver.FindFieldChain(sourceType, false, 0) is { Count: > 0 } leadChain
                        ? leadChain[^1].FieldType
                        : null;
                    LoadOperand(convertedValue, method, locals, writeLine, sourceExpected);
                    if (convertedType.FullName is "System.Single" or "System.Double"
                        && IsUnsignedIntegerForFloatConversion(sourceType))
                        instructions.Add(CilOpCodes.Conv_R_Un);
                    if (ConvertedTypeOpCode(convertedType) is { } conversion)
                        instructions.Add(conversion);
                }
                else
                    instructions.Add(CilOpCodes.Nop);

                StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                break;

            case OpCode.Throw:
                if (instruction.Operands is [TypeAnalysisContext exceptionType]
                    && exceptionType.Methods.FirstOrDefault(m => m.Name == ".ctor" && m.Parameters.Count == 0) is { } exceptionCtor)
                    instructions.Add(CilOpCodes.Newobj, exceptionCtor.ToMethodDescriptor());
                else if (instruction.Operands is [LocalVariable or FieldReference])
                    LoadOperand(instruction.Operands[0], method, locals, writeLine); // an already-constructed exception
                else
                    instructions.Add(CilOpCodes.Ldnull);

                instructions.Add(CilOpCodes.Throw);
                break;

            case OpCode.Phi:
                instructions.Add(CilOpCodes.Ldstr, Diagnostic($"Phi opcodes should not exist at this point in decompilation ({instruction})"));
                instructions.Add(CilOpCodes.Call, writeLine);
                break;

            case OpCode.Call:
            case OpCode.CallVoid:
                if (instruction.Operands[0] is not MethodAnalysisContext targetMethod)
                {
                    if (instruction.Operands[0] is Immediate targetAddress)
                        instructions.Add(CilOpCodes.Ldstr, $"Method not found @{targetAddress.UnsignedValue:X}");
                    else // Probably key function. Just the target, the full operand dump is huge and blows the 16MB #US heap limit
                        instructions.Add(CilOpCodes.Ldstr, Diagnostic($"Unknown call target operand: {instruction.Operands[0]}"));

                    instructions.Add(CilOpCodes.Call, writeLine);
                    if (instruction.IsTerminalCall)
                    {
                        instructions.Add(CilOpCodes.Ldnull);
                        instructions.Add(CilOpCodes.Throw);
                    }
                    break;
                }

                var importedMethod = targetMethod.ToMethodDescriptor();

                var thisParamIndex = instruction.OpCode == OpCode.Call ? 2 : 1;
                var callParamIndex = instruction.OpCode == OpCode.Call ? (targetMethod.IsStatic ? 2 : 3) : (targetMethod.IsStatic ? 1 : 2);
                // A call whose target was only identified after lifting still carries the operands the
                // unknown-callee convention gave it, which may be fewer than the method actually takes.
                // The stack still has to match the signature, so anything missing gets a placeholder
                // and an explicit diagnostic emitted before the call arguments are pushed.
                var availableArgs = System.Math.Max(0, instruction.Operands.Count - callParamIndex);
                if (availableArgs < targetMethod.Parameters.Count)
                {
                    instructions.Add(CilOpCodes.Ldstr, Diagnostic($"Missing call argument(s) {availableArgs}..{targetMethod.Parameters.Count - 1} for {targetMethod.FullName}"));
                    instructions.Add(CilOpCodes.Call, writeLine);
                }

                if (!targetMethod.IsStatic) // Load 'this' param
                {
                    // A value type's instance method takes 'this' as a managed pointer even though
                    // DeclaringType names the value, so there is no by-value expectation here.
                    var receiverType = targetMethod.DeclaringType is { IsValueType: true } ? null : targetMethod.DeclaringType;

                    if ((instruction.Operands.Count - 1) >= thisParamIndex)
                    {
                        var receiverOperand = instruction.Operands[thisParamIndex];
                        if (targetMethod.DeclaringType is { IsValueType: true } vtDecl
                            && receiverOperand is LocalVariable { Type: { IsValueType: true } localVt } receiverLocal
                            && localVt is not (ByRefTypeAnalysisContext or PointerTypeAnalysisContext)
                            && IsSameType(localVt, vtDecl))
                        {
                            receiverOperand = new AddressOf(receiverLocal);
                        }

                        LoadOperand(receiverOperand, method, locals, writeLine, receiverType);
                    }
                    else
                    {
                        instructions.Add(CilOpCodes.Ldstr, Diagnostic($"Non static method called without 'this' param ({instruction})"));
                        instructions.Add(CilOpCodes.Call, writeLine);
                        instructions.Add(CilOpCodes.Ldnull);
                    }
                }

                // Load normal params
                for (var i = 0; i < targetMethod.Parameters.Count; i++)
                {
                    var parameterType = targetMethod.Parameters[i].ParameterType;

                    if (i < availableArgs)
                        LoadOperand(instruction.Operands[callParamIndex + i], method, locals, writeLine, parameterType);
                    else
                        PushDefaultOf(parameterType, instructions);
                }

                instructions.Add(instruction.IsVirtualCall ? CilOpCodes.Callvirt : CilOpCodes.Call, importedMethod);

                // the lifter's guess at whether the callee returns anything can disagree with the
                // signature we later resolved, so go by the signature and balance the stack
                if (!targetMethod.IsVoid)
                {
                    if (instruction.OpCode == OpCode.Call)
                        StoreToOperand(instruction.Operands[1], method, locals, writeLine);
                    else
                        instructions.Add(CilOpCodes.Pop);
                }

                if (instruction.IsTerminalCall)
                {
                    instructions.Add(CilOpCodes.Ldnull);
                    instructions.Add(CilOpCodes.Throw);
                }

                break;

            case OpCode.IndirectCall:
                instructions.Add(CilOpCodes.Ldstr, Diagnostic($"Indirect call: {instruction.Operands[0]} (should have been resolved before IL gen)"));
                instructions.Add(CilOpCodes.Call, writeLine);
                break;

            case OpCode.Return:
                if (!context.IsVoid && instruction.Operands.Count == 0)
                {
                    instructions.Add(CilOpCodes.Ldstr, Diagnostic($"Missing return value for {context.FullName}"));
                    instructions.Add(CilOpCodes.Call, writeLine);
                    EmitDefaultReturn(context, method);
                    break;
                }
                if (!context.IsVoid)
                    LoadOperand(instruction.Operands[0], method, locals, writeLine, context.ReturnType);
                instructions.Add(CilOpCodes.Ret);
                break;

            case OpCode.Jump:
                instructions.Add(CilOpCodes.Br, new CilInstructionLabel());
                break;

            case OpCode.ConditionalJump:
                LoadOperand(instruction.Operands[1], method, locals, writeLine);
                instructions.Add(CilOpCodes.Brtrue, new CilInstructionLabel());
                break;

            case OpCode.IndirectJump:
                instructions.Add(CilOpCodes.Ldstr, Diagnostic($"Indirect jump: {instruction.Operands[0]} (should have been resolved before IL gen)"));
                instructions.Add(CilOpCodes.Call, writeLine);
                EmitDefaultReturn(context, method);
                break;

            case OpCode.ShiftStack:
                instructions.Add(CilOpCodes.Ldstr, Diagnostic($"Stack shift: {instruction} (stack analysis should have removed these)"));
                instructions.Add(CilOpCodes.Call, writeLine);
                break;

            case OpCode.CheckEqual:
            case OpCode.CheckGreater:
            case OpCode.CheckLess:
            case OpCode.CheckNotEqual:
            case OpCode.CheckGreaterOrEqual:
            case OpCode.CheckLessOrEqual:
            case OpCode.CheckGreaterUnsigned:
            case OpCode.CheckLessUnsigned:
            case OpCode.CheckGreaterOrEqualUnsigned:
            case OpCode.CheckLessOrEqualUnsigned:

            case OpCode.Add:
            case OpCode.Subtract:
            case OpCode.Multiply:
            case OpCode.Divide:
            case OpCode.DivideUnsigned:
            case OpCode.Modulo:
            case OpCode.ModuloUnsigned:

            case OpCode.ShiftLeft:
            case OpCode.ShiftRight:
            case OpCode.ShiftRightUnsigned:

            case OpCode.And:
            case OpCode.Or:
            case OpCode.Xor:
                // klass pointer read => GetType
                if (instruction.OpCode is OpCode.CheckEqual or OpCode.CheckNotEqual
                    && TryEmitExactTypeComparison(instruction, method, locals, writeLine))
                    break;

                // Float arithmetic on a promoted integer operand needs an explicit conversion, so both
                // operands are coerced to the (float) result type. A no-op when they already match.
                var floatType = FloatArithmeticType(instruction);
                var floatConversion = ConvertedTypeOpCode(floatType);

                // A comparison is only meaningful between operands of one type, so each side tells the
                // other what to be. This is what makes `0xFFFFFF9C` a 32-bit -100 next to an int, and
                // what makes a struct's offset-0 field be read next to an int literal.
                var isComparison = instruction.OpCode.IsComparison();
                var leftExpected = isComparison ? ComparisonSiblingType(instruction.Operands[2], context) : null;
                var rightExpected = isComparison ? ComparisonSiblingType(instruction.Operands[1], context) : null;

                LoadOperand(instruction.Operands[1], method, locals, writeLine, floatType ?? leftExpected);
                if (floatConversion is { } conv1)
                {
                    if (IsUnsignedIntegerForFloatConversion(StoredType(instruction.Operands[1], context)))
                        instructions.Add(CilOpCodes.Conv_R_Un);
                    instructions.Add(conv1);
                }
                LoadOperand(instruction.Operands[2], method, locals, writeLine, floatType ?? rightExpected ?? (isComparison ? null : instruction.ResultTypeHint));
                if (floatConversion is { } conv2)
                {
                    if (IsUnsignedIntegerForFloatConversion(StoredType(instruction.Operands[2], context)))
                        instructions.Add(CilOpCodes.Conv_R_Un);
                    instructions.Add(conv2);
                }

                switch (instruction.OpCode)
                {
                    case OpCode.CheckEqual: instructions.Add(CilOpCodes.Ceq); break;
                    case OpCode.CheckGreater: instructions.Add(CilOpCodes.Cgt); break;
                    case OpCode.CheckLess: instructions.Add(CilOpCodes.Clt); break;
                    case OpCode.CheckGreaterUnsigned: instructions.Add(CilOpCodes.Cgt_Un); break;
                    case OpCode.CheckLessUnsigned: instructions.Add(CilOpCodes.Clt_Un); break;

                    // a != b  ==  (a == b) == 0
                    case OpCode.CheckNotEqual:
                        instructions.Add(CilOpCodes.Ceq);
                        instructions.Add(CilOpCodes.Ldc_I4_0);
                        instructions.Add(CilOpCodes.Ceq);
                        break;
                    // a >= b  ==  !(a < b)
                    case OpCode.CheckGreaterOrEqual:
                        instructions.Add(CilOpCodes.Clt);
                        instructions.Add(CilOpCodes.Ldc_I4_0);
                        instructions.Add(CilOpCodes.Ceq);
                        break;
                    // a <= b  ==  !(a > b)
                    case OpCode.CheckLessOrEqual:
                        instructions.Add(CilOpCodes.Cgt);
                        instructions.Add(CilOpCodes.Ldc_I4_0);
                        instructions.Add(CilOpCodes.Ceq);
                        break;
                    // a >=_u b  ==  !(a <_u b)
                    case OpCode.CheckGreaterOrEqualUnsigned:
                        instructions.Add(CilOpCodes.Clt_Un);
                        instructions.Add(CilOpCodes.Ldc_I4_0);
                        instructions.Add(CilOpCodes.Ceq);
                        break;
                    // a <=_u b  ==  !(a >_u b)
                    case OpCode.CheckLessOrEqualUnsigned:
                        instructions.Add(CilOpCodes.Cgt_Un);
                        instructions.Add(CilOpCodes.Ldc_I4_0);
                        instructions.Add(CilOpCodes.Ceq);
                        break;

                    case OpCode.Add: instructions.Add(CilOpCodes.Add); break;
                    case OpCode.Subtract: instructions.Add(CilOpCodes.Sub); break;
                    case OpCode.Multiply: instructions.Add(CilOpCodes.Mul); break;
                    case OpCode.Divide: instructions.Add(CilOpCodes.Div); break;
                    case OpCode.DivideUnsigned: instructions.Add(CilOpCodes.Div_Un); break;
                    case OpCode.Modulo: instructions.Add(CilOpCodes.Rem); break;
                    case OpCode.ModuloUnsigned: instructions.Add(CilOpCodes.Rem_Un); break;

                    case OpCode.ShiftLeft: instructions.Add(CilOpCodes.Shl); break;
                    case OpCode.ShiftRight: instructions.Add(CilOpCodes.Shr); break;
                    case OpCode.ShiftRightUnsigned: instructions.Add(CilOpCodes.Shr_Un); break;

                    case OpCode.And: instructions.Add(CilOpCodes.And); break;
                    case OpCode.Or: instructions.Add(CilOpCodes.Or); break;
                    case OpCode.Xor: instructions.Add(CilOpCodes.Xor); break;
                }

                StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                break;

            case OpCode.Not:
            case OpCode.BitwiseNot:
            case OpCode.Negate:
                LoadOperand(instruction.Operands[1], method, locals, writeLine);

                if (instruction.OpCode == OpCode.Negate)
                    instructions.Add(CilOpCodes.Neg);
                else if (instruction.OpCode == OpCode.Not)
                {
                    instructions.Add(CilOpCodes.Ldc_I4_0);
                    instructions.Add(CilOpCodes.Ceq);
                }
                else
                    instructions.Add(CilOpCodes.Not);

                StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                break;

            default:
                instructions.Add(CilOpCodes.Ldstr, Diagnostic($"Unknown instruction: {instruction}"));
                instructions.Add(CilOpCodes.Call, writeLine);
                break;
        }
    }

    // A struct slot only ever receives a value of one of its own fields this way - a whole-struct copy
    // names the struct type, and an initialised slot is stored through its address elsewhere.
    private static bool TryEmitStructFieldStore(Instruction instruction, MethodAnalysisContext context, MethodDefinition method,
        Dictionary<LocalVariable, CilLocalVariable> locals, IMethodDescriptor writeLine)
    {
        if (instruction.Operands is not [LocalVariable { Type: { } slotType } slot, var stored])
            return false;

        if (!slotType.IsValueType || slotType.IsEnumType || slotType.Type.IsIl2CppPrimitive())
            return false;

        // `Move slot, 0` is whole-struct zero-initialisation (initobj), not a store to offset 0.
        if (stored is Immediate { Value: 0 })
            return false;

        if (StoredType(stored, context) is not { } storedType
            || !storedType.IsValueType && IsBoxCarrier(storedType)
            || storedType.FullName == slotType.FullName
            || MetadataResolver.FindFieldChainForAccess(slotType, 0, storedType) is not { Count: > 0 } chain)
            return false;

        LoadLocalAddress(slot, method, locals);
        var instructions = method.CilMethodBody!.Instructions;
        for (var i = 0; i < chain.Count - 1; i++)
            instructions.Add(CilOpCodes.Ldflda, chain[i].ToFieldDescriptor());
        LoadOperand(stored, method, locals, writeLine, chain[^1].FieldType);
        instructions.Add(CilOpCodes.Stfld, chain[^1].ToFieldDescriptor());
        return true;
    }

    private static TypeAnalysisContext? StoredType(IOperand operand, MethodAnalysisContext context) => operand switch
    {
        LocalVariable { Type: { } type } => type,
        FieldReference field => field.Field.FieldType,
        ArrayAccess { Array.Type: SzArrayTypeAnalysisContext { ElementType: { } element } } => element,
        FloatLiteral => context.AppContext.SystemTypes.SystemSingleType,
        DoubleLiteral => context.AppContext.SystemTypes.SystemDoubleType,
        Immediate { Value: >= int.MinValue and <= uint.MaxValue } => context.AppContext.SystemTypes.SystemInt32Type,
        Immediate => context.AppContext.SystemTypes.SystemInt64Type,
        _ => null,
    };

    private static bool IsUnsignedIntegerForFloatConversion(TypeAnalysisContext? type) =>
        type?.FullName is "System.UInt32" or "System.UInt64" or "System.UIntPtr";

    private static int ConstructorReceiverIndex(Instruction constructorCall) => constructorCall.OpCode == OpCode.CallVoid ? 1 : 2;

    // Try find the follow-up `.ctor` call after a `Newobj`, only along a straight-line path where
    // the allocated local is untouched in between. Reports whether hoisting `.ctor` up to `newobj`
    // is safe (no intervening writes to constructor arguments or aliasing side effects), and whether
    // both live in the same block (allowing safe sinking when hoisting is blocked).
    private static bool TryMatchConstructorCall(MethodAnalysisContext context, Instruction newobj,
        List<Graphs.Block> orderedBlocks, out Instruction constructorCall, out bool canHoist, out bool canSink)
    {
        constructorCall = null!;
        canHoist = false;
        canSink = false;

        var cfg = context.ControlFlowGraph!;
        var newObject = newobj.Operands[0] as LocalVariable;
        if (newObject == null)
            return false;

        var startBlock = cfg.FindBlockByInstruction(newobj);
        if (startBlock == null)
            return false;

        var startIndex = startBlock.Instructions.IndexOf(newobj);
        if (startIndex < 0)
            return false;

        var intervening = new List<Instruction>();
        var visited = new HashSet<Graphs.Block> { startBlock };
        var currentBlock = startBlock;
        var index = startIndex + 1;

        while (true)
        {
            for (; index < currentBlock.Instructions.Count; index++)
            {
                var candidate = currentBlock.Instructions[index];
                if (candidate is { OpCode: OpCode.Call or OpCode.CallVoid, Operands: [MethodAnalysisContext { Name: ".ctor" }, ..] })
                {
                    var receiver = ConstructorReceiverIndex(candidate);
                    if (candidate.Operands.Count > receiver && ReferenceEquals(candidate.Operands[receiver], newObject))
                    {
                        constructorCall = candidate;
                        canHoist = CanHoistConstructorCall(candidate, intervening);
                        canSink = ReferenceEquals(currentBlock, startBlock)
                            || orderedBlocks.IndexOf(currentBlock) > orderedBlocks.IndexOf(startBlock);
                        return canHoist || canSink;
                    }
                }

                // If `newObject` is read, addressed, or overwritten before `.ctor`, fusing cannot move it.
                if (candidate.Operands.Any(op => Instruction.EnumerateLocals(op, includeStaticFieldReceivers: true).Any(l => ReferenceEquals(l, newObject))))
                    return false;

                intervening.Add(candidate);
            }

            // Only follow unconditional straight-line fallthrough blocks so we never hoist `.ctor`
            // out of a conditional arm or across a join.
            if (currentBlock.Successors.Count != 1)
                return false;

            var next = currentBlock.Successors[0];
            if (next == cfg.ExitBlock || next.Predecessors.Count != 1 || !visited.Add(next))
                return false;

            currentBlock = next;
            index = 0;
        }
    }

    private static bool CanHoistConstructorCall(Instruction constructorCall, List<Instruction> intervening)
    {
        if (intervening.Count == 0)
            return true;

        var constructor = (MethodAnalysisContext)constructorCall.Operands[0];
        var args = constructorCall.Operands.Skip(ConstructorReceiverIndex(constructorCall) + 1).Take(constructor.Parameters.Count).ToList();

        var argLocals = new HashSet<LocalVariable>();
        var readsStorage = false;
        foreach (var arg in args)
        {
            foreach (var local in Instruction.EnumerateLocals(arg, includeStaticFieldReceivers: true))
                argLocals.Add(local);

            if (arg is FieldReference or MemoryOperand or ArrayAccess or ArrayLength or AddressOf)
                readsStorage = true;
        }

        foreach (var step in intervening)
        {
            if (step.OpCode is OpCode.Nop or OpCode.Jump)
                continue;

            if (step.Destination is LocalVariable written && argLocals.Contains(written))
                return false;

            if (step.ImplicitResultLocal is { } implicitWritten && argLocals.Contains(implicitWritten))
                return false;

            // A call, throw, or store between allocation and constructor can alter observable order
            // or mutate storage that constructor arguments (or the constructor body itself) read.
            if (step.IsCall || step.OpCode is OpCode.IndirectCall or OpCode.Throw or OpCode.Newobj or OpCode.NewArr)
                return false;

            if (step.Destination is FieldReference or MemoryOperand or ArrayAccess)
                return false;

            if (readsStorage && step.Operands.Any(op => op is AddressOf))
                return false;
        }

        return true;
    }

    // The type a native allocation operand names. il2cpp_object_new is given the runtime class
    // handle for the type, which resolution may have left as a RuntimeClassTypeAnalysisContext.
    private static TypeAnalysisContext? AllocatedType(IOperand operand) => operand switch
    {
        LocalVariable { Type: RuntimeClassTypeAnalysisContext { RepresentedType: var represented } } => represented,
        RuntimeClassTypeAnalysisContext { RepresentedType: var represented } => represented,
        TypeAnalysisContext type => type,
        _ => null,
    };

    private static MethodAnalysisContext? FindParameterlessConstructor(TypeAnalysisContext type)
    {
        var instance = type as GenericInstanceTypeAnalysisContext;
        var definition = instance?.GenericType ?? type;

        // An abstract type or interface has no instance to create; a value type's allocation is a
        // zeroed slot rather than a constructor call.
        if ((definition.Attributes & TypeAttributes.Abstract) != 0 || type.IsValueType || type.IsInterface)
            return null;

        if (definition.Methods.FirstOrDefault(m => m is { Name: ".ctor", IsStatic: false, Parameters.Count: 0 }) is not { } ctor)
            return null;

        return instance == null ? ctor : new ConcreteGenericMethodAnalysisContext(ctor, instance.GenericArguments, []);
    }

    private static bool ResolveMatchedConstructor(
        Instruction newobjInstruction,
        MethodAnalysisContext constructor,
        out MethodAnalysisContext? constructed,
        out TypeAnalysisContext? emitUninitializedForObjectCtor)
    {
        constructed = constructor;
        emitUninitializedForObjectCtor = null;

        var allocated = (newobjInstruction.Operands.Count > 1 ? AllocatedType(newobjInstruction.Operands[1]) : null)
            ?? (newobjInstruction.Operands[0] is LocalVariable { Type: { } destType } ? destType : null);
        if (allocated == null)
            return true;

        var baseType = constructor.DeclaringType;
        if (baseType == null)
            return true;

        var instance = allocated as GenericInstanceTypeAnalysisContext;
        var definition = instance?.GenericType ?? allocated;

        if (definition.IsValueType || definition.IsInterface || !MetadataResolver.IsStrictSubtype(definition, baseType))
            return true;

        if (ConcreteConstructor(constructor, allocated) is { } concrete)
        {
            constructed = concrete;
            return true;
        }

        // Base `System.Object::.ctor()` called after `il2cpp_object_new(ConcreteSubtype)` when
        // ConcreteSubtype has no matching 0-arg constructor (e.g. compiler-generated iterator).
        if (baseType.FullName == "System.Object" && constructor.Parameters.Count == 0 && CanAllocateUninitialized(allocated))
        {
            constructed = null;
            emitUninitializedForObjectCtor = allocated;
            return true;
        }

        // Never fuse `newobj Base::.ctor()` when allocating a concrete strict subtype.
        return false;
    }

    // The allocation names the class il2cpp_object_new was given, while the fused constructor call
    // may belong to a base class whose body the compiler inlined. The allocated type is the
    // concrete type the source created, so its own constructor is the one to emit.
    private static MethodAnalysisContext? ConcreteConstructor(MethodAnalysisContext constructor, TypeAnalysisContext allocated)
    {
        var baseType = constructor.DeclaringType;
        if (baseType == null)
            return null;

        var instance = allocated as GenericInstanceTypeAnalysisContext;
        var definition = instance?.GenericType ?? allocated;
        if (definition.IsValueType || definition.IsInterface
            || (definition.Attributes & TypeAttributes.Abstract) != 0
            || !MetadataResolver.IsStrictSubtype(definition, baseType))
            return null;

        var constructors = definition.Methods.Where(m => m is { IsStatic: false, Name: ".ctor" }).ToList();
        var matching = constructors.Where(m => SameParameterSignature(m, constructor)).ToList();
        if (matching is [var unique])
            return instance == null ? unique : new ConcreteGenericMethodAnalysisContext(unique, instance.GenericArguments, []);

        // `new Derived()` whose base constructor computes its own argument: the derived type's
        // parameterless constructor has to supply what the inlined base body was passed.
        return constructors is [{ Parameters.Count: 0 } parameterless]
            ? instance == null ? parameterless : new ConcreteGenericMethodAnalysisContext(parameterless, instance.GenericArguments, [])
            : null;
    }

    private static bool SameParameterSignature(MethodAnalysisContext constructor, MethodAnalysisContext other) =>
        constructor.Parameters.Count == other.Parameters.Count
        && constructor.Parameters.Zip(other.Parameters, (first, second) => (First: first, Second: second))
            .All(pair => pair.First.ParameterType.FullName == pair.Second.ParameterType.FullName);

    // A reference type whose instance can exist without a managed constructor. An abstract type
    // stays allocatable here: its class handle still names a real allocation, and keeping an
    // uninitialized placeholder is better than dropping the value to null.
    private static bool CanAllocateUninitialized(TypeAnalysisContext type) =>
        !type.IsValueType && !type.IsInterface && type.FullName != "System.String"
        && type is not (SzArrayTypeAnalysisContext or GenericParameterTypeAnalysisContext
            or ByRefTypeAnalysisContext or PointerTypeAnalysisContext);

    // A value type whose zeroed instance can be materialised directly. Generic parameters and
    // runtime handles are not the value type itself.
    private static bool IsAllocatableValueType(TypeAnalysisContext type) =>
        type.IsValueType && type is not (ByRefTypeAnalysisContext or PointerTypeAnalysisContext or GenericParameterTypeAnalysisContext);

    // RuntimeHelpers.GetUninitializedObject is exactly what il2cpp_object_new does for the
    // allocation half of a constructor whose body the compiler inlined into field stores.
    private static void EmitUninitializedObject(TypeAnalysisContext type, CorLibTypeFactory factory, CilInstructionCollection instructions)
    {
        var corLibScope = factory.CorLibScope;
        var systemType = corLibScope.CreateTypeReference("System", "Type").ToTypeSignature(false);
        var getTypeFromHandle = corLibScope.CreateTypeReference("System", "Type")
            .CreateMemberReference("GetTypeFromHandle", MethodSignature.CreateStatic(systemType,
                [corLibScope.CreateTypeReference("System", "RuntimeTypeHandle").ToTypeSignature(true)]));
        var getUninitializedObject = corLibScope.CreateTypeReference("System.Runtime.CompilerServices", "RuntimeHelpers")
            .CreateMemberReference("GetUninitializedObject", MethodSignature.CreateStatic(factory.Object, [systemType]));

        var typeSignature = type.ToTypeSignature().ToTypeDefOrRef();
        instructions.Add(CilOpCodes.Ldtoken, typeSignature);
        instructions.Add(CilOpCodes.Call, getTypeFromHandle);
        instructions.Add(CilOpCodes.Call, getUninitializedObject);
        instructions.Add(CilOpCodes.Castclass, typeSignature);
    }

    private static void NoteUnresolved(CilInstructionCollection instructions, IMethodDescriptor writeLine, string message)
    {
        instructions.Add(CilOpCodes.Ldstr, Diagnostic(message));
        instructions.Add(CilOpCodes.Call, writeLine);
    }

    // The scalar float width an arithmetic instruction computes in. The destination's type decides
    // it, and so does a scalar SSE result hint when the destination local was never typed. The width
    // also applies to both operands: an operand read out of a struct slot is its leading scalar
    // field, and an integer operand is converted to match.
    private static TypeAnalysisContext? FloatArithmeticType(Instruction instruction)
    {
        if (instruction.OpCode is not (OpCode.Add or OpCode.Subtract or OpCode.Multiply or OpCode.Divide or OpCode.Modulo))
            return null;

        var type = instruction.ResultTypeHint ?? (instruction.Operands[0] as LocalVariable)?.Type;
        return type?.FullName is "System.Single" or "System.Double" ? type : null;
    }

    private static CilOpCode? ConvertedTypeOpCode(TypeAnalysisContext? type) =>
        type?.FullName switch
        {
            "System.Single" => CilOpCodes.Conv_R4,
            "System.Double" => CilOpCodes.Conv_R8,
            "System.SByte" => CilOpCodes.Conv_I1,
            "System.Byte" => CilOpCodes.Conv_U1,
            "System.Int16" => CilOpCodes.Conv_I2,
            "System.UInt16" or "System.Char" => CilOpCodes.Conv_U2,
            "System.Int32" => CilOpCodes.Conv_I4,
            "System.UInt32" => CilOpCodes.Conv_U4,
            "System.Int64" => CilOpCodes.Conv_I8,
            "System.UInt64" => CilOpCodes.Conv_U8,
            "System.IntPtr" => CilOpCodes.Conv_I,
            "System.UIntPtr" => CilOpCodes.Conv_U,
            _ => null,
        };

    // A comparison can only compare like with like, so each side tells the other what to be: an int
    // operand makes its sibling a 32-bit int (so 0xFFFFFF9C is -100 rather than a widened long), and a
    // struct compared against an int is read through its own offset-0 field. A non-scalar struct says
    // nothing, and a zero literal says nothing either - `x == 0` against a reference is a null test.
    private static TypeAnalysisContext? ComparisonSiblingType(IOperand operand, MethodAnalysisContext context) => operand switch
    {
        LocalVariable { Type: { } local } => ScalarOrReferenceType(local),
        FieldReference field => ScalarOrReferenceType(field.Field.FieldType),
        ArrayAccess { Array.Type: SzArrayTypeAnalysisContext { ElementType: { } element } } => ScalarOrReferenceType(element),
        MemoryOperand { Index: null, Scale: 0, Addend: 0, Base: LocalVariable { Type: ByRefTypeAnalysisContext { ElementType: { } referent } } }
            => ScalarOrReferenceType(referent),
        FloatLiteral => context.AppContext.SystemTypes.SystemSingleType,
        DoubleLiteral => context.AppContext.SystemTypes.SystemDoubleType,
        Immediate { Value: not 0 and >= int.MinValue and <= 4294967295L } => context.AppContext.SystemTypes.SystemInt32Type,
        _ => null,
    };

    private static TypeAnalysisContext? ScalarOrReferenceType(TypeAnalysisContext type) =>
        !type.IsValueType || type.IsEnumType || type.Type is { } il2CppType && il2CppType.IsIl2CppPrimitive()
            ? type
            : null;
}
