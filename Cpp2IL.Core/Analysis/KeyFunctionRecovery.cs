using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Il2CppApiFunctions;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// Maps calls to KeyFunctionAddresses to their underlying IL opcodes. E.g. il2cpp_codegen_object_new => newobj.
/// Eventually will include box/unbox/throw/etc
/// </summary>
public static class KeyFunctionRecovery
{
    //All of these have the same params in the same order so we treat them as equal.
    private static readonly HashSet<string> ObjectNewFunctions =
    [
        "il2cpp_object_new",
        "il2cpp_vm_object_new",
        "il2cpp_codegen_object_new",
    ];

    //These all take the exception to throw as their only real argument.
    private static readonly HashSet<string> RaiseExceptionFunctions =
    [
        nameof(BaseKeyFunctionAddresses.il2cpp_raise_exception),
        nameof(BaseKeyFunctionAddresses.il2cpp_vm_exception_raise),
        nameof(BaseKeyFunctionAddresses.il2cpp_codegen_raise_exception),
    ];

    //Both take the class to box as and a pointer to the value.
    private static readonly HashSet<string> BoxFunctions =
    [
        nameof(BaseKeyFunctionAddresses.il2cpp_value_box),
        nameof(BaseKeyFunctionAddresses.il2cpp_vm_object_box),
    ];

    private static readonly HashSet<string> TypeObjectFunctions =
    [
        nameof(BaseKeyFunctionAddresses.il2cpp_vm_reflection_get_type_object),
        nameof(BaseKeyFunctionAddresses.il2cpp_type_get_object),
    ];

    private static readonly HashSet<string> ClassFromTypeFunctions =
    [
        nameof(BaseKeyFunctionAddresses.il2cpp_class_from_il2cpp_type),
        nameof(BaseKeyFunctionAddresses.il2cpp_vm_class_from_il2cpp_type),
    ];

    public static void Run(MethodAnalysisContext method)
    {
        var instructions = method.ControlFlowGraph!.Blocks.SelectMany(block => block.Instructions).ToList();
        var defs = new Dictionary<LocalVariable, Instruction>();
        foreach (var insn in instructions)
        {
            if (insn.Destination is LocalVariable dest)
                defs[dest] = insn;
        }

        var byvalOffset = method.AppContext.Binary.PointerSizeBytes == 8 ? 0x20L : 0x10L;

        foreach (var instruction in instructions)
        {
            // The managed IL2CPP wrapper also consumes the native Il2CppType* directly.
            if (instruction.OpCode == OpCode.Call && instruction.Operands[0] is MethodAnalysisContext
                {
                    DeclaringType.FullName: "System.Type", Name: "GetTypeFromHandle",
                    Parameters: [{ ParameterType.FullName: "System.RuntimeTypeHandle" }],
                })
            {
                RewriteTypeObject(instruction, method, defs, byvalOffset);
                continue;
            }

            if (instruction.Operands is not [StringLiteral { Value: var keyFunction }, ..])
                continue;

            if (ObjectNewFunctions.Contains(keyFunction))
                RewriteObjectNew(instruction);
            else if (keyFunction == nameof(BaseKeyFunctionAddresses.il2cpp_codegen_write_barrier))
                RemoveWriteBarrier(instruction);
            else if (RaiseExceptionFunctions.Contains(keyFunction))
                RewriteRaiseException(instruction);
            else if (BoxFunctions.Contains(keyFunction))
                RewriteBox(instruction, defs);
            else if (ClassFromTypeFunctions.Contains(keyFunction))
                RewriteClassFromIl2CppType(instruction, defs, byvalOffset);
            else if (TypeObjectFunctions.Contains(keyFunction))
                RewriteTypeObject(instruction, method, defs, byvalOffset);
            else if (keyFunction == nameof(BaseKeyFunctionAddresses.il2cpp_vm_object_is_inst))
                RewriteIsInst(instruction, method);
            else if (keyFunction == nameof(BaseKeyFunctionAddresses.InternalCalls_Resolve))
                RewriteInternalCallResolve(instruction, method);
            else if (keyFunction == "il2cpp_get_exception_argument_null")
                RewriteArgumentNullFactory(instruction, method, defs);
            else if (keyFunction == "il2cpp_class_get_static_field_data")
                RewriteGetStaticFieldData(instruction, method);
        }
    }

    private static void RemoveWriteBarrier(Instruction instruction)
    {
        instruction.OpCode = OpCode.Nop;
        instruction.SetOperands();
    }
    
    private static void RewriteRaiseException(Instruction instruction)
    {
        // A void call has no return value operand, so the exception is one slot earlier
        var exceptionIndex = instruction.OpCode == OpCode.CallVoid ? 1 : 2;

        if (!instruction.IsCall || instruction.Operands.Count <= exceptionIndex)
            return;

        var exception = instruction.Operands[exceptionIndex];

        instruction.OpCode = OpCode.Throw;
        instruction.SetOperands(exception);
    }

    private static void RewriteBox(Instruction instruction, Dictionary<LocalVariable, Instruction> defs)
    {
        // function name, result, class, address of value.
        if (instruction.OpCode != OpCode.Call || instruction.Operands is not [_, var result, var klass, var value, ..]
            || ResolveClassMetadata(klass, defs) is not { } boxedType)
            return;

        instruction.OpCode = OpCode.Box;
        instruction.SetOperands(result, boxedType, value);
    }

    internal static bool IsConcreteTypeMetadata(TypeAnalysisContext type) =>
        type is not (RuntimeClassTypeAnalysisContext or RuntimeTypeAnalysisContext or RgctxTableTypeAnalysisContext
            or MethodRgctxTableTypeAnalysisContext or StaticFieldStorageTypeAnalysisContext
            or RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext);

    internal static TypeAnalysisContext? ResolveClassMetadata(IOperand operand, Dictionary<LocalVariable, Instruction> defs)
    {
        if (operand is LocalVariable { Type: RuntimeClassTypeAnalysisContext { RepresentedType: var type } })
            return type;

        return ExactTypeCastRecovery.ChaseMoves(operand, defs) switch
        {
            RuntimeClassTypeAnalysisContext { RepresentedType: var represented } => represented,
            LocalVariable { Type: RuntimeClassTypeAnalysisContext { RepresentedType: var represented } } => represented,
            TypeAnalysisContext direct when IsConcreteTypeMetadata(direct) => direct,
            _ => null,
        };
    }

    private static TypeAnalysisContext? ResolveTypeMetadata(IOperand operand, Dictionary<LocalVariable, Instruction> defs, long byvalOffset)
    {
        if (operand is LocalVariable { Type: RuntimeTypeAnalysisContext { RepresentedType: var type } })
            return type;

        return ExactTypeCastRecovery.ChaseMoves(operand, defs) switch
        {
            RuntimeTypeAnalysisContext { RepresentedType: var represented } => represented,
            LocalVariable { Type: RuntimeTypeAnalysisContext { RepresentedType: var represented } } => represented,
            LocalVariable local when defs.TryGetValue(local, out var definition)
                && definition is { OpCode: OpCode.Add, Operands: [_, var klass, Immediate offset] }
                && offset.Value == byvalOffset => ResolveClassMetadata(klass, defs),
            TypeAnalysisContext direct when IsConcreteTypeMetadata(direct) => direct,
            _ => null,
        };
    }

    private static void RewriteClassFromIl2CppType(
        Instruction instruction,
        Dictionary<LocalVariable, Instruction> defs,
        long byvalOffset)
    {
        if (instruction.OpCode != OpCode.Call || instruction.Operands is not [_, LocalVariable result, var typeArg, ..])
            return;

        if (ResolveTypeMetadata(typeArg, defs, byvalOffset) is not { } provenType)
            return;

        var runtimeClass = new RuntimeClassTypeAnalysisContext(provenType, provenType.DeclaringAssembly);
        instruction.OpCode = OpCode.Move;
        instruction.SetOperands(result, runtimeClass);
        result.Type = runtimeClass;
    }

    private static void RewriteTypeObject(
        Instruction instruction,
        MethodAnalysisContext method,
        Dictionary<LocalVariable, Instruction> defs,
        long byvalOffset)
    {
        if (instruction.OpCode != OpCode.Call || instruction.Operands is not [_, var result, var typeArg, ..]
            || ResolveTypeMetadata(typeArg, defs, byvalOffset) is not { } type)
            return;

        instruction.OpCode = OpCode.Move;
        instruction.SetOperands(result, type);
        if (result is LocalVariable resultLocal)
            resultLocal.Type = method.AppContext.SystemTypes.SystemTypeType;
    }

    private static void RewriteIsInst(Instruction instruction, MethodAnalysisContext method)
    {
        if (instruction.OpCode != OpCode.Call || instruction.Operands is not [_, var result, var obj, var klass, ..])
            return;

        var targetType = klass switch
        {
            RuntimeClassTypeAnalysisContext { RepresentedType: var t } => t,
            LocalVariable { Type: RuntimeClassTypeAnalysisContext { RepresentedType: var t } } => t,
            TypeAnalysisContext t when IsConcreteTypeMetadata(t) => t,
            _ => null,
        };

        if (targetType == null || !IsValidIsInstTarget(targetType))
            return;

        instruction.OpCode = OpCode.IsInst;
        instruction.SetOperands(result, targetType, obj);

        if (result is LocalVariable resultLocal)
            resultLocal.Type = targetType.IsValueType ? method.AppContext.SystemTypes.SystemObjectType : targetType;
    }

    private static bool IsValidIsInstTarget(TypeAnalysisContext t) =>
        IsConcreteTypeMetadata(t)
        && t is not (PointerTypeAnalysisContext or ByRefTypeAnalysisContext or PinnedTypeAnalysisContext or BoxedTypeAnalysisContext);

    private static void RewriteInternalCallResolve(Instruction instruction, MethodAnalysisContext method)
    {
        if (instruction.OpCode != OpCode.Call || instruction.Operands is not [_, var result, Immediate nameAddress, ..])
            return;

        if (ThrowHelperRecovery.ReadCStringAtVirtualAddress(method.AppContext, nameAddress.UnsignedValue, 256) is not { } name)
            return;

        if (ResolveInternalCallName(method.AppContext, name) is not { DeclaringType.DeclaringAssembly: { } assembly } resolved)
            return;

        var pointer = new RuntimeMethodInfoAnalysisContext(resolved, assembly);

        instruction.OpCode = OpCode.Move;
        instruction.SetOperands(result, pointer);

        RewriteCachedPointerLoads(method, result, pointer);
    }

    private static void RewriteArgumentNullFactory(Instruction instruction, MethodAnalysisContext method, Dictionary<LocalVariable, Instruction> defs)
    {
        if (instruction.OpCode != OpCode.Call || instruction.Operands.Count < 3)
            return;

        if (method.AppContext.LibCpp2IlContext.ReflectionCache.GetType("ArgumentNullException", "System") is not { } argNullDef
            || method.AppContext.ResolveContextForType(argNullDef) is not { } argNullType)
            return;

        var result = instruction.Operands[1];
        var paramName = ResolveCStringOperand(instruction.Operands[2], method, defs);

        if (paramName != null)
        {
            var strCtor = argNullType.Methods.FirstOrDefault(m =>
                m.Name == ".ctor"
                && m.Parameters.Count == 1
                && m.Parameters[0].ParameterType.FullName == "System.String");
            if (strCtor != null)
            {
                instruction.OpCode = OpCode.Newobj;
                instruction.SetOperands(result, strCtor, new StringLiteral(paramName));
                return;
            }
        }

        instruction.OpCode = OpCode.Newobj;
        instruction.SetOperands(result, argNullType);
    }

    private static string? ResolveCStringOperand(IOperand operand, MethodAnalysisContext method, Dictionary<LocalVariable, Instruction> defs)
    {
        var visited = new HashSet<LocalVariable>();
        var cur = operand;
        while (true)
        {
            if (cur is Immediate imm)
                return ThrowHelperRecovery.ReadCStringAtVirtualAddress(method.AppContext, imm.UnsignedValue, 128);

            if (cur is LocalVariable local && visited.Add(local) && defs.TryGetValue(local, out var def)
                && def is { OpCode: OpCode.Move, Operands: [_, var src] })
            {
                cur = src;
                continue;
            }

            return null;
        }
    }

    private static void RewriteGetStaticFieldData(Instruction instruction, MethodAnalysisContext method)
    {
        if (instruction.OpCode != OpCode.Call || instruction.Operands is not [_, var result, LocalVariable klassLocal, ..])
            return;

        var staticFieldsOffset = Il2CppRuntimeOffsets.ClassStaticFields(method.AppContext);
        instruction.OpCode = OpCode.Move;
        instruction.SetOperands(result, new MemoryOperand(klassLocal, addend: staticFieldsOffset));
    }

    private static void RewriteCachedPointerLoads(MethodAnalysisContext method, IOperand result, RuntimeMethodInfoAnalysisContext pointer)
    {
        var cache = method.ControlFlowGraph!.Instructions
            .Where(i => i is { OpCode: OpCode.Move, Operands: [MemoryOperand { IsConstant: true }, _] })
            .Where(i => ReferenceEquals(i.Operands[1], result))
            .Select(i => ((MemoryOperand)i.Operands[0]).Addend)
            .Distinct()
            .ToList();

        if (cache.Count != 1)
            return;

        foreach (var instruction in method.ControlFlowGraph.Instructions)
        {
            if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable destination, MemoryOperand { IsConstant: true } load] }
                && load.Addend == cache[0])
                instruction.SetOperands(destination, pointer);
        }
    }

    internal static MethodAnalysisContext? ResolveInternalCallName(ApplicationAnalysisContext appContext, string name)
    {
        var separator = name.IndexOf("::", StringComparison.Ordinal);

        if (separator < 0)
            return null;

        var typeName = name[..separator].Replace('/', '+');
        var signature = name[(separator + 2)..];
        var parenthesis = signature.IndexOf('(');
        var methodName = parenthesis < 0 ? signature : signature[..parenthesis];

        if (appContext.LibCpp2IlContext.ReflectionCache.GetTypeByFullName(typeName) is not { } typeDefinition
            || appContext.ResolveContextForType(typeDefinition) is not { } type)
            return null;

        var candidates = type.Methods.Where(m => m.Name == methodName).ToList();

        if (candidates.Count <= 1)
            return candidates.FirstOrDefault();

        // Overloaded, so fall back on the parameter list in the name
        var parameters = parenthesis < 0 ? "" : signature[(parenthesis + 1)..].TrimEnd(')');
        var paramNames = SplitTopLevelArgs(parameters);

        var byParameterCount = candidates.Where(m => m.Parameters.Count == paramNames.Count).ToList();
        if (byParameterCount.Count <= 1)
            return byParameterCount.FirstOrDefault();

        var exact = byParameterCount.Where(m =>
        {
            for (var i = 0; i < paramNames.Count; i++)
            {
                var expected = paramNames[i].Replace('/', '+');
                var actual = FormatIcallTypeName(m.Parameters[i].ParameterType);
                if (!string.Equals(expected, actual, StringComparison.Ordinal))
                    return false;
            }
            return true;
        }).ToList();

        return exact.Count == 1 ? exact[0] : null;
    }

    private static List<string> SplitTopLevelArgs(string args)
    {
        if (string.IsNullOrEmpty(args))
            return [];

        var result = new List<string>();
        var depth = 0;
        var start = 0;
        for (var i = 0; i < args.Length; i++)
        {
            var c = args[i];
            if (c is '<' or '[' or '(') depth++;
            else if (c is '>' or ']' or ')') depth--;
            else if (c == ',' && depth == 0)
            {
                result.Add(args[start..i].Trim());
                start = i + 1;
            }
        }
        result.Add(args[start..].Trim());
        return result;
    }

    private static string FormatIcallTypeName(TypeAnalysisContext t) => t switch
    {
        ByRefTypeAnalysisContext b => $"{FormatIcallTypeName(b.ElementType)}&",
        SzArrayTypeAnalysisContext a => $"{FormatIcallTypeName(a.ElementType)}[]",
        PointerTypeAnalysisContext p => $"{FormatIcallTypeName(p.ElementType)}*",
        _ => t.Definition?.FullName ?? t.FullName,
    };

    private static void RewriteObjectNew(Instruction instruction)
    {
        // Needs the function name, the result, and the class argument.
        if (instruction.OpCode != OpCode.Call || instruction.Operands.Count < 3)
            return;

        var result = instruction.Operands[1];
        var klass = instruction.Operands[2];

        instruction.OpCode = OpCode.Newobj;
        instruction.SetOperands(result, klass);
    }
}
