using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// Recovers native dispatch through a delegate's invoke_impl as a managed Invoke call.
public static class DelegateInvokeRecovery
{
    public static void Run(MethodAnalysisContext method)
    {
        while (RecoverCalls(method))
        {
            DeadCodeEliminator.EliminateDeadRegisters(method);
            // One Invoke result can be the receiver of a later delegate call.
            LocalVariables.ResolveTypesAndFields(method);
        }
    }

    private static bool RecoverCalls(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        var definitions = MetadataResolver.GetSsaDefinitions(cfg);

        // Il2CppObject is two pointers (klass, monitor), then method_ptr, then invoke_impl.
        var invokeImplOffset = (method.AppContext.Binary.is32Bit ? 4 : 8) * 3;
        var changed = false;

        foreach (var block in cfg.Blocks)
        {
            for (var i = 0; i < block.Instructions.Count; i++)
            {
                var instruction = block.Instructions[i];
                if (instruction.OpCode is not (OpCode.IndirectCall or OpCode.IndirectJump))
                    continue;

                if (RecoverSharedGenericInvoke(method, definitions, instruction))
                {
                    changed = true;
                    continue;
                }

                if (GetInvokeImplDelegate(instruction, definitions, invokeImplOffset) is not { } delegateLocal)
                    continue;

                var delegateType = delegateLocal.Type ?? (MetadataResolver.ChaseCopies(definitions, delegateLocal) as LocalVariable)?.Type;
                if (ResolveInvoke(delegateType) is not { } invoke
                    || !MetadataResolver.RewriteIndirectDispatch(method, block, instruction, invoke))
                    continue;

                // The raw receiver register holds invoke_impl_this. Replace it after argument remapping.
                instruction.SetOperand(invoke.IsVoid ? 1 : 2, delegateLocal);
                changed = true;
            }
        }

        return changed;
    }

    // A shared generic body cannot name the instantiation's delegate invoke, so it dispatches through
    // the MethodInfo's invoker with a pointer array of copies of its own arguments. The body only
    // forwards those arguments, so the managed call passes the parameters themselves.
    private static bool RecoverSharedGenericInvoke(MethodAnalysisContext method,
        Dictionary<LocalVariable, Instruction> definitions, Instruction call)
    {
        var pointerSize = method.AppContext.Binary.is32Bit ? 4 : 8;
        if (call.Operands.Count < 5
            || ChasedTarget(call.Operands[0], definitions) is not { Index: null, Scale: 0, Base: LocalVariable info } target
            || target.Addend != 2L * pointerSize || !IsMethodInfo(info, definitions)
            || EmbeddedMethodInfo(call) is not { } represented
            || ResolveInvoke(represented.DeclaringType) is not { } invoke
            || !ReferenceEquals(invoke.Definition, represented.Definition))
            return false;

        // The raw MethodInfo register also arrives as a parameter local, but a managed delegate
        // invocation has no such argument.
        var parameters = method.ParameterLocals
            .Where(parameter => !parameter.IsThis && parameter.Type is not RuntimeMethodInfoAnalysisContext).ToList();
        var delegates = parameters.FindAll(parameter => IsDelegateType(parameter.Type) && IsSameType(parameter.Type, invoke.DeclaringType));
        var arguments = parameters.Skip(System.Math.Max(0, parameters.Count - invoke.Parameters.Count)).ToArray();
        if (parameters.Count < invoke.Parameters.Count + 1 || delegates is not [var receiver]
            || !arguments.Select((argument, index) => IsSameType(argument.Type, invoke.Parameters[index].ParameterType)).All(matches => matches))
            return false;

        var operands = new List<IOperand> { invoke };
        if (!invoke.IsVoid)
        {
            if (call.OpCode != OpCode.Call || call.Operands[1] is not LocalVariable result
                || !call.TrySelectFloatingCallResult(invoke, validateOnly: true))
                return false;
            operands.Add(result);
        }

        operands.Add(receiver);
        operands.AddRange(arguments);
        call.SetOperands(operands);
        call.OpCode = invoke.IsVoid ? OpCode.CallVoid : OpCode.Call;
        call.IsVirtualCall = true;
        call.TrySelectFloatingCallResult(invoke);

        DropMarshallingCopies(method);
        return true;
    }

    // The call carries the embedded MethodInfo, either as a handle operand or as a typed register.
    private static MethodAnalysisContext? EmbeddedMethodInfo(Instruction call) =>
        call.Operands.Select(operand => operand switch
            {
                RuntimeMethodInfoAnalysisContext handle => handle.RepresentedMethod,
                LocalVariable { Type: RuntimeMethodInfoAnalysisContext handle } => handle.RepresentedMethod,
                _ => null,
            })
            .FirstOrDefault(represented => represented != null);

    // The invoker load may already be copied out of the MethodInfo into a register.
    private static MemoryOperand? ChasedTarget(IOperand operand, Dictionary<LocalVariable, Instruction> definitions)
    {
        var target = MetadataResolver.ChaseCopies(definitions, operand);
        if (target is LocalVariable local && definitions.TryGetValue(local, out var definition)
                                           && definition is { OpCode: OpCode.Move, Operands: [_, var source] })
            target = source;

        return target is MemoryOperand memory ? memory : null;
    }

    private static bool IsMethodInfo(LocalVariable local, Dictionary<LocalVariable, Instruction> definitions) =>
        local.Type is RuntimeMethodInfoAnalysisContext
        || MetadataResolver.ChaseCopies(definitions, local) is LocalVariable { Type: RuntimeMethodInfoAnalysisContext };

    private static bool IsDelegateType(TypeAnalysisContext? type) =>
        type is GenericInstanceTypeAnalysisContext { GenericType.IsDelegate: true } or { IsDelegate: true };

    private static bool IsSameType(TypeAnalysisContext? a, TypeAnalysisContext? b) => a?.FullName == b?.FullName;

    // The marshalling buffers only exist to feed the invoker's pointer array, so a buffer that is
    // never read after the call is written for nothing.
    private static void DropMarshallingCopies(MethodAnalysisContext method)
    {
        // The pointer copies that fed the argument array are dead once the call names its arguments.
        DeadCodeEliminator.EliminateDeadRegisters(method);
        var cfg = method.ControlFlowGraph!;
        var copies = cfg.Instructions.Where(instruction => instruction is
            { OpCode: OpCode.Call, Operands: [Immediate target, _, var destination, ..] }
            && IsMarshallingCopy(method, target) && DestinationBuffer(destination) is not null).ToArray();
        if (copies.Length == 0)
            return;

        var addresses = new HashSet<LocalVariable>(copies.Select(copy => DestinationBuffer(copy.Operands[2])!));
        var read = cfg.Instructions.Where(instruction => !copies.Contains(instruction))
            .SelectMany(DeadCodeEliminator.UsedLocals).ToHashSet();
        if (addresses.Any(read.Contains))
            return;

        foreach (var copy in copies)
        {
            copy.OpCode = OpCode.Nop;
            copy.SetOperands();
        }
    }

    private static LocalVariable? DestinationBuffer(IOperand operand) => operand switch
    {
        AddressOf { Target: LocalVariable addressed } => addressed,
        LocalVariable local => local,
        _ => null,
    };

    private static bool IsMarshallingCopy(MethodAnalysisContext method, Immediate target) =>
        method.AppContext.NativeHints != null
        && (NativeHintMethodResolver.IsMemcpySymbol(method.AppContext, target.UnsignedValue)
            || NativeHintMethodResolver.GetNormalizedSymbol(method.AppContext, target.UnsignedValue) == "memset");

    private static MethodAnalysisContext? ResolveInvoke(TypeAnalysisContext? type)
    {
        var instance = type as GenericInstanceTypeAnalysisContext;
        var definition = instance?.GenericType ?? type;
        if (definition is not { IsDelegate: true }
            || definition.Methods.FirstOrDefault(m => m is { Name: "Invoke", IsStatic: false }) is not { } invoke)
            return null;

        return instance == null ? invoke : new ConcreteGenericMethodAnalysisContext(invoke, instance.GenericArguments, []);
    }

    // The delegate whose invoke_impl is being called, whether raw [delegate+0x18] or resolved FieldReference.
    private static LocalVariable? GetInvokeImplDelegate(Instruction call, Dictionary<LocalVariable, Instruction> definitions, long invokeImplOffset)
    {
        if (call.Operands.Count == 0)
            return null;

        var loaded = MetadataResolver.ChaseCopies(definitions, call.Operands[0]);
        if (loaded is LocalVariable target)
            loaded = definitions.TryGetValue(target, out var definition)
                     && definition is { OpCode: OpCode.Move, Operands: [_, var src] } ? src : null;

        return loaded switch
        {
            MemoryOperand mem when mem.Addend == invokeImplOffset && mem.Index == null && mem.Scale == 0 => mem.Base as LocalVariable,
            FieldReference { Field.Name: "invoke_impl", Local: { } local } => local,
            _ => null,
        };
    }
}
