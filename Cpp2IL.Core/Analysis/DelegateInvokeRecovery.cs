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
            DeadCodeEliminator.Run(method);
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
