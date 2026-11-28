using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

//Recovers IndirectCall (call reg) for delegate invoke back to actual calls on Invoke
public static class DelegateInvokeRecovery
{
    public static void Run(MethodAnalysisContext method)
    {
        var instructions = method.ControlFlowGraph!.Blocks.SelectMany(block => block.Instructions).ToList();

        // Il2CppObject is two pointers (klass, monitor), then method_ptr, then invoke_impl.
        var invokeImplOffset = (method.AppContext.Binary.is32Bit ? 4 : 8) * 3;
        var changed = false;

        foreach (var block in method.ControlFlowGraph.Blocks.ToList())
        {
            foreach (var instruction in block.Instructions.ToList())
            {
                if (instruction.OpCode is not (OpCode.IndirectCall or OpCode.IndirectJump))
                    continue;

                if (GetInvokeImplLoad(instruction, instructions) is not { } memory)
                    continue;

                if (memory.Addend != invokeImplOffset || memory.Index != null || memory.Scale != 0)
                    continue;

                if (memory.Base is not LocalVariable delegateLocal || delegateLocal.Type is not { IsDelegate: true } delegateType)
                    continue;

                if (delegateType.Methods.FirstOrDefault(m => m.Name == "Invoke") is not { } invoke)
                    continue;

                changed |= RewriteAsInvoke(method, block, instruction, delegateLocal, invoke);
            }
        }

        if (changed)
            DeadCodeEliminator.Run(method);
    }

    // The address being called, whether it is still a separate load or has been inlined
    private static MemoryOperand? GetInvokeImplLoad(Instruction call, List<Instruction> instructions)
    {
        if (call.Operands.Count == 0)
            return null;

        if (call.Operands[0] is MemoryOperand folded)
            return folded;

        if (call.Operands[0] is not LocalVariable target)
            return null;

        var definition = instructions.FirstOrDefault(i => ReferenceEquals(i.Destination, target));

        return definition is { OpCode: OpCode.Move, Operands: [_, MemoryOperand loaded] } ? loaded : null;
    }

    private static bool RewriteAsInvoke(MethodAnalysisContext caller, Graphs.Block block, Instruction call, LocalVariable delegateLocal, MethodAnalysisContext invoke)
    {
        if (invoke.AppContext.InstructionSet.CallingConventionResolver is not { } callingConventions
            || !callingConventions.HasRawArgumentLayout(call, invoke.AppContext))
            return false;

        if (call.OpCode == OpCode.IndirectJump)
        {
            if (callingConventions.ReturnsViaHiddenBuffer(invoke) || 1 + invoke.Parameters.Count > 4)
                return false;

            var operands = new List<IOperand> { invoke };
            if (!invoke.IsVoid)
            {
                var retLocal = new LocalVariable($"delegateTail_{caller.Locals.Count}", callingConventions.ReturnRegister(invoke))
                {
                    Type = invoke.ReturnType,
                };
                caller.Locals.Add(retLocal);
                operands.Add(retLocal);
            }
            operands.Add(delegateLocal);
            operands.AddRange(call.Operands.Skip(3));

            call.OpCode = invoke.IsVoid ? OpCode.CallVoid : OpCode.Call;
            call.SetOperands(operands);
            callingConventions.RemapRawArguments(call, invoke);

            var returnOperands = !caller.IsVoid && !invoke.IsVoid
                ? new List<IOperand> { call.Operands[1] }
                : [];
            block.AddInstruction(new Instruction(-1, OpCode.Return, returnOperands));
            block.CalculateBlockType();
            return true;
        }

        if (invoke.IsVoid)
            call.RemoveOperandAt(1);

        call.OpCode = invoke.IsVoid ? OpCode.CallVoid : OpCode.Call;
        call.SetOperand(0, invoke);

        // the receiver register holds invoke_impl_this rather than the delegate itself
        call.SetOperand(invoke.IsVoid ? 1 : 2, delegateLocal);

        callingConventions.RemapRawArguments(call, invoke);
        return true;
    }
}
