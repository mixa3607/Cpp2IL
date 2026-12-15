using System.Collections.Generic;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.Analysis;

public class StackAnalyzer
{
    private readonly record struct StackAddress(Instruction? Allocation, int Offset);

    private sealed class StackState
    {
        // Known offsets from the entry stack pointer, including the stack pointer itself.
        // An absent register is unknown; an absent block input is unvisited.
        private readonly Dictionary<string, StackAddress> _offsets;

        public StackState() => _offsets = new() { [StackPointer] = new(null, 0) };

        private StackState(Dictionary<string, StackAddress> offsets) => _offsets = new(offsets);

        public StackState Copy() => new(_offsets);

        public StackAddress? Get(string register) => _offsets.TryGetValue(register, out var offset) ? offset : null;

        public void Set(string register, StackAddress? offset)
        {
            if (offset is { } value)
                _offsets[register] = value;
            else
                _offsets.Remove(register);
        }

        public bool MergeFrom(StackState predecessor)
        {
            var changed = false;
            foreach (var (register, offset) in _offsets)
            {
                if (predecessor.Get(register) != offset)
                    changed |= _offsets.Remove(register);
            }

            return changed;
        }

        public void ClobberX64Volatiles(bool windows)
        {
            foreach (var register in _offsets.Keys)
            {
                if (register is "rsp" or "rbx" or "rbp" or "r12" or "r13" or "r14" or "r15"
                    || (windows && register is "rsi" or "rdi" or "xmm6" or "xmm7" or "xmm8"
                        or "xmm9" or "xmm10" or "xmm11" or "xmm12" or "xmm13" or "xmm14" or "xmm15"))
                    continue;

                _offsets.Remove(register);
            }
        }
    }

    private const string StackPointer = "rsp";
    private readonly bool _x64;
    private readonly bool _windows;

    /// <summary>
    /// Max allowed count of blocks to visit (-1 for no limit).
    /// </summary>
    public static int MaxBlockVisitCount = 500000;

    private StackAnalyzer(MethodAnalysisContext method)
    {
        var app = method.AppContext;
        _x64 = app.InstructionSet.CallingConventionResolver is X64CallingConventionResolver && !app.Binary.is32Bit;
        _windows = app.Binary is PE;
    }

    public static void Analyze(MethodAnalysisContext method)
    {
        var analyzer = new StackAnalyzer(method);
        var graph = method.ControlFlowGraph!;
        graph.RemoveUnreachableBlocks();
        var blockInputs = analyzer.ComputeBlockInputs(graph);

        // No exit state is expected for methods that only loop or call a non-returning function.
        if (blockInputs.TryGetValue(graph.ExitBlock, out var exit) && exit.Get(StackPointer) is { Allocation: null, Offset: var delta } && delta != 0)
            method.AddWarning($"Method ends with non empty stack ({FormatOffset(delta)}), the output could be wrong!");

        // Replay the unchanged transfer function from each converged block input. Rewriting only
        // now avoids baking the offsets of the first path to reach a join into the graph.
        foreach (var block in graph.Blocks)
        {
            if (!blockInputs.TryGetValue(block, out var input))
                continue;

            var state = input.Copy();
            for (var i = 0; i < block.Instructions.Count; i++)
            {
                var instruction = block.Instructions[i];
                if (analyzer._x64 && (instruction.IsCall || instruction.OpCode == OpCode.IndirectCall))
                {
                    var convention = method.AppContext.InstructionSet.CallingConventionResolver!;
                    if (convention.HasRawArgumentLayout(instruction, method.AppContext))
                    {
                        if (analyzer._windows)
                            CaptureOutgoingStackArguments(method, block, i, state);
                        convention.TrackRawArgumentLayout(instruction);
                    }
                    i = BindStackAddressesAtCall(block, i, state);
                }
                else if (analyzer._x64 && instruction.OpCode == OpCode.IndirectJump
                    && method.AppContext.InstructionSet.CallingConventionResolver is { } convention
                    && convention.HasRawArgumentLayout(instruction, method.AppContext))
                    convention.TrackRawArgumentLayout(instruction);

                var nextOffset = AssignedOffset(instruction, state);
                analyzer.Rewrite(instruction, state, nextOffset, block.BlockType == BlockType.TailCall);
            }
        }

        for (var i = 0; i < method.ParameterOperands.Count; i++)
        {
            if (method.ParameterOperands[i] is StackOffset offset)
                method.ParameterOperands[i] = SlotRegister(new(null, offset.Offset));
        }

        graph.RemoveNops();
        graph.RemoveEmptyBlocks();
    }

    private Dictionary<Block, StackState> ComputeBlockInputs(ISILControlFlowGraph graph)
    {
        var inputs = new Dictionary<Block, StackState> { [graph.EntryBlock] = new() };
        var work = new Queue<Block>();
        var queued = new HashSet<Block> { graph.EntryBlock };
        work.Enqueue(graph.EntryBlock);
        var visits = 0;

        // An input changes at most once per register after its first visit: a disagreement
        // discards the known offset permanently. Even a loop with a net stack shift settles.
        while (work.Count != 0)
        {
            var block = work.Dequeue();
            queued.Remove(block);
            if (MaxBlockVisitCount != -1 && ++visits > MaxBlockVisitCount)
                throw new DecompilerException($"Stack state not settling! ({visits} blocks already visited)");

            var output = inputs[block].Copy();
            foreach (var instruction in block.Instructions)
                Transfer(instruction, output, instruction.Destination as Register?, AssignedOffset(instruction, output));

            if (block.BlockType == BlockType.TailCall)
                output.Set(StackPointer, new(null, 0));

            foreach (var successor in block.Successors)
            {
                if (successor == graph.ExitBlock && block.Instructions is [.., { IsTerminalCall: true }])
                    continue;

                if (!inputs.TryGetValue(successor, out var input))
                    inputs.Add(successor, output.Copy());
                else if (!input.MergeFrom(output))
                    continue;

                if (queued.Add(successor))
                    work.Enqueue(successor);
            }
        }

        return inputs;
    }

    private static StackAddress? AssignedOffset(Instruction instruction, StackState state) => instruction switch
    {
        { OpCode: OpCode.Move, Operands: [Register, Register source] } => state.Get(source.Name),
        { OpCode: OpCode.Move, Operands: [Register, AddressOf { Target: StackOffset slot }] }
            => AddOffset(state.Get(StackPointer), slot.Offset),
        { OpCode: OpCode.Add, Operands: [Register, Register source, Immediate delta] }
            => AddOffset(state.Get(source.Name), delta.Value),
        { OpCode: OpCode.Subtract, Operands: [Register, Register source, Immediate delta] }
            when delta.Value != long.MinValue => AddOffset(state.Get(source.Name), -delta.Value),
        _ => null,
    };

    private void Transfer(Instruction instruction, StackState state, Register? destination, StackAddress? assignedOffset)
    {
        if (instruction is { OpCode: OpCode.ShiftStack, Operands: [Immediate delta] })
        {
            state.Set(StackPointer, AddOffset(state.Get(StackPointer), delta.Value));
            return;
        }

        if (instruction is { OpCode: OpCode.ShiftStack, Operands: [Register] })
        {
            // The displacement from entry RSP is dynamic. Offsets from this allocation are
            // still known and must not alias static frame slots or a different allocation.
            state.Set(StackPointer, new(instruction, 0));
            return;
        }

        if (_x64 && (instruction.IsCall || instruction.OpCode == OpCode.IndirectCall))
            state.ClobberX64Volatiles(_windows);

        if (destination is { } written)
            state.Set(written.Name, assignedOffset);
        if (instruction.ImplicitDefinition is { } clobbered)
            state.Set(clobbered.Name, null);
    }

    private void Rewrite(Instruction instruction, StackState state, StackAddress? assignedOffset, bool isTailCall)
    {
        var destination = instruction.Destination as Register?;
        if (instruction.OpCode == OpCode.ShiftStack || (destination?.Name == StackPointer && assignedOffset.HasValue))
        {
            Transfer(instruction, state, destination, assignedOffset);
            instruction.OpCode = OpCode.Nop;
            instruction.SetOperands();
            return;
        }

        if (destination is { } register && assignedOffset is { } address)
        {
            // Keep a canonical frame-address definition for any surviving register uses;
            // SSA dead code elimination removes it if its uses were all resolved to slots.
            Transfer(instruction, state, destination, assignedOffset);
            instruction.OpCode = OpCode.Move;
            instruction.SetOperands(register, new AddressOf(SlotRegister(address)));
            return;
        }

        var stackPointerOffset = state.Get(StackPointer);
        var firstArgument = instruction.OpCode == OpCode.CallVoid ? 1 : 2;
        // A real x64 call pushes a return address before callee entry RSP; a tail call is a jmp
        // and reuses the caller's existing return address slot, so its StackOffset arguments
        // already match entry RSP without subtracting ReturnAddressSize.
        var callHasReturnAddress = _x64 && !isTailCall && (instruction.IsCall || instruction.OpCode == OpCode.IndirectCall);
        for (var i = 0; i < instruction.Operands.Count; i++)
        {
            var operand = instruction.Operands[i];
            switch (operand)
            {
                case StackOffset slot:
                    // The stack-argument layout uses callee entry RSP. A real call introduces a
                    // return address between that point and the caller's pre-call RSP.
                    var displacement = slot.Offset - (callHasReturnAddress && i >= firstArgument
                        ? X64CallingConventionResolver.ReturnAddressSize : 0);
                    instruction.SetOperand(i, ResolveStackSlot(stackPointerOffset, displacement));
                    break;
                case AddressOf { Target: StackOffset addressed }:
                    instruction.SetOperand(i, new AddressOf(ResolveStackSlot(stackPointerOffset, addressed.Offset)));
                    break;
                case MemoryOperand { Index: null, Scale: 0, Base: Register baseRegister } memory
                    when AddOffset(state.Get(baseRegister.Name), memory.Addend) is { } offset:
                    instruction.SetOperand(i, SlotRegister(offset));
                    break;
            }
        }

        Transfer(instruction, state, destination, assignedOffset);
    }

    private static int BindStackAddressesAtCall(Block block, int index, StackState state)
    {
        // The slot can be written between the original LEA and the call, so bind its address
        // again here for SSA. Keep the call's physical register layout for signature recovery.
        var call = block.Instructions[index];
        var firstArgument = call.OpCode == OpCode.CallVoid ? 1 : 2;
        for (var i = firstArgument; i < call.Operands.Count; i++)
        {
            if (call.Operands[i] is Register argument && state.Get(argument.Name) is { } offset)
                block.Instructions.Insert(index++, new Instruction(-1, OpCode.Move, argument, new AddressOf(SlotRegister(offset))));
        }

        return index;
    }

    private static void CaptureOutgoingStackArguments(MethodAnalysisContext method, Block block, int index, StackState state)
    {
        var rsp = state.Get(StackPointer);
        if (rsp == null)
            return;

        var start = X64CallingConventionResolver.Win64HomeSize;
        if (block.BlockType == BlockType.TailCall)
            start += X64CallingConventionResolver.ReturnAddressSize;

        var stores = new HashSet<Register>();
        for (var i = index - 1; i >= 0; i--)
        {
            var previous = block.Instructions[i];
            if (previous.IsCall || previous.OpCode == OpCode.IndirectCall)
                break;
            if (previous.Destination is Register slot && slot.Name.StartsWith("stack_", System.StringComparison.Ordinal))
                stores.Add(slot);
        }

        // A tail call inherits its caller's incoming stack arguments in place when the current
        // frame has already unwound back to entry RSP, without rewriting those slots locally.
        if (block.BlockType == BlockType.TailCall && rsp is { Allocation: null, Offset: 0 })
        {
            foreach (var parameter in method.ParameterOperands)
            {
                if (parameter is StackOffset paramSlot && paramSlot.Offset >= start)
                    stores.Add(SlotRegister(new(null, paramSlot.Offset)));
            }
        }

        var call = block.Instructions[index];
        for (var slot = 0; slot < 8; slot++)
        {
            var offset = AddOffset(rsp, start + slot * X64CallingConventionResolver.ReturnAddressSize);
            if (offset is not { } address || !stores.Contains(SlotRegister(address)))
                break;
            call.AddOperands([SlotRegister(address)]);
        }
    }

    private static IOperand ResolveStackSlot(StackAddress? baseOffset, int displacement) =>
        AddOffset(baseOffset, displacement) is { } offset
            ? SlotRegister(offset)
            : new MemoryOperand(new Register(null, StackPointer), addend: displacement);

    private static StackAddress? AddOffset(StackAddress? offset, long delta) =>
        offset is { Offset: var value } address && delta is >= int.MinValue and <= int.MaxValue
            && (value + delta) is >= int.MinValue and <= int.MaxValue
                ? address with { Offset = (int)(value + delta) }
                : null;

    private static Register SlotRegister(StackAddress address) => address.Allocation is { } allocation
        ? new(null, $"stack_alloc_{allocation.Index:X}_{FormatOffset(address.Offset)}")
        : new(null, $"stack_{FormatOffset(address.Offset)}");

    private static string FormatOffset(int offset) => offset < 0 ? $"-{-(long)offset:X}" : $"{offset:X}";
}
