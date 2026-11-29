using System.Collections.Generic;
using System.Linq;
using Iced.Intel;

namespace Cpp2IL.Core.InstructionSets;

public partial class X86InstructionSet
{
    private sealed partial class InstructionLifter
    {
        private bool TryLiftPackedExtraction(Instruction instruction, int index)
        {
            if (_packedCaptures.TryGetValue(index, out var captures))
            {
                foreach (var (destination, source) in captures)
                    Add(instruction.IP, ISIL.OpCode.Move, destination, source);
            }

            if (_packedPairStores.TryGetValue(index, out var pair))
            {
                // A native 8-byte store splits into its two proven Single lanes. The hint is what
                // says each store only covers four bytes; a frame slot keeps the struct type its
                // address is taken with, so only the lanes that land elsewhere are marked.
                var single = context?.AppContext.SystemTypes.SystemSingleType;
                var low = Add(instruction.IP, ISIL.OpCode.Move, OffsetOperand(instruction, 0, 0), pair.Low);
                var high = Add(instruction.IP, ISIL.OpCode.Move, OffsetOperand(instruction, 0, 4), pair.High);
                if (!IsStackRelative(instruction))
                {
                    low.ResultTypeHint = single;
                    high.ResultTypeHint = single;
                }
                return true;
            }

            if (!_packedExtracts.TryGetValue(index, out var extract))
                return false;

            Add(instruction.IP, ISIL.OpCode.Move, ConvertOperand(instruction, 0), extract);
            return true;
        }

        private readonly Dictionary<int, List<(ISIL.Register Destination, ISIL.IOperand Source)>> _packedCaptures = new();
        private readonly Dictionary<int, ISIL.IOperand> _packedExtracts = new();

        // An 8-byte store whose value provably is the two Single lanes an unpcklps/broadcast shufps
        // packed, split back into its two scalar stores.
        private readonly Dictionary<int, (ISIL.Register Low, ISIL.Register High)> _packedPairStores = new();

        public void PlanPackedExtractions(List<Instruction> native, HashSet<ulong> branchTargets)
        {
            if (!native.Any(i => i.Mnemonic is Mnemonic.Psrldq or Mnemonic.Shufps or Mnemonic.Pshufd
                    or Mnemonic.Movhlps or Mnemonic.Unpckhps or Mnemonic.Unpcklps))
                return;

            var predecessors = PackedPredecessors(native);
            var infoFactory = new InstructionInfoFactory();
            PlanPackedShiftExtractions(native, predecessors, branchTargets, infoFactory);
            PlanPackedLaneExtractions(native, predecessors, infoFactory);
            PlanPackedPairStores(native, predecessors, infoFactory);
        }

        private void PlanPackedShiftExtractions(List<Instruction> native, List<int>[] predecessors,
            HashSet<ulong> branchTargets, InstructionInfoFactory infoFactory)
        {
            for (var index = 0; index < native.Count; index++)
            {
                var shift = native[index];
                if (shift.Mnemonic != Mnemonic.Psrldq)
                    continue;

                if (shift.Immediate8 >= 16)
                {
                    _packedExtracts[index] = Imm(0L);
                    continue;
                }
                if (shift.Immediate8 == 0)
                {
                    _packedExtracts[index] = ConvertOperand(shift, 0);
                    continue;
                }

                var transferIndex = FindPackedTransfer(native, index, shift.Op0Register, branchTargets, infoFactory);
                var bytes = transferIndex >= 0 && native[transferIndex].Mnemonic is Mnemonic.Movd or Mnemonic.Movss ? 4 : 8;
                if (!TryPlanPackedSlice(native, predecessors, index, shift.Op0Register, shift.Immediate8, bytes, index, infoFactory, out var slice))
                    continue;

                _packedExtracts[index] = slice;

                // MOVQ r64, xmm; SHR r64, 32 selects another dword from the same
                // original memory load. Capture that dword before any intervening stores.
                if (transferIndex < 0)
                    continue;
                var transfer = native[transferIndex];
                if (transfer.Mnemonic == Mnemonic.Movq && transfer.Op0Register.IsGPR64()
                    && transferIndex + 1 < native.Count
                    && !branchTargets.Contains(transfer.IP))
                {
                    var highDword = native[transferIndex + 1];
                    if (highDword.Mnemonic == Mnemonic.Shr && highDword.Op0Register == transfer.Op0Register
                        && highDword.Op1Kind == OpKind.Immediate8 && highDword.Immediate8 == 32
                        && !branchTargets.Contains(highDword.IP)
                        && TryPlanPackedSlice(native, predecessors, index, shift.Op0Register, shift.Immediate8 + 4, 4,
                            transferIndex + 1, infoFactory, out var highSlice))
                        _packedExtracts[transferIndex + 1] = highSlice;
                }
            }
        }

        // The other lane selectors. Each one leaves a single 32-bit slice in the destination's low
        // lane, which is exactly what TryPlanPackedSlice names.
        private void PlanPackedLaneExtractions(List<Instruction> native, List<int>[] predecessors,
            InstructionInfoFactory infoFactory)
        {
            for (var index = 0; index < native.Count; index++)
            {
                var instruction = native[index];
                switch (instruction.Mnemonic)
                {
                    // SHUFPS xmm1, xmm2, imm8: DEST[31:0] is a lane of xmm1, the old destination.
                    case Mnemonic.Shufps when instruction.Op0Kind == OpKind.Register
                                              && instruction.Op1Kind == OpKind.Register
                                              && (instruction.Immediate8 & 3) > 0:
                        if (TryPlanPackedSlice(native, predecessors, index, instruction.Op0Register,
                                (instruction.Immediate8 & 3) * 4, 4, index, infoFactory, out var shuffled))
                            _packedExtracts[index] = shuffled;
                        break;

                    // PSHUFD xmm1, xmm2/m128, imm8: DEST[31:0] is a lane of the source.
                    case Mnemonic.Pshufd when instruction.Op0Kind == OpKind.Register:
                        {
                            var lane = (instruction.Immediate8 & 3) * 4;
                            if (instruction.Op1Kind == OpKind.Memory)
                                _packedExtracts[index] = PackedMemorySlice(instruction, lane);
                            else if (instruction.Op1Kind == OpKind.Register && lane == 0)
                                _packedExtracts[index] = ConvertOperand(instruction, 1);
                            else if (instruction.Op1Kind == OpKind.Register
                                     && TryPlanPackedSlice(native, predecessors, index, instruction.Op1Register, lane, 4,
                                         index, infoFactory, out var permuted))
                                _packedExtracts[index] = permuted;
                            break;
                        }

                    // MOVHLPS xmm1, xmm2: DEST[31:0] = xmm2[63:32].
                    case Mnemonic.Movhlps when instruction.Op0Kind == OpKind.Register
                                               && instruction.Op1Kind == OpKind.Register:
                        if (TryPlanPackedSlice(native, predecessors, index, instruction.Op1Register, 8, 4, index,
                                infoFactory, out var moved))
                            _packedExtracts[index] = moved;
                        break;

                    // UNPCKHPS xmm1, xmm2: DEST[31:0] = xmm1[63:32].
                    case Mnemonic.Unpckhps when instruction.Op0Kind == OpKind.Register
                                               && instruction.Op1Kind == OpKind.Register:
                        if (TryPlanPackedSlice(native, predecessors, index, instruction.Op0Register, 8, 4, index,
                                infoFactory, out var unpacked))
                            _packedExtracts[index] = unpacked;
                        break;
                }
            }
        }

        /// <summary>
        /// A 64-bit store of a register that provably holds two packed <see cref="float"/> lanes:
        /// Win64 returns and passes a <c>Vector2</c> this way, and the compiler interleaves two
        /// scalar differences into one <c>unpcklps</c> before storing them. The two lanes are
        /// captured before the packer overwrites them and the store becomes two scalar stores.
        ///
        /// Only a proven packer is split: an <c>movsd</c> pair is indistinguishable from an 8-byte
        /// <see cref="double"/> or <see cref="long"/> copy, so those are left whole.
        /// </summary>
        private void PlanPackedPairStores(List<Instruction> native, List<int>[] predecessors,
            InstructionInfoFactory infoFactory)
        {
            for (var index = 0; index < native.Count; index++)
            {
                var store = native[index];
                if (store.Mnemonic is not (Mnemonic.Movsd or Mnemonic.Movq)
                    || store.Op0Kind != OpKind.Memory || store.Op1Kind != OpKind.Register
                    || !store.Op1Register.IsVectorRegister())
                    continue;

                if (!TryFindPackedPair(native, predecessors, index, store.Op1Register, infoFactory,
                        out var packer, out var low, out var high))
                    continue;

                var lowRegister = new ISIL.Register(null, $"PAIR_LO_{index}_{store.Op1Register}");
                var highRegister = new ISIL.Register(null, $"PAIR_HI_{index}_{store.Op1Register}");
                if (!_packedCaptures.TryGetValue(packer, out var captures))
                    _packedCaptures[packer] = captures = [];
                captures.Add((lowRegister, low));
                captures.Add((highRegister, high));
                _packedPairStores[index] = (lowRegister, highRegister);
            }
        }

        // Every path that reaches the store must arrive at one and the same packer, so the two
        // captured lanes describe the value on all of them.
        private bool TryFindPackedPair(List<Instruction> native, List<int>[] predecessors, int index, Register value,
            InstructionInfoFactory infoFactory, out int packer, out ISIL.IOperand low, out ISIL.IOperand high)
        {
            packer = -1;
            low = high = Imm(0L);
            var pending = new Stack<(int Index, Register Value)>();
            var visited = new HashSet<(int Index, Register Value)>();
            pending.Push((index, value));
            while (pending.TryPop(out var state))
            {
                if (!visited.Add(state))
                    continue;
                if (state.Index == 0 || predecessors[state.Index].Count == 0)
                    return false;

                foreach (var predecessor in predecessors[state.Index])
                {
                    var candidate = native[predecessor];
                    var register = state.Value;
                    if (candidate.FlowControl is FlowControl.Call or FlowControl.IndirectCall
                        && !(register is >= Register.XMM6 and <= Register.XMM15 && context?.AppContext.Binary is LibCpp2IL.PE.PE))
                        return false;
                    if (!WritesVectorRegister(candidate, register, infoFactory))
                    {
                        pending.Push((predecessor, register));
                        continue;
                    }

                    if (candidate.Op0Kind != OpKind.Register || candidate.Op0Register != register)
                        return false;

                    // A wide register copy carries the packed pair along with it.
                    if (candidate.Op1Kind == OpKind.Register
                        && candidate.Mnemonic is Mnemonic.Movaps or Mnemonic.Movups or Mnemonic.Movdqa or Mnemonic.Movdqu)
                    {
                        pending.Push((predecessor, candidate.Op1Register));
                        continue;
                    }

                    if (packer >= 0 && packer != predecessor)
                        return false;

                    if (candidate.Mnemonic == Mnemonic.Unpcklps && candidate.Op1Kind == OpKind.Register)
                    {
                        packer = predecessor;
                        low = ConvertOperand(candidate, 0);
                        high = ConvertOperand(candidate, 1);
                        continue;
                    }

                    // shufps xmm, xmm, 0 duplicates the low lane into both.
                    if (candidate.Mnemonic == Mnemonic.Shufps && candidate.Op1Kind == OpKind.Register
                        && (candidate.Immediate8 & 3) == 0 && ((candidate.Immediate8 >> 2) & 3) == 0)
                    {
                        packer = predecessor;
                        low = high = ConvertOperand(candidate, 0);
                        continue;
                    }

                    return false;
                }
            }

            return packer >= 0;
        }

        private ISIL.IOperand PackedMemorySlice(Instruction instruction, int offset)
            => OffsetOperand(instruction, 1, offset);

        private ISIL.IOperand OffsetOperand(Instruction instruction, int operandIndex, int offset)
        {
            var memory = ConvertOperand(instruction, operandIndex);
            return memory is ISIL.StackOffset stack
                ? new ISIL.StackOffset(stack.Offset + offset)
                : OffsetMemory((ISIL.MemoryOperand)memory, offset);
        }

        private static ISIL.MemoryOperand OffsetMemory(ISIL.MemoryOperand memory, int offset)
        {
            memory.Addend += offset;
            return memory;
        }

        // The lifter names a frame access as a stack offset, which the stack analyzer later maps to
        // the struct slot the address of is taken.
        private static bool IsStackRelative(Instruction instruction) =>
            instruction.MemoryBase is Register.RSP or Register.RBP or Register.ESP or Register.EBP;

        private List<int>[] PackedPredecessors(List<Instruction> native)
        {
            var positions = native.Select((instruction, index) => (instruction.IP, index)).ToDictionary(p => p.IP, p => p.index);
            var predecessors = native.Select(_ => new List<int>()).ToArray();
            var switches = context != null && native.Any(i => i.FlowControl == FlowControl.IndirectBranch)
                ? ((X86InstructionSet)context.AppContext.InstructionSet).DetectRvaSwitches(native, context)?.JmpCascades : null;
            for (var i = 0; i < native.Count; i++)
            {
                var instruction = native[i];
                if (instruction.FlowControl is FlowControl.Next or FlowControl.Call or FlowControl.IndirectCall or FlowControl.ConditionalBranch
                    && i + 1 < native.Count && instruction.NextIP == native[i + 1].IP)
                    predecessors[i + 1].Add(i);

                if (instruction.FlowControl is FlowControl.ConditionalBranch or FlowControl.UnconditionalBranch
                    && positions.TryGetValue(instruction.NearBranchTarget, out var target))
                    predecessors[target].Add(i);

                if (switches?.TryGetValue(i, out var cascade) == true)
                {
                    if (positions.TryGetValue(cascade.DefaultTarget, out var defaultTarget))
                        predecessors[defaultTarget].Add(i);
                    foreach (var (_, address) in cascade.Cases)
                        if (positions.TryGetValue(address, out var caseTarget))
                            predecessors[caseTarget].Add(i);
                }
            }
            return predecessors;
        }

        private static int FindPackedTransfer(List<Instruction> native, int index, Register value,
            HashSet<ulong> branchTargets, InstructionInfoFactory infoFactory)
        {
            for (var i = index + 1; i < native.Count; i++)
            {
                var candidate = native[i];
                if (branchTargets.Contains(candidate.IP) || candidate.FlowControl != FlowControl.Next)
                    break;

                if (candidate.Op1Kind == OpKind.Register && candidate.Op1Register == value
                    && candidate.Mnemonic is Mnemonic.Movd or Mnemonic.Movq or Mnemonic.Movss or Mnemonic.Movsd)
                    return i;

                if (WritesVectorRegister(candidate, value, infoFactory))
                    break;
            }
            return -1;
        }

        private bool TryPlanPackedSlice(List<Instruction> native, List<int>[] predecessors, int index, Register value,
            int offset, int bytes, int consumer, InstructionInfoFactory infoFactory, out ISIL.Register slice)
        {
            // Follow every reaching definition. Each wide register copy also copies the
            // extracted lane, so SSA can merge different loads without re-reading memory.
            slice = SliceRegister(value);
            var pending = new Stack<(int Index, Register Value)>();
            var visited = new HashSet<(int Index, Register Value)>();
            var definitions = new Dictionary<(int Index, Register Value), ISIL.IOperand>();
            pending.Push((index, value));
            while (pending.TryPop(out var state))
            {
                if (!visited.Add(state))
                    continue;
                if (state.Index == 0 || predecessors[state.Index].Count == 0)
                    return false;

                foreach (var predecessor in predecessors[state.Index])
                {
                    var candidate = native[predecessor];
                    value = state.Value;
                    if (candidate.FlowControl is FlowControl.Call or FlowControl.IndirectCall
                        && !(value is >= Register.XMM6 and <= Register.XMM15 && context?.AppContext.Binary is LibCpp2IL.PE.PE))
                        return false;
                    if (!WritesVectorRegister(candidate, value, infoFactory))
                    {
                        pending.Push((predecessor, value));
                        continue;
                    }

                    var wideMove = candidate.Mnemonic is Mnemonic.Movaps or Mnemonic.Movups or Mnemonic.Movdqa or Mnemonic.Movdqu;
                    // UNPCKLPS reg, src keeps the destination's low lane and takes the high lane
                    // from the source's low lane. Both lanes are inputs to the interleave.
                    if (bytes == 4 && candidate.Mnemonic == Mnemonic.Unpcklps
                        && candidate.Op0Kind == OpKind.Register && candidate.Op0Register == value
                        && candidate.Op1Kind == OpKind.Register)
                    {
                        if (offset == 0)
                        {
                            pending.Push((predecessor, value));
                            continue;
                        }
                        if (offset == 4)
                        {
                            definitions[(predecessor, value)] = ConvertOperand(candidate, 1);
                            continue;
                        }
                        return false;
                    }

                    if (candidate.Op0Kind != OpKind.Register || candidate.Op0Register != value)
                        return false;
                    if ((wideMove || candidate.Mnemonic is Mnemonic.Movq or Mnemonic.Movsd or Mnemonic.Movss or Mnemonic.Movd)
                        && candidate.Op1Kind == OpKind.Memory)
                    {
                        var size = wideMove ? 16 : candidate.Mnemonic is Mnemonic.Movq or Mnemonic.Movsd ? 8 : 4;
                        if (offset < size && offset + bytes > size)
                            return false;
                        definitions[(predecessor, value)] = offset >= size ? Imm(0L) : PackedMemorySlice(candidate, offset);
                    }
                    else if (wideMove && candidate.Op1Kind == OpKind.Register)
                    {
                        definitions[(predecessor, value)] = SliceRegister(candidate.Op1Register);
                        pending.Push((predecessor, candidate.Op1Register));
                    }
                    else
                        return false;
                }
            }

            foreach (var ((producer, vector), source) in definitions)
            {
                if (!_packedCaptures.TryGetValue(producer, out var captures))
                    _packedCaptures[producer] = captures = [];
                captures.Add((SliceRegister(vector), source));
            }
            return definitions.Count > 0;

            ISIL.Register SliceRegister(Register vector) => new(null, $"PACKED_SLICE_{consumer}_{vector}");
        }

        private static bool WritesVectorRegister(Instruction instruction, Register register, InstructionInfoFactory infoFactory)
        {
            var info = infoFactory.GetInfo(instruction);
            foreach (var operation in info.GetUsedRegisters())
                if (operation.Register.GetFullRegister() == register.GetFullRegister()
                    && operation.Access is OpAccess.Write or OpAccess.CondWrite or OpAccess.ReadWrite or OpAccess.ReadCondWrite)
                    return true;
            return false;
        }
    }
}
