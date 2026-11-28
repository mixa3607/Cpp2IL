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

            if (!_packedExtracts.TryGetValue(index, out var extract))
                return false;

            Add(instruction.IP, ISIL.OpCode.Move, ConvertOperand(instruction, 0), extract);
            return true;
        }

        private readonly Dictionary<int, List<(ISIL.Register Destination, ISIL.IOperand Source)>> _packedCaptures = new();
        private readonly Dictionary<int, ISIL.IOperand> _packedExtracts = new();

        public void PlanPackedExtractions(List<Instruction> native, HashSet<ulong> branchTargets)
        {
            if (!native.Any(i => i.Mnemonic == Mnemonic.Psrldq))
                return;

            var predecessors = PackedPredecessors(native);
            var infoFactory = new InstructionInfoFactory();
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

        private ISIL.IOperand PackedMemorySlice(Instruction instruction, int offset)
        {
            var memory = ConvertOperand(instruction, 1);
            return memory is ISIL.StackOffset stack
                ? new ISIL.StackOffset(stack.Offset + offset)
                : OffsetMemory((ISIL.MemoryOperand)memory, offset);
        }

        private static ISIL.MemoryOperand OffsetMemory(ISIL.MemoryOperand memory, int offset)
        {
            memory.Addend += offset;
            return memory;
        }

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
