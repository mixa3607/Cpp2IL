using System.Collections.Generic;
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
        private readonly Dictionary<int, ISIL.Register> _packedExtracts = new();

        public void PlanPackedExtractions(List<Instruction> native, HashSet<ulong> branchTargets)
        {
            var infoFactory = new InstructionInfoFactory();
            for (var index = 1; index + 1 < native.Count; index++)
            {
                var shift = native[index];
                if (shift.Mnemonic != Mnemonic.Psrldq || shift.Immediate8 is 0 or >= 16
                    || branchTargets.Contains(shift.IP))
                    continue;

                var transfer = native[index + 1];
                if (transfer.Mnemonic is not (Mnemonic.Movd or Mnemonic.Movq or Mnemonic.Movss or Mnemonic.Movsd)
                    || transfer.Op1Kind != OpKind.Register || transfer.Op1Register != shift.Op0Register)
                    continue;

                var bytes = transfer.Mnemonic is Mnemonic.Movd or Mnemonic.Movss ? 4 : 8;
                var producer = FindPackedLoad(native, index, shift.Op0Register, branchTargets, infoFactory, out var sourceSize);
                if (producer < 0 || shift.Immediate8 >= sourceSize)
                    continue;

                if (shift.Immediate8 + bytes <= sourceSize)
                    _packedExtracts[index] = CapturePackedSlice(native, producer, shift.Immediate8, index);

                // MOVQ r64, xmm; SHR r64, 32 selects another dword from the same
                // original memory load. Capture that dword before any intervening stores.
                if (transfer.Mnemonic == Mnemonic.Movq && transfer.Op0Register.IsGPR64()
                    && index + 2 < native.Count && shift.Immediate8 + 8 <= sourceSize
                    && !branchTargets.Contains(transfer.IP))
                {
                    var highDword = native[index + 2];
                    if (highDword.Mnemonic == Mnemonic.Shr && highDword.Op0Register == transfer.Op0Register
                        && highDword.Op1Kind == OpKind.Immediate8 && highDword.Immediate8 == 32
                        && !branchTargets.Contains(highDword.IP))
                        _packedExtracts[index + 2] = CapturePackedSlice(native, producer, shift.Immediate8 + 4, index + 2);
                }
            }
        }

        private ISIL.Register CapturePackedSlice(List<Instruction> native, int producer, int offset, int consumer)
        {
            var memory = ConvertOperand(native[producer], 1);
            ISIL.IOperand slice = memory is ISIL.StackOffset stack
                ? new ISIL.StackOffset(stack.Offset + offset)
                : OffsetMemory((ISIL.MemoryOperand)memory, offset);

            var captured = new ISIL.Register(null, $"PACKED_SLICE_{consumer}");
            if (!_packedCaptures.TryGetValue(producer, out var captures))
                _packedCaptures[producer] = captures = [];
            captures.Add((captured, slice));
            return captured;
        }

        private static ISIL.MemoryOperand OffsetMemory(ISIL.MemoryOperand memory, int offset)
        {
            memory.Addend += offset;
            return memory;
        }

        private int FindPackedLoad(List<Instruction> native, int index, Register value,
            HashSet<ulong> branchTargets, InstructionInfoFactory infoFactory, out int sourceSize)
        {
            sourceSize = 0;
            for (var pos = index - 1; pos >= 0; pos--)
            {
                var candidate = native[pos];
                var preservesVector = candidate.FlowControl is FlowControl.Call or FlowControl.IndirectCall
                                      && value is >= Register.XMM6 and <= Register.XMM15
                                      && context?.AppContext.Binary is LibCpp2IL.PE.PE;
                if (candidate.FlowControl is not (FlowControl.Next or FlowControl.ConditionalBranch) && !preservesVector)
                    return -1;

                var wideMove = candidate.Mnemonic is Mnemonic.Movaps or Mnemonic.Movups or Mnemonic.Movdqa or Mnemonic.Movdqu;
                if (!WritesVectorRegister(candidate, value, infoFactory))
                {
                    if (branchTargets.Contains(candidate.IP))
                        return -1;
                    continue;
                }

                if (candidate.OpCount > 0 && candidate.Op0Register == value)
                {
                    if ((wideMove || candidate.Mnemonic is Mnemonic.Movq or Mnemonic.Movsd)
                        && candidate.Op1Kind == OpKind.Memory)
                    {
                        sourceSize = wideMove ? 16 : 8;
                        return pos;
                    }

                    if (!wideMove || candidate.Op1Kind != OpKind.Register)
                        return -1;
                    value = candidate.Op1Register;
                }
                else
                {
                    return -1;
                }

                if (branchTargets.Contains(candidate.IP))
                    return -1;
            }

            return -1;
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
