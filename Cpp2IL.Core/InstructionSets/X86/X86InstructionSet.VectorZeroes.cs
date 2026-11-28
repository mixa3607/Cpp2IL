using System.Collections.Generic;
using System.Linq;
using Iced.Intel;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.InstructionSets;

public partial class X86InstructionSet
{
    private sealed partial class InstructionLifter
    {
        private readonly Dictionary<ulong, uint> _floatCompareZeroes = new();

        public void FindFloatCompareZeroes(List<Instruction> native, SwitchPlan? switches)
        {
            if (!native.Any(instruction => IsFloatCompare(instruction.Mnemonic)))
                return;

            // A self-XOR of an XMM register is common before comparing a float to zero.
            // Keep its regular integer representation for integer/vector consumers, but
            // supply a floating literal to a compare when every incoming path proves zero.
            var indices = new Dictionary<ulong, int>(native.Count);
            var written = new uint[native.Count];
            var incoming = new uint[native.Count];
            var infoFactory = new InstructionInfoFactory();
            for (var index = 0; index < native.Count; index++)
            {
                var instruction = native[index];
                incoming[index] = uint.MaxValue;
                indices.Add(instruction.IP, index);
                var info = infoFactory.GetInfo(instruction);
                foreach (var operand in info.GetUsedRegisters())
                    if (operand.Access is OpAccess.Write or OpAccess.CondWrite or OpAccess.ReadWrite or OpAccess.ReadCondWrite)
                        written[index] |= VectorBit(operand.Register);
            }

            var queue = new Queue<int>();
            Visit(0, 0);
            while (queue.Count > 0)
            {
                var index = queue.Dequeue();
                var instruction = native[index];
                var zeroes = incoming[index] & ~written[index];

                if (instruction.Mnemonic is Mnemonic.Xorps or Mnemonic.Xorpd or Mnemonic.Pxor
                    && instruction.Op0Register == instruction.Op1Register)
                    zeroes |= VectorBit(instruction.Op0Register);

                if (instruction.FlowControl is FlowControl.Call or FlowControl.IndirectCall)
                    zeroes &= context?.AppContext.Binary is PE ? 0xffc0U : 0; // Windows x64 preserves xmm6 through xmm15.

                if (instruction.FlowControl is FlowControl.ConditionalBranch or FlowControl.UnconditionalBranch)
                    VisitTarget(instruction.NearBranchTarget, zeroes);
                if (instruction.FlowControl is FlowControl.Next or FlowControl.ConditionalBranch or FlowControl.Call or FlowControl.IndirectCall
                    && index + 1 < native.Count)
                    Visit(index + 1, zeroes);
                if (switches?.JmpCascades.TryGetValue(index, out var cascade) == true)
                {
                    VisitTarget(cascade.DefaultTarget, zeroes);
                    foreach (var (_, target) in cascade.Cases)
                        VisitTarget(target, zeroes);
                }
            }

            for (var index = 0; index < native.Count; index++)
                if (incoming[index] != uint.MaxValue && IsFloatCompare(native[index].Mnemonic))
                    _floatCompareZeroes.Add(native[index].IP, incoming[index]);

            void VisitTarget(ulong address, uint zeroes)
            {
                if (indices.TryGetValue(address, out var target))
                    Visit(target, zeroes);
            }

            void Visit(int index, uint zeroes)
            {
                var common = incoming[index] & zeroes;
                if (incoming[index] != common)
                {
                    incoming[index] = common;
                    queue.Enqueue(index);
                }
            }
        }

        private static uint VectorBit(Register register)
        {
            var full = register.GetFullRegister();
            return full is >= Register.ZMM0 and <= Register.ZMM15
                ? 1U << (full - Register.ZMM0) : 0;
        }

        private static bool IsFloatCompare(Mnemonic mnemonic)
            => mnemonic is Mnemonic.Comiss or Mnemonic.Ucomiss or Mnemonic.Comisd or Mnemonic.Ucomisd;

        private ISIL.IOperand ConvertFloatCompareOperand(Instruction instruction, int operand, bool single)
        {
            if (instruction.GetOpKind(operand) == OpKind.Register
                && _floatCompareZeroes.TryGetValue(instruction.IP, out var zeroes)
                && (zeroes & VectorBit(instruction.GetOpRegister(operand))) != 0)
                return single ? new ISIL.FloatLiteral(0) : new ISIL.DoubleLiteral(0);

            return ConvertScalarFloatOperand(instruction, operand, single, context);
        }
    }
}
