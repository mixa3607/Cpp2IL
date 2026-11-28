using System.Collections.Generic;
using Iced.Intel;

namespace Cpp2IL.Core.InstructionSets;

public partial class X86InstructionSet
{
    private sealed partial class InstructionLifter
    {
        private static ISIL.Register OrderedFloatEqual() => new(null, "FLOAT_COMPARE_EQUAL");

        private bool TryLiftFloatingEqualityBranch(List<Instruction> native, int index, HashSet<ulong> branchTargets)
        {
            if (index < 1)
                return false;

            var current = native[index];
            if (current.Mnemonic == Mnemonic.Jp && index + 1 < native.Count)
            {
                var next = native[index + 1];
                if (!IsGuardedEquality(native[index - 1], current, next, branchTargets))
                    return false;

                if (next.Mnemonic == Mnemonic.Jne && current.NearBranchTarget == next.NearBranchTarget)
                {
                    // Unordered or ordered-not-equal reaches the same target: managed !=.
                    AddOrderedEqualityJump(current, negate: true);
                    return true;
                }
                if (next.Mnemonic == Mnemonic.Je && current.NearBranchTarget == next.NextIP)
                {
                    // The next jump already checks ordered equality and skips unordered inputs.
                    Add(current.IP, ISIL.OpCode.Nop);
                    return true;
                }
                return false;
            }

            if (index < 2 || !IsGuardedEquality(native[index - 2], native[index - 1], current, branchTargets))
                return false;

            if (current.Mnemonic == Mnemonic.Jne && current.NearBranchTarget == native[index - 1].NearBranchTarget)
                Add(current.IP, ISIL.OpCode.Nop); // The preceding JP already branches for either condition.
            else
                AddOrderedEqualityJump(current, negate: current.Mnemonic == Mnemonic.Jne);
            return true;
        }

        private static bool IsGuardedEquality(Instruction compare, Instruction parity, Instruction equality,
            HashSet<ulong> branchTargets)
            => IsFloatCompare(compare.Mnemonic)
               && parity.Mnemonic == Mnemonic.Jp
               && equality.Mnemonic is Mnemonic.Je or Mnemonic.Jne
               && !branchTargets.Contains(parity.IP) && !branchTargets.Contains(equality.IP);

        private void AddOrderedEqualityJump(Instruction branch, bool negate)
        {
            var condition = OrderedFloatEqual();
            if (negate)
            {
                var notEqual = new ISIL.Register(null, "TEMP");
                Add(branch.IP, ISIL.OpCode.CheckNotEqual, notEqual, condition, Imm(1));
                condition = notEqual;
            }
            Add(branch.IP, ISIL.OpCode.ConditionalJump, Imm(branch.NearBranchTarget), condition);
        }

        private void AddFloatCompareInstruction(Instruction instruction)
        {
            var ip = instruction.IP;
            var single = instruction.Mnemonic is Mnemonic.Comiss or Mnemonic.Ucomiss;
            var left = ConvertFloatCompareOperand(instruction, 0, single);
            var right = ConvertFloatCompareOperand(instruction, 1, single);
            if (right is ISIL.MemoryOperand or ISIL.StackOffset)
            {
                var captured = new ISIL.Register(null, "FLOAT_COMPARE_RIGHT");
                var load = Add(ip, ISIL.OpCode.Move, captured, right);
                load.ResultTypeHint = FloatingType(context?.AppContext, single);
                right = captured;
            }

            var parity = new ISIL.Register(null, "PF");
            var booleanType = context?.AppContext?.SystemTypes.SystemBooleanType;
            var leftNaN = new ISIL.Register(null, "FLOAT_COMPARE_LEFT_NAN");
            var rightNaN = new ISIL.Register(null, "FLOAT_COMPARE_RIGHT_NAN");
            var equal = OrderedFloatEqual();
            var less = new ISIL.Register(null, "FLOAT_COMPARE_LESS");
            AddNaNCheck(ip, leftNaN, left);
            AddNaNCheck(ip, rightNaN, right);
            Add(ip, ISIL.OpCode.Or, parity, leftNaN, rightNaN).ResultTypeHint = booleanType;
            Add(ip, ISIL.OpCode.CheckEqual, equal, left, right);
            Add(ip, ISIL.OpCode.CheckLess, less, left, right);
            Add(ip, ISIL.OpCode.Or, new ISIL.Register(null, "ZF"), equal, parity).ResultTypeHint = booleanType;
            Add(ip, ISIL.OpCode.Or, new ISIL.Register(null, "CF"), less, parity).ResultTypeHint = booleanType;
            Add(ip, ISIL.OpCode.Move, new ISIL.Register(null, "SF"), Imm(0));
            Add(ip, ISIL.OpCode.Move, new ISIL.Register(null, "OF"), Imm(0));
        }

        private void AddNaNCheck(ulong ip, ISIL.Register result, ISIL.IOperand value)
        {
            if (value is ISIL.FloatLiteral single)
                Add(ip, ISIL.OpCode.Move, result, Imm(float.IsNaN(single.Value) ? 1 : 0));
            else if (value is ISIL.DoubleLiteral dbl)
                Add(ip, ISIL.OpCode.Move, result, Imm(double.IsNaN(dbl.Value) ? 1 : 0));
            else
                Add(ip, ISIL.OpCode.CheckNotEqual, result, value, value);
        }
    }
}
