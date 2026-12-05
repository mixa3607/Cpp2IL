using System;
using Cpp2IL.Core.Extensions;
using Cpp2IL.Core.Utils;
using Iced.Intel;

namespace Cpp2IL.Core.InstructionSets;

public partial class X86InstructionSet
{
    private sealed partial class InstructionLifter
    {
        private bool TryLiftInteger(Instruction instruction)
        {
            switch (instruction.Mnemonic)
            {
                case Mnemonic.Xor:
                    // A self-XOR is how the compiler materialises zero. Only the general-purpose form
                    // writes EFLAGS: the vector encoding has its own mnemonics and never touches them.
                    if (instruction.Op0Kind == OpKind.Register && instruction.Op1Kind == OpKind.Register && instruction.Op0Register == instruction.Op1Register)
                    {
                        Add(instruction.IP, ISIL.OpCode.Move, ConvertOperand(instruction, 0), Imm(0));
                        if (!instruction.Op0Register.IsVectorRegister())
                            AddZeroFlags(instruction.IP);
                    }
                    else
                    {
                        var xorResult = ConvertOperand(instruction, 0);
                        Add(instruction.IP, ISIL.OpCode.Xor, xorResult, xorResult, ConvertOperand(instruction, 1));
                        if (!IsVectorOperand(instruction, 0))
                            AddLogicalFlags(instruction.IP, xorResult);
                    }
                    break;
                case Mnemonic.Shl: // unsigned shift
                case Mnemonic.Sal: // signed shift
                    Add(instruction.IP, ISIL.OpCode.ShiftLeft, ConvertOperand(instruction, 0), ConvertOperand(instruction, 0), ConvertOperand(instruction, 1));
                    break;
                case Mnemonic.Shr: // unsigned shift
                    Add(instruction.IP, ISIL.OpCode.ShiftRightUnsigned, ConvertOperand(instruction, 0), ConvertOperand(instruction, 0), ConvertOperand(instruction, 1));
                    break;
                case Mnemonic.Sar: // signed shift
                    Add(instruction.IP, ISIL.OpCode.ShiftRight, ConvertOperand(instruction, 0), ConvertOperand(instruction, 0), ConvertOperand(instruction, 1));
                    break;
                case Mnemonic.And:
                    {
                        var andResult = ConvertOperand(instruction, 0);
                        Add(instruction.IP, ISIL.OpCode.And, andResult, andResult, ConvertOperand(instruction, 1));
                        AddLogicalFlags(instruction.IP, andResult);
                        break;
                    }
                case Mnemonic.Or:
                    {
                        var orResult = ConvertOperand(instruction, 0);
                        Add(instruction.IP, ISIL.OpCode.Or, orResult, orResult, ConvertOperand(instruction, 1));
                        AddLogicalFlags(instruction.IP, orResult);
                        break;
                    }
                case Mnemonic.Bt:
                case Mnemonic.Bts:
                case Mnemonic.Btr:
                    {
                        var dest = ConvertOperand(instruction, 0);
                        var bit = ConvertOperand(instruction, 1);
                        var temp = new ISIL.Register(null, "TEMP");
                        Add(instruction.IP, ISIL.OpCode.ShiftRightUnsigned, temp, dest, bit);
                        Add(instruction.IP, ISIL.OpCode.And, new ISIL.Register(null, "CF"), temp, Imm(1));
                        if (instruction.Mnemonic == Mnemonic.Bt)
                            break;

                        Add(instruction.IP, ISIL.OpCode.ShiftLeft, temp, Imm(1), bit);
                        if (instruction.Mnemonic == Mnemonic.Btr)
                        {
                            Add(instruction.IP, ISIL.OpCode.BitwiseNot, temp, temp);
                            Add(instruction.IP, ISIL.OpCode.And, dest, dest, temp);
                        }
                        else
                        {
                            Add(instruction.IP, ISIL.OpCode.Or, dest, dest, temp);
                        }
                        break;
                    }
                case Mnemonic.Not:
                    Add(instruction.IP, ISIL.OpCode.BitwiseNot, ConvertOperand(instruction, 0), ConvertOperand(instruction, 0));
                    break;
                case Mnemonic.Neg: // dest := -dest
                    {
                        // NEG publishes every flag: CF is the borrow (set when the source was
                        // non-zero), and ZF/SF/OF/PF describe the negated result. `neg`
                        // followed by `sbb reg, reg` is how MSVC materialises `-condition`, so a
                        // stale CF here silently inverts the condition.
                        var operand = ConvertOperand(instruction, 0);
                        var previous = new ISIL.Register(null, "NEG_SRC");
                        Add(instruction.IP, ISIL.OpCode.Move, previous, operand);
                        Add(instruction.IP, ISIL.OpCode.Negate, operand, previous);

                        var carry = Add(instruction.IP, ISIL.OpCode.CheckNotEqual, FlagRegister("CF"), previous, Imm(0));
                        carry.ResultTypeHint = context?.AppContext.SystemTypes.SystemBooleanType;
                        Add(instruction.IP, ISIL.OpCode.CheckEqual, FlagRegister("ZF"), operand, Imm(0));
                        Add(instruction.IP, ISIL.OpCode.CheckLess, FlagRegister("SF"), operand, Imm(0));
                        AddSubtractionOverflowFlag(instruction.IP, Imm(0), previous, operand);
                        if (trackIntegerParity)
                            AddIntegerParity(instruction.IP, operand);
                        break;
                    }
                case Mnemonic.Mul:
                case Mnemonic.Imul:
                    if (instruction.OpCount == 1)
                    {
                        var isUnsigned = instruction.Mnemonic == Mnemonic.Mul;
                        var shiftRightOp = isUnsigned ? ISIL.OpCode.ShiftRightUnsigned : ISIL.OpCode.ShiftRight;
                        int opSize = instruction.Op0Kind == OpKind.Register ? instruction.Op0Register.GetSize() : instruction.MemorySize.GetSize();
                        switch (opSize) // TODO: I don't know how to work with dual registers here, I left hints though
                        {
                            case 1: // Op0 * AL -> AX
                                Add(instruction.IP, ISIL.OpCode.Multiply, Register.AX.MakeIndependent(), ConvertOperand(instruction, 0), Register.AL.MakeIndependent());
                                return true;
                            case 2: // Op0 * AX -> DX:AX
                            {
                                var temp = new ISIL.Register(null, "TEMP");
                                Add(instruction.IP, ISIL.OpCode.Multiply, temp, Register.AX.MakeIndependent(), ConvertOperand(instruction, 0));
                                Add(instruction.IP, ISIL.OpCode.Move, Register.AX.MakeIndependent(), temp);
                                Add(instruction.IP, shiftRightOp, Register.DX.MakeIndependent(), temp, Imm(16));
                                return true;
                            }
                            case 4: // Op0 * EAX -> EDX:EAX
                            {
                                var eax = Register.EAX.MakeIndependent();
                                var edx = Register.EDX.MakeIndependent();
                                var op0 = ConvertOperand(instruction, 0);
                                var temp = new ISIL.Register(null, "TEMP");
                                if (context?.AppContext.SystemTypes is { } types)
                                {
                                    var narrowType = isUnsigned ? types.SystemUInt32Type : types.SystemInt32Type;
                                    var wideType = isUnsigned ? types.SystemUInt64Type : types.SystemInt64Type;
                                    var narrowLeft = new ISIL.Register(null, "TEMP_MUL_L32");
                                    var narrowRight = new ISIL.Register(null, "TEMP_MUL_R32");
                                    var wideLeft = new ISIL.Register(null, "TEMP_MUL_L");
                                    var wideRight = new ISIL.Register(null, "TEMP_MUL_R");
                                    var high = new ISIL.Register(null, "TEMP_MUL_HI");
                                    Add(instruction.IP, ISIL.OpCode.NumericConvert, narrowLeft, narrowType, eax);
                                    Add(instruction.IP, ISIL.OpCode.NumericConvert, narrowRight, narrowType, op0);
                                    Add(instruction.IP, ISIL.OpCode.NumericConvert, wideLeft, wideType, narrowLeft);
                                    Add(instruction.IP, ISIL.OpCode.NumericConvert, wideRight, wideType, narrowRight);
                                    var product = Add(instruction.IP, ISIL.OpCode.Multiply, temp, wideLeft, wideRight);
                                    product.ResultTypeHint = wideType;
                                    Add(instruction.IP, ISIL.OpCode.NumericConvert, eax, narrowType, temp);
                                    var shifted = Add(instruction.IP, shiftRightOp, high, temp, Imm(32));
                                    shifted.ResultTypeHint = wideType;
                                    Add(instruction.IP, ISIL.OpCode.NumericConvert, edx, narrowType, high);
                                }
                                else
                                {
                                    Add(instruction.IP, ISIL.OpCode.Multiply, temp, eax, op0);
                                    Add(instruction.IP, ISIL.OpCode.Move, eax, temp);
                                    Add(instruction.IP, shiftRightOp, edx, temp, Imm(32));
                                }
                                return true;
                            }
                            case 8: // Op0 * RAX -> RDX:RAX

                                break;
                            default: // prob 0, I think fallback to architecture alignment would be good here(issue: idk how to find out arch alignment)

                                break;
                        }

                        // if got to here, it didn't work
                        return false;
                    }
                    else if (instruction.OpCount == 3) Add(instruction.IP, ISIL.OpCode.Multiply, ConvertOperand(instruction, 0), ConvertOperand(instruction, 1), ConvertOperand(instruction, 2));
                    else Add(instruction.IP, ISIL.OpCode.Multiply, ConvertOperand(instruction, 0), ConvertOperand(instruction, 0), ConvertOperand(instruction, 1));

                    break;
                case Mnemonic.Idiv:
                case Mnemonic.Div:
                    {
                        var isUnsigned = instruction.Mnemonic == Mnemonic.Div;
                        var divisorSize = instruction.Op0Kind == OpKind.Register ? instruction.Op0Register.GetSize() : instruction.MemorySize.GetSize();

                        // the 8-bit form puts the remainder in AH, which we can't deal with
                        if (divisorSize is not (2 or 4 or 8))
                            return false;

                        // The real dividend is the D:A register pair, but every compiler sets D up with cdq/cqo or
                        // an xor immediately beforehand, so in reality it's just rax
                        var quotient = new ISIL.Register(null, X86Utils.GetRegisterName(Register.RAX));
                        var remainder = new ISIL.Register(null, X86Utils.GetRegisterName(Register.RDX));

                        var dividend = new ISIL.Register(null, "TEMP_DIVIDEND");
                        var divisor = new ISIL.Register(null, "TEMP_DIVISOR");

                        Add(instruction.IP, ISIL.OpCode.Move, dividend, quotient);
                        Add(instruction.IP, ISIL.OpCode.Move, divisor, ConvertOperand(instruction, 0));
                        Add(instruction.IP, isUnsigned ? ISIL.OpCode.DivideUnsigned : ISIL.OpCode.Divide, quotient, dividend, divisor);
                        Add(instruction.IP, isUnsigned ? ISIL.OpCode.ModuloUnsigned : ISIL.OpCode.Modulo, remainder, dividend, divisor);
                        break;
                    }
                case Mnemonic.Sub:
                case Mnemonic.Add:
                    {
                        var isSubtract = instruction.Mnemonic == Mnemonic.Sub;

                        // Special case - stack shift. Adjusting the stack pointer is a frame bookkeeping
                        // step, not arithmetic whose flags anything could observe, and the lifter models
                        // it as a dedicated opcode.
                        if (instruction.Op0Register == Register.RSP && instruction.Op1Kind.IsImmediate())
                        {
                            var amount = (int)instruction.GetImmediate(1);
                            Add(instruction.IP, ISIL.OpCode.ShiftStack, Imm(isSubtract ? -amount : amount));
                            break;
                        }

                        var left = ConvertOperand(instruction, 0);
                        var right = ConvertOperand(instruction, 1);

                        // The destination is overwritten by the operation, but the flags have to describe
                        // the operands as they were before it. Keep the incoming value under its own name
                        // so a recovered condition reads `left <op> right` instead of `result <op> right`.
                        var previous = new ISIL.Register(null, isSubtract ? "SUB_LHS" : "ADD_LHS");
                        Add(instruction.IP, ISIL.OpCode.Move, previous, left);

                        if (isSubtract)
                        {
                            // A subtraction's flags are exactly a comparison's flags.
                            AddCompareInstruction(instruction.IP, previous, right);
                            Add(instruction.IP, ISIL.OpCode.Subtract, left, previous, right);
                        }
                        else
                        {
                            Add(instruction.IP, ISIL.OpCode.Add, left, previous, right);
                            AddAdditionFlags(instruction.IP, previous, right, left);
                        }

                        break;
                    }
                case Mnemonic.Sbb:
                    {
                        var cf = new ISIL.Register(null, "CF");
                        var dest = ConvertOperand(instruction, 0);
                        if (instruction.Op0Kind == OpKind.Register && instruction.Op1Kind == OpKind.Register && instruction.Op0Register == instruction.Op1Register)
                        {
                            Add(instruction.IP, ISIL.OpCode.Subtract, dest, Imm(0), cf);
                        }
                        else
                        {
                            var temp = new ISIL.Register(null, "TEMP");
                            Add(instruction.IP, ISIL.OpCode.Subtract, temp, dest, ConvertOperand(instruction, 1));
                            Add(instruction.IP, ISIL.OpCode.Subtract, dest, temp, cf);
                        }
                        break;
                    }
                // The following pair of instructions does not update the Carry Flag (CF):
                case Mnemonic.Dec:
                case Mnemonic.Inc:
                    {
                        var isIncrement = instruction.Mnemonic == Mnemonic.Inc;
                        var destination = ConvertOperand(instruction, 0);
                        var previous = new ISIL.Register(null, isIncrement ? "INC_PREVIOUS" : "DEC_PREVIOUS");
                        Add(instruction.IP, ISIL.OpCode.Move, previous, destination);
                        Add(instruction.IP, isIncrement ? ISIL.OpCode.Add : ISIL.OpCode.Subtract, destination, previous, Imm(1));

                        // ZF, SF, OF and PF describe the updated value; CF keeps whatever the last
                        // carry-producing instruction left behind, so it is deliberately not rewritten.
                        Add(instruction.IP, ISIL.OpCode.CheckEqual, new ISIL.Register(null, "ZF"), destination, Imm(0));
                        Add(instruction.IP, ISIL.OpCode.CheckLess, new ISIL.Register(null, "SF"), destination, Imm(0));
                        if (isIncrement)
                            AddAdditionOverflowFlag(instruction.IP, previous, Imm(1), destination);
                        else
                            AddSubtractionOverflowFlag(instruction.IP, previous, Imm(1), destination);
                        if (trackIntegerParity)
                            AddIntegerParity(instruction.IP, destination);
                        break;
                    }

                case Mnemonic.Xadd:
                    {
                        // Iced keeps LOCK as a prefix on XADD. ISIL records the exchanged
                        // values, but has no atomic arithmetic opcode.
                        var destination = ConvertOperand(instruction, 0);
                        var source = ConvertOperand(instruction, 1);
                        var previous = new ISIL.Register(null, "XADD_PREVIOUS");
                        Add(instruction.IP, ISIL.OpCode.Move, previous, destination);
                        Add(instruction.IP, ISIL.OpCode.Add, destination, previous, source);
                        if (!Equals(destination, source))
                            Add(instruction.IP, ISIL.OpCode.Move, source, previous);
                        break;
                    }

                case Mnemonic.Cmpxchg: // compare and exchange
                    {
                        var accumulator = new ISIL.Register(null, instruction.Op1Register.GetSize() switch
                        {
                            8 => X86Utils.GetRegisterName(Register.RAX),
                            4 => X86Utils.GetRegisterName(Register.EAX),
                            2 => X86Utils.GetRegisterName(Register.AX),
                            1 => X86Utils.GetRegisterName(Register.AL),
                            _ => throw new NotSupportedException("unexpected behavior")
                        });
                        var dest = ConvertOperand(instruction, 0);
                        var src = ConvertOperand(instruction, 1);
                        AddCompareInstruction(instruction.IP, accumulator, dest); // compare dest & accumulator
                        Add(instruction.IP, ISIL.OpCode.Not, new ISIL.Register(null, "TEMP"), new ISIL.Register(null, "ZF")); // TEMP = !ZF
                        Add(instruction.IP, ISIL.OpCode.ConditionalJump, Imm(instruction.IP + 1), new ISIL.Register(null, "TEMP")); // if accumulator == dest
                                                                                                                               // SET ZF = 1
                        Add(instruction.IP, ISIL.OpCode.Move, dest, src); // DEST = SRC
                        Add(instruction.IP, ISIL.OpCode.Jump, Imm(instruction.IP + 2)); // END IF
                                                                                   // ELSE
                                                                                   // SET ZF = 0
                        Add(instruction.IP + 1, ISIL.OpCode.Move, accumulator, dest); // accumulator = dest

                        Add(instruction.IP + 2, ISIL.OpCode.Nop); // exit for IF
                        break;
                    }

                default:
                    return false;
            }

            return true;
        }

        private bool IsVectorOperand(Instruction instruction, int operand) =>
            instruction.GetOpKind(operand) == OpKind.Register && instruction.GetOpRegister(operand).IsVectorRegister();

        private static ISIL.Register FlagRegister(string name) => new(null, name);

        // `xor reg, reg` clears every flag it can reach: the result is zero, so ZF is set, SF, CF and
        // OF are clear, and the parity of a zero byte is even.
        private void AddZeroFlags(ulong ip)
        {
            Add(ip, ISIL.OpCode.Move, FlagRegister("ZF"), Imm(1));
            Add(ip, ISIL.OpCode.Move, FlagRegister("SF"), Imm(0));
            Add(ip, ISIL.OpCode.Move, FlagRegister("CF"), Imm(0));
            Add(ip, ISIL.OpCode.Move, FlagRegister("OF"), Imm(0));
            if (trackIntegerParity)
                Add(ip, ISIL.OpCode.Move, FlagRegister("PF"), Imm(1));
        }

        // AND/OR/XOR leave CF and OF clear and take ZF/SF from the result, exactly like a TEST.
        private void AddLogicalFlags(ulong ip, ISIL.IOperand result)
        {
            var scratch = new ISIL.Register(null, "TEMP");
            Add(ip, ISIL.OpCode.CheckEqual, FlagRegister("ZF"), result, Imm(0));
            Add(ip, ISIL.OpCode.CheckLess, FlagRegister("SF"), result, Imm(0));
            Add(ip, ISIL.OpCode.Move, FlagRegister("CF"), Imm(0));
            Add(ip, ISIL.OpCode.Move, FlagRegister("OF"), Imm(0));
            if (trackIntegerParity)
            {
                AddIntegerParity(ip, result);
                return;
            }

            Add(ip, ISIL.OpCode.And, scratch, result, Imm(1));
            Add(ip, ISIL.OpCode.CheckEqual, FlagRegister("PF"), scratch, Imm(0));
        }

        // ZF/SF/OF for `left + right`. CF is the unsigned carry out, which IL2CPP never consumes
        // (there are no adc/sbb chains in managed code), so it is modelled as clear.
        private void AddAdditionFlags(ulong ip, ISIL.IOperand left, ISIL.IOperand right, ISIL.IOperand result)
        {
            Add(ip, ISIL.OpCode.CheckEqual, FlagRegister("ZF"), result, Imm(0));
            Add(ip, ISIL.OpCode.CheckLess, FlagRegister("SF"), result, Imm(0));
            Add(ip, ISIL.OpCode.Move, FlagRegister("CF"), Imm(0));
            AddAdditionOverflowFlag(ip, left, right, result);
            if (trackIntegerParity)
                AddIntegerParity(ip, result);
        }

        // OF for `left + right`: both operands had the same sign and the result has the other one.
        private void AddAdditionOverflowFlag(ulong ip, ISIL.IOperand left, ISIL.IOperand right, ISIL.IOperand result)
        {
            var operands = new ISIL.Register(null, "TEMP");
            var flipped = new ISIL.Register(null, "TEMP2");
            var overflow = new ISIL.Register(null, "TEMP3");
            Add(ip, ISIL.OpCode.Xor, operands, left, right);
            Add(ip, ISIL.OpCode.Not, operands, operands); // ~(left ^ right) is set where the signs agree
            Add(ip, ISIL.OpCode.Xor, flipped, left, result);
            Add(ip, ISIL.OpCode.And, overflow, operands, flipped);
            Add(ip, ISIL.OpCode.CheckLess, FlagRegister("OF"), overflow, Imm(0));
        }

        // OF for `left - right`: the operands disagreed and the result disagrees with the left one.
        private void AddSubtractionOverflowFlag(ulong ip, ISIL.IOperand left, ISIL.IOperand right, ISIL.IOperand result)
        {
            var operands = new ISIL.Register(null, "TEMP");
            var flipped = new ISIL.Register(null, "TEMP2");
            var overflow = new ISIL.Register(null, "TEMP3");
            Add(ip, ISIL.OpCode.Xor, operands, left, right);
            Add(ip, ISIL.OpCode.Xor, flipped, left, result);
            Add(ip, ISIL.OpCode.And, overflow, operands, flipped);
            Add(ip, ISIL.OpCode.CheckLess, FlagRegister("OF"), overflow, Imm(0));
        }

        private void AddIntegerParity(ulong ip, ISIL.IOperand value)
        {
            // PF is even parity of the low byte. Fold that byte to one bit.
            var parity = new ISIL.Register(null, "PARITY_BITS");
            var shifted = new ISIL.Register(null, "PARITY_SHIFTED");
            Add(ip, ISIL.OpCode.And, parity, value, Imm(0xff));
            for (var distance = 4; distance > 0; distance /= 2)
            {
                Add(ip, ISIL.OpCode.ShiftRight, shifted, parity, Imm(distance));
                Add(ip, ISIL.OpCode.Xor, parity, parity, shifted);
            }
            Add(ip, ISIL.OpCode.And, parity, parity, Imm(1));
            Add(ip, ISIL.OpCode.CheckEqual, new ISIL.Register(null, "PF"), parity, Imm(0));
        }
    }
}
