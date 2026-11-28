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
                    if (instruction.Op0Kind == OpKind.Register && instruction.Op1Kind == OpKind.Register && instruction.Op0Register == instruction.Op1Register)
                        Add(instruction.IP, ISIL.OpCode.Move, ConvertOperand(instruction, 0), Imm(0));
                    else
                        Add(instruction.IP, ISIL.OpCode.Xor, ConvertOperand(instruction, 0), ConvertOperand(instruction, 0), ConvertOperand(instruction, 1));
                    break;
                case Mnemonic.Shl: // unsigned shift
                case Mnemonic.Sal: // signed shift
                    Add(instruction.IP, ISIL.OpCode.ShiftLeft, ConvertOperand(instruction, 0), ConvertOperand(instruction, 0), ConvertOperand(instruction, 1));
                    break;
                case Mnemonic.Shr: // unsigned shift
                case Mnemonic.Sar: // signed shift
                    Add(instruction.IP, ISIL.OpCode.ShiftRight, ConvertOperand(instruction, 0), ConvertOperand(instruction, 0), ConvertOperand(instruction, 1));
                    break;
                case Mnemonic.And:
                    Add(instruction.IP, ISIL.OpCode.And, ConvertOperand(instruction, 0), ConvertOperand(instruction, 0), ConvertOperand(instruction, 1));
                    break;
                case Mnemonic.Or:
                    Add(instruction.IP, ISIL.OpCode.Or, ConvertOperand(instruction, 0), ConvertOperand(instruction, 0), ConvertOperand(instruction, 1));
                    break;
                case Mnemonic.Bt:
                case Mnemonic.Bts:
                case Mnemonic.Btr:
                    {
                        var dest = ConvertOperand(instruction, 0);
                        var bit = ConvertOperand(instruction, 1);
                        var temp = new ISIL.Register(null, "TEMP");
                        Add(instruction.IP, ISIL.OpCode.ShiftRight, temp, dest, bit);
                        Add(instruction.IP, ISIL.OpCode.And, new ISIL.Register(null, "CF"), temp, Imm(1));
                        if (instruction.Mnemonic == Mnemonic.Bt)
                            break;

                        Add(instruction.IP, ISIL.OpCode.ShiftLeft, temp, Imm(1), bit);
                        if (instruction.Mnemonic == Mnemonic.Btr)
                        {
                            Add(instruction.IP, ISIL.OpCode.Not, temp, temp);
                            Add(instruction.IP, ISIL.OpCode.And, dest, dest, temp);
                        }
                        else
                        {
                            Add(instruction.IP, ISIL.OpCode.Or, dest, dest, temp);
                        }
                        break;
                    }
                case Mnemonic.Not:
                    Add(instruction.IP, ISIL.OpCode.Not, ConvertOperand(instruction, 0), ConvertOperand(instruction, 0));
                    break;
                case Mnemonic.Neg: // dest := -dest
                    Add(instruction.IP, ISIL.OpCode.Negate, ConvertOperand(instruction, 0), ConvertOperand(instruction, 0));
                    break;
                case Mnemonic.Mul:
                case Mnemonic.Imul:
                    if (instruction.OpCount == 1)
                    {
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
                                Add(instruction.IP, ISIL.OpCode.ShiftRight, Register.DX.MakeIndependent(), temp, Imm(16));
                                return true;
                            }
                            case 4: // Op0 * EAX -> EDX:EAX
                            {
                                var temp = new ISIL.Register(null, "TEMP");
                                Add(instruction.IP, ISIL.OpCode.Multiply, temp, Register.EAX.MakeIndependent(), ConvertOperand(instruction, 0));
                                Add(instruction.IP, ISIL.OpCode.Move, Register.EAX.MakeIndependent(), temp);
                                Add(instruction.IP, ISIL.OpCode.ShiftRight, Register.EDX.MakeIndependent(), temp, Imm(32));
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
                        Add(instruction.IP, ISIL.OpCode.Divide, quotient, dividend, divisor);
                        Add(instruction.IP, ISIL.OpCode.Modulo, remainder, dividend, divisor);
                        break;
                    }
                case Mnemonic.Sub:
                case Mnemonic.Add:
                    var isSubtract = instruction.Mnemonic == Mnemonic.Sub;

                    // Special case - stack shift
                    if (instruction.Op0Register == Register.RSP && instruction.Op1Kind.IsImmediate())
                    {
                        var amount = (int)instruction.GetImmediate(1);
                        Add(instruction.IP, ISIL.OpCode.ShiftStack, Imm(isSubtract ? -amount : amount));
                        break;
                    }

                    var left = ConvertOperand(instruction, 0);
                    var right = ConvertOperand(instruction, 1);
                    if (isSubtract)
                        Add(instruction.IP, ISIL.OpCode.Subtract, left, left, right);
                    else
                        Add(instruction.IP, ISIL.OpCode.Add, left, left, right);

                    break;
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
                    Add(instruction.IP, ISIL.OpCode.Subtract, ConvertOperand(instruction, 0), ConvertOperand(instruction, 0), Imm(1));
                    break;
                case Mnemonic.Inc:
                    Add(instruction.IP, ISIL.OpCode.Add, ConvertOperand(instruction, 0), ConvertOperand(instruction, 0), Imm(1));
                    break;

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
