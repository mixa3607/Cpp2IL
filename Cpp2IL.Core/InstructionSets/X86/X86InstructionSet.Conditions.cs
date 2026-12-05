using System.Collections.Generic;
using Iced.Intel;

namespace Cpp2IL.Core.InstructionSets;

public partial class X86InstructionSet
{
    private sealed partial class InstructionLifter
    {
        private bool TryLiftConditions(Instruction instruction)
        {
            switch (instruction.Mnemonic)
            {
                case Mnemonic.Test:
                    if (!trackIntegerParity
                        && instruction.Op0Kind == OpKind.Register && instruction.Op1Kind == OpKind.Register && instruction.Op0Register == instruction.Op1Register)
                    {
                        AddCompareInstruction(instruction.IP, ConvertOperand(instruction, 0), Imm(0));
                        break;
                    }
                    AddTestInstruction(instruction.IP, ConvertOperand(instruction, 0), ConvertOperand(instruction, 1));
                    break;
                case Mnemonic.Cmp:
                    AddCompareInstruction(instruction.IP, ConvertOperand(instruction, 0), ConvertOperand(instruction, 1));
                    break;
                case Mnemonic.Comiss:
                case Mnemonic.Ucomiss:
                case Mnemonic.Comisd:
                case Mnemonic.Ucomisd:
                    AddFloatCompareInstruction(instruction);
                    break;

                case Mnemonic.Cmove: // move if condition
                case Mnemonic.Cmovne:
                case Mnemonic.Cmova:
                case Mnemonic.Cmovg:
                case Mnemonic.Cmovae:
                case Mnemonic.Cmovge:
                case Mnemonic.Cmovb:
                case Mnemonic.Cmovl:
                case Mnemonic.Cmovbe:
                case Mnemonic.Cmovle:
                case Mnemonic.Cmovs:
                case Mnemonic.Cmovns:
                    switch (instruction.Mnemonic)
                    {
                        case Mnemonic.Cmove: // equals
                            Add(instruction.IP, ISIL.OpCode.Not, new ISIL.Register(null, "TEMP"), new ISIL.Register(null, "ZF")); // TEMP = !ZF
                            Add(instruction.IP, ISIL.OpCode.ConditionalJump, Imm(instruction.IP + 1), new ISIL.Register(null, "TEMP")); // skip if not eq
                            break;
                        case Mnemonic.Cmovne: // not equals
                            Add(instruction.IP, ISIL.OpCode.ConditionalJump, Imm(instruction.IP + 1), new ISIL.Register(null, "ZF")); // skip if eq
                            break;
                        case Mnemonic.Cmovs: // sign
                            Add(instruction.IP, ISIL.OpCode.Not, new ISIL.Register(null, "TEMP"), new ISIL.Register(null, "SF")); // TEMP = !SF
                            Add(instruction.IP, ISIL.OpCode.ConditionalJump, Imm(instruction.IP + 1), new ISIL.Register(null, "TEMP")); // skip if not sign
                            break;
                        case Mnemonic.Cmovns: // not sign
                            Add(instruction.IP, ISIL.OpCode.ConditionalJump, Imm(instruction.IP + 1), new ISIL.Register(null, "SF")); // skip if sign
                            break;
                        case Mnemonic.Cmova:
                            var unsignedAbove = new ISIL.Register(null, "TEMP");
                            Add(instruction.IP, ISIL.OpCode.Or, unsignedAbove, new ISIL.Register(null, "CF"), new ISIL.Register(null, "ZF"));
                            Add(instruction.IP, ISIL.OpCode.ConditionalJump, Imm(instruction.IP + 1), unsignedAbove);
                            break;
                        case Mnemonic.Cmovg: // greater
                            var temp = new ISIL.Register(null, "TEMP");
                            Add(instruction.IP, ISIL.OpCode.CheckEqual, temp, new ISIL.Register(null, "SF"), new ISIL.Register(null, "OF")); // TEMP = SF == OF
                            Add(instruction.IP, ISIL.OpCode.Not, temp, temp); // TEMP = !TEMP
                            Add(instruction.IP, ISIL.OpCode.Or, temp, temp, new ISIL.Register(null, "ZF")); // TEMP = TEMP || ZF
                            Add(instruction.IP, ISIL.OpCode.ConditionalJump, Imm(instruction.IP + 1), temp); // skip if not gt
                            break;
                        case Mnemonic.Cmovae:
                            Add(instruction.IP, ISIL.OpCode.ConditionalJump, Imm(instruction.IP + 1), new ISIL.Register(null, "CF"));
                            break;
                        case Mnemonic.Cmovge: // greater or eq
                            temp = new ISIL.Register(null, "TEMP");
                            Add(instruction.IP, ISIL.OpCode.CheckEqual, temp, new ISIL.Register(null, "SF"), new ISIL.Register(null, "OF")); // TEMP = SF == OF
                            Add(instruction.IP, ISIL.OpCode.Not, temp, temp); // TEMP = !TEMP
                            Add(instruction.IP, ISIL.OpCode.ConditionalJump, Imm(instruction.IP + 1), temp); // skip if not gt or eq
                            break;
                        case Mnemonic.Cmovb:
                            var notCarry = new ISIL.Register(null, "TEMP");
                            Add(instruction.IP, ISIL.OpCode.CheckEqual, notCarry, new ISIL.Register(null, "CF"), Imm(0));
                            Add(instruction.IP, ISIL.OpCode.ConditionalJump, Imm(instruction.IP + 1), notCarry);
                            break;
                        case Mnemonic.Cmovl: // less
                            temp = new ISIL.Register(null, "TEMP");
                            Add(instruction.IP, ISIL.OpCode.CheckEqual, temp, new ISIL.Register(null, "SF"), new ISIL.Register(null, "OF")); // TEMP = SF == OF
                            Add(instruction.IP, ISIL.OpCode.ConditionalJump, Imm(instruction.IP + 1), temp); // skip if not lt
                            break;
                        case Mnemonic.Cmovbe:
                            var notBelowOrEqual = new ISIL.Register(null, "TEMP");
                            Add(instruction.IP, ISIL.OpCode.Or, notBelowOrEqual, new ISIL.Register(null, "CF"), new ISIL.Register(null, "ZF"));
                            Add(instruction.IP, ISIL.OpCode.CheckEqual, notBelowOrEqual, notBelowOrEqual, Imm(0));
                            Add(instruction.IP, ISIL.OpCode.ConditionalJump, Imm(instruction.IP + 1), notBelowOrEqual);
                            break;
                        case Mnemonic.Cmovle: // less or eq
                            temp = new ISIL.Register(null, "TEMP");
                            var temp2 = new ISIL.Register(null, "TEMP2");
                            Add(instruction.IP, ISIL.OpCode.CheckEqual, temp, new ISIL.Register(null, "SF"), new ISIL.Register(null, "OF")); // TEMP = SF == OF
                            Add(instruction.IP, ISIL.OpCode.Not, temp2, new ISIL.Register(null, "ZF")); // TEMP2 = !ZF
                            Add(instruction.IP, ISIL.OpCode.And, temp, temp, temp2); // TEMP = TEMP && TEMP2
                            Add(instruction.IP, ISIL.OpCode.ConditionalJump, Imm(instruction.IP + 1), temp); // skip if not lt or eq
                            break;
                    }
                    Add(instruction.IP, ISIL.OpCode.Move, ConvertOperand(instruction, 0), ConvertOperand(instruction, 1)); // set if cond
                    Add(instruction.IP + 1, ISIL.OpCode.Nop);
                    break;

                // Convert a flag condition into the (byte) destination as 0/1, mirroring the Cmov conditions.
                case Mnemonic.Sete: // ZF
                case Mnemonic.Setne: // !ZF
                case Mnemonic.Seta: // above: !CF && !ZF
                case Mnemonic.Setae: // above or equal: !CF
                case Mnemonic.Setb: // below: CF
                case Mnemonic.Setbe: // below or equal: CF || ZF
                case Mnemonic.Setg: // greater: !ZF && SF == OF
                case Mnemonic.Setge: // greater or equal: SF == OF
                case Mnemonic.Setl: // less: SF != OF
                case Mnemonic.Setle: // less or equal: ZF || SF != OF
                case Mnemonic.Sets: // SF
                case Mnemonic.Setns: // !SF
                case Mnemonic.Setp:
                case Mnemonic.Setnp:
                    {
                        var dest = ConvertOperand(instruction, 0);
                        var cf = new ISIL.Register(null, "CF");
                        var zf = new ISIL.Register(null, "ZF");
                        var sf = new ISIL.Register(null, "SF");
                        var of = new ISIL.Register(null, "OF");
                        var temp = new ISIL.Register(null, "TEMP");

                        switch (instruction.Mnemonic)
                        {
                            case Mnemonic.Sete:
                                Add(instruction.IP, ISIL.OpCode.Move, dest, zf);
                                break;
                            case Mnemonic.Setne:
                                Add(instruction.IP, ISIL.OpCode.CheckEqual, dest, zf, Imm(0));
                                break;
                            case Mnemonic.Setb:
                                Add(instruction.IP, ISIL.OpCode.Move, dest, cf);
                                break;
                            case Mnemonic.Setae:
                                Add(instruction.IP, ISIL.OpCode.CheckEqual, dest, cf, Imm(0));
                                break;
                            case Mnemonic.Seta:
                                Add(instruction.IP, ISIL.OpCode.CheckEqual, temp, cf, Imm(0)); // TEMP = !CF
                                Add(instruction.IP, ISIL.OpCode.CheckEqual, dest, zf, Imm(0)); // dest = !ZF
                                Add(instruction.IP, ISIL.OpCode.And, dest, dest, temp); // dest = !CF && !ZF
                                break;
                            case Mnemonic.Setbe:
                                Add(instruction.IP, ISIL.OpCode.Or, dest, cf, zf); // dest = CF || ZF
                                break;
                            case Mnemonic.Sets:
                                Add(instruction.IP, ISIL.OpCode.Move, dest, sf);
                                break;
                        case Mnemonic.Setns:
                            Add(instruction.IP, ISIL.OpCode.CheckEqual, dest, sf, Imm(0));
                            break;
                        case Mnemonic.Setp:
                            Add(instruction.IP, ISIL.OpCode.Move, dest, new ISIL.Register(null, "PF"));
                            break;
                        case Mnemonic.Setnp:
                            Add(instruction.IP, ISIL.OpCode.CheckNotEqual, dest, new ISIL.Register(null, "PF"), Imm(1));
                            break;
                            case Mnemonic.Setge:
                                Add(instruction.IP, ISIL.OpCode.CheckEqual, dest, sf, of); // dest = SF == OF
                                break;
                            case Mnemonic.Setl:
                                Add(instruction.IP, ISIL.OpCode.CheckNotEqual, dest, sf, of); // dest = SF != OF
                                break;
                            case Mnemonic.Setg:
                                Add(instruction.IP, ISIL.OpCode.CheckEqual, temp, sf, of); // TEMP = SF == OF
                                Add(instruction.IP, ISIL.OpCode.CheckEqual, dest, zf, Imm(0)); // dest = !ZF
                                Add(instruction.IP, ISIL.OpCode.And, dest, dest, temp); // dest = !ZF && SF == OF
                                break;
                            case Mnemonic.Setle:
                                Add(instruction.IP, ISIL.OpCode.CheckNotEqual, temp, sf, of); // TEMP = SF != OF
                                Add(instruction.IP, ISIL.OpCode.Or, dest, temp, zf); // dest = ZF || SF != OF
                                break;
                        }
                        break;
                    }

                case Mnemonic.Je:
                    if (instruction.Op0Kind != OpKind.Register)
                    {
                        var jumpTarget = instruction.NearBranchTarget;

                        Add(instruction.IP, ISIL.OpCode.ConditionalJump, Imm(jumpTarget), new ISIL.Register(null, "ZF")); // if ZF == 1
                        break;
                    }

                    return false;
                case Mnemonic.Jne:
                    if (instruction.Op0Kind != OpKind.Register)
                    {
                        var jumpTarget = instruction.NearBranchTarget;

                    Add(instruction.IP, ISIL.OpCode.Not, new ISIL.Register(null, "TEMP"), new ISIL.Register(null, "ZF")); // TEMP = !ZF
                        Add(instruction.IP, ISIL.OpCode.ConditionalJump, Imm(jumpTarget), new ISIL.Register(null, "TEMP"));
                        break;
                    }
                    return false;
                case Mnemonic.Js:
                    if (instruction.Op0Kind != OpKind.Register)
                    {
                        var jumpTarget = instruction.NearBranchTarget;

                        Add(instruction.IP, ISIL.OpCode.ConditionalJump, Imm(jumpTarget), new ISIL.Register(null, "SF")); // if SF == 1
                        break;
                    }

                    return false;
                case Mnemonic.Jns:
                    if (instruction.Op0Kind != OpKind.Register)
                    {
                        var jumpTarget = instruction.NearBranchTarget;

                        Add(instruction.IP, ISIL.OpCode.Not, new ISIL.Register(null, "TEMP"), new ISIL.Register(null, "SF")); // TEMP = !SF
                        Add(instruction.IP, ISIL.OpCode.ConditionalJump, Imm(jumpTarget), new ISIL.Register(null, "TEMP"));
                        break;
                    }

                    return false;
                case Mnemonic.Jp:
                case Mnemonic.Jnp:
                    var parity = new ISIL.Register(null, "PF");
                    if (instruction.Mnemonic == Mnemonic.Jnp)
                    {
                        var ordered = new ISIL.Register(null, "TEMP");
                        Add(instruction.IP, ISIL.OpCode.CheckNotEqual, ordered, parity, Imm(1));
                        parity = ordered;
                    }
                    Add(instruction.IP, ISIL.OpCode.ConditionalJump, Imm(instruction.NearBranchTarget), parity);
                    break;
                case Mnemonic.Ja:
                case Mnemonic.Jae:
                case Mnemonic.Jb:
                case Mnemonic.Jbe:
                    var carry = new ISIL.Register(null, "CF");
                    var unsignedCondition = carry;
                    if (instruction.Mnemonic is Mnemonic.Ja or Mnemonic.Jbe)
                    {
                        unsignedCondition = new ISIL.Register(null, "TEMP");
                        Add(instruction.IP, ISIL.OpCode.Or, unsignedCondition, carry, new ISIL.Register(null, "ZF"))
                            .ResultTypeHint = context?.AppContext?.SystemTypes.SystemBooleanType;
                    }
                    if (instruction.Mnemonic is Mnemonic.Ja or Mnemonic.Jae)
                    {
                        var inverted = new ISIL.Register(null, "TEMP");
                        Add(instruction.IP, ISIL.OpCode.CheckEqual, inverted, unsignedCondition, Imm(0));
                        unsignedCondition = inverted;
                    }
                    Add(instruction.IP, ISIL.OpCode.ConditionalJump, Imm(instruction.NearBranchTarget), unsignedCondition);
                    break;
                case Mnemonic.Jg:
                    if (instruction.Op0Kind != OpKind.Register)
                    {
                        var jumpTarget = instruction.NearBranchTarget;
                        var temp = new ISIL.Register(null, "TEMP");
                        var temp2 = new ISIL.Register(null, "TEMP2");

                        Add(instruction.IP, ISIL.OpCode.CheckEqual, temp, new ISIL.Register(null, "SF"), new ISIL.Register(null, "OF")); // TEMP = SF == OF
                        Add(instruction.IP, ISIL.OpCode.Not, temp2, new ISIL.Register(null, "ZF")); // TEMP2 = !ZF
                        Add(instruction.IP, ISIL.OpCode.And, temp, temp, temp2); // TEMP = TEMP && TEMP2
                        Add(instruction.IP, ISIL.OpCode.ConditionalJump, Imm(jumpTarget), temp);
                        break;
                    }

                    return false;
                case Mnemonic.Jl:
                    if (instruction.Op0Kind != OpKind.Register)
                    {
                        var jumpTarget = instruction.NearBranchTarget;
                        var temp = new ISIL.Register(null, "TEMP");

                        Add(instruction.IP, ISIL.OpCode.CheckEqual, temp, new ISIL.Register(null, "SF"), new ISIL.Register(null, "OF")); // TEMP = SF == OF
                        Add(instruction.IP, ISIL.OpCode.Not, temp, temp); // TEMP = !TEMP
                        Add(instruction.IP, ISIL.OpCode.ConditionalJump, Imm(jumpTarget), temp);
                        break;
                    }

                    return false;
                case Mnemonic.Jge:
                    if (instruction.Op0Kind != OpKind.Register)
                    {
                        var jumpTarget = instruction.NearBranchTarget;
                        var temp = new ISIL.Register(null, "TEMP");

                        Add(instruction.IP, ISIL.OpCode.CheckEqual, temp, new ISIL.Register(null, "SF"), new ISIL.Register(null, "OF")); // TEMP = SF == OF
                        Add(instruction.IP, ISIL.OpCode.ConditionalJump, Imm(jumpTarget), temp);
                        break;
                    }

                    return false;
                case Mnemonic.Jle:
                    if (instruction.Op0Kind != OpKind.Register)
                    {
                        var jumpTarget = instruction.NearBranchTarget;
                        var temp = new ISIL.Register(null, "TEMP");

                        Add(instruction.IP, ISIL.OpCode.CheckEqual, temp, new ISIL.Register(null, "SF"), new ISIL.Register(null, "OF")); // TEMP = SF == OF
                        Add(instruction.IP, ISIL.OpCode.Not, temp, temp); // TEMP = !TEMP
                        Add(instruction.IP, ISIL.OpCode.Or, temp, temp, new ISIL.Register(null, "ZF")); // TEMP = TEMP || ZF
                        Add(instruction.IP, ISIL.OpCode.ConditionalJump, Imm(jumpTarget), temp);
                        break;
                    }

                    return false;
                default:
                    return false;
            }

            return true;
        }

        private void AddCompareInstruction(ulong ip, ISIL.IOperand op0, ISIL.IOperand op1)
        {
            var temp1 = new ISIL.Register(null, "TEMP1");
            var temp2 = new ISIL.Register(null, "TEMP2");
            var temp3 = new ISIL.Register(null, "TEMP3");
            var temp4 = new ISIL.Register(null, "TEMP4");
            var temp5 = new ISIL.Register(null, "TEMP5");

            Add(ip, ISIL.OpCode.CheckLessUnsigned, new ISIL.Register(null, "CF"), op0, op1); // CF = op0 <_u op1
            Add(ip, ISIL.OpCode.Subtract, temp1, op0, op1); // temp1 = op1 - op2
            Add(ip, ISIL.OpCode.Xor, temp2, op0, op1); // temp2 = op1 ^ op2
            Add(ip, ISIL.OpCode.Xor, temp3, op0, temp1); // temp3 = op1 ^ temp1
            Add(ip, ISIL.OpCode.And, temp4, temp2, temp3); // temp4 = temp2 & temp3
            Add(ip, ISIL.OpCode.CheckLess, new ISIL.Register(null, "OF"), temp4, Imm(0)); // OF = temp4 < 0
            Add(ip, ISIL.OpCode.CheckLess, new ISIL.Register(null, "SF"), temp1, Imm(0)); // SF = temp1 < 0
            Add(ip, ISIL.OpCode.CheckEqual, new ISIL.Register(null, "ZF"), temp1, Imm(0)); // ZF = temp1 == 0
            if (trackIntegerParity)
                AddIntegerParity(ip, temp1);
            else
            {
                Add(ip, ISIL.OpCode.And, temp5, temp2, Imm(1)); // temp5 = tmp2 & 1
                Add(ip, ISIL.OpCode.CheckEqual, new ISIL.Register(null, "PF"), temp5, Imm(0)); // PF = temp5 == 0
            }
        }

        private void AddTestInstruction(ulong ip, ISIL.IOperand op0, ISIL.IOperand op1)
        {
            var temp = new ISIL.Register(null, "TEMP");
            var temp2 = new ISIL.Register(null, "TEMP2");
            var temp5 = new ISIL.Register(null, "TEMP5");

            Add(ip, ISIL.OpCode.And, temp, op0, op1); // temp = op0 & op1
            Add(ip, ISIL.OpCode.CheckEqual, new ISIL.Register(null, "ZF"), temp, Imm(0)); // ZF = temp == 0
            Add(ip, ISIL.OpCode.CheckLess, new ISIL.Register(null, "SF"), temp, Imm(0)); // SF = temp < 0
            Add(ip, ISIL.OpCode.Move, new ISIL.Register(null, "CF"), Imm(0));  // CF = 0
            Add(ip, ISIL.OpCode.Move, new ISIL.Register(null, "OF"), Imm(0));  // OF = 0
            if (trackIntegerParity)
                AddIntegerParity(ip, temp);
            else
            {
                Add(ip, ISIL.OpCode.Xor, temp2, temp, Imm(0)); // temp2 = temp ^ 0
                Add(ip, ISIL.OpCode.And, temp5, temp2, Imm(1)); // temp5 = temp2 & 1
                Add(ip, ISIL.OpCode.CheckEqual, new ISIL.Register(null, "PF"), temp5, Imm(0)); // PF = temp5 == 0
            }
        }
    }
}
