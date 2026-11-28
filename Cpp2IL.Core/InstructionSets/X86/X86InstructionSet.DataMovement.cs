using Cpp2IL.Core.Utils;
using Iced.Intel;

namespace Cpp2IL.Core.InstructionSets;

public partial class X86InstructionSet
{
    private sealed partial class InstructionLifter
    {
        private bool TryLiftDataMovement(Instruction instruction)
        {
            int operandSize;
            switch (instruction.Mnemonic)
            {
                case Mnemonic.Mov:
                case Mnemonic.Movzx: // For all intents and purposes we don't care about zero-extending
                case Mnemonic.Movsx: // move with sign-extendign
                case Mnemonic.Movsxd: // same
                case Mnemonic.Movd: // Mov but specifically dword
                case Mnemonic.Movq: // Mov but specifically qword
                case Mnemonic.Cvtdq2ps: // Technically a convert double to single, but for analysis purposes we can just treat it as a move
                case Mnemonic.Cvtps2pd: // same, but float to double
                case Mnemonic.Cvtss2sd: // scalar float to double
                case Mnemonic.Cvtdq2pd: // int to double
                case Mnemonic.Cvtsi2ss: // int to scalar float
                case Mnemonic.Cvtsi2sd: // int to scalar double
                case Mnemonic.Cvtpd2ps: // double to float
                case Mnemonic.Cvtsd2ss: // scalar double to float
                case Mnemonic.Cvttss2si: // scalar float to int
                case Mnemonic.Cvttsd2si: // same, but double to integer
                    Add(instruction.IP, ISIL.OpCode.Move, ConvertOperand(instruction, 0), ConvertOperand(instruction, 1));
                    break;
                case Mnemonic.Movaps:
                case Mnemonic.Movups:
                case Mnemonic.Movdqa:
                case Mnemonic.Movdqu:
                    var packedSource = ConvertOperand(instruction, 1);
                    Add(instruction.IP, ISIL.OpCode.Move, ConvertOperand(instruction, 0),
                        IsZeroVector(packedSource) ? Imm(0) : packedSource);
                    break;
                case Mnemonic.Movss: // scalar single - as a move, but a load from a constant address is a float literal
                case Mnemonic.Movsd: // scalar double
                    Add(instruction.IP, ISIL.OpCode.Move, ConvertOperand(instruction, 0), ConvertScalarFloatOperand(instruction, 1, instruction.Mnemonic == Mnemonic.Movss, context));
                    break;
                case Mnemonic.Cbw: // AX := sign-extend AL
                    Add(instruction.IP, ISIL.OpCode.Move, new ISIL.Register(null, X86Utils.GetRegisterName(Register.AX)),
                        new ISIL.Register(null, X86Utils.GetRegisterName(Register.AL)));
                    break;
                case Mnemonic.Cwde: // EAX := sign-extend AX
                    Add(instruction.IP, ISIL.OpCode.Move, new ISIL.Register(null, X86Utils.GetRegisterName(Register.EAX)),
                        new ISIL.Register(null, X86Utils.GetRegisterName(Register.AX)));
                    break;
                case Mnemonic.Cdqe: // RAX := sign-extend EAX
                    Add(instruction.IP, ISIL.OpCode.Move, new ISIL.Register(null, X86Utils.GetRegisterName(Register.RAX)),
                        new ISIL.Register(null, X86Utils.GetRegisterName(Register.EAX)));
                    break;
                case Mnemonic.Cwd: // DX:AX := sign-extend AX
                    Add(instruction.IP, ISIL.OpCode.ShiftRight, new ISIL.Register(null, X86Utils.GetRegisterName(Register.DX)),
                        new ISIL.Register(null, X86Utils.GetRegisterName(Register.AX)), Imm(15));
                    break;
                case Mnemonic.Cdq: // EDX:EAX := sign-extend EAX
                    Add(instruction.IP, ISIL.OpCode.ShiftRight, new ISIL.Register(null, X86Utils.GetRegisterName(Register.EDX)),
                        new ISIL.Register(null, X86Utils.GetRegisterName(Register.EAX)), Imm(31));
                    break;
                case Mnemonic.Cqo: // RDX:RAX := sign-extend RAX
                    Add(instruction.IP, ISIL.OpCode.ShiftRight, new ISIL.Register(null, X86Utils.GetRegisterName(Register.RDX)),
                        new ISIL.Register(null, X86Utils.GetRegisterName(Register.RAX)), Imm(63));
                    break;
                case Mnemonic.Lea:
                    var destination = ConvertOperand(instruction, 0);

                    // RIP-relative LEA is effectively loading the absolute address.
                    if (instruction.IsIPRelativeMemoryOperand)
                    {
                        Add(instruction.IP, ISIL.OpCode.Move, destination, Imm((long)instruction.IPRelativeMemoryAddress));
                        return true;
                    }

                    // Stack-address LEA keeps stack semantics represented as address-of stack slot.
                    if (instruction is { MemoryBase: Register.RSP, MemoryIndex: Register.None })
                    {
                        Add(instruction.IP, ISIL.OpCode.Move, destination, ConvertOperand(instruction, 1, true));
                        return true;
                    }

                    // Absolute-address LEA also computes a value rather than loading from memory.
                    if (instruction.MemoryBase == Register.None && instruction.MemoryIndex == Register.None)
                    {
                        Add(instruction.IP, ISIL.OpCode.Move, destination, Imm((long)instruction.MemoryDisplacement64));
                        return true;
                    }

                    if (instruction.MemoryIndex != Register.None)
                    {
                        ISIL.IOperand? baseRegister = instruction.MemoryBase != Register.None
                            ? new ISIL.Register(null, X86Utils.GetRegisterName(instruction.MemoryBase))
                            : null;
                        var indexRegister = new ISIL.Register(null, X86Utils.GetRegisterName(instruction.MemoryIndex));
                        var source = (ISIL.IOperand)indexRegister;

                        if (instruction.MemoryIndexScale > 1)
                        {
                            if (baseRegister != null)
                            {
                                var temp = new ISIL.Register(null, "TEMP");
                                Add(instruction.IP, ISIL.OpCode.Multiply, temp, indexRegister, Imm(instruction.MemoryIndexScale));
                                source = temp;
                            }
                            else
                            {
                                Add(instruction.IP, ISIL.OpCode.Multiply, destination, indexRegister, Imm(instruction.MemoryIndexScale));
                                source = destination;
                            }
                        }

                        if (baseRegister != null)
                            Add(instruction.IP, ISIL.OpCode.Add, destination, baseRegister, source);
                        else if (!ReferenceEquals(source, destination))
                            Add(instruction.IP, ISIL.OpCode.Move, destination, source);

                        var displacement = unchecked((long)instruction.MemoryDisplacement64);
                        if (displacement > 0)
                            Add(instruction.IP, ISIL.OpCode.Add, destination, destination, Imm(displacement));
                        else if (displacement < 0)
                            Add(instruction.IP, ISIL.OpCode.Subtract, destination, destination, Imm(-displacement));

                        return true;
                    }

                    if (instruction.MemoryBase != Register.None && instruction.MemoryBase != Register.RSP)
                    {
                        var baseRegister = new ISIL.Register(null, X86Utils.GetRegisterName(instruction.MemoryBase));
                        var displacement = unchecked((long)instruction.MemoryDisplacement64);

                        if (displacement == 0)
                            Add(instruction.IP, ISIL.OpCode.Move, destination, baseRegister);
                        else if (displacement > 0)
                            Add(instruction.IP, ISIL.OpCode.Add, destination, baseRegister, Imm(displacement));
                        else
                            Add(instruction.IP, ISIL.OpCode.Subtract, destination, baseRegister, Imm(-displacement));

                        return true;
                    }

                    Add(instruction.IP, ISIL.OpCode.Move, destination, ConvertOperand(instruction, 1, true));
                    break;
                case Mnemonic.Push:
                    operandSize = instruction.Op0Kind == OpKind.Register ? instruction.Op0Register.GetSize() : instruction.MemorySize.GetSize();
                    Add(instruction.IP, ISIL.OpCode.ShiftStack, Imm(-operandSize));
                    Add(instruction.IP, ISIL.OpCode.Move, new ISIL.StackOffset(0), ConvertOperand(instruction, 0));
                    break;
                case Mnemonic.Pop:
                    operandSize = instruction.Op0Kind == OpKind.Register ? instruction.Op0Register.GetSize() : instruction.MemorySize.GetSize();
                    Add(instruction.IP, ISIL.OpCode.Move, ConvertOperand(instruction, 0), new ISIL.StackOffset(0));
                    Add(instruction.IP, ISIL.OpCode.ShiftStack, Imm(operandSize));
                    break;
                case Mnemonic.Xchg:
                    Add(instruction.IP, ISIL.OpCode.Move, new ISIL.Register(null, "TEMP"), ConvertOperand(instruction, 0)); // TEMP = op0
                    Add(instruction.IP, ISIL.OpCode.Move, ConvertOperand(instruction, 0), ConvertOperand(instruction, 1)); // op0 = op1
                    Add(instruction.IP, ISIL.OpCode.Move, ConvertOperand(instruction, 1), new ISIL.Register(null, "TEMP")); // op1 = TEMP
                    break;
                default:
                    return false;
            }

            return true;
        }
    }
}
