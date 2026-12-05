using Cpp2IL.Core.Model.Contexts;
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
                case Mnemonic.Movsxd: // sign-extend 32->64 (used for pointer/array indexing)
                case Mnemonic.Movd: // Mov but specifically dword
                case Mnemonic.Movq: // Mov but specifically qword
                    Add(instruction.IP, ISIL.OpCode.Move, ConvertOperand(instruction, 0), ConvertOperand(instruction, 1));
                    break;
                case Mnemonic.Movzx:
                case Mnemonic.Movsx:
                    if (!TryLiftRegisterExtension(instruction))
                        Add(instruction.IP, ISIL.OpCode.Move, ConvertOperand(instruction, 0), ConvertOperand(instruction, 1));
                    break;
                case Mnemonic.Cvtdq2ps: // packed integer to packed single
                case Mnemonic.Cvtps2pd: // packed single to packed double
                case Mnemonic.Cvtss2sd: // scalar single to double
                case Mnemonic.Cvtdq2pd: // packed integer to packed double
                case Mnemonic.Cvtsi2ss: // integer to scalar single
                case Mnemonic.Cvtsi2sd: // integer to scalar double
                case Mnemonic.Cvtpd2ps: // packed double to packed single
                case Mnemonic.Cvtsd2ss: // scalar double to single
                case Mnemonic.Cvttss2si: // scalar single to integer
                case Mnemonic.Cvttsd2si: // same, but double to integer
                    // A conversion changes the representation of the value, so it must not be lifted
                    // as a copy: keeping it distinct stops type propagation from treating the source
                    // and the destination as one value, and keeps the conv.* in the generated IL.
                    if (!TryLiftNumericConvert(instruction))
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
                    if (context?.AppContext.SystemTypes is { } cbwTypes)
                        Add(instruction.IP, ISIL.OpCode.NumericConvert, new ISIL.Register(null, X86Utils.GetRegisterName(Register.AX)),
                            cbwTypes.SystemSByteType, new ISIL.Register(null, X86Utils.GetRegisterName(Register.AL)));
                    else
                        Add(instruction.IP, ISIL.OpCode.Move, new ISIL.Register(null, X86Utils.GetRegisterName(Register.AX)),
                            new ISIL.Register(null, X86Utils.GetRegisterName(Register.AL)));
                    break;
                case Mnemonic.Cwde: // EAX := sign-extend AX
                    if (context?.AppContext.SystemTypes is { } cwdeTypes)
                        Add(instruction.IP, ISIL.OpCode.NumericConvert, new ISIL.Register(null, X86Utils.GetRegisterName(Register.EAX)),
                            cwdeTypes.SystemInt16Type, new ISIL.Register(null, X86Utils.GetRegisterName(Register.AX)));
                    else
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

        // The type each cvt* mnemonic produces. A conversion's result type is a property of the
        // instruction alone, so it is recorded as the operand's type rather than inferred.
        private bool TryLiftNumericConvert(Instruction instruction)
        {
            if (context?.AppContext.SystemTypes is not { } types)
                return false;

            TypeAnalysisContext? target = instruction.Mnemonic switch
            {
                Mnemonic.Cvtsi2ss or Mnemonic.Cvtsd2ss or Mnemonic.Cvtdq2ps or Mnemonic.Cvtpd2ps => types.SystemSingleType,
                Mnemonic.Cvtsi2sd or Mnemonic.Cvtss2sd or Mnemonic.Cvtps2pd or Mnemonic.Cvtdq2pd => types.SystemDoubleType,
                // cvttss2si/cvttsd2si truncate to the width of the destination register.
                Mnemonic.Cvttss2si or Mnemonic.Cvttsd2si => instruction.Op0Register.GetSize() == 8
                    ? types.SystemInt64Type
                    : types.SystemInt32Type,
                _ => null,
            };

            if (target == null)
                return false;

            // A scalar conversion reads a scalar of its source width: a rodata constant is
            // therefore a literal, not a memory load of an unresolved address.
            var source = instruction.Mnemonic switch
            {
                Mnemonic.Cvtss2sd or Mnemonic.Cvttss2si => ConvertScalarFloatOperand(instruction, 1, true, context),
                Mnemonic.Cvtsd2ss or Mnemonic.Cvttsd2si => ConvertScalarFloatOperand(instruction, 1, false, context),
                _ => ConvertOperand(instruction, 1),
            };

            Add(instruction.IP, ISIL.OpCode.NumericConvert, ConvertOperand(instruction, 0), target, source);
            return true;
        }

        // Register-to-register movzx/movsx narrows the canonicalized register to its low 8 or 16
        // bits (e.g., `(byte)x`, `(sbyte)x`, `(ushort)x`, `(short)x`). Memory loads are left as
        // Move so field resolution can keep bool/char/enum types intact.
        private bool TryLiftRegisterExtension(Instruction instruction)
        {
            if (instruction.Op1Kind != OpKind.Register || context?.AppContext.SystemTypes is not { } types)
                return false;

            var target = (instruction.Mnemonic, instruction.Op1Register.GetSize()) switch
            {
                (Mnemonic.Movzx, 1) => types.SystemByteType,
                (Mnemonic.Movzx, 2) => types.SystemUInt16Type,
                (Mnemonic.Movsx, 1) => types.SystemSByteType,
                (Mnemonic.Movsx, 2) => types.SystemInt16Type,
                _ => null,
            };

            if (target == null)
                return false;

            Add(instruction.IP, ISIL.OpCode.NumericConvert, ConvertOperand(instruction, 0), target, ConvertOperand(instruction, 1));
            return true;
        }
    }
}
