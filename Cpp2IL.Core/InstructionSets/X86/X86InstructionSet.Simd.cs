using System;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Iced.Intel;

namespace Cpp2IL.Core.InstructionSets;

public partial class X86InstructionSet
{
    private sealed partial class InstructionLifter
    {
        private bool TryLiftSimd(Instruction instruction)
        {
            switch (instruction.Mnemonic)
            {
                case Mnemonic.Sqrtss:
                case Mnemonic.Vsqrtss:
                case Mnemonic.Sqrtsd:
                case Mnemonic.Vsqrtsd:
                case Mnemonic.Sqrtpd:
                    return TryLiftSquareRoot(instruction);
                case Mnemonic.Psrldq when instruction.Immediate8 == 0:
                    Add(instruction.IP, ISIL.OpCode.Nop);
                    break;
                case Mnemonic.Psrldq when instruction.Immediate8 >= 16:
                    Add(instruction.IP, ISIL.OpCode.Move, ConvertOperand(instruction, 0), Imm(0));
                    break;
                case Mnemonic.Xorps:
                case Mnemonic.Xorpd:
                case Mnemonic.Andps:
                case Mnemonic.Andpd:
                case Mnemonic.Orps:
                case Mnemonic.Orpd:
                    LiftPackedLogic(instruction);
                    break;
                case Mnemonic.Mulss:
                case Mnemonic.Vmulss:
                case Mnemonic.Mulsd:
                case Mnemonic.Vmulsd:
                    {
                        var isSingle = instruction.Mnemonic is Mnemonic.Mulss or Mnemonic.Vmulss;
                        ISIL.Instruction multiply;
                        if (instruction.OpCount == 3)
                            multiply = Add(instruction.IP, ISIL.OpCode.Multiply, ConvertOperand(instruction, 0), ConvertScalarFloatOperand(instruction, 1, isSingle, context), ConvertScalarFloatOperand(instruction, 2, isSingle, context));
                        else if (instruction.OpCount == 2)
                            multiply = Add(instruction.IP, ISIL.OpCode.Multiply, ConvertOperand(instruction, 0), ConvertOperand(instruction, 0), ConvertScalarFloatOperand(instruction, 1, isSingle, context));
                        else
                            return false;

                        MarkScalarResult(multiply, isSingle);
                        break;
                    }

                case Mnemonic.Divss: // Divide Scalar Single Precision Floating-Point Values. DEST[31:0] = DEST[31:0] / SRC[31:0]
                case Mnemonic.Divsd:
                    MarkScalarResult(
                        Add(instruction.IP, ISIL.OpCode.Divide, ConvertOperand(instruction, 0), ConvertOperand(instruction, 0),
                            ConvertScalarFloatOperand(instruction, 1, instruction.Mnemonic == Mnemonic.Divss, context)),
                        instruction.Mnemonic == Mnemonic.Divss);
                    break;
                case Mnemonic.Vdivss: // VEX Divide Scalar Single Precision Floating-Point Values. DEST[31:0] = SRC1[31:0] / SRC2[31:0]
                case Mnemonic.Vdivsd:
                    MarkScalarResult(
                        Add(instruction.IP, ISIL.OpCode.Divide, ConvertOperand(instruction, 0),
                            ConvertScalarFloatOperand(instruction, 1, instruction.Mnemonic == Mnemonic.Vdivss, context),
                            ConvertScalarFloatOperand(instruction, 2, instruction.Mnemonic == Mnemonic.Vdivss, context)),
                        instruction.Mnemonic == Mnemonic.Vdivss);
                    break;

                case Mnemonic.Addss:
                case Mnemonic.Subss:
                case Mnemonic.Addsd:
                case Mnemonic.Subsd:
                    {
                        var isSingle = instruction.Mnemonic is Mnemonic.Addss or Mnemonic.Subss;
                        var isSub = instruction.Mnemonic is Mnemonic.Subss or Mnemonic.Subsd;
                        // Addss and subss are just floating point add/sub, but we don't need to handle the stack stuff
                        // But we do need to handle 2 vs 3 operand forms
                        ISIL.IOperand dest;
                        ISIL.IOperand src1;
                        ISIL.IOperand src2;

                        if (instruction.OpCount == 3)
                        {
                            //dest, src1, src2
                            dest = ConvertOperand(instruction, 0);
                            src1 = ConvertScalarFloatOperand(instruction, 1, isSingle, context);
                            src2 = ConvertScalarFloatOperand(instruction, 2, isSingle, context);
                        }
                        else if (instruction.OpCount == 2)
                        {
                            //DestAndSrc1, Src2
                            dest = ConvertOperand(instruction, 0);
                            src1 = dest;
                            src2 = ConvertScalarFloatOperand(instruction, 1, isSingle, context);
                        }
                        else
                            return false;

                        if (isSub)
                            MarkScalarResult(Add(instruction.IP, ISIL.OpCode.Subtract, dest, src1, src2), isSingle);
                        else
                            MarkScalarResult(Add(instruction.IP, ISIL.OpCode.Add, dest, src1, src2), isSingle);
                        break;
                    }
                case Mnemonic.Shufps: // Packed Interleave Shuffle of Quadruplets of Single Precision Floating-Point Values
                    {
                        if (instruction.Op1Kind == OpKind.Memory)
                            return false;

                        var imm = instruction.Immediate8;
                        var src1 = X86Utils.GetRegisterName(instruction.Op0Register);
                        var src2 = X86Utils.GetRegisterName(instruction.Op1Register);

                        // Element selection
                        Add(instruction.IP, ISIL.OpCode.Move,
                            new ISIL.Register(null, "XMM_TEMP" + "_0"),
                            new ISIL.Register(null, $"{src1}_{imm & 0b11}"));

                        Add(instruction.IP, ISIL.OpCode.Move,
                            new ISIL.Register(null, "XMM_TEMP" + "_1"),
                            new ISIL.Register(null, $"{src1}_{(imm >> 2) & 0b11}"));

                        Add(instruction.IP, ISIL.OpCode.Move,
                            new ISIL.Register(null, "XMM_TEMP" + "_2"),
                            new ISIL.Register(null, $"{src2}_{(imm >> 4) & 0b11}"));

                        Add(instruction.IP, ISIL.OpCode.Move,
                            new ISIL.Register(null, "XMM_TEMP" + "_3"),
                            new ISIL.Register(null, $"{src2}_{(imm >> 6) & 0b11}"));

                        Add(instruction.IP, ISIL.OpCode.Move,
                            ConvertOperand(instruction, 0),
                            new ISIL.Register(null, "XMM_TEMP"));

                        break;
                    }

                case Mnemonic.Unpcklps: // Unpack and Interleave Low Packed Single Precision Floating-Point Values
                case Mnemonic.Unpcklpd:
                    {
                        if (instruction.Op1Kind == OpKind.Memory)
                            return false;

                        var src1 = X86Utils.GetRegisterName(instruction.Op0Register);
                        var src2 = X86Utils.GetRegisterName(instruction.Op1Register);

                        if (instruction.Mnemonic == Mnemonic.Unpcklpd)
                        {
                            Add(instruction.IP, ISIL.OpCode.Move, new ISIL.Register(null, $"{src1}_2"), ConvertOperand(instruction, 1));
                            Add(instruction.IP, ISIL.OpCode.Move, new ISIL.Register(null, $"{src1}_3"), new ISIL.Register(null, $"{src2}_1"));
                            break;
                        }

                        // Interleaving lanes
                        Add(instruction.IP, ISIL.OpCode.Move,
                            new ISIL.Register(null, (string?)"XMM_TEMP" + "_0"),
                            new ISIL.Register(null, $"{src1}_0")); // SRC1[31:0]

                        Add(instruction.IP, ISIL.OpCode.Move,
                            new ISIL.Register(null, (string?)"XMM_TEMP" + "_1"),
                            new ISIL.Register(null, $"{src2}_0")); // SRC2[31:0]

                        Add(instruction.IP, ISIL.OpCode.Move,
                            new ISIL.Register(null, (string?)"XMM_TEMP" + "_2"),
                            new ISIL.Register(null, $"{src1}_1")); // SRC1[63:32]

                        Add(instruction.IP, ISIL.OpCode.Move,
                            new ISIL.Register(null, (string?)"XMM_TEMP" + "_3"),
                            new ISIL.Register(null, $"{src2}_1")); // SRC2[63:32]

                        Add(instruction.IP, ISIL.OpCode.Move,
                            ConvertOperand(instruction, 0),
                            new ISIL.Register(null, (string?)"XMM_TEMP"));

                        break;
                    }

                case Mnemonic.Maxss: // dest < src ? src : dest
                case Mnemonic.Minss: // dest > src ? src : dest
                    {
                        var dest = ConvertOperand(instruction, 0);
                        var src = ConvertOperand(instruction, 1);
                        AddCompareInstruction(instruction.IP, dest, src); // compare dest & src
                        if (instruction.Mnemonic == Mnemonic.Maxss)
                        {
                            var temp = new ISIL.Register(null, "TEMP");
                            Add(instruction.IP, ISIL.OpCode.CheckEqual, temp, new ISIL.Register(null, "SF"), new ISIL.Register(null, "OF")); // TEMP = SF == OF
                            Add(instruction.IP, ISIL.OpCode.ConditionalJump, Imm(instruction.IP + 1), temp); // enter if dest < src
                        }
                        else
                        {
                            var temp = new ISIL.Register(null, "TEMP");
                            Add(instruction.IP, ISIL.OpCode.CheckEqual, temp, new ISIL.Register(null, "SF"), new ISIL.Register(null, "OF")); // TEMP = SF == OF
                            Add(instruction.IP, ISIL.OpCode.Not, temp, temp); // TEMP = !TEMP
                            Add(instruction.IP, ISIL.OpCode.Or, temp, temp, new ISIL.Register(null, "ZF")); // TEMP = TEMP || ZF
                            Add(instruction.IP, ISIL.OpCode.ConditionalJump, Imm(instruction.IP + 1), temp); // enter if dest > src
                        }

                        MarkScalarResult(Add(instruction.IP, ISIL.OpCode.Move, dest, src), true); // dest = src
                        Add(instruction.IP + 1, ISIL.OpCode.Nop); // exit for IF
                        break;
                    }

                default:
                    return false;
            }

            return true;
        }

        private bool TryLiftSquareRoot(Instruction instruction)
        {
            var single = instruction.Mnemonic is Mnemonic.Sqrtss or Mnemonic.Vsqrtss;
            var source = ConvertScalarFloatOperand(instruction, instruction.OpCount - 1, single, context);
            return TryEmitMathCall(instruction.IP, single ? "sqrtf" : "sqrt", ConvertOperand(instruction, 0), source);
        }

        private bool TryEmitMathCall(ulong ip, string symbol, ISIL.IOperand destination, ISIL.IOperand source)
        {
            if (context?.AppContext is not { } app
                || Analysis.IdaHintMethodResolver.ResolveMathMethod(app, symbol) is not { } method)
                return false;

            var call = Add(ip, ISIL.OpCode.Call, method, destination, source);
            call.ResultTypeHint = method.ReturnType;
            return true;
        }

        private void LiftPackedLogic(Instruction instruction)
        {
            var operation = instruction.Mnemonic switch
            {
                Mnemonic.Xorps or Mnemonic.Xorpd => ISIL.OpCode.Xor,
                Mnemonic.Andps or Mnemonic.Andpd => ISIL.OpCode.And,
                _ => ISIL.OpCode.Or
            };
            var dest = ConvertOperand(instruction, 0);
            var source = ConvertOperand(instruction, 1);
            if (operation == ISIL.OpCode.Xor && Equals(dest, source))
            {
                Add(instruction.IP, ISIL.OpCode.Move, dest, Imm(0));
                return;
            }

            if (source is ISIL.MemoryOperand { IsConstant: true } mask
                && TryReadReadOnlyConstant(mask.Addend, out var bytes))
            {
                var single = instruction.Mnemonic is Mnemonic.Xorps or Mnemonic.Andps;
                if (operation == ISIL.OpCode.Xor && IsSignFlipMask(bytes, single))
                {
                    var negate = Add(instruction.IP, ISIL.OpCode.Negate, dest, dest);
                    negate.ResultTypeHint = FloatingType(context?.AppContext, single);
                    return;
                }

                if (operation == ISIL.OpCode.And && IsAbsoluteValueMask(bytes, single)
                    && TryEmitMathCall(instruction.IP, single ? "fabsf" : "fabs", dest, dest))
                    return;
            }

            Add(instruction.IP, operation, dest, dest, source);
        }

        // A scalar SSE arithmetic instruction always produces the scalar form of its width, whatever
        // its inputs were typed as: an operand is often one lane read out of a struct at offset 0, so
        // it carries the struct's type rather than Single/Double.
        private void MarkScalarResult(ISIL.Instruction instruction, bool single)
            => instruction.ResultTypeHint = FloatingType(context?.AppContext, single);

        private static TypeAnalysisContext? FloatingType(ApplicationAnalysisContext? app, bool single)
            => single ? app?.SystemTypes.SystemSingleType : app?.SystemTypes.SystemDoubleType;

        private static bool IsSignFlipMask(ReadOnlySpan<byte> bytes, bool single)
        {
            var width = single ? 4 : 8;
            var sign = single ? 0x80000000UL : 0x8000000000000000UL;
            return IsUniformLaneMask(bytes, width, sign, 0);
        }

        private static bool IsAbsoluteValueMask(ReadOnlySpan<byte> bytes, bool single)
        {
            var width = single ? 4 : 8;
            var mask = single ? 0x7FFFFFFFUL : 0x7FFFFFFFFFFFFFFFUL;
            return IsUniformLaneMask(bytes, width, mask, mask << 1 | 1);
        }

        private static bool IsUniformLaneMask(ReadOnlySpan<byte> bytes, int width, ulong mask, ulong unchanged)
        {
            for (var offset = 0; offset < bytes.Length; offset += width)
            {
                var lane = width == 4
                    ? System.Buffers.Binary.BinaryPrimitives.ReadUInt32LittleEndian(bytes[offset..])
                    : System.Buffers.Binary.BinaryPrimitives.ReadUInt64LittleEndian(bytes[offset..]);
                if (lane != mask && (offset == 0 || lane != unchanged))
                    return false;
            }
            return true;
        }
    }
}
