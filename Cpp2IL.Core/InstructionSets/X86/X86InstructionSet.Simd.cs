using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Iced.Intel;

namespace Cpp2IL.Core.InstructionSets;

public partial class X86InstructionSet
{
    private sealed partial class InstructionLifter
    {
        // Packed masks an XMM register provably holds at each native instruction, by rodata
        // address. Computed on demand; see PackedMaskFacts.
        private Dictionary<ulong, (Register Register, long Address)[]>? _packedMaskFacts;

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
                case Mnemonic.Pxor:
                case Mnemonic.Pand:
                case Mnemonic.Por:
                case Mnemonic.Vxorps:
                case Mnemonic.Vxorpd:
                case Mnemonic.Vandps:
                case Mnemonic.Vandpd:
                case Mnemonic.Vorps:
                case Mnemonic.Vorpd:
                case Mnemonic.Vpxor:
                case Mnemonic.Vpand:
                case Mnemonic.Vpor:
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
                case Mnemonic.Vaddss:
                case Mnemonic.Vsubss:
                case Mnemonic.Vaddsd:
                case Mnemonic.Vsubsd:
                    {
                        var isSingle = instruction.Mnemonic is Mnemonic.Addss or Mnemonic.Subss or Mnemonic.Vaddss or Mnemonic.Vsubss;
                        var isSub = instruction.Mnemonic is Mnemonic.Subss or Mnemonic.Subsd or Mnemonic.Vsubss or Mnemonic.Vsubsd;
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
                        // DEST = shuffle(DEST, SRC, imm8): PlanPackedExtractions handles every
                        // traceable lane extraction before we get here. When imm8's low two bits
                        // select lane 0 of DEST (e.g., broadcast shufps xmm0, xmm0, 0), the low
                        // scalar lane is unchanged; otherwise leaving it as a Nop silently keeps
                        // the wrong lane, so report NotImplemented instead.
                        if ((instruction.Immediate8 & 3) != 0)
                            return false;

                        Add(instruction.IP, ISIL.OpCode.Nop);
                        break;
                    }

                case Mnemonic.Unpcklps: // Unpack and Interleave Low Packed Single Precision Floating-Point Values
                case Mnemonic.Unpcklpd:
                    {
                        // Both forms leave the destination's low lane bit-for-bit unchanged. The two
                        // lanes a 64-bit store consumes are captured by PlanPackedPairStores before
                        // this instruction, so there is nothing left to model here. Interleaving
                        // lanes into temporaries would name registers the lifter never materialises.
                        Add(instruction.IP, ISIL.OpCode.Nop);
                        break;
                    }

                case Mnemonic.Maxss: // src1 < src2 ? src2 : src1
                case Mnemonic.Minss: // src1 > src2 ? src2 : src1
                case Mnemonic.Maxsd:
                case Mnemonic.Minsd:
                case Mnemonic.Vmaxss:
                case Mnemonic.Vminss:
                case Mnemonic.Vmaxsd:
                case Mnemonic.Vminsd:
                    {
                        var isSingle = instruction.Mnemonic
                            is Mnemonic.Maxss or Mnemonic.Minss or Mnemonic.Vmaxss or Mnemonic.Vminss;
                        var isMax = instruction.Mnemonic
                            is Mnemonic.Maxss or Mnemonic.Maxsd or Mnemonic.Vmaxss or Mnemonic.Vmaxsd;

                        if (instruction.OpCount is < 2 or > 3)
                            return false;

                        var dest = ConvertOperand(instruction, 0);
                        // An operand is a scalar of the instruction's width, so a rodata constant is
                        // a literal rather than an unresolved memory load. The two-operand form
                        // reads its first input from the destination; the VEX form names both.
                        var src1 = instruction.OpCount == 3 ? ConvertScalarFloatOperand(instruction, 1, isSingle, context) : dest;
                        var src2 = ConvertScalarFloatOperand(instruction, instruction.OpCount - 1, isSingle, context);

                        // A VEX form may name the destination as its second source (vmaxss xmm0,
                        // xmm1, xmm0); the destination move would destroy it, so keep a copy.
                        if (instruction.OpCount == 3 && Equals(dest, src2))
                        {
                            var source = new ISIL.Register(null, "SRC2");
                            Add(instruction.IP, ISIL.OpCode.Move, source, src2);
                            src2 = source;
                        }

                        // minss/maxss leave every EFLAGS bit alone, so the choice is a plain
                        // comparison: src1 wins only when it is strictly less (min) or greater
                        // (max), and an unordered pair falls through to src2 either way.
                        var src1Wins = new ISIL.Register(null, "TEMP");
                        var comparison = Add(instruction.IP, isMax ? ISIL.OpCode.CheckGreater : ISIL.OpCode.CheckLess,
                            src1Wins, src1, src2);
                        comparison.ResultTypeHint = context?.AppContext.SystemTypes.SystemBooleanType;

                        if (instruction.OpCount == 3)
                            Add(instruction.IP, ISIL.OpCode.Move, dest, src1);

                        Add(instruction.IP, ISIL.OpCode.ConditionalJump, Imm(instruction.IP + 1), src1Wins); // src1 wins, so skip the store of src2

                        MarkScalarResult(Add(instruction.IP, ISIL.OpCode.Move, dest, src2), isSingle); // dest = src2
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
                Mnemonic.Xorps or Mnemonic.Xorpd or Mnemonic.Pxor
                    or Mnemonic.Vxorps or Mnemonic.Vxorpd or Mnemonic.Vpxor => ISIL.OpCode.Xor,
                Mnemonic.Andps or Mnemonic.Andpd or Mnemonic.Pand
                    or Mnemonic.Vandps or Mnemonic.Vandpd or Mnemonic.Vpand => ISIL.OpCode.And,
                _ => ISIL.OpCode.Or
            };
            var dest = ConvertOperand(instruction, 0);
            var isVexThreeOp = instruction.OpCount == 3;
            var leftIndex = isVexThreeOp ? 1 : 0;
            var rightIndex = isVexThreeOp ? 2 : 1;
            var left = isVexThreeOp ? ConvertOperand(instruction, 1) : dest;
            var right = ConvertOperand(instruction, rightIndex);
            if (operation == ISIL.OpCode.Xor && Equals(left, right))
            {
                Add(instruction.IP, ISIL.OpCode.Move, dest, Imm(0));
                return;
            }

            if (TryLiftPackedMaskOp(instruction, operation, dest, left, rightIndex, right)
                || TryLiftPackedMaskOp(instruction, operation, dest, right, leftIndex, left))
                return;

            Add(instruction.IP, operation, dest, left, right);
        }

        private bool TryLiftPackedMaskOp(Instruction instruction, ISIL.OpCode operation,
            ISIL.IOperand dest, ISIL.IOperand value, int maskOperandIndex, ISIL.IOperand maskOperand)
        {
            if (operation == ISIL.OpCode.Or || !TryGetPackedMask(instruction, maskOperandIndex, maskOperand, out var bytes))
                return false;

            var isGenericInt = instruction.Mnemonic is Mnemonic.Pxor or Mnemonic.Pand or Mnemonic.Vpxor or Mnemonic.Vpand;
            var prefersSingle = instruction.Mnemonic is Mnemonic.Xorps or Mnemonic.Andps or Mnemonic.Vxorps or Mnemonic.Vandps;

            bool? matchedSingle = null;
            if (operation == ISIL.OpCode.Xor)
            {
                if (isGenericInt)
                    matchedSingle = IsSignFlipMask(bytes, true) ? true : IsSignFlipMask(bytes, false) ? false : null;
                else if (IsSignFlipMask(bytes, prefersSingle))
                    matchedSingle = prefersSingle;

                if (matchedSingle is { } single)
                {
                    var negate = Add(instruction.IP, ISIL.OpCode.Negate, dest, value);
                    negate.ResultTypeHint = FloatingType(context?.AppContext, single);
                    return true;
                }
            }
            else if (operation == ISIL.OpCode.And)
            {
                if (isGenericInt)
                    matchedSingle = IsAbsoluteValueMask(bytes, true) ? true : IsAbsoluteValueMask(bytes, false) ? false : null;
                else if (IsAbsoluteValueMask(bytes, prefersSingle))
                    matchedSingle = prefersSingle;

                if (matchedSingle is { } single
                    && TryEmitMathCall(instruction.IP, single ? "fabsf" : "fabs", dest, value))
                    return true;
            }

            return false;
        }

        /// <summary>
        /// The 16 bytes of a packed abs/sign-flip mask the logical operation applies, whether the
        /// mask is the instruction's own memory operand or a register that provably holds the same
        /// literal. MSVC hoists the load of a mask that is used more than once, so the register
        /// form has to be recognised too.
        /// </summary>
        private bool TryGetPackedMask(Instruction instruction, int operandIndex, ISIL.IOperand operand, out ReadOnlySpan<byte> bytes)
        {
            if (operand is ISIL.MemoryOperand { IsConstant: true } memory && TryReadReadOnlyConstant(memory.Addend, out bytes))
                return true;

            bytes = default;
            if (instruction.GetOpKind(operandIndex) != OpKind.Register)
                return false;

            var opRegister = instruction.GetOpRegister(operandIndex);
            if (opRegister < Register.XMM0 || opRegister > Register.XMM15
                || PackedMaskFacts() is not { } facts
                || !facts.TryGetValue(instruction.IP, out var held))
                return false;

            foreach (var (register, address) in held)
                if (register == opRegister)
                    return TryReadReadOnlyConstant(address, out bytes);

            return false;
        }

        /// <summary>
        /// The packed masks each XMM register provably holds at every native instruction, over all
        /// paths that reach it. A join keeps a register's mask only when every incoming path agrees,
        /// so a mask loaded on one arm of a branch is never attributed to the other.
        ///
        /// Computed on demand and only for methods that load such a literal at all, and cached: the
        /// whole method is decoding work, while the query itself happens once per andps/xorps.
        /// </summary>
        private Dictionary<ulong, (Register Register, long Address)[]> PackedMaskFacts()
        {
            if (_packedMaskFacts != null)
                return _packedMaskFacts;

            _packedMaskFacts = [];
            if (context == null)
                return _packedMaskFacts;

            var native = X86Utils.Iterate(context).ToList();
            if (!native.Any(LoadsPackedMask))
                return _packedMaskFacts;

            var indexByIp = new Dictionary<ulong, int>(native.Count);
            var successors = new List<int>[native.Count];
            for (var index = 0; index < native.Count; index++)
            {
                indexByIp[native[index].IP] = index;
                successors[index] = [];
            }

            for (var index = 0; index < native.Count; index++)
            {
                var instruction = native[index];
                if (instruction.FlowControl is FlowControl.Next or FlowControl.Call or FlowControl.IndirectCall or FlowControl.ConditionalBranch
                    && index + 1 < native.Count)
                    successors[index].Add(index + 1);
                if (instruction.FlowControl is FlowControl.ConditionalBranch or FlowControl.UnconditionalBranch
                    && indexByIp.TryGetValue(instruction.NearBranchTarget, out var target))
                    successors[index].Add(target);

                // A switch jump table names no single destination, so every instruction is a
                // possible target. Treating them all as successors keeps the analysis sound at a
                // negligible cost: the lattice is tiny and an over-approximated edge only clears
                // facts the join can no longer prove.
                if (instruction.FlowControl == FlowControl.IndirectBranch)
                    successors[index].AddRange(Enumerable.Range(0, native.Count));
            }

            // A null state is "not yet known from any path" - the identity of the meet - so the
            // first path that reaches an instruction supplies its facts. The entry is seeded with
            // the empty set, which is why nothing is assumed about an unreachable instruction.
            var states = new (Register, long)[native.Count][];
            var infoFactory = new InstructionInfoFactory();
            var pending = new Queue<int>();
            var queued = new bool[native.Count];
            states[0] = [];
            pending.Enqueue(0);
            queued[0] = true;

            while (pending.Count > 0)
            {
                var index = pending.Dequeue();
                queued[index] = false;

                var output = Transfer(native[index], states[index], infoFactory);
                foreach (var next in successors[index])
                {
                    var merged = Meet(states[next], output);
                    if (states[next] is { } current && current.SequenceEqual(merged))
                        continue;

                    states[next] = merged;
                    if (!queued[next])
                    {
                        queued[next] = true;
                        pending.Enqueue(next);
                    }
                }
            }

            for (var index = 0; index < native.Count; index++)
                if (states[index] is { Length: > 0 } facts)
                    _packedMaskFacts[native[index].IP] = facts;

            return _packedMaskFacts;
        }

        private bool LoadsPackedMask(Instruction instruction)
            => instruction.Mnemonic is Mnemonic.Movaps or Mnemonic.Movups or Mnemonic.Movdqa or Mnemonic.Movdqu
                   or Mnemonic.Vmovaps or Mnemonic.Vmovups or Mnemonic.Vmovdqa or Mnemonic.Vmovdqu
               && instruction.Op0Kind == OpKind.Register && ReadsConstant(instruction)
               && TryReadReadOnlyConstant(unchecked((long)ConstantAddress(instruction)), out var bytes)
               && IsPackedMask(bytes);

        private (Register Register, long Address)[]? Transfer(Instruction instruction,
            (Register Register, long Address)[]? state, InstructionInfoFactory infoFactory)
        {
            if (state == null)
                return null;

            var facts = state.ToList();

            // A call may destroy the vector registers a callee is allowed to clobber.
            // Win64 makes xmm0-xmm5 volatile and keeps xmm6-xmm15; every other calling
            // convention keeps none of them.
            if (instruction.FlowControl is FlowControl.Call or FlowControl.IndirectCall)
            {
                if (context?.AppContext.Binary is LibCpp2IL.PE.PE)
                    facts.RemoveAll(fact => fact.Register <= Register.XMM5);
                else
                    facts.Clear();
            }

            // Whatever the instruction writes no longer holds the literal it may have held before.
            foreach (var used in infoFactory.GetInfo(instruction).GetUsedRegisters())
                if (used.Access is OpAccess.Write or OpAccess.CondWrite or OpAccess.ReadWrite or OpAccess.ReadCondWrite)
                    facts.RemoveAll(fact => fact.Register.GetFullRegister() == used.Register.GetFullRegister());

            if (instruction.Mnemonic is Mnemonic.Movaps or Mnemonic.Movups or Mnemonic.Movdqa or Mnemonic.Movdqu
                    or Mnemonic.Vmovaps or Mnemonic.Vmovups or Mnemonic.Vmovdqa or Mnemonic.Vmovdqu
                && instruction.Op0Kind == OpKind.Register)
            {
                if (ReadsConstant(instruction)
                    && TryReadReadOnlyConstant(unchecked((long)ConstantAddress(instruction)), out var bytes)
                    && IsPackedMask(bytes))
                    facts.Add((instruction.Op0Register, unchecked((long)ConstantAddress(instruction))));
                else if (instruction.Op1Kind == OpKind.Register
                         && CopiedMask(facts, instruction.Op1Register) is { } copied)
                    facts.Add((instruction.Op0Register, copied));
            }

            return [.. facts];

            static long? CopiedMask(List<(Register Register, long Address)> facts, Register register)
            {
                foreach (var fact in facts)
                    if (fact.Register == register)
                        return fact.Address;
                return null;
            }
        }

        private static (Register Register, long Address)[] Meet((Register Register, long Address)[]? current,
            (Register Register, long Address)[]? incoming)
        {
            if (current == null)
                return incoming ?? [];
            if (incoming == null)
                return current;

            return [.. current.Where(fact => incoming.Contains(fact))];
        }

        // The literal a load's memory operand names, whether it is rip-relative or absolute.
        private static ulong ConstantAddress(Instruction instruction)
            => instruction.IsIPRelativeMemoryOperand ? instruction.IPRelativeMemoryAddress : instruction.MemoryDisplacement64;

        // A memory operand that addresses one fixed location: rip-relative, or an absolute
        // displacement. A base or index register makes the address a computed one.
        private static bool ReadsConstant(Instruction instruction)
            => instruction.Op1Kind == OpKind.Memory
               && (instruction.IsIPRelativeMemoryOperand
                   || instruction is { MemoryBase: Register.None, MemoryIndex: Register.None });

        private static bool IsPackedMask(ReadOnlySpan<byte> bytes)
            => IsAbsoluteValueMask(bytes, true) || IsSignFlipMask(bytes, true)
               || IsAbsoluteValueMask(bytes, false) || IsSignFlipMask(bytes, false);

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
