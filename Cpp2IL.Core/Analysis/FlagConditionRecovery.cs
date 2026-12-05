using System.Collections.Generic;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// Recovers high-level relational conditions from the explicit EFLAGS computations the lifter emits.
///
/// The x86 lifter models a <c>cmp</c>/<c>test</c> as a cluster of flag pseudo-registers
/// (ZF = (a-b)==0, SF = (a-b)&lt;0, OF = signed overflow, ...) and lowers each <c>jcc</c> into a
/// boolean expression over those flags. This pass recovers the original compare operands for
/// branches and Boolean results, retaining ordered/unordered semantics for floating-point carry
/// conditions. The dead-code pass removes the now-orphaned flag arithmetic.
///
/// Runs in SSA form, where each flag/temporary has a single, version-stable definition, so the
/// operands referenced at the branch are provably the ones captured at the compare.
///
/// Integer carry conditions emit the unsigned relational opcodes in ISIL, except for
/// comparisons against zero or the width's unsigned maximum, which simplify to equality tests.
/// </summary>
public static class FlagConditionRecovery
{
    public static void Run(MethodAnalysisContext method) =>
        Run(method.ControlFlowGraph!, method.Locals, method.AppContext.SystemTypes.SystemBooleanType);

    public static void Run(ISILControlFlowGraph cfg) => Run(cfg, null, null);

    private static void Run(ISILControlFlowGraph cfg, List<LocalVariable>? locals, TypeAnalysisContext? boolean)
    {
        var defOf = MetadataResolver.GetSsaDefinitions(cfg);

        // Keep the original definitions available throughout matching. For example, SETA can
        // write !ZF to an intermediate SSA version and then consume it in the final AND.
        var rewrites = new Dictionary<Instruction, (OpCode OpCode, IOperand Left, IOperand Right, bool FloatCarry)>();
        foreach (var instruction in cfg.Instructions)
        {
            if (instruction.OpCode == OpCode.ConditionalJump && instruction.Operands[1] is LocalVariable branchCondition
                && TryClassify(branchCondition, defOf, out var branchOp, out var branchLeft, out var branchRight, out var branchFloatCarry))
                rewrites[defOf[branchCondition]] = (branchOp, branchLeft!, branchRight!, branchFloatCarry);
            else if (instruction.Destination is LocalVariable dest
                     && dest.Register.Name is not ("CF" or "ZF" or "SF" or "OF" or "PF")
                     && TryClassify(dest, defOf, out var valueOp, out var valueLeft, out var valueRight, out var valueFloatCarry))
                rewrites[instruction] = (valueOp, valueLeft!, valueRight!, valueFloatCarry);
        }

        foreach (var block in cfg.Blocks)
        for (var i = 0; i < block.Instructions.Count; i++)
        {
            var instruction = block.Instructions[i];
            if (!rewrites.TryGetValue(instruction, out var rewrite))
                continue;

            var (opcode, left, right, floatCarry) = rewrite;
            if (floatCarry)
            {
                // CIL lowers the existing >= opcode as !(a < b), which is true on
                // unordered inputs. Use two ordered comparisons for JAE, then
                // negate their union for JB (unordered-or-less).
                var greater = NewFlagLocal("float_greater");
                var equal = NewFlagLocal("float_equal");
                block.Instructions.Insert(i++, new Instruction(instruction.Index, OpCode.CheckGreater, greater, left, right));
                block.Instructions.Insert(i++, new Instruction(instruction.Index, OpCode.CheckEqual, equal, left, right));
                if (opcode == OpCode.CheckLess)
                {
                    var orderedGe = NewFlagLocal("float_ordered_ge");
                    block.Instructions.Insert(i++, new Instruction(instruction.Index, OpCode.Or, orderedGe, greater, equal)
                        { ResultTypeHint = boolean });
                    (opcode, left, right) = (OpCode.CheckEqual, orderedGe, new Immediate(0));
                }
                else
                {
                    (opcode, left, right) = (OpCode.Or, greater, equal);
                    instruction.ResultTypeHint = boolean;
                }
            }

            instruction.OpCode = opcode;
            instruction.SetOperands(instruction.Operands[0], left, right);
        }

        LocalVariable NewFlagLocal(string name)
        {
            var local = new LocalVariable($"{name}_{locals?.Count ?? 0}", new Register(null, "TEMP"), boolean);
            locals?.Add(local);
            return local;
        }
    }

    private static bool TryClassify(LocalVariable condition, Dictionary<LocalVariable, Instruction> defOf,
        out OpCode relop, out IOperand? op0, out IOperand? op1, out bool floatCarry)
    {
        relop = default;
        op0 = op1 = null;
        floatCarry = false;

        var definition = Def(condition, defOf);
        if (definition == null)
            return false;

        var root = definition is { OpCode: OpCode.Move, Operands: [_, LocalVariable source] }
            ? source : condition;
        var inverted = false;
        if (root.Register.Name is not ("CF" or "ZF" or "SF" or "OF" or "PF")
            && TryGetInvertedInput(Def(root, defOf), out var input))
        {
            inverted = true;
            root = input;
        }

        if (TryMatchCarryCondition(root, defOf, ref inverted, out var includesZero, out var isFloat, out op0, out op1, out var nonZeroCarry))
        {
            // NEG publishes CF = (source != 0), so `jb`/`jae` after it is that non-zero test.
            // It is not an unsigned relational comparison and must not reach the
            // comparison-against-zero rewrite below.
            if (nonZeroCarry)
            {
                relop = inverted ? OpCode.CheckEqual : OpCode.CheckNotEqual;
                return true;
            }

            // For floating point, CIL cgt is ordered, and !cgt includes unordered. The
            // current IL emitter implements CheckLessOrEqual as !cgt. Carry alone
            // needs ordered >= (or its negation) instead of the integer relop.
            floatCarry = isFloat && !includesZero;

            relop = (inverted, includesZero, isFloat) switch
            {
                (false, false, true) => OpCode.CheckLess,
                (false, true, true) => OpCode.CheckLessOrEqual,
                (true, false, true) => OpCode.CheckGreaterOrEqual,
                (true, true, true) => OpCode.CheckGreater,
                (false, false, false) => OpCode.CheckLessUnsigned,
                (false, true, false) => OpCode.CheckLessOrEqualUnsigned,
                (true, false, false) => OpCode.CheckGreaterOrEqualUnsigned,
                (true, true, false) => OpCode.CheckGreaterUnsigned,
            };

            if (!isFloat && IsZeroConstant(op1!))
            {
                if (includesZero)
                    relop = inverted ? OpCode.CheckNotEqual : OpCode.CheckEqual;
                else
                {
                    // Nothing is unsigned-less than zero. Use constant operands to retain
                    // a Boolean result even before the constant-folder pass.
                    op0 = op1;
                    relop = inverted ? OpCode.CheckEqual : OpCode.CheckNotEqual;
                }
            }
            else if (!isFloat && IsAllOnesConstant(op0!, op1!))
            {
                // A sign-extended all-ones constant is the unsigned maximum, at either width.
                if (includesZero)
                {
                    op0 = op1;
                    relop = inverted ? OpCode.CheckNotEqual : OpCode.CheckEqual;
                }
                else
                    relop = inverted ? OpCode.CheckEqual : OpCode.CheckNotEqual;
            }

            return true;
        }

        if (IsZeroFlag(root, defOf, out op0, out op1))
        {
            relop = inverted ? OpCode.CheckNotEqual : OpCode.CheckEqual;
            return true;
        }
        if (IsSignFlag(root, defOf, out op0, out op1))
        {
            relop = inverted ? OpCode.CheckGreaterOrEqual : OpCode.CheckLess;
            return true;
        }
        if (IsSignEqualsOverflow(root, defOf, out op0, out op1))
        {
            relop = inverted ^ (Def(root, defOf)!.OpCode == OpCode.CheckNotEqual)
                ? OpCode.CheckLess : OpCode.CheckGreaterOrEqual;
            return true;
        }

        switch (definition.OpCode)
        {
            case OpCode.And:
                // (SF==OF) && !ZF  =>  a > b   (jg)
                if (IsSignGreater(definition, defOf, out op0, out op1)) { relop = OpCode.CheckGreater; return true; }
                return false;

            case OpCode.Or:
                // !(SF==OF) || ZF  =>  a <= b   (jle)
                if (IsSignLessOrEqual(definition, defOf, out op0, out op1)) { relop = OpCode.CheckLessOrEqual; return true; }
                return false;

            default:
                return false;
        }
    }

    private static bool TryGetInvertedInput(Instruction? instruction, out LocalVariable input)
    {
        input = instruction switch
        {
            { OpCode: OpCode.Not, Operands: [LocalVariable destination, LocalVariable inner] }
                when destination.Register.Name.StartsWith("TEMP", System.StringComparison.Ordinal) => inner,
            { OpCode: OpCode.CheckEqual, Operands: [_, LocalVariable inner, Immediate { Value: 0 }] } => inner,
            _ => null!,
        };
        return input != null;
    }

    private static bool TryMatchCarryCondition(LocalVariable root, Dictionary<LocalVariable, Instruction> defOf,
        ref bool inverted, out bool includesZero, out bool isFloat, out IOperand? left, out IOperand? right,
        out bool nonZeroCarry)
    {
        left = right = null;
        includesZero = isFloat = nonZeroCarry = false;
        var carry = root;
        LocalVariable? zero = null;
        if (root.Register.Name != "CF")
        {
            if (Def(root, defOf) is not { OpCode: OpCode.Or or OpCode.And, Operands: [_, LocalVariable first, LocalVariable second] } combine)
                return false;
            if (combine.OpCode == OpCode.And)
            {
                if (!TryGetInvertedInput(Def(first, defOf), out first) || !TryGetInvertedInput(Def(second, defOf), out second))
                    return false;
                inverted = !inverted;
            }

            (carry, zero) = first.Register.Name == "CF" ? (first, second) : (second, first);
            if (carry.Register.Name != "CF" || zero.Register.Name != "ZF")
                return false;
        }

        var carryDef = Def(carry, defOf);
        isFloat = TryMatchFloatFlag(carry, "FLOAT_COMPARE_LESS", OpCode.CheckLess, defOf, out left, out right, out var parity);
        if (!isFloat)
        {
            if (carryDef is { OpCode: OpCode.CheckLess or OpCode.CheckLessUnsigned, Operands: [_, var a, var b] })
                (left, right) = (a, b);
            else if (zero == null
                     && carryDef is { OpCode: OpCode.CheckNotEqual, Operands: [_, var source, Immediate { Value: 0 }] })
            {
                // `neg` publishes CF as "the source was non-zero"; a carry branch after it is
                // that test, not an unsigned comparison.
                (left, right) = (source, new Immediate(0));
                nonZeroCarry = true;
            }
            else
                return false;
        }

        if (zero == null)
            return true;

        includesZero = true;
        return isFloat
            ? TryMatchFloatFlag(zero, "FLOAT_COMPARE_EQUAL", OpCode.CheckEqual, defOf, out var zeroLeft, out var zeroRight, out var zeroParity)
              && Equals(parity, zeroParity) && Equals(left, zeroLeft) && Equals(right, zeroRight)
            : IsZeroFlagFor(zero, defOf, left, right);
    }

    private static bool TryMatchFloatFlag(LocalVariable? flag, string orderedRegister, OpCode comparison,
        Dictionary<LocalVariable, Instruction> defOf, out IOperand? left, out IOperand? right, out IOperand? parity)
    {
        left = right = parity = null;
        if (Def(flag, defOf) is not { OpCode: OpCode.Or, Operands: [_, LocalVariable ordered, LocalVariable { Register.Name: "PF" } pf] }
            || ordered.Register.Name != orderedRegister
            || Def(ordered, defOf) is not { Operands: [_, var a, var b] } orderedDef || orderedDef.OpCode != comparison
            || Def(pf, defOf) is not { OpCode: OpCode.Or, Operands: [_, LocalVariable { Register.Name: "FLOAT_COMPARE_LEFT_NAN" }, LocalVariable { Register.Name: "FLOAT_COMPARE_RIGHT_NAN" }] })
            return false;

        (left, right, parity) = (a, b, pf);
        return true;
    }

    // ZF: local := CheckEqual(t, 0) where t := Subtract(a, b)
    private static bool IsZeroFlag(LocalVariable? local, Dictionary<LocalVariable, Instruction> defOf, out IOperand? op0, out IOperand? op1)
    {
        op0 = op1 = null;
        var def = Def(local, defOf);
        if (local?.Register.Name != "ZF" || def is not { OpCode: OpCode.CheckEqual } || !IsZeroConstant(def.Operands[2]))
            return false;
        return IsSubtraction(AsLocal(def.Operands[1]), defOf, out op0, out op1);
    }

    // SF: local := CheckLess(t, 0) where t := Subtract(a, b)
    private static bool IsSignFlag(LocalVariable? local, Dictionary<LocalVariable, Instruction> defOf, out IOperand? op0, out IOperand? op1)
    {
        op0 = op1 = null;
        var def = Def(local, defOf);
        if (local?.Register.Name != "SF" || def is not { OpCode: OpCode.CheckLess } || !IsZeroConstant(def.Operands[2]))
            return false;
        return IsSubtraction(AsLocal(def.Operands[1]), defOf, out op0, out op1);
    }

    // local := Subtract(a, b)
    private static bool IsSubtraction(LocalVariable? local, Dictionary<LocalVariable, Instruction> defOf, out IOperand? op0, out IOperand? op1)
    {
        op0 = op1 = null;
        var def = Def(local, defOf);
        if (def is not { OpCode: OpCode.Subtract })
            return false;
        op0 = def.Operands[1];
        op1 = def.Operands[2];
        return true;
    }

    // local := CheckEqual(SF, OF) - the signed "not less" test. Operands are taken from the SF side.
    private static bool IsSignEqualsOverflow(LocalVariable? local, Dictionary<LocalVariable, Instruction> defOf, out IOperand? op0, out IOperand? op1)
    {
        op0 = op1 = null;
        var def = Def(local, defOf);
        if (def is not { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, LocalVariable sf, LocalVariable { Register.Name: "OF" }] })
            return false;
        return IsSignFlag(sf, defOf, out op0, out op1);
    }

    // local := Not(CheckEqual(SF, OF))
    private static bool IsNotSignEqualsOverflow(LocalVariable? local, Dictionary<LocalVariable, Instruction> defOf, out IOperand? op0, out IOperand? op1)
    {
        op0 = op1 = null;
        var def = Def(local, defOf);
        if (def is { OpCode: OpCode.CheckNotEqual })
            return IsSignEqualsOverflow(local, defOf, out op0, out op1);
        return TryGetInvertedInput(def, out var inner) && Def(inner, defOf)?.OpCode == OpCode.CheckEqual
               && IsSignEqualsOverflow(inner, defOf, out op0, out op1);
    }

    private static bool IsZeroFlagFor(LocalVariable? flag, Dictionary<LocalVariable, Instruction> defOf,
        IOperand? left, IOperand? right) =>
        IsZeroFlag(flag, defOf, out var zeroLeft, out var zeroRight)
        && Equals(left, zeroLeft) && Equals(right, zeroRight);

    // And((SF==OF), !ZF), in either operand order
    private static bool IsSignGreater(Instruction and, Dictionary<LocalVariable, Instruction> defOf, out IOperand? op0, out IOperand? op1)
    {
        var left = AsLocal(and.Operands[1]);
        var right = AsLocal(and.Operands[2]);

        if (Def(left, defOf)?.OpCode == OpCode.CheckEqual && IsSignEqualsOverflow(left, defOf, out op0, out op1)
            && TryGetInvertedInput(Def(right, defOf), out var rightFlag) && IsZeroFlagFor(rightFlag, defOf, op0, op1))
            return true;
        if (Def(right, defOf)?.OpCode == OpCode.CheckEqual && IsSignEqualsOverflow(right, defOf, out op0, out op1)
            && TryGetInvertedInput(Def(left, defOf), out var leftFlag) && IsZeroFlagFor(leftFlag, defOf, op0, op1))
            return true;

        op0 = op1 = null;
        return false;
    }

    // Or(!(SF==OF), ZF), in either operand order
    private static bool IsSignLessOrEqual(Instruction or, Dictionary<LocalVariable, Instruction> defOf, out IOperand? op0, out IOperand? op1)
    {
        var left = AsLocal(or.Operands[1]);
        var right = AsLocal(or.Operands[2]);

        if (IsNotSignEqualsOverflow(left, defOf, out op0, out op1) && IsZeroFlagFor(right, defOf, op0, op1))
            return true;
        if (IsNotSignEqualsOverflow(right, defOf, out op0, out op1) && IsZeroFlagFor(left, defOf, op0, op1))
            return true;

        op0 = op1 = null;
        return false;
    }

    private static Instruction? Def(LocalVariable? local, Dictionary<LocalVariable, Instruction> defOf)
        => local != null && defOf.TryGetValue(local, out var def) ? def : null;

    private static LocalVariable? AsLocal(IOperand operand) => operand as LocalVariable;

    private static bool IsZeroConstant(IOperand operand) => operand is Immediate { Value: 0 };

    // Iced reports a 32-bit immediate zero-extended, so `-1` reaches the lifter as 4294967295.
    // Restrict the 32-bit spelling to non-64-bit operands so 64-bit `ulong` comparisons against
    // `uint.MaxValue` are not folded as unsigned-maximum checks.
    private static bool IsAllOnesConstant(IOperand left, IOperand right) =>
        right is Immediate { Value: -1 }
        || right is Immediate { Value: 4294967295 } && !IsWideOperand(left);

    private static bool IsWideOperand(IOperand operand) => operand switch
    {
        LocalVariable { Type: { } type } => type.FullName is "System.Int64" or "System.UInt64" or "System.IntPtr" or "System.UIntPtr"
            || !type.IsValueType,
        FieldReference field => field.Field.FieldType.FullName is "System.Int64" or "System.UInt64" or "System.IntPtr" or "System.UIntPtr"
            || !field.Field.FieldType.IsValueType,
        _ => false,
    };
}
