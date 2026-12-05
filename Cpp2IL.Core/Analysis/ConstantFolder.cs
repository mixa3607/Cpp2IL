using System;
using System.Collections.Generic;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// Folds operations whose operands have become constant, and applies algebraic identities.
public static class ConstantFolder
{
    public static bool Run(MethodAnalysisContext method) => Run(method.ControlFlowGraph!, method.AppContext.SystemTypes);

    public static bool Run(ISILControlFlowGraph cfg) => Run(cfg, null);

    private static bool Run(ISILControlFlowGraph cfg, SystemTypesContext? systemTypes)
    {
        var changed = false;
        var moves = SingleMoveDefinitions(cfg);
        var definitions = SingleDefinitions(cfg);

        foreach (var instruction in cfg.Instructions)
            changed |= TryFold(instruction, moves, definitions, systemTypes);

        return changed;
    }

    private static bool TryFold(Instruction instruction, Dictionary<LocalVariable, IOperand> moves,
        Dictionary<LocalVariable, Instruction> definitions, SystemTypesContext? systemTypes)
    {
        // Unary constant folds.
        if (instruction is { OpCode: OpCode.Not, Operands: [_, Immediate n] })
            return ToConstant(instruction, n.Value == 0 ? 1 : 0);
        if (instruction is { OpCode: OpCode.BitwiseNot, Operands: [_, Immediate bn] })
            return ToConstant(instruction, ~bn.Value);
        if (instruction is { OpCode: OpCode.Negate, Operands: [_, Immediate m] })
            return ToConstant(instruction, -m.Value);

        // metadata handles are by definition never null, so a null test on one is a constant. The
        // operand is usually the handle itself (SSA forwards it into the comparison), but it can
        // still be a local holding it.
        if (instruction is { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, var handleLeft, var handleRight] }
            && IsMetadataHandle(handleLeft, moves) != IsMetadataHandle(handleRight, moves)
            && (handleLeft is Immediate || handleRight is Immediate))
            return ToConstant(instruction, instruction.OpCode == OpCode.CheckEqual ? 0 : 1);

        // `(a - b) == 0` is exactly `a == b` for two's-complement integers, native ints and
        // references: MSVC inlines reference equality as `sub`/`sete`, and the lifter keeps the
        // subtraction when it rebuilds the zero flag from it. Folding the comparison back onto the
        // operands is what removes the invalid object subtraction, and the now-dead `sub` with it.
        if (instruction is { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [var compareDest, var compareLeft, var compareRight] })
        {
            IOperand? differenceLeft = null;
            IOperand? differenceRight = null;
            if (compareLeft is Immediate { Value: 0 }
                    && TryGetIntegerDifference(compareRight, definitions, systemTypes, out differenceLeft, out differenceRight)
                || compareRight is Immediate { Value: 0 }
                    && TryGetIntegerDifference(compareLeft, definitions, systemTypes, out differenceLeft, out differenceRight))
            {
                instruction.SetOperands(compareDest, differenceLeft!, differenceRight!);
                return true;
            }
        }

        // A packed sign flip arrives as `x ^ -0f` once the mask load is propagated: `xorps` with
        // the sign bit is a negation, not an integer xor with a float.
        if (instruction is { OpCode: OpCode.Xor, Operands: [var destination, var xorLeft, var xorRight] })
        {
            if (SignFlipType(xorLeft, systemTypes) is { } leftType)
            {
                instruction.OpCode = OpCode.Negate;
                instruction.SetOperands(destination, xorRight);
                instruction.ResultTypeHint = leftType;
                return true;
            }

            if (SignFlipType(xorRight, systemTypes) is { } rightType)
            {
                instruction.OpCode = OpCode.Negate;
                instruction.SetOperands(destination, xorLeft);
                instruction.ResultTypeHint = rightType;
                return true;
            }
        }

        // `x ^ +0f` is x itself.
        if (instruction is { OpCode: OpCode.Xor, Operands: [_, var plusLeft, var plusRight] })
        {
            if (IsZeroFloatLiteral(plusLeft) && !IsZeroFloatLiteral(plusRight))
                return ToMove(instruction, plusRight);
            if (IsZeroFloatLiteral(plusRight) && !IsZeroFloatLiteral(plusLeft))
                return ToMove(instruction, plusLeft);
        }

        // Binary constant folds.
        if (BinaryConstants(instruction, out var a, out var b))
        {
            switch (instruction.OpCode)
            {
                case OpCode.CheckEqual: return ToConstant(instruction, a == b ? 1 : 0);
                case OpCode.CheckNotEqual: return ToConstant(instruction, a != b ? 1 : 0);
                case OpCode.And: return ToConstant(instruction, a & b);
                case OpCode.Or: return ToConstant(instruction, a | b);
                case OpCode.Xor: return ToConstant(instruction, a ^ b);
                case OpCode.ShiftLeft: return ToConstant(instruction, a << (int)(b & 0x3F));
                case OpCode.ShiftRight: return ToConstant(instruction, a >> (int)(b & 0x3F));
                case OpCode.ShiftRightUnsigned: return ToConstant(instruction, unchecked((long)((ulong)a >> (int)(b & 0x3F))));
                case OpCode.Add when IsIntegerArithmetic(instruction): return ToConstant(instruction, unchecked(a + b));
                case OpCode.Subtract when IsIntegerArithmetic(instruction): return ToConstant(instruction, unchecked(a - b));
                case OpCode.Multiply when IsIntegerArithmetic(instruction): return ToConstant(instruction, unchecked(a * b));
            }
        }

        // One-constant algebraic identities.
        switch (instruction.OpCode)
        {
            case OpCode.And:
                if (Constant(instruction.Operands[1]) == 0 || Constant(instruction.Operands[2]) == 0)
                    return ToConstant(instruction, 0);
                // `test reg, reg` lifts to `reg & reg`, which is the register itself.
                if (SamePureOperand(instruction.Operands[1], instruction.Operands[2]))
                    return ToMove(instruction, instruction.Operands[1]);
                // x & 1 == x only when x is a 0/1 boolean
                return BooleanIdentity(instruction, 1) is { } andBool && ToMove(instruction, andBool);
            case OpCode.Or:
                // `or reg, reg` is likewise the register itself.
                if (SamePureOperand(instruction.Operands[1], instruction.Operands[2]))
                    return ToMove(instruction, instruction.Operands[1]);
                return Identity(instruction, 0);
            case OpCode.Xor:
                if (IsSameIntegerLocal(instruction.Operands[1], instruction.Operands[2]))
                    return ToConstant(instruction, 0);
                return Identity(instruction, 0);
            case OpCode.Add:
                return Identity(instruction, 0);
            case OpCode.Multiply:
                if (IsIntegerArithmetic(instruction)
                    && (Constant(instruction.Operands[1]) == 0 || Constant(instruction.Operands[2]) == 0))
                    return ToConstant(instruction, 0);
                return Identity(instruction, 1);
            case OpCode.Subtract:
                // x - x == 0 for two's-complement integers.
                if (IsSameIntegerLocal(instruction.Operands[1], instruction.Operands[2]))
                    return ToConstant(instruction, 0);
                // right identity only: x - 0 / x << 0 / x >> 0 == x, but 0 - x etc. are not
                return Constant(instruction.Operands[2]) == 0 && ToMove(instruction, instruction.Operands[1]);
            case OpCode.ShiftLeft:
            case OpCode.ShiftRight:
            case OpCode.ShiftRightUnsigned:
                return Constant(instruction.Operands[2]) == 0 && ToMove(instruction, instruction.Operands[1]);
        }

        return false;
    }

    // Whether both operands name the same value the generator would load twice with no observable
    // difference: the same typed local, the same field, or the same constant. An untyped local is
    // left alone: it is often a reference whose `and` is an inlined runtime type check, and folding
    // that away would erase the check the code performs rather than just its redundant operand.
    private static bool SamePureOperand(IOperand left, IOperand right) =>
        left switch
        {
            LocalVariable { Type: not null } => ReferenceEquals(left, right),
            FieldReference => ReferenceEquals(left, right),
            Immediate => right is Immediate && left.Equals(right),
            _ => false,
        };

    // `reg ^ reg` and `reg - reg` are zero, but only for integers: a floating-point subtraction of
    // a value from itself is NaN, not zero.
    private static bool IsSameIntegerLocal(IOperand left, IOperand right) =>
        left is LocalVariable local
        && ReferenceEquals(left, right)
        && local.Type?.FullName is not ("System.Single" or "System.Double")
        && !IsVectorRegister(local.Register.Name);

    // The two operands whose integer difference `operand` holds, when it is a local defined exactly
    // once by a non-floating subtraction.
    private static bool TryGetIntegerDifference(IOperand operand, Dictionary<LocalVariable, Instruction> definitions,
        SystemTypesContext? systemTypes, out IOperand? left, out IOperand? right)
    {
        (left, right) = (null, null);

        if (operand is not LocalVariable difference || IsFloatingValue(difference, systemTypes)
            || !definitions.TryGetValue(difference, out var definition)
            || definition.OpCode != OpCode.Subtract
            || definition.Operands is not [_, var minuend, var subtrahend]
            || IsFloatingValue(minuend, systemTypes) || IsFloatingValue(subtrahend, systemTypes))
            return false;

        (left, right) = (minuend, subtrahend);
        return true;
    }

    private static bool IsFloatingValue(IOperand operand, SystemTypesContext? systemTypes) => operand switch
    {
        FloatLiteral or DoubleLiteral => true,
        LocalVariable local => IsVectorRegister(local.Register.Name)
                              || local.Type?.FullName is "System.Single" or "System.Double",
        FieldReference field => field.Field.FieldType.FullName is "System.Single" or "System.Double",
        _ => false,
    };

    // Integer constant folding and `x * 0` must not touch a float computation, whose operands share
    // the same bit patterns but have IEEE-754 results.
    private static bool IsIntegerArithmetic(Instruction instruction) =>
        instruction.ResultTypeHint?.FullName is not ("System.Single" or "System.Double")
        && !(instruction.Operands[0] is LocalVariable destination && IsVectorRegister(destination.Register.Name));

    private static bool IsVectorRegister(string name) =>
        name.StartsWith("xmm", StringComparison.Ordinal)
        || name.StartsWith("ymm", StringComparison.Ordinal)
        || name.StartsWith("zmm", StringComparison.Ordinal);

    // A local that is written exactly once, mapped to the source it is copied from. Chasing one
    // of these is the same substitution SSA would make, but it also works after SSA is gone.
    private static Dictionary<LocalVariable, IOperand> SingleMoveDefinitions(ISILControlFlowGraph cfg)
    {
        var definitions = new Dictionary<LocalVariable, IOperand>();
        var duplicated = new HashSet<LocalVariable>();

        foreach (var instruction in cfg.Instructions)
        {
            if (instruction is not { OpCode: OpCode.Move, Operands: [LocalVariable destination, var source] })
                continue;

            if (!definitions.TryAdd(destination, source))
                duplicated.Add(destination);
        }

        foreach (var duplicate in duplicated)
            definitions.Remove(duplicate);

        return definitions;
    }

    // The instruction that defines each local exactly once, whatever the operation. A subtraction
    // only proves `a == b` when the tested value has no other definition.
    private static Dictionary<LocalVariable, Instruction> SingleDefinitions(ISILControlFlowGraph cfg)
    {
        var definitions = new Dictionary<LocalVariable, Instruction>();
        var duplicated = new HashSet<LocalVariable>();

        foreach (var instruction in cfg.Instructions)
        {
            if (instruction.Destination is not LocalVariable destination)
                continue;

            if (!definitions.TryAdd(destination, instruction))
                duplicated.Add(destination);
        }

        foreach (var duplicate in duplicated)
            definitions.Remove(duplicate);

        return definitions;
    }

    // A value that names reconstructed metadata: the handle exists for the lifetime of the
    // process, so a comparison of one against zero is decided at decompile time.
    private static bool IsMetadataHandle(IOperand operand, Dictionary<LocalVariable, IOperand> definitions)
    {
        if (operand is LocalVariable local && definitions.TryGetValue(local, out var source))
            operand = source;

        return operand is RuntimeMethodInfoAnalysisContext or RuntimeClassTypeAnalysisContext
            or RuntimeTypeAnalysisContext or RuntimeFieldInfoAnalysisContext
            or RgctxTableTypeAnalysisContext or MethodRgctxTableTypeAnalysisContext
            or StaticFieldStorageTypeAnalysisContext;
    }

    // The float type whose sign-bit mask this operand is, or null when it is not one.
    private static TypeAnalysisContext? SignFlipType(IOperand operand, SystemTypesContext? systemTypes)
    {
        if (systemTypes == null)
            return null;

        return operand switch
        {
            FloatLiteral single when NumericBits.SingleToUInt32Bits(single.Value) == 0x80000000u
                => systemTypes.SystemSingleType,
            DoubleLiteral @double when NumericBits.DoubleToUInt64Bits(@double.Value) == 0x8000000000000000UL
                => systemTypes.SystemDoubleType,
            _ => null,
        };
    }

    private static bool IsZeroFloatLiteral(IOperand operand) => operand switch
    {
        FloatLiteral single => NumericBits.SingleToUInt32Bits(single.Value) == 0u,
        DoubleLiteral @double => NumericBits.DoubleToUInt64Bits(@double.Value) == 0ul,
        _ => false,
    };

    // For a commutative op, if one operand is the identity constant, the result is the other operand.
    private static bool Identity(Instruction instruction, long identity)
    {
        if (Constant(instruction.Operands[1]) == identity)
            return ToMove(instruction, instruction.Operands[2]);
        if (Constant(instruction.Operands[2]) == identity)
            return ToMove(instruction, instruction.Operands[1]);
        return false;
    }

    // The boolean operand of `bool & const`, or null if that isn't the shape.
    private static IOperand? BooleanIdentity(Instruction instruction, long constant)
    {
        if (Constant(instruction.Operands[2]) == constant && IsBoolean(instruction.Operands[1]))
            return instruction.Operands[1];
        if (Constant(instruction.Operands[1]) == constant && IsBoolean(instruction.Operands[2]))
            return instruction.Operands[2];
        return null;
    }

    private static bool IsBoolean(IOperand operand) => operand is LocalVariable { Type.FullName: "System.Boolean" };

    private static bool BinaryConstants(Instruction instruction, out long left, out long right)
    {
        (left, right) = (0, 0);

        if (instruction.Operands is [_, Immediate a, Immediate b])
        {
            (left, right) = (a.Value, b.Value);
            return true;
        }

        return false;
    }

    private static long? Constant(IOperand operand) => operand is Immediate immediate ? immediate.Value : null;

    private static bool ToConstant(Instruction instruction, long value)
    {
        instruction.OpCode = OpCode.Move;
        instruction.SetOperands(instruction.Operands[0], new Immediate(value));
        return true;
    }

    private static bool ToMove(Instruction instruction, IOperand source)
    {
        instruction.OpCode = OpCode.Move;
        instruction.SetOperands(instruction.Operands[0], source);
        return true;
    }
}
