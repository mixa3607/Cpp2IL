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
        var definitions = SingleDefinitions(cfg);

        foreach (var instruction in cfg.Instructions)
            changed |= TryFold(instruction, definitions, systemTypes);

        return changed;
    }

    private static bool TryFold(Instruction instruction, Dictionary<LocalVariable, IOperand> definitions,
        SystemTypesContext? systemTypes)
    {
        // Unary constant folds.
        if (instruction is { OpCode: OpCode.Not, Operands: [_, Immediate n] })
            return ToConstant(instruction, ~n.Value);
        if (instruction is { OpCode: OpCode.Negate, Operands: [_, Immediate m] })
            return ToConstant(instruction, -m.Value);

        // metadata handles are by definition never null, so a null test on one is a constant. The
        // operand is usually the handle itself (SSA forwards it into the comparison), but it can
        // still be a local holding it.
        if (instruction is { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, var left, var right] }
            && IsMetadataHandle(left, definitions) != IsMetadataHandle(right, definitions)
            && (left is Immediate || right is Immediate))
            return ToConstant(instruction, instruction.OpCode == OpCode.CheckEqual ? 0 : 1);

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
            }
        }

        // One-constant algebraic identities.
        switch (instruction.OpCode)
        {
            case OpCode.And:
                if (Constant(instruction.Operands[1]) == 0 || Constant(instruction.Operands[2]) == 0)
                    return ToConstant(instruction, 0);
                // x & 1 == x only when x is a 0/1 boolean
                return BooleanIdentity(instruction, 1) is { } andBool && ToMove(instruction, andBool);
            case OpCode.Or:
            case OpCode.Xor:
            case OpCode.Add:
                return Identity(instruction, 0);
            case OpCode.Multiply:
                return Identity(instruction, 1);
            case OpCode.Subtract:
            case OpCode.ShiftLeft:
            case OpCode.ShiftRight:
                // right identity only: x - 0 / x << 0 / x >> 0 == x, but 0 - x etc. are not
                return Constant(instruction.Operands[2]) == 0 && ToMove(instruction, instruction.Operands[1]);
        }

        return false;
    }

    // A local that is written exactly once, mapped to the source it is copied from. Chasing one
    // of these is the same substitution SSA would make, but it also works after SSA is gone.
    private static Dictionary<LocalVariable, IOperand> SingleDefinitions(ISILControlFlowGraph cfg)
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
            FloatLiteral single when BitConverter.SingleToUInt32Bits(single.Value) == 0x80000000u
                => systemTypes.SystemSingleType,
            DoubleLiteral @double when BitConverter.DoubleToUInt64Bits(@double.Value) == 0x8000000000000000UL
                => systemTypes.SystemDoubleType,
            _ => null,
        };
    }

    private static bool IsZeroFloatLiteral(IOperand operand) => operand switch
    {
        FloatLiteral single => BitConverter.SingleToUInt32Bits(single.Value) == 0u,
        DoubleLiteral @double => BitConverter.DoubleToUInt64Bits(@double.Value) == 0ul,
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
