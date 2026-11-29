using System;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// Recovers literals which are being put into float fields/used as float constants,
/// converting them from their uint bit patterns into actual float/double literals.
/// </summary>
public static class FloatLiteralRecovery
{
    public static void Run(MethodAnalysisContext method)
    {
        foreach (var instruction in method.ControlFlowGraph!.Blocks.SelectMany(block => block.Instructions))
        {
            if (instruction.OpCode == OpCode.Move && instruction.Operands is [FieldReference field, _])
                TryConvert(instruction, 1, field.Field.FieldType);
            else if (instruction.OpCode == OpCode.Move && instruction.Operands is [LocalVariable local, _])
                TryConvert(instruction, 1, local.Type);
            else if (instruction.OpCode == OpCode.Move && instruction.Operands is [ArrayAccess access, _])
                TryConvert(instruction, 1, ArrayElementType(access));
            else if (instruction.OpCode == OpCode.Newobj && instruction.Operands is [_, MethodAnalysisContext constructor, ..])
                ConvertArguments(instruction, constructor, 2);
            else if (instruction.OpCode == OpCode.Return && instruction.Operands.Count == 1)
                TryConvert(instruction, 0, method.ReturnType);
            else if (instruction.IsCall && instruction.Operands is [MethodAnalysisContext target, ..])
                ConvertArguments(instruction, target, (instruction.OpCode == OpCode.Call ? 2 : 1) + (target.IsStatic ? 0 : 1));
            else if (instruction.OpCode == OpCode.Modulo
                && (instruction.ResultTypeHint ?? (instruction.Operands[0] as LocalVariable)?.Type) is { FullName: "System.Single" or "System.Double" } modType)
            {
                TryConvert(instruction, 1, modType);
                TryConvert(instruction, 2, modType);
            }
            else if (instruction.OpCode is OpCode.Add or OpCode.Subtract or OpCode.Multiply or OpCode.Divide
                     or >= OpCode.CheckEqual and <= OpCode.CheckLessOrEqual)
                ConvertPromotedOperand(instruction);
        }
    }

    private static void ConvertArguments(Instruction call, MethodAnalysisContext target, int firstArgument)
    {
        for (var i = 0; i < target.Parameters.Count; i++)
        {
            var index = firstArgument + i;

            if (index >= call.Operands.Count)
                break;

            TryConvert(call, index, target.Parameters[i].ParameterType);
        }
    }

    // A float arithmetic or relational instruction promotes an integer operand to the other operand's
    // float type, so the literal has to be recovered before the width is lost.
    private static void ConvertPromotedOperand(Instruction instruction)
    {
        if (instruction.Operands.Count != 3)
            return;

        if (FloatTypeName(instruction.Operands[1]) is { } left)
            TryConvert(instruction, 2, left);

        if (FloatTypeName(instruction.Operands[2]) is { } right)
            TryConvert(instruction, 1, right);
    }

    private static string? FloatTypeName(IOperand operand) => operand switch
    {
        FloatLiteral => "System.Single",
        DoubleLiteral => "System.Double",
        LocalVariable local => AsFloatTypeName(local.Type?.FullName),
        FieldReference field => AsFloatTypeName(field.Field.FieldType.FullName),
        ArrayAccess { Array.Type: SzArrayTypeAnalysisContext array } => AsFloatTypeName(array.ElementType.FullName),
        _ => null,
    };

    private static TypeAnalysisContext? ArrayElementType(ArrayAccess access) =>
        (access.Array.Type as SzArrayTypeAnalysisContext)?.ElementType;

    private static string? AsFloatTypeName(string? typeName) => typeName is "System.Single" or "System.Double" ? typeName : null;

    private static void TryConvert(Instruction instruction, int operandIndex, TypeAnalysisContext? type) =>
        TryConvert(instruction, operandIndex, type?.FullName);

    private static void TryConvert(Instruction instruction, int operandIndex, string? typeName)
    {
        if (!TryGetIntegerBits(instruction.Operands[operandIndex], out var bits))
            return;

        // TODO FIXME: We have to compare by name, not reference, because a field on a generic type resolves
        // TODO FIXME: to its own Single/Double context instance rather than the canonical one in SystemTypes.
        switch (typeName)
        {
            case "System.Single" when !IsSubnormalSingle((uint)bits):
                instruction.SetOperand(operandIndex, new FloatLiteral(BitConverter.ToSingle(BitConverter.GetBytes((uint)bits), 0)));
                break;
            case "System.Double" when !IsSubnormalDouble(bits):
                instruction.SetOperand(operandIndex, new DoubleLiteral(BitConverter.ToDouble(BitConverter.GetBytes(bits), 0)));
                break;
        }
    }

    private static bool TryGetIntegerBits(IOperand operand, out ulong bits)
    {
        if (operand is Immediate immediate)
        {
            bits = immediate.UnsignedValue;
            return true;
        }

        bits = 0;
        return false;
    }

    // A subnormal has a zero exponent and a non-zero mantissa (zero itself is exempt). Real source
    // constants are never subnormal, so such a decode is a mislabelled integer rather than a float.
    private static bool IsSubnormalSingle(uint bits) => (bits & 0x7F800000u) == 0 && (bits & 0x007FFFFFu) != 0;

    private static bool IsSubnormalDouble(ulong bits) => (bits & 0x7FF0000000000000UL) == 0 && (bits & 0x000FFFFFFFFFFFFFUL) != 0;
}
