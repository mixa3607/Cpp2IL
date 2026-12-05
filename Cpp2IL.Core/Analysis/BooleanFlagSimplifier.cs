using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// Fixes the compare-a-flag-against-zero pairs the we get for every conditional: <c>bool != 0</c>
/// is the bool itself, and <c>bool == 0</c> is its negation.
/// </summary>
public static class BooleanFlagSimplifier
{
    public static void Run(MethodAnalysisContext method)
    {
        var booleanType = method.AppContext.SystemTypes.SystemBooleanType;
        var byteType = method.AppContext.SystemTypes.SystemByteType;

        // `sete al; movzx eax, al` and `call GetBool; movzx eax, al` zero-extend an already 0/1
        // boolean into a register. Keep the result boolean instead of turning it into a byte cast.
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (instruction.OpCode == OpCode.NumericConvert
                && instruction.Operands is [LocalVariable dest, TypeAnalysisContext target, LocalVariable { Type: { } srcType } src]
                && target == byteType
                && srcType == booleanType)
            {
                instruction.OpCode = OpCode.Move;
                instruction.SetOperands(dest, src);
                dest.Type = booleanType;
            }
        }

        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (instruction.OpCode is not (OpCode.CheckEqual or OpCode.CheckNotEqual) || instruction.Operands.Count < 3)
                continue;

            if (!IsZeroConstant(instruction.Operands[2]))
                continue;

            if (instruction.Operands[1] is not LocalVariable { Type: { } type } || type != booleanType)
                continue;

            instruction.OpCode = instruction.OpCode == OpCode.CheckNotEqual ? OpCode.Move : OpCode.Not;
            instruction.SetOperands(instruction.Operands[0], instruction.Operands[1]);
        }
    }

    private static bool IsZeroConstant(IOperand operand) => operand is Immediate { Value: 0 };
}
