using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>Restores the public dictionary membership test when only the sign of FindEntry is used.</summary>
public static class CollectionIdiomRecovery
{
    public static void Run(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        var calls = cfg.Instructions.Where(i => i is
            { OpCode: OpCode.Call, Operands: [MethodAnalysisContext { Name: "FindEntry" }, LocalVariable, _, _, ..] }).ToList();
        if (calls.Count == 0)
            return;

        var uses = IndexUses(cfg.Instructions);
        var types = method.AppContext.SystemTypes;
        var changed = false;
        foreach (var call in calls)
        {
            var findEntry = (MethodAnalysisContext)call.Operands[0];
            var index = (LocalVariable)call.Operands[1];
            var definition = (findEntry as ConcreteGenericMethodAnalysisContext)?.BaseMethodContext ?? findEntry;
            if (definition.DeclaringType is not { FullName: "System.Collections.Generic.Dictionary`2" } dictionary
                || findEntry.IsStatic || findEntry.Parameters.Count != 1 || findEntry.ReturnType != types.SystemInt32Type
                || !uses.TryGetValue(index, out var indexUses))
                continue;

            var containsKey = dictionary.Methods.FirstOrDefault(m => m.Name == "ContainsKey" && !m.IsStatic
                && m.GenericParameters.Count == 0 && m.ReturnType == types.SystemBooleanType && m.Parameters.Count == 1
                && m.Parameters[0].ParameterType == definition.Parameters[0].ParameterType);
            if (containsKey == null)
                continue;

            var tests = new List<(Instruction Instruction, bool Negated)>();
            if (!indexUses.All(use => CollectSignTests(index, use, uses, types.SystemBooleanType, tests)))
                continue;

            if (findEntry is ConcreteGenericMethodAnalysisContext instance)
                containsKey = new ConcreteGenericMethodAnalysisContext(containsKey, instance.TypeGenericParameters, []);

            var receiver = call.Operands[2];
            var key = call.Operands[3];
            call.SetOperands(containsKey, index, receiver, key);
            index.Type = types.SystemBooleanType;
            foreach (var (test, negated) in tests)
            {
                var result = (LocalVariable)test.Operands[0];
                result.Type = types.SystemBooleanType;
                test.OpCode = negated ? OpCode.Not : OpCode.Move;
                test.SetOperands(result, index);
            }
            changed = true;
        }

        if (changed)
            DeadCodeEliminator.EliminateDeadRegisters(cfg);
    }

    private static bool CollectSignTests(LocalVariable index, Instruction use,
        Dictionary<LocalVariable, List<Instruction>> uses, TypeAnalysisContext booleanType,
        List<(Instruction, bool)> tests)
    {
        if (use.Operands is [LocalVariable, var left, var right])
        {
            var comparison = (ReferenceEquals(left, index), ReferenceEquals(right, index), use.OpCode) switch
            {
                (true, false, OpCode.CheckGreaterOrEqual) when right is Immediate { Value: 0 } => false,
                (true, false, OpCode.CheckLess) when right is Immediate { Value: 0 } => true,
                (false, true, OpCode.CheckLessOrEqual) when left is Immediate { Value: 0 } => false,
                (false, true, OpCode.CheckGreater) when left is Immediate { Value: 0 } => true,
                _ => (bool?)null
            };
            if (comparison is { } negated)
            {
                tests.Add((use, negated));
                return true;
            }
        }

        return use is { OpCode: OpCode.ShiftRight or OpCode.ShiftRightUnsigned, Operands: [LocalVariable sign, var source, Immediate { Value: 31 }] }
            && ReferenceEquals(source, index) && uses.TryGetValue(sign, out var signUses)
            && signUses.All(test => CollectBitTests(sign, test, booleanType, tests));
    }

    private static bool CollectBitTests(LocalVariable sign, Instruction test, TypeAnalysisContext booleanType,
        List<(Instruction, bool)> tests)
    {
        if (test is { OpCode: OpCode.Not, Operands: [LocalVariable, var input] }
            && ReferenceEquals(sign, input) && sign.Type == booleanType)
        {
            tests.Add((test, false));
            return true;
        }

        if (test.Operands is not [LocalVariable result, var left, var right])
            return false;

        var constant = ReferenceEquals(sign, left) ? right : ReferenceEquals(sign, right) ? left : null;
        var negated = (test.OpCode, constant) switch
        {
            (OpCode.CheckEqual, Immediate { Value: 0 }) => false,
            (OpCode.CheckNotEqual, Immediate { Value: 0 }) => true,
            (OpCode.And, Immediate { Value: 1 }) => true,
            // MSVC's shr eax, 31; xor al, 1. Require the narrowed boolean result:
            // the lifter represents both SHR and SAR with the same opcode.
            (OpCode.Xor, Immediate { Value: 1 }) when result.Type == booleanType => false,
            _ => (bool?)null
        };
        if (negated is not { } invert)
            return false;
        tests.Add((test, invert));
        return true;
    }

    internal static Dictionary<LocalVariable, List<Instruction>> IndexUses(IEnumerable<Instruction> instructions)
    {
        var uses = new Dictionary<LocalVariable, List<Instruction>>();
        foreach (var instruction in instructions)
        {
            var destination = instruction.Destination as LocalVariable;
            var writeIndex = destination == null ? -1 : instruction.IsCall || instruction.OpCode == OpCode.IndirectCall ? 1 : 0;
            for (var i = 0; i < instruction.Operands.Count; i++)
            {
                if (i == writeIndex)
                    continue;
                foreach (var local in ReferencedLocals(instruction.Operands[i]))
                {
                    if (!uses.TryGetValue(local, out var readers))
                        uses.Add(local, readers = []);
                    if (readers.Count == 0 || readers[^1] != instruction)
                        readers.Add(instruction);
                }
            }
        }
        return uses;
    }

    private static IEnumerable<LocalVariable> ReferencedLocals(IOperand? operand) => operand switch
    {
        LocalVariable local => [local],
        MemoryOperand memory => ReferencedLocals(memory.Base).Concat(ReferencedLocals(memory.Index)),
        FieldReference field => [field.Local],
        ArrayAccess array => ReferencedLocals(array.Index).Prepend(array.Array),
        ArrayLength length => [length.Array],
        AddressOf address => ReferencedLocals(address.Target),
        _ => []
    };
}
