using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests;

public class FlagsAndCastsRecoveryTests
{
    [TestCase(false, OpCode.CheckGreaterUnsigned)]
    [TestCase(true, OpCode.CheckNotEqual)]
    public void SetAboveCombinesTheOriginalCarryAndZeroFlags(bool againstZero, OpCode expected)
    {
        var a = Local("rcx");
        IOperand b = againstZero ? new Immediate(0) : Local("rdx");
        var sub = Local("TEMP1");
        var cf = Local("CF");
        var zf = Local("ZF");
        var notCf = Local("TEMP");
        var notZf = Local("rax");
        var result = Local("rax");
        var setAbove = new Instruction(5, OpCode.And, result, notZf, notCf);
        var graph = new ISILControlFlowGraph([
            new(0, OpCode.CheckLess, cf, a, b),
            new(1, OpCode.Subtract, sub, a, b),
            new(2, OpCode.CheckEqual, zf, sub, new Immediate(0)),
            new(3, OpCode.CheckEqual, notCf, cf, new Immediate(0)),
            new(4, OpCode.CheckEqual, notZf, zf, new Immediate(0)),
            setAbove,
            new(6, OpCode.Return, result),
        ]);

        FlagConditionRecovery.Run(graph);

        Assert.That(setAbove.OpCode, Is.EqualTo(expected));
        Assert.That(setAbove.Operands[1], Is.SameAs(a));
        Assert.That(setAbove.Operands[2], Is.EqualTo(b));
    }

    [Test]
    public void CombiningFlagsFromDifferentComparesDoesNotFold()
    {
        var a = Local("rcx");
        var b = Local("rdx");
        var sub = Local("TEMP1");
        var cf = Local("CF");
        var zf = Local("ZF");
        var result = Local("rax");
        var combine = new Instruction(3, OpCode.Or, result, cf, zf);
        var graph = new ISILControlFlowGraph([
            new(0, OpCode.CheckLess, cf, a, b),
            new(1, OpCode.Subtract, sub, a, new Immediate(1)),
            new(2, OpCode.CheckEqual, zf, sub, new Immediate(0)),
            combine,
            new(4, OpCode.Return, result),
        ]);

        FlagConditionRecovery.Run(graph);

        Assert.That(combine.OpCode, Is.EqualTo(OpCode.Or));
    }

    [TestCase(0L, OpCode.CheckEqual)]
    [TestCase(7L, OpCode.CheckLessOrEqualUnsigned)]
    public void BelowOrEqualBranchUsesTheOriginalCompare(long immediate, OpCode expected)
    {
        var a = Local("rcx");
        var b = new Immediate(immediate);
        var sub = Local("TEMP1");
        var cf = Local("CF");
        var zf = Local("ZF");
        var condition = Local("TEMP");
        var combined = new Instruction(3, OpCode.Or, condition, cf, zf);
        var taken = new Instruction(6, OpCode.Return);
        var graph = new ISILControlFlowGraph([
            new(0, OpCode.CheckLess, cf, a, b),
            new(1, OpCode.Subtract, sub, a, b),
            new(2, OpCode.CheckEqual, zf, sub, new Immediate(0)),
            combined,
            new(4, OpCode.ConditionalJump, taken, condition),
            new(5, OpCode.Return),
            taken,
        ]);

        FlagConditionRecovery.Run(graph);

        Assert.That(combined.OpCode, Is.EqualTo(expected));
        Assert.That(combined.Operands[1], Is.SameAs(a));
        Assert.That(combined.Operands[2], Is.EqualTo(b));
    }

    [TestCase("a", false, false)]
    [TestCase("ae", true, false)]
    [TestCase("b", false, true)]
    [TestCase("be", true, true)]
    public void FloatCarryRecoveryPreservesOrderedAndUnorderedInputs(string condition, bool onEquality, bool onNaN)
    {
        var a = Local("xmm0");
        var b = Local("xmm1");
        var leftNaN = Local("FLOAT_COMPARE_LEFT_NAN");
        var rightNaN = Local("FLOAT_COMPARE_RIGHT_NAN");
        var pf = Local("PF");
        var eq = Local("FLOAT_COMPARE_EQUAL");
        var lt = Local("FLOAT_COMPARE_LESS");
        var zf = Local("ZF");
        var cf = Local("CF");
        var either = Local("TEMP");
        var result = Local("rax");
        var zero = new Immediate(0);
        var instruction = condition switch
        {
            "a" => new Instruction(8, OpCode.CheckEqual, result, either, zero),
            "ae" => new Instruction(8, OpCode.CheckEqual, result, cf, zero),
            "b" => new Instruction(8, OpCode.Move, result, cf),
            _ => new Instruction(8, OpCode.Or, result, cf, zf),
        };
        var graph = new ISILControlFlowGraph([
            new(0, OpCode.CheckNotEqual, leftNaN, a, a),
            new(1, OpCode.CheckNotEqual, rightNaN, b, b),
            new(2, OpCode.Or, pf, leftNaN, rightNaN),
            new(3, OpCode.CheckEqual, eq, a, b),
            new(4, OpCode.CheckLess, lt, a, b),
            new(5, OpCode.Or, zf, eq, pf),
            new(6, OpCode.Or, cf, lt, pf),
            new(7, OpCode.Or, either, cf, zf),
            instruction,
            new(9, OpCode.Return, result),
        ]);

        FlagConditionRecovery.Run(graph);
        DeadCodeEliminator.Run(graph);

        Assert.That(graph.Instructions.Any(i => i.Destination == pf), Is.False);
        Assert.That(Evaluate(1, 1), Is.EqualTo(onEquality));
        Assert.That(Evaluate(double.NaN, 1), Is.EqualTo(onNaN));
        Assert.That(Evaluate(1, double.NaN), Is.EqualTo(onNaN));
        Assert.That(Evaluate(2, 1), Is.EqualTo(!onNaN));
        Assert.That(Evaluate(1, 2), Is.EqualTo(onNaN));

        bool Evaluate(double left, double right)
        {
            var values = new Dictionary<LocalVariable, double> { [a] = left, [b] = right };
            foreach (var op in graph.Instructions)
            {
                if (op is not { Operands: [LocalVariable dest, var first, var second] })
                    continue;
                var x = Resolve(first);
                var y = Resolve(second);
                values[dest] = (op.OpCode switch
                {
                    OpCode.CheckGreater => x > y,
                    OpCode.CheckLessOrEqual => !(x > y), // IL generator's cgt, ldc.i4.0, ceq
                    OpCode.CheckEqual => x == y,
                    OpCode.Or => x != 0 || y != 0,
                    _ => throw new System.InvalidOperationException($"Unexpected condition: {op}"),
                }) ? 1 : 0;
            }
            return values[result] != 0;

            double Resolve(IOperand operand) => operand is Immediate immediate ? immediate.Value : values[(LocalVariable)operand];
        }
    }

    [TestCase(false)]
    [TestCase(true)]
    public void InlinedClassCheckKeepsTheInvalidCastOrBooleanResult(bool returnsBoolean)
    {
        Cpp2IlApi.ResetInternalState();
        var app = TestGameLoader.LoadSimple2022Game();
        var type = app.SystemTypes.SystemStringType;
        var receiver = Local("rcx", app.SystemTypes.SystemObjectType);
        var klass = Local("rax");
        var target = Local("rdx");
        var depth = Local("r8");
        var shallow = Local("CF");
        var hierarchy = Local("r9");
        var matches = Local("ZF");
        var result = Local("rax");
        var exception = app.ResolveContextForType(app.LibCpp2IlContext.ReflectionCache.GetTypeByFullName("System.InvalidCastException"))!;
        var normal = new Block { Instructions = [new(9, OpCode.Return, receiver)] };
        var failure = returnsBoolean
            ? new Block { Instructions = [new(9, OpCode.Phi, result, new Immediate(0), matches), new(10, OpCode.Return, result)] }
            : new Block { Instructions = [new(10, OpCode.Throw, exception)] };
        var guard = new Block
        {
            Instructions = [
                new(0, OpCode.Move, klass, new MemoryOperand(receiver)),
                new(1, OpCode.Move, target, type),
                new(2, OpCode.Move, depth, new MemoryOperand(target, addend: 0x130)),
                new(3, OpCode.CheckLess, shallow, new MemoryOperand(klass, addend: 0x130), depth),
                new(4, OpCode.ConditionalJump, failure, shallow),
            ],
        };
        var check = new Block
        {
            Instructions = [
                new(5, OpCode.Move, hierarchy, new MemoryOperand(klass, addend: 0xC8)),
                new(6, OpCode.CheckEqual, matches, new MemoryOperand(hierarchy, depth, -8, 8), type),
                new(7, returnsBoolean ? OpCode.Jump : OpCode.ConditionalJump, returnsBoolean ? [failure] : [normal, matches]),
            ],
        };
        var method = new InjectedMethodAnalysisContext(type, "InlinedCheck", returnsBoolean ? app.SystemTypes.SystemBooleanType : type, MethodAttributes.Static, []);
        var graph = new ISILControlFlowGraph([]);
        method.ControlFlowGraph = graph;
        graph.Blocks.AddRange(returnsBoolean ? [guard, check, failure] : [guard, check, normal, failure]);
        Connect(graph.EntryBlock, guard);
        Connect(guard, failure);
        Connect(guard, check);
        Connect(check, failure);
        if (!returnsBoolean)
        {
            Connect(check, normal);
            Connect(normal, graph.ExitBlock);
        }
        Connect(failure, graph.ExitBlock);
        guard.CalculateBlockType();
        check.CalculateBlockType();

        InlinedIsInstRecovery.Run(method);

        var cast = guard.Instructions.Single(i => i.OpCode == OpCode.IsInst);
        Assert.That(cast.Operands[2], Is.SameAs(receiver));
        Assert.That(failure.Predecessors, Is.EqualTo(new[] { guard }));
        if (returnsBoolean)
        {
            Assert.That(graph.Blocks, Does.Not.Contain(check));
            var value = failure.Instructions[0].Operands[1];
            Assert.That(guard.Instructions.Any(i => i.OpCode == OpCode.CheckNotEqual && i.Destination == value), Is.True);
        }
        else
        {
            Assert.That(normal.Instructions[0].Operands[0], Is.SameAs(cast.Destination));
            Assert.That(failure.Instructions[0].Operands[0], Is.SameAs(exception));
        }
    }

    [TestCase(false)]
    [TestCase(true)]
    public void MetadataFlagGuardWithDuplicatedReturnsKeepsTheSameValue(bool differentValue)
    {
        var flag = new MemoryOperand(addend: 0x182EB807D);
        var receiver = Local("rdx");
        var receiverCopy = Local("rbx");
        var coldValue = Local("rax");
        var warmValue = Local("rax");
        var condition = Local("TEMP");
        var warm = new Block
        {
            Instructions = [
                new(6, OpCode.Move, warmValue, new MemoryOperand(receiver, addend: differentValue ? 8 : 0)),
                new(7, OpCode.Return, warmValue),
            ],
        };
        var cold = new Block
        {
            Instructions = [
                new(2, OpCode.CallVoid, new StringLiteral("il2cpp_codegen_initialize_runtime_metadata"), new Immediate(0x182EC1000)),
                new(3, OpCode.Move, coldValue, new MemoryOperand(receiverCopy)),
                new(4, OpCode.Move, flag, new Immediate(1)),
                new(5, OpCode.Return, coldValue),
            ],
        };
        var guard = new Block
        {
            Instructions = [
                new(0, OpCode.Move, receiverCopy, receiver),
                new(1, OpCode.CheckNotEqual, condition, flag, new Immediate(0)),
                new(2, OpCode.ConditionalJump, warm, condition),
            ],
        };
        var graph = new ISILControlFlowGraph([]);
        graph.Blocks.AddRange([guard, cold, warm]);
        Connect(graph.EntryBlock, guard);
        Connect(guard, cold);
        Connect(guard, warm);
        Connect(cold, graph.ExitBlock);
        Connect(warm, graph.ExitBlock);
        guard.CalculateBlockType();

        MetadataInitGuardRemover.Run(graph, 0x135);

        Assert.That(graph.Blocks.Contains(cold), Is.EqualTo(differentValue));
    }

    private static LocalVariable Local(string register, TypeAnalysisContext? type = null) => new(register, new Register(null, register), type);

    private static void Connect(Block from, Block to)
    {
        from.Successors.Add(to);
        to.Predecessors.Add(from);
    }
}
