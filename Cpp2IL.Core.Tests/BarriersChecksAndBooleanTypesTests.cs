using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests;

public class BarriersChecksAndBooleanTypesTests
{
    private ApplicationAnalysisContext _app = null!;
    private TypeAnalysisContext _nullReference = null!;

    [SetUp]
    public void SetUp()
    {
        Cpp2IlApi.ResetInternalState();
        _app = TestGameLoader.LoadSimple2022Game();
        _nullReference = _app.ResolveContextForType(
            _app.LibCpp2IlContext.ReflectionCache.GetTypeByFullName("System.NullReferenceException"))!;
    }

    // A failed `as` cast produces null, so the null test after it is only the injected check when the
    // code dereferences the result straight away. Returning the cast result instead must keep the edge.
    [TestCase(true)]
    [TestCase(false)]
    public void IsInstNullCheckIsOnlyFoldedWhenTheResultIsDereferenced(bool dereferences)
    {
        var receiver = Local("rcx", _app.SystemTypes.SystemObjectType);
        var cast = Local("rax", _app.SystemTypes.SystemStringType);
        var condition = Local("TEMP", _app.SystemTypes.SystemBooleanType);

        var continuation = new Block();
        var guard = new Block();
        var failure = new Block { Instructions = [new Instruction(9, OpCode.Throw, _nullReference)] };
        var graph = new ISILControlFlowGraph([]);

        guard.Instructions = [
            new(1, OpCode.IsInst, cast, _app.SystemTypes.SystemStringType, receiver),
            new(2, OpCode.CheckNotEqual, condition, cast, new Immediate(0)),
            new(3, OpCode.ConditionalJump, continuation, condition),
        ];
        continuation.Instructions.Add(dereferences
            ? new Instruction(4, OpCode.Move, new MemoryOperand(cast), new Immediate(1))
            : new Instruction(4, OpCode.Return, cast));

        guard.CalculateBlockType();
        continuation.CalculateBlockType();
        graph.Blocks.AddRange([guard, continuation, failure]);
        Connect(graph.EntryBlock, guard);
        Connect(guard, continuation);
        Connect(guard, failure);
        Connect(continuation, graph.ExitBlock);
        Connect(failure, graph.ExitBlock);

        InjectedCheckRemover.Run(graph);

        Assert.That(guard.Instructions[^1].OpCode, Is.EqualTo(dereferences ? OpCode.Jump : OpCode.ConditionalJump));
        Assert.That(graph.Blocks.Contains(failure), Is.EqualTo(!dereferences));
    }

    // `flag & flag2`, `flag | 1` and `!flag` are booleans, but the integer-result rule deliberately
    // ignores boolean operands, so the result stayed untyped and read as a System.Object downstream.
    [Test]
    public void BooleanBitwiseLogicKeepsItsResultType()
    {
        var left = Local("rcx", _app.SystemTypes.SystemBooleanType);
        var right = Local("rdx", _app.SystemTypes.SystemBooleanType);
        var and = new Instruction(1, OpCode.And, Local("rax"), left, right);
        var withConstant = new Instruction(2, OpCode.Or, Local("rdi"), left, new Immediate(1));
        var not = new Instruction(3, OpCode.Not, Local("rsi"), left);
        var method = Caller();

        var block = new Block
        {
            Instructions = [and, withConstant, not, new Instruction(4, OpCode.Return)],
        };
        block.CalculateBlockType();
        method.ControlFlowGraph!.Blocks.Add(block);
        Connect(method.ControlFlowGraph.EntryBlock, block);

        LocalVariables.PropagateTypesSweep(method);

        Assert.That(((LocalVariable)and.Destination!).Type, Is.SameAs(_app.SystemTypes.SystemBooleanType));
        Assert.That(((LocalVariable)withConstant.Destination!).Type, Is.SameAs(_app.SystemTypes.SystemBooleanType));
        Assert.That(((LocalVariable)not.Destination!).Type, Is.SameAs(_app.SystemTypes.SystemBooleanType));
    }

    private MethodAnalysisContext Caller() =>
        new InjectedMethodAnalysisContext(_app.SystemTypes.SystemObjectType, "Caller", _app.SystemTypes.SystemVoidType,
            MethodAttributes.Static, [])
        {
            ControlFlowGraph = new ISILControlFlowGraph([]),
        };

    // A float-literal join is a float, not an integer: the zero arm shares its bits with 0.0f, so typing
    // the join from the integer fallback would report it to the generator as a System.Int32.
    [Test]
    public void JoinOfAFloatLiteralAndZeroKeepsTheFloatType()
    {
        var single = _app.SystemTypes.SystemSingleType;
        var literal = Local("rcx", single);
        var phi = new Instruction(1, OpCode.Phi, Local("rax"), literal, new Immediate(0));
        var method = Caller();

        var block = new Block { Instructions = [phi, new Instruction(2, OpCode.Return)] };
        block.CalculateBlockType();
        method.ControlFlowGraph!.Blocks.Add(block);
        Connect(method.ControlFlowGraph.EntryBlock, block);

        LocalVariables.PropagateTypesSweep(method);

        Assert.That(((LocalVariable)phi.Destination!).Type, Is.SameAs(single));
    }

    private static LocalVariable Local(string register, TypeAnalysisContext? type = null) => new(register, new Register(null, register), type);

    private static void Connect(Block from, Block to)
    {
        from.Successors.Add(to);
        to.Predecessors.Add(from);
    }
}
