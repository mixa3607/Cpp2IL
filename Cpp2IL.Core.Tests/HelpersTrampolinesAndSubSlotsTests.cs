using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests;

public class HelpersTrampolinesAndSubSlotsTests
{
    private ApplicationAnalysisContext _app = null!;

    [SetUp]
    public void LoadGame()
    {
        Cpp2IlApi.ResetInternalState();
        _app = TestGameLoader.LoadSimple2022Game();
    }

    // A method may call two `out` helpers that reuse the same stack space for different structs.
    // Each helper only describes the reads that follow it, so neither may veto the other.
    [Test]
    public void ReusedOutStructSlotScopesEachSubSlotReadToItsOwnProducer()
    {
        var vector3 = FindType("UnityEngine.Vector3");
        var transform = FindType("UnityEngine.Transform");
        var position = transform.Methods.Single(method => method.Name == "get_position_Injected");
        var receiver = Local("rcx", transform);

        // Both out calls write their struct at the same frame offset; only the lane locals the
        // lifter named for the sub-slot reads differ.
        var first = Local("stack_-40", vector3);
        var firstLane = Lane("firstLane", "stack_-3C");
        var second = Local("stack_-40", vector3);
        var secondLane = Lane("secondLane", "stack_-3C");
        var firstResult = Local("first", _app.SystemTypes.SystemSingleType);
        var secondResult = Local("second", _app.SystemTypes.SystemSingleType);
        var firstRead = new Instruction(2, OpCode.Move, firstResult, firstLane);
        var secondRead = new Instruction(4, OpCode.Move, secondResult, secondLane);
        var method = Method(_app.SystemTypes.SystemVoidType,
        [
            new Instruction(0, OpCode.CallVoid, position, receiver, new AddressOf(first)),
            new Instruction(1, OpCode.Nop),
            firstRead,
            new Instruction(3, OpCode.CallVoid, position, receiver, new AddressOf(second)),
            secondRead,
            new Instruction(5, OpCode.Return),
        ], first, firstLane, second, secondLane, firstResult, secondResult, receiver);

        StackStructRecovery.Run(method);

        var firstField = firstRead.Operands[1] as FieldReference;
        Assert.That(firstField, Is.Not.Null, "the read before the slot is reused belongs to the first out call");
        Assert.That(firstField!.Local, Is.SameAs(first));
        Assert.That(firstField.Field.Name, Is.EqualTo("y"));

        var secondField = secondRead.Operands[1] as FieldReference;
        Assert.That(secondField, Is.Not.Null, "the read after the slot is reused belongs to the second out call");
        Assert.That(secondField!.Local, Is.SameAs(second));
        Assert.That(secondField.Field.Name, Is.EqualTo("y"));
    }

    // The compiler batches every generic method initialization a body needs behind one .data flag.
    // The helpers are internal and stay unresolved, but the guard already proves what they do.
    [Test]
    public void RemovesABatchedGenericInitializerGuardWithUnresolvedHelpers()
    {
        var flag = new MemoryOperand(addend: 0x182EB78A8);
        var condition = Local("TEMP");
        var handle = Local("rcx");
        var graph = Method().ControlFlowGraph!;
        var merge = BlockWith(new Instruction(9, OpCode.Return));
        var init = BlockWith(
            new Instruction(2, OpCode.Move, handle, RuntimeClassOf(_app.SystemTypes.SystemObjectType)),
            new Instruction(3, OpCode.CallVoid, new Immediate(0x1802F2810), handle),
            new Instruction(4, OpCode.Move, new MemoryOperand(addend: flag.Addend), new Immediate(1)),
            new Instruction(5, OpCode.Jump, merge));
        var guard = BlockWith(
            new Instruction(0, OpCode.CheckNotEqual, condition, flag, new Immediate(0)),
            new Instruction(1, OpCode.ConditionalJump, merge, condition));
        graph.Blocks.AddRange([guard, init, merge]);
        Connect(graph.EntryBlock, guard);
        Connect(guard, init);
        Connect(guard, merge);
        Connect(init, merge);
        Connect(merge, graph.ExitBlock);

        MetadataInitGuardRemover.Run(graph, 0x135);

        Assert.That(graph.Blocks, Does.Not.Contain(init));
        Assert.That(guard.Successors, Is.EqualTo(new[] { merge }));
    }

    private RuntimeClassTypeAnalysisContext RuntimeClassOf(TypeAnalysisContext type) =>
        new(type, type.DeclaringAssembly);

    private TypeAnalysisContext FindType(string name)
        => _app.Assemblies.Select(assembly => assembly.GetTypeByFullName(name)).First(type => type != null)!;

    private static LocalVariable Local(string name, TypeAnalysisContext? type = null) => new(name, new Register(null, name), type);

    private static LocalVariable Lane(string name, string stackSlot) => new(name, new Register(null, stackSlot));

    private InjectedMethodAnalysisContext Method(TypeAnalysisContext returnType, List<Instruction> instructions,
        params LocalVariable[] locals)
        => new(_app.SystemTypes.SystemObjectType, "Test", returnType, MethodAttributes.Public | MethodAttributes.Static, [])
        {
            ControlFlowGraph = new ISILControlFlowGraph(instructions),
            Locals = [.. locals]
        };

    private MethodAnalysisContext Method() =>
        new InjectedMethodAnalysisContext(_app.SystemTypes.SystemObjectType, "Caller", _app.SystemTypes.SystemVoidType,
            MethodAttributes.Static, [])
        {
            ControlFlowGraph = new ISILControlFlowGraph([]),
        };

    private static Block BlockWith(params Instruction[] instructions)
    {
        var block = new Block { Instructions = [.. instructions] };
        block.CalculateBlockType();
        return block;
    }

    private static void Connect(Block from, Block to)
    {
        from.Successors.Add(to);
        to.Predecessors.Add(from);
    }
}
