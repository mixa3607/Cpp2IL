using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests;

// Structural fixes for value-type layout, staged struct copies and the one-time .data flag
// guards the compiler emits around metadata initialization.
public class BugFixStructsAndEnumeratorsTests
{
    private ApplicationAnalysisContext _app = null!;

    [SetUp]
    public void LoadGame()
    {
        Cpp2IlApi.ResetInternalState();
        _app = TestGameLoader.LoadSimple2022Game();
    }

    // A struct aligns to its most-aligned field, not to its padded size: an 8-byte struct of two
    // Int32s aligns to 4, so a generic field after it starts at 4 and not at 8.
    [Test]
    public void GenericLayoutAlignsAStructFieldToItsWidestField()
    {
        var pair = new GenericInstanceTypeAnalysisContext(
            FindType("Mono.ValueTuple`2"),
            [FindType("System.Int32"), FindType("Interop+Kernel32+FILE_TIME")]);

        var chain = MetadataResolver.FindFieldChain(pair, false, 4);

        Assert.That(chain, Is.Not.Null, "the second field starts right after the four-byte first one");
        Assert.That(chain![^1].Name, Is.EqualTo("Item2"));
    }

    // Win64 spills an 8-byte Vector2 parameter into the shadow space and the body reads its lanes
    // through that copy, so the copy is what names the Interior field.
    [Test]
    public void StagedVector2ParameterLetsItsInteriorFieldResolve()
    {
        var vector2 = FindType("UnityEngine.Vector2");
        var parameter = Local("rcx", vector2);
        var slot = Local("stack_-40", vector2);
        var lane = Lane("lane", "stack_-3C");
        var result = Local("result", _app.SystemTypes.SystemSingleType);
        var read = new Instruction(2, OpCode.Move, result, lane);
        var method = Method(_app.SystemTypes.SystemVoidType,
        [
            new Instruction(0, OpCode.Move, slot, parameter),
            new Instruction(1, OpCode.Nop),
            read,
            new Instruction(3, OpCode.Return),
        ], parameter, slot, lane, result);

        StackStructRecovery.Run(method);

        var field = read.Operands[1] as FieldReference;
        Assert.That(field, Is.Not.Null, "the lane read belongs to the staged copy");
        Assert.That(field!.Local, Is.SameAs(slot));
        Assert.That(field.Field.Name, Is.EqualTo("y"));
    }

    // The compiler batches the metadata initializers a body needs behind one .data flag, and the
    // branch that skips them is the negation of the folded comparison over that flag.
    [Test]
    public void RemovesANegatedDataFlagGuardAroundAnInitializer()
    {
        var flag = new MemoryOperand(addend: 0x182EB5493);
        var loaded = Local("TEMP");
        var tested = Local("TEMP");
        var zeroComparison = Local("ZF");
        var nonzero = Local("TEMP");
        var klass = Local("rcx");
        var graph = Method().ControlFlowGraph!;
        var merge = BlockWith(new Instruction(9, OpCode.Return));
        var init = BlockWith(
            new Instruction(2, OpCode.Move, klass, RuntimeClassOf(_app.SystemTypes.SystemObjectType)),
            new Instruction(3, OpCode.CallVoid, new StringLiteral("il2cpp_runtime_class_init_export"), klass),
            new Instruction(4, OpCode.Move, new MemoryOperand(addend: flag.Addend), new Immediate(1)),
            new Instruction(5, OpCode.Jump, merge));
        var guard = BlockWith(
            new Instruction(0, OpCode.Move, loaded, flag),
            new Instruction(1, OpCode.And, tested, flag, flag),
            new Instruction(2, OpCode.CheckEqual, zeroComparison, tested, new Immediate(0)),
            new Instruction(3, OpCode.Not, nonzero, zeroComparison),
            new Instruction(4, OpCode.ConditionalJump, merge, nonzero));
        init.Instructions.RemoveAt(init.Instructions.Count - 1);
        graph.Blocks.AddRange([guard, init, merge]);
        Connect(graph.EntryBlock, guard);
        Connect(guard, init);
        Connect(guard, merge);
        Connect(init, merge);
        Connect(merge, graph.ExitBlock);

        MetadataInitGuardRemover.Run(graph, 0x135);

        Assert.That(graph.Blocks, Does.Not.Contain(init), "the initializer and its flag store are gone");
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
