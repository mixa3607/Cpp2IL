using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests;

// Enumerators whose body the compiler inlined, the lanes a callee writes through an address,
// field selection between constant offsets, and pointer loops biased into their array.
public class EnumeratorsFieldsAndCallsTests
{
    private ApplicationAnalysisContext _app = null!;

    [SetUp]
    public void LoadGame()
    {
        Cpp2IlApi.ResetInternalState();
        _app = TestGameLoader.LoadSimple2019Game();
    }

    [Test]
    public void InlinedListEnumeratorStagingCopyBecomesGetEnumerator()
    {
        var (listType, enumeratorType, moveNext) = ListEnumerator();
        var list = Local("list", listType);
        var slot = Local("stack_-28", enumeratorType);
        var carrier = Local("rcx");
        var moved = Local("moved", _app.SystemTypes.SystemBooleanType);
        var stage = new Instruction(0, OpCode.Move, slot, list);
        var address = new Instruction(1, OpCode.Move, carrier, new AddressOf(slot));
        var call = new Instruction(2, OpCode.Call, moveNext, moved, carrier);
        var method = Method([stage, address, call, new Instruction(3, OpCode.Return)], list, slot, carrier, moved);

        Assert.That(StackStructRecovery.RecoverInlinedEnumeratorCopies(method), Is.True);

        Assert.That(stage.OpCode, Is.EqualTo(OpCode.Call));
        Assert.That(stage.Operands[0], Is.TypeOf<ConcreteGenericMethodAnalysisContext>());
        Assert.That(((MethodAnalysisContext)stage.Operands[0]!).Name, Is.EqualTo("GetEnumerator"));
        Assert.That(stage.Operands[1], Is.SameAs(slot));
        Assert.That(stage.Operands[2], Is.SameAs(list));
    }

    [Test]
    public void AnOutLaneReadIsRecoveredDespiteItsZeroInitialisation()
    {
        var vector3 = FindType("UnityEngine.Vector3");
        var owner = new InjectedTypeAnalysisContext(vector3.DeclaringAssembly, "Tests", "Writer",
            _app.SystemTypes.SystemObjectType, TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed);
        var setter = new InjectedMethodAnalysisContext(owner, "Set", _app.SystemTypes.SystemVoidType,
            MethodAttributes.Public | MethodAttributes.Static, [new ByRefTypeAnalysisContext(vector3)],
            ["value"], [ParameterAttributes.Out]);
        var slot = Local("stack_-28", vector3);
        var lane = Local("stack_-24");
        var result = Local("result", _app.SystemTypes.SystemSingleType);
        var method = Method([
            new Instruction(0, OpCode.Move, lane, new Immediate(0)),
            new Instruction(1, OpCode.CallVoid, setter, new AddressOf(slot)),
            new Instruction(2, OpCode.Move, result, lane),
            new Instruction(3, OpCode.Return),
        ], slot, lane, result);

        Assert.That(StackStructRecovery.RecoverSubSlotsInSsa(method), Is.True);

        var read = method.ControlFlowGraph!.Instructions.Single(instruction => instruction.Destination == result);
        Assert.That(read.Operands[1], Is.TypeOf<FieldReference>());
        var field = (FieldReference)read.Operands[1];
        Assert.That(field.Local, Is.SameAs(slot));
        Assert.That(field.Field.Name, Is.EqualTo("y"));
    }

    [Test]
    public void AStructImplementedByTheFieldTypeIsAnAcceptedAccessType()
    {
        var int32 = _app.SystemTypes.SystemInt32Type;
        var listType = FindType("System.Collections.Generic.List`1").MakeGenericInstanceType([int32]);
        var listInterface = FindType("System.Collections.Generic.IList`1").MakeGenericInstanceType([int32]);
        var owner = new InjectedTypeAnalysisContext(_app.SystemTypes.SystemObjectType.DeclaringAssembly,
            "Tests", "Holder", _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var field = owner.InjectFieldContext("Items", listType, FieldAttributes.Public);
        field.Offset = 0x10;

        var chain = MetadataResolver.FindFieldChainForAccess(owner, 0x10, listInterface);
        Assert.That(chain, Is.Not.Null);
        Assert.That(chain![^1], Is.SameAs(field));

        Assert.That(MetadataResolver.FindFieldChainForAccess(owner, 0x10, int32), Is.Null);
    }

    [Test]
    public void ASlotReusedForAnotherOutStructGetsItsOwnStorage()
    {
        var quaternion = FindType("UnityEngine.Quaternion");
        var vector3 = FindType("UnityEngine.Vector3");
        var owner = new InjectedTypeAnalysisContext(vector3.DeclaringAssembly, "Tests", "Writer",
            _app.SystemTypes.SystemObjectType, TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed);
        var setter = new InjectedMethodAnalysisContext(owner, "Set", _app.SystemTypes.SystemVoidType,
            MethodAttributes.Public | MethodAttributes.Static, [new ByRefTypeAnalysisContext(quaternion)],
            ["value"], [ParameterAttributes.Out]);
        var slot = Local("stack_-128", vector3);
        var y = Local("stack_-124");
        var z = Local("stack_-120");
        var w = Local("stack_-11C");
        var yValue = Local("yValue", _app.SystemTypes.SystemSingleType);
        var zValue = Local("zValue", _app.SystemTypes.SystemSingleType);
        var wValue = Local("wValue", _app.SystemTypes.SystemSingleType);
        var call = new Instruction(0, OpCode.CallVoid, setter, new AddressOf(slot));
        var method = Method([
            call,
            new Instruction(1, OpCode.Move, yValue, y),
            new Instruction(2, OpCode.Move, zValue, z),
            new Instruction(3, OpCode.Move, wValue, w),
            new Instruction(4, OpCode.Return),
        ], slot, y, z, w, yValue, zValue, wValue);

        StackStructRecovery.Run(method);

        Assert.That(call.Operands[1], Is.TypeOf<AddressOf>());
        var storage = (LocalVariable)((AddressOf)call.Operands[1]).Target;
        Assert.That(storage, Is.Not.SameAs(slot));
        Assert.That(storage.Type, Is.SameAs(quaternion));

        Assert.That(Fields(method, yValue), Is.EqualTo(new[] { "y" }));
        Assert.That(Fields(method, zValue), Is.EqualTo(new[] { "z" }));
        Assert.That(Fields(method, wValue), Is.EqualTo(new[] { "w" }));
        foreach (var value in new[] { yValue, zValue, wValue })
            Assert.That(((FieldReference)method.ControlFlowGraph!.Instructions.Single(i => i.Destination == value).Operands[1]).Local,
                Is.SameAs(storage));
    }

    [Test]
    public void ABiasedPointerLoopKeepsANegativeDisplacementAsAnElement()
    {
        var elementType = FindType("UnityEngine.Transform");
        var array = Local("array", new SzArrayTypeAnalysisContext(elementType));
        var cursor = Local("cursor");
        var previous = Local("previous", elementType);
        var current = Local("current", elementType);
        var stride = _app.Binary.PointerSizeBytes;
        var initializer = new Instruction(0, OpCode.Add, cursor, array,
            new Immediate(4L * stride + 2L * stride));
        var loadPrevious = new Instruction(1, OpCode.Move, previous, new MemoryOperand(cursor, addend: -stride));
        var loadCurrent = new Instruction(2, OpCode.Move, current, new MemoryOperand(cursor));
        var step = new Instruction(3, OpCode.Add, cursor, cursor, new Immediate(stride));
        var method = Method([initializer, loadPrevious, loadCurrent, step, new Instruction(4, OpCode.Return)],
            array, cursor, previous, current);

        ArrayRecovery.Run(method);

        Assert.That(initializer.OpCode, Is.EqualTo(OpCode.Move));
        Assert.That(((Immediate)initializer.Operands[1]).Value, Is.EqualTo(2));
        Assert.That(((Immediate)step.Operands[2]).Value, Is.EqualTo(1));

        var currentAccess = (ArrayAccess)loadCurrent.Operands[1];
        Assert.That(currentAccess.Array, Is.SameAs(((ArrayAccess)loadPrevious.Operands[1]).Array));
        Assert.That(method.ControlFlowGraph!.Instructions.Single(instruction => instruction.Destination == currentAccess.Array)
            .Operands[1], Is.SameAs(array));
        Assert.That(currentAccess.Index, Is.SameAs(cursor));

        var previousAccess = (ArrayAccess)loadPrevious.Operands[1];
        var index = (LocalVariable)previousAccess.Index;
        var offset = method.ControlFlowGraph!.Instructions.Single(instruction => instruction.Destination == index);
        Assert.That(offset.Operands[1], Is.SameAs(cursor));
        Assert.That(((Immediate)offset.Operands[2]).Value, Is.EqualTo(-1));
    }

    [Test]
    public void AnUnrelatedArrayLoadInTheJoinDoesNotHideTheSelectedField()
    {
        var obj = _app.SystemTypes.SystemObjectType;
        var owner = new InjectedTypeAnalysisContext(obj.DeclaringAssembly, "Tests", "Emitter", obj, TypeAttributes.Public);
        var first = owner.InjectFieldContext("Night", _app.SystemTypes.SystemStringType, FieldAttributes.Public);
        first.Offset = 0x28;
        var second = owner.InjectFieldContext("Day", _app.SystemTypes.SystemStringType, FieldAttributes.Public);
        second.Offset = 0x30;
        var receiver = Local("receiver", owner);
        var offset = Local("offset");
        var flag = Local("flag", _app.SystemTypes.SystemBooleanType);
        var array = Local("array", new SzArrayTypeAnalysisContext(obj));
        var counter = Local("counter", _app.SystemTypes.SystemInt32Type);
        var loaded = Local("loaded", obj);
        var result = Local("result");
        var load = new Instruction(4, OpCode.Move, result, new MemoryOperand(offset, receiver, scale: 1));
        var right = new Instruction(3, OpCode.Move, offset, new Immediate(second.Offset));
        var method = Method([
            new(0, OpCode.ConditionalJump, right, flag),
            new(1, OpCode.Move, offset, new Immediate(first.Offset)),
            new(2, OpCode.Jump, load),
            right,
            new(-1, OpCode.Move, loaded, new MemoryOperand(array, counter, 8, 4 * _app.Binary.PointerSizeBytes)),
            load,
            new(5, OpCode.Return),
        ], receiver, offset, flag, array, counter, loaded, result);

        var join = method.ControlFlowGraph!.FindBlockByInstruction(load)!;
        var inputs = new List<IOperand>();
        foreach (var predecessor in join.Predecessors)
        {
            var assignment = predecessor.Instructions.Single(i => i.Destination == offset);
            var constant = Local($"constant{predecessor.ID}");
            var arm = Local($"arm{predecessor.ID}");
            predecessor.Instructions.Insert(predecessor.Instructions.IndexOf(assignment),
                new Instruction(-1, OpCode.Move, constant, assignment.Operands[1]));
            assignment.SetOperands(arm, constant);
            inputs.Add(arm);
        }
        join.Instructions.Insert(0, new Instruction(-1, OpCode.Phi, [offset, .. inputs]));

        Assert.That(MetadataResolver.ResolveConditionalFieldLoads(method, inSsa: true), Is.True);

        var selected = (LocalVariable)load.Operands[1];
        var phi = method.ControlFlowGraph.Instructions.Single(instruction =>
            instruction.OpCode == OpCode.Phi && instruction.Destination == selected);
        Assert.That(phi.Destination, Is.SameAs(selected));
        Assert.That(phi.Operands.OfType<FieldReference>().Select(field => field.Field),
            Is.EquivalentTo(new[] { first, second }));
    }

    private static string[] Fields(MethodAnalysisContext method, LocalVariable destination) =>
        method.ControlFlowGraph!.Instructions.Single(instruction => instruction.Destination == destination)
            .Operands[1] is FieldReference field
            ? [field.Field.Name]
            : [];

    private (TypeAnalysisContext List, TypeAnalysisContext Enumerator, MethodAnalysisContext MoveNext) ListEnumerator()
    {
        var int32 = _app.SystemTypes.SystemInt32Type;
        var definition = FindType("System.Collections.Generic.List`1");
        var listType = definition.MakeGenericInstanceType([int32]);
        var getEnumerator = new ConcreteGenericMethodAnalysisContext(
            definition.Methods.Single(method => method.Name == "GetEnumerator"), [int32], []);
        var enumerator = (GenericInstanceTypeAnalysisContext)getEnumerator.ReturnType;
        var moveNext = new ConcreteGenericMethodAnalysisContext(
            enumerator.GenericType.Methods.Single(method => method.Name == "MoveNext"), enumerator.GenericArguments, []);
        return (listType, enumerator, moveNext);
    }

    private TypeAnalysisContext FindType(string name)
        => _app.Assemblies.Select(assembly => assembly.GetTypeByFullName(name)).First(type => type != null)!;

    private static LocalVariable Local(string name, TypeAnalysisContext? type = null) => new(name, new Register(null, name), type);

    private InjectedMethodAnalysisContext Method(List<Instruction> instructions, params LocalVariable[] locals)
        => new(_app.SystemTypes.SystemObjectType, "Test", _app.SystemTypes.SystemVoidType,
            MethodAttributes.Public | MethodAttributes.Static, [])
        {
            ControlFlowGraph = new ISILControlFlowGraph(instructions),
            Locals = [.. locals]
        };
}
