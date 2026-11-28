using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests;

public class EnumeratorsAndSteppedArraysTests
{
    private ApplicationAnalysisContext _app = null!;

    [SetUp]
    public void LoadGame()
    {
        Cpp2IlApi.ResetInternalState();
        _app = TestGameLoader.LoadSimple2019Game();
    }

    [TestCase(false)]
    [TestCase(true)]
    public void EnumeratorInteriorFeedsADereferenceUnlessTheStackSlotWasWritten(bool independentWrite)
    {
        var owner = new InjectedTypeAnalysisContext(_app.SystemTypes.SystemObjectType.DeclaringAssembly, "Tests", "Item",
            _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var count = owner.InjectFieldContext("Count", _app.SystemTypes.SystemInt32Type, FieldAttributes.Public);
        count.Offset = 0x20;
        var dictionary = FindType("System.Collections.Generic.Dictionary`2");
        var getEnumerator = new ConcreteGenericMethodAnalysisContext(dictionary.Methods.Single(m => m.Name == "GetEnumerator"),
            [_app.SystemTypes.SystemInt32Type, owner], []);
        var enumerator = (GenericInstanceTypeAnalysisContext)getEnumerator.ReturnType;
        var moveNext = new ConcreteGenericMethodAnalysisContext(enumerator.GenericType.Methods.Single(m => m.Name == "MoveNext"),
            enumerator.GenericArguments, []);
        var slot = Local("stack_-40", enumerator);
        var raw = Local("stack_-28");
        var result = Local("result", _app.SystemTypes.SystemInt32Type);
        var read = new Instruction(2, OpCode.Move, result, new MemoryOperand(raw, addend: 0x20));
        var method = Method(result.Type!,
        [
            independentWrite ? new Instruction(0, OpCode.Move, raw, new Immediate(0)) : new Instruction(0, OpCode.Nop),
            new Instruction(1, OpCode.Call, moveNext, Local("moved", _app.SystemTypes.SystemBooleanType), new AddressOf(slot)),
            read,
            new Instruction(3, OpCode.Return, result),
        ], slot, raw, result);

        StackStructRecovery.Run(method);
        MetadataResolver.ResolveFieldOffsets(method, includeNested: true);

        if (independentWrite)
        {
            Assert.That(read.Operands[1], Is.TypeOf<MemoryOperand>());
            return;
        }

        var outer = (FieldReference)read.Operands[1];
        var load = method.ControlFlowGraph!.Instructions.Single(instruction => instruction.Destination == outer.Local);
        var current = (FieldReference)load.Operands[1];
        Assert.That(outer.Field, Is.SameAs(count));
        Assert.That(current.Local, Is.SameAs(slot));
        Assert.That(current.Chain.Select(field => field.Name.TrimStart('_')), Is.EqualTo(new[] { "current", "value" }));
    }

    [Test]
    public void DirectWin64HiddenResultIsWrittenIntoTheUsedStackSlot()
    {
        var getter = FindType("UnityEngine.Transform").Methods.Single(method => method.Name == "get_position");
        var slot = new Register(null, "stack_-30");
        var address = new Instruction(0, OpCode.Move, new Register(null, "rcx"), new AddressOf(slot));
        var call = new Instruction(1, OpCode.Call, new Immediate((long)getter.UnderlyingPointer), new Register(null, "rax"), new Register(null, "rdx"));
        var read = new Instruction(2, OpCode.Return, slot);
        var method = Method(getter.ReturnType, [address, call, read]);

        LocalVariables.CreateAll(method);
        call.SetOperand(0, getter);
        DeadCodeEliminator.Run(method);
        StackStructRecovery.Run(method);

        Assert.That(call.Destination, Is.SameAs(read.Operands[0]));
        Assert.That(((LocalVariable)call.Destination!).Type, Is.EqualTo(getter.ReturnType));
    }

    [Test]
    public void TakingTheAddressOfASavedReceiverStillKeepsItsValue()
    {
        var type = FindType("UnityEngine.Transform");
        var receiver = new Register(null, "rcx");
        var saved = new Register(null, "stack_8", 1);
        var addressed = saved.Copy(version: 2);
        var spill = new Instruction(0, OpCode.Move, saved, receiver);
        var takeAddress = new Instruction(1, OpCode.Move, new Register(null, "rdx"), new AddressOf(addressed));
        var read = new Instruction(2, OpCode.Return, addressed);
        var method = new InjectedMethodAnalysisContext(type, "Test", type, MethodAttributes.Public, [])
        {
            ControlFlowGraph = new ISILControlFlowGraph([spill, takeAddress, read]),
            ParameterOperands = [receiver],
        };

        LocalVariables.CreateAll(method);
        var initialize = method.ControlFlowGraph.Instructions.Single(i => i.Destination == read.Operands[0]);

        Assert.That(initialize.Operands[1], Is.SameAs(spill.Destination));
    }

    [TestCase(false)]
    [TestCase(true)]
    public void PointerLoopOnlyBecomesManagedIndexWhenThePointerDoesNotEscape(bool escape)
    {
        var elementType = FindType("UnityEngine.Transform");
        var array = Local("array", new SzArrayTypeAnalysisContext(elementType));
        var cursor = Local("cursor");
        var item = Local("item", _app.SystemTypes.SystemObjectType);
        var done = Local("done", _app.SystemTypes.SystemBooleanType);
        var stride = _app.Binary.PointerSizeBytes;
        var initializer = new Instruction(0, OpCode.Add, cursor, array, new Immediate(4 * stride));
        var exit = escape ? new Instruction(4, OpCode.Return, cursor) : new Instruction(4, OpCode.Return);
        var header = new Instruction(1, OpCode.ConditionalJump, exit, done);
        var load = new Instruction(2, OpCode.Move, item, new MemoryOperand(cursor));
        var step = new Instruction(3, OpCode.Add, cursor, cursor, new Immediate(stride));
        var method = Method(_app.SystemTypes.SystemVoidType,
            [initializer, header, load, step, new Instruction(5, OpCode.Jump, header), exit],
            array, cursor, item, done);

        ArrayRecovery.Run(method);

        if (escape)
        {
            Assert.That(initializer.OpCode, Is.EqualTo(OpCode.Add));
            Assert.That(load.Operands[1], Is.TypeOf<MemoryOperand>());
            return;
        }

        var access = (ArrayAccess)load.Operands[1];
        Assert.That(access.Index, Is.SameAs(cursor));
        Assert.That(method.ControlFlowGraph!.Instructions.Single(i => i.Destination == access.Array).Operands[1], Is.SameAs(array));
        Assert.That(initializer.OpCode, Is.EqualTo(OpCode.Move));
        Assert.That(((Immediate)step.Operands[2]).Value, Is.EqualTo(1));
        Assert.That(item.Type, Is.EqualTo(elementType));
    }

    [Test]
    public void WholeStructArrayStoreUsesTheUnscaledIndex()
    {
        var element = FindType("UnityEngine.Vector3");
        var array = Local("array", new SzArrayTypeAnalysisContext(element));
        var index = Local("index", _app.SystemTypes.SystemInt32Type);
        var scaled = Local("scaled");
        var value = Local("vector", element);
        var store = new Instruction(1, OpCode.Move,
            new MemoryOperand(array, scaled, 4 * _app.Binary.PointerSizeBytes, 4), value);
        var method = Method(_app.SystemTypes.SystemVoidType,
        [
            new Instruction(0, OpCode.Multiply, scaled, index, new Immediate(3)),
            store,
            new Instruction(2, OpCode.Return),
        ], array, index, scaled, value);

        ArrayRecovery.Run(method);

        var access = (ArrayAccess)store.Operands[0];
        Assert.That(access.Array, Is.SameAs(array));
        Assert.That(access.Index, Is.SameAs(index));
    }

    [Test]
    public void PointerLoopReusesAnExistingLockstepCounter()
    {
        var array = Local("array", new SzArrayTypeAnalysisContext(_app.SystemTypes.SystemObjectType));
        var pointer = Local("pointer");
        var counter = Local("counter", _app.SystemTypes.SystemInt32Type);
        var item = Local("item");
        var done = Local("done", _app.SystemTypes.SystemBooleanType);
        var stride = _app.Binary.PointerSizeBytes;
        var initializer = new Instruction(0, OpCode.Add, pointer, array, new Immediate(4 * stride));
        var exit = new Instruction(7, OpCode.Return);
        var header = new Instruction(2, OpCode.ConditionalJump, exit, done);
        var load = new Instruction(3, OpCode.Move, item, new MemoryOperand(pointer));
        var step = new Instruction(5, OpCode.Add, pointer, pointer, new Immediate(stride));
        var method = Method(_app.SystemTypes.SystemVoidType,
        [
            initializer,
            new Instruction(1, OpCode.Move, counter, new Immediate(0)),
            header,
            load,
            new Instruction(4, OpCode.Add, counter, counter, new Immediate(1)),
            step,
            new Instruction(6, OpCode.Jump, header),
            exit,
        ], array, pointer, counter, item, done);

        ArrayRecovery.Run(method);

        Assert.That(((ArrayAccess)load.Operands[1]).Index, Is.SameAs(counter));
        Assert.That(initializer.OpCode, Is.EqualTo(OpCode.Nop));
        Assert.That(step.OpCode, Is.EqualTo(OpCode.Nop));
    }

    [Test]
    public void ProvenBoxedStructFieldCanBePassedDirectlyToAManagedCall()
    {
        var pair = new GenericInstanceTypeAnalysisContext(FindType("System.Collections.Generic.KeyValuePair`2"),
            [_app.SystemTypes.SystemStringType, _app.SystemTypes.SystemInt32Type]);
        var sink = FindType("System.GC").Methods.Single(method => method.Name == "KeepAlive");
        var boxed = Local("boxed", _app.SystemTypes.SystemObjectType);
        var actualClass = Local("actualClass", new RuntimeClassTypeAnalysisContext(boxed.Type!, pair.DeclaringAssembly));
        var expectedClass = Local("expectedClass", new RuntimeClassTypeAnalysisContext(pair, pair.DeclaringAssembly));
        var condition = Local("condition", _app.SystemTypes.SystemBooleanType);
        var failure = new Instruction(5, OpCode.Throw, FindType("System.InvalidCastException"));
        var call = new Instruction(3, OpCode.CallVoid, sink, new MemoryOperand(boxed, addend: 0x10));
        var method = Method(_app.SystemTypes.SystemVoidType,
        [
            new Instruction(0, OpCode.Move, actualClass, new MemoryOperand(boxed)),
            new Instruction(1, OpCode.CheckNotEqual, condition,
                new MemoryOperand(actualClass, addend: 0x40), new MemoryOperand(expectedClass, addend: 0x40)),
            new Instruction(2, OpCode.ConditionalJump, failure, condition),
            call,
            new Instruction(4, OpCode.Return),
            failure,
        ], boxed, actualClass, expectedClass, condition);

        UnboxRecovery.Run(method);

        var unbox = method.ControlFlowGraph!.Instructions.Single(instruction => instruction.OpCode == OpCode.Unbox);
        var key = (FieldReference)call.Operands[1];
        Assert.That(key.Local, Is.SameAs(unbox.Operands[0]));
        Assert.That(key.Field.FieldType.FullName, Is.EqualTo("System.String"));
    }

    private TypeAnalysisContext FindType(string name)
        => _app.Assemblies.Select(assembly => assembly.GetTypeByFullName(name)).First(type => type != null)!;

    private static LocalVariable Local(string name, TypeAnalysisContext? type = null) => new(name, new Register(null, name), type);

    private InjectedMethodAnalysisContext Method(TypeAnalysisContext returnType, List<Instruction> instructions, params LocalVariable[] locals)
        => new(_app.SystemTypes.SystemObjectType, "Test", returnType, MethodAttributes.Public | MethodAttributes.Static, [])
        {
            ControlFlowGraph = new ISILControlFlowGraph(instructions),
            Locals = [.. locals]
        };
}
