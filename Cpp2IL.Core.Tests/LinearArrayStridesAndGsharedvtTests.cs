using System.Linq;
using System.Collections.Generic;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests;

public class LinearArrayStridesAndGsharedvtTests
{
    private ApplicationAnalysisContext _app = null!;

    [SetUp]
    public void LoadGame()
    {
        Cpp2IlApi.ResetInternalState();
        _app = TestGameLoader.LoadSimple2019Game();
    }

    // MSVC turns a 24-byte struct stride into `lea rax, [i + i*2]` plus a `*8` index scale, so the
    // element index is only visible as a linear form over the address expression.
    [Test]
    public void LinearFormOfThreeTimesAnIndexNamesTheElement()
    {
        var element = FindType("UnityEngine.Bounds");
        var array = Local("array", new SzArrayTypeAnalysisContext(element));
        var index = Local("index", _app.SystemTypes.SystemInt32Type);
        var doubled = Local("doubled", _app.SystemTypes.SystemInt32Type);
        var tripled = Local("tripled", _app.SystemTypes.SystemInt32Type);
        var value = Local("value", element);
        var load = new Instruction(3, OpCode.Move, value,
            new MemoryOperand(array, tripled, 4 * _app.Binary.PointerSizeBytes, 8));
        var method = Method(_app.SystemTypes.SystemVoidType,
        [
            new(0, OpCode.Multiply, doubled, index, new Immediate(2)),
            new(1, OpCode.Add, tripled, index, doubled),
            load,
            new(4, OpCode.Return),
        ], array, index, doubled, tripled, value);

        ArrayRecovery.Run(method);

        var access = (ArrayAccess)load.Operands[1];
        Assert.That(access.Array, Is.SameAs(array));
        Assert.That(access.Index, Is.SameAs(index));
    }

    // The data offset is folded into the index arithmetic: `[array + 8 + (2*i + 4) * 8]` is the
    // field at +8 of the element `i`, not element `2*i + 4`.
    [Test]
    public void FoldedBiasKeepsTheElementAndNamesTheInteriorField()
    {
        var element = FindType("UnityEngine.Vector4");
        var array = Local("array", new SzArrayTypeAnalysisContext(element));
        var index = Local("index", _app.SystemTypes.SystemInt32Type);
        var biased = Local("biased", _app.SystemTypes.SystemInt32Type);
        var doubled = Local("doubled", _app.SystemTypes.SystemInt32Type);
        var value = Local("value", _app.SystemTypes.SystemSingleType);
        var load = new Instruction(4, OpCode.Move, value, new MemoryOperand(array, doubled, 8, 8));
        var method = Method(_app.SystemTypes.SystemVoidType,
        [
            new(0, OpCode.Add, biased, index, new Immediate(2)),
            new(1, OpCode.Add, doubled, biased, biased),
            load,
            new(5, OpCode.Return),
        ], array, index, biased, doubled, value);

        ArrayRecovery.Run(method);

        var reference = (FieldReference)load.Operands[1];
        Assert.That(reference.Field.Offset, Is.EqualTo(8));
        var access = (ArrayAccess)((AddressOf)method.ControlFlowGraph!.Instructions
            .Single(instruction => instruction.Destination == reference.Local).Operands[1]).Target;
        Assert.That(access.Array, Is.SameAs(array));
        Assert.That(access.Index, Is.SameAs(index));
    }

    // A switch that stores one byte offset per arm is a constant element selector, so the arms
    // become the element indices themselves.
    [Test]
    public void SwitchSelectedByteOffsetsBecomeElementIndices()
    {
        var element = FindType("UnityEngine.Transform");
        var array = Local("array", new SzArrayTypeAnalysisContext(element));
        var cursor = Local("cursor", _app.SystemTypes.SystemInt32Type);
        var flag = Local("flag", _app.SystemTypes.SystemBooleanType);
        var value = Local("value", element);
        var dataOffset = 4 * _app.Binary.PointerSizeBytes;
        var load = new Instruction(3, OpCode.Move, value, new MemoryOperand(array, cursor, scale: 1));
        var first = new Instruction(-1, OpCode.Move, cursor, new Immediate(dataOffset + 8));
        var second = new Instruction(2, OpCode.Move, cursor, new Immediate(dataOffset + 16));
        var method = Method(_app.SystemTypes.SystemVoidType,
        [
            first,
            new(0, OpCode.ConditionalJump, second, flag),
            new(1, OpCode.Jump, load),
            second,
            load,
            new(4, OpCode.Return),
        ], array, cursor, flag, value);

        ArrayRecovery.Run(method);

        var access = (ArrayAccess)load.Operands[1];
        Assert.That(access.Array, Is.SameAs(array));
        Assert.That(access.Index, Is.SameAs(cursor));
        Assert.That(((Immediate)first.Operands[1]).Value, Is.EqualTo(1));
        Assert.That(((Immediate)second.Operands[1]).Value, Is.EqualTo(2));
    }

    [Test]
    public void StructElementLoadIntoAnUntypedTemporaryIsTheElement()
    {
        var element = FindType("UnityEngine.Bounds");
        var array = Local("array", new SzArrayTypeAnalysisContext(element));
        var index = Local("index", _app.SystemTypes.SystemInt32Type);
        var scaled = Local("scaled", _app.SystemTypes.SystemInt32Type);
        var item = Local("item");
        var load = new Instruction(2, OpCode.Move, item, new MemoryOperand(array, scaled, 4 * _app.Binary.PointerSizeBytes, 8));
        var method = Method(_app.SystemTypes.SystemVoidType,
        [
            new(0, OpCode.Multiply, scaled, index, new Immediate(3)),
            load,
            new(3, OpCode.Return),
        ], array, index, scaled, item);

        ArrayRecovery.Run(method);

        var access = (ArrayAccess)load.Operands[1];
        Assert.That(access.Index, Is.SameAs(index));
        Assert.That(item.Type, Is.SameAs(element));
    }

    // A shared element read is typed with the array's element type, which names the value more
    // precisely than the base class the result was seeded with.
    [Test]
    public void ArrayElementReadRefinesASupertypeToTheElementType()
    {
        var component = FindType("UnityEngine.Component");
        var routePoint = new InjectedTypeAnalysisContext(component.DeclaringAssembly, "Tests", "RoutePoint", component,
            TypeAttributes.Public);
        var array = Local("array", new SzArrayTypeAnalysisContext(routePoint));
        var index = Local("index", _app.SystemTypes.SystemInt32Type);
        var item = Local("item", component);
        var load = new Instruction(1, OpCode.Move, item, new MemoryOperand(array, index, 4 * _app.Binary.PointerSizeBytes, 8));
        var method = Method(_app.SystemTypes.SystemVoidType,
        [
            new(0, OpCode.Nop),
            load,
            new(2, OpCode.Return),
        ], array, index, item);

        ArrayRecovery.Run(method);

        Assert.That(item.Type, Is.SameAs(routePoint));
    }

    // A shared generic body cannot name its instantiation's delegate invoke, so it dispatches
    // through the MethodInfo's invoker with pointers to copies of its own arguments. The body only
    // forwards those arguments, so the managed call names the parameters themselves.
    [Test]
    public void SharedGenericInvokerForwardsTheBodysOwnParameters()
    {
        var stringType = _app.SystemTypes.SystemStringType;
        var action = new GenericInstanceTypeAnalysisContext(FindType("System.Action`1"), [stringType]);
        var invoke = new ConcreteGenericMethodAnalysisContext(
            action.GenericType.Methods.Single(method => method.Name == "Invoke"), action.GenericArguments, []);
        var methodInfo = new RuntimeMethodInfoAnalysisContext(invoke, action.DeclaringAssembly);

        var receiver = new Register(null, "rcx");
        var argument = new Register(null, "r8");
        var info = new Register(null, "rdx");
        var target = new Register(null, "rax");
        var result = new Register(null, "r10");
        var loadInvoker = new Instruction(0, OpCode.Move, target, new MemoryOperand(info, addend: 2 * _app.Binary.PointerSizeBytes));
        var call = new Instruction(1, OpCode.IndirectCall, target, result, methodInfo, receiver, argument,
            new AddressOf(new Register(null, "r9")));
        var method = new InjectedMethodAnalysisContext(_app.SystemTypes.SystemObjectType, "NullSafeInvoke",
            _app.SystemTypes.SystemVoidType, MethodAttributes.Public | MethodAttributes.Static, [action, stringType])
        {
            ControlFlowGraph = new ISILControlFlowGraph([loadInvoker, call, new Instruction(2, OpCode.Return)]),
            ParameterOperands = [receiver, argument],
        };

        LocalVariables.CreateAll(method);
        var receiverLocal = method.ParameterLocals[0];
        var argumentLocal = method.ParameterLocals[1];
        receiverLocal.Type = invoke.DeclaringType;
        argumentLocal.Type = invoke.Parameters[0].ParameterType;
        method.Locals.Single(local => local.Register.Name == "rdx").Type = methodInfo;

        DelegateInvokeRecovery.Run(method);

        Assert.That(call.OpCode, Is.EqualTo(OpCode.CallVoid));
        Assert.That(call.Operands[0], Is.InstanceOf<MethodAnalysisContext>());
        Assert.That(((MethodAnalysisContext)call.Operands[0]).Name, Is.EqualTo("Invoke"));
        Assert.That(call.Operands[1], Is.SameAs(receiverLocal));
        Assert.That(call.Operands[2], Is.SameAs(argumentLocal));
    }

    // A join whose arms each select a fixed element offset is one indexed element read.
    [Test]
    public void ConditionalArrayElementSelectionUsesEachArmsConstantOffset()
    {
        var element = FindType("UnityEngine.Transform");
        var array = Local("array", new SzArrayTypeAnalysisContext(element));
        var offset = Local("offset", _app.SystemTypes.SystemInt32Type);
        var flag = Local("flag", _app.SystemTypes.SystemBooleanType);
        var result = Local("result", element);
        var load = new Instruction(4, OpCode.Move, result, new MemoryOperand(array, offset, scale: 1));
        var first = new Instruction(1, OpCode.Move, offset, new Immediate(4 * _app.Binary.PointerSizeBytes + 8));
        var second = new Instruction(3, OpCode.Move, offset, new Immediate(4 * _app.Binary.PointerSizeBytes + 16));
        var method = Method(_app.SystemTypes.SystemVoidType,
        [
            new(0, OpCode.ConditionalJump, second, flag),
            first,
            new(2, OpCode.Jump, load),
            second,
            load,
            new(5, OpCode.Return),
        ], array, offset, flag, result);

        MetadataResolver.ResolveFieldOffsets(method, includeNested: true);

        Assert.That(load.Operands[1], Is.TypeOf<LocalVariable>());
        var selected = (LocalVariable)load.Operands[1];
        Assert.That(selected.Type, Is.SameAs(element));
        var block = method.ControlFlowGraph!.FindBlockByInstruction(load)!;
        Assert.That(block.Predecessors.Select(predecessor =>
            predecessor.Instructions.Single(instruction => instruction.Destination == selected)), Has.All.Matches<Instruction>(
            instruction => instruction.Operands[1] is ArrayAccess { Index: Immediate }));
    }

    private InjectedTypeAnalysisContext InjectStruct(string name, params int[] fieldOffsets)
    {
        var owner = new InjectedTypeAnalysisContext(_app.SystemTypes.SystemObjectType.DeclaringAssembly, "Tests", name,
            _app.SystemTypes.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.SequentialLayout);
        for (var i = 0; i < fieldOffsets.Length; i++)
            owner.InjectFieldContext($"Field{i}", _app.SystemTypes.SystemInt64Type, FieldAttributes.Public).Offset = fieldOffsets[i];
        return owner;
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
