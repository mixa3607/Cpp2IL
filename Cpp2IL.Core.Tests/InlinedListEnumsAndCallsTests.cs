using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests;

public class InlinedListEnumsAndCallsTests
{
    private ApplicationAnalysisContext _app = null!;

    [SetUp]
    public void SetUp()
    {
        Cpp2IlApi.ResetInternalState();
        _app = TestGameLoader.LoadSimple2022Game();
    }

    [Test]
    public void AddressingAStagedSlotBindsTheValueTheBlockStored()
    {
        var listType = FindType("System.Collections.Generic.List`1").MakeGenericInstanceType([_app.SystemTypes.SystemInt32Type]);
        var stored = Stack("stack_-40", 1);
        var addressed = Stack("stack_-40", 2);
        var collection = Local("rcx", listType);
        var carrier = Local("rax");
        var version = Local("rdx");
        var read = new Instruction(2, OpCode.Move, version, new MemoryOperand(addressed, addend: 0x1C));
        var method = Method(_app.SystemTypes.SystemInt32Type,
        [
            new Instruction(0, OpCode.Move, stored, collection),
            new Instruction(1, OpCode.Move, carrier, new AddressOf(addressed)),
            read,
            new Instruction(3, OpCode.Return, version),
        ], collection, carrier, version);

        StackStructRecovery.CaptureStackCopies(method);
        LocalVariables.PropagateTypesSweep(method);
        MetadataResolver.ResolveFieldOffsets(method, includeNested: true);

        Assert.That(method.ControlFlowGraph!.Instructions.Single(i => i.Destination == addressed).Operands[1], Is.SameAs(stored));
        var field = (FieldReference)read.Operands[1];
        Assert.That(field.Local, Is.SameAs(addressed));
        Assert.That(field.Field.Name, Is.EqualTo("_version"));
        Assert.That(field.Field.FieldType, Is.SameAs(_app.SystemTypes.SystemInt32Type));
    }

    [Test]
    public void AddressingASlotThatOnlyEscapesToACalleeKeepsItsRawMemoryAccess()
    {
        var listType = FindType("System.Collections.Generic.List`1").MakeGenericInstanceType([_app.SystemTypes.SystemInt32Type]);
        var stored = Stack("stack_-40", 1);
        var addressed = Stack("stack_-40", 2);
        var collection = Local("rcx", listType);
        var carrier = Local("rax");
        var version = Local("rdx");
        var sink = FindType("System.GC").Methods.Single(m => m.Name == "KeepAlive");
        var read = new Instruction(3, OpCode.Move, version, new MemoryOperand(addressed, addend: 0x1C));
        var method = Method(_app.SystemTypes.SystemInt32Type,
        [
            new Instruction(0, OpCode.Move, stored, collection),
            new Instruction(1, OpCode.Move, carrier, new AddressOf(addressed)),
            new Instruction(2, OpCode.CallVoid, sink, carrier),
            read,
            new Instruction(4, OpCode.Return, version),
        ], collection, carrier, version);

        StackStructRecovery.CaptureStackCopies(method);

        Assert.That(method.ControlFlowGraph!.Instructions.Any(i => i.Destination == addressed), Is.False);
        Assert.That(read.Operands[1], Is.TypeOf<MemoryOperand>());
    }

    [Test]
    public void InteriorLanesOfAStagedCopyCarryTheCounter()
    {
        var counter = Local("rcx", _app.SystemTypes.SystemInt32Type);
        var packed = Local("xmm0");
        var source = Stack("stack_-40", 1);
        var sourceCounter = Stack("stack_-38", 1);
        var target = Stack("stack_-28", 1);
        var copiedCounter = Stack("stack_-20", -1);
        var copiedVersion = Stack("stack_-1C", -1);
        var equal = Local("zf", _app.SystemTypes.SystemBooleanType);
        var method = Method(_app.SystemTypes.SystemVoidType,
        [
            new Instruction(0, OpCode.Move, counter, new Immediate(0)),
            new Instruction(1, OpCode.Move, sourceCounter, counter),
            new Instruction(2, OpCode.Move, packed, source),
            new Instruction(3, OpCode.Move, target, packed),
            new Instruction(4, OpCode.CheckEqual, equal, copiedVersion, copiedCounter),
            new Instruction(5, OpCode.Return),
        ], counter, packed, source, sourceCounter, target, copiedCounter, copiedVersion, equal);

        StackStructRecovery.CaptureStackCopies(method);
        LocalVariables.PropagateTypesSweep(method);

        Assert.That(method.ControlFlowGraph!.Instructions.Single(i => i.Destination == copiedCounter).Operands[1], Is.SameAs(sourceCounter));
        Assert.That(copiedCounter.Type, Is.SameAs(_app.SystemTypes.SystemInt32Type));
    }

    [Test]
    public void GenericParameterThatOnlyAppearsInTheReturnTypeIsBoundByTheConsumer()
    {
        // List<T>.ToArray() mentions its element type only in the return type.
        var toArray = FindType("System.Collections.Generic.List`1").Methods.Single(m => m.Name == "ToArray");
        var shared = new InjectedTypeAnalysisContext(_app.SystemTypes.SystemObjectType.DeclaringAssembly,
            "Unity.IL2CPP.Metadata", "__Il2CppFullySharedGenericType", _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var sharedInstance = new ConcreteGenericMethodAnalysisContext(toArray, [shared], []);
        var stringArray = new SzArrayTypeAnalysisContext(_app.SystemTypes.SystemStringType);
        var result = Local("rax", stringArray);
        var call = new Instruction(0, OpCode.Call, sharedInstance, result, Local("rcx", sharedInstance.DeclaringType));
        var caller = Caller([call, new Instruction(1, OpCode.Return, result)]);

        Assert.That(MetadataResolver.ResolveCallsViaMethodInfo(caller), Is.True);

        var refined = (ConcreteGenericMethodAnalysisContext)call.Operands[0];
        Assert.That(refined.TypeGenericParameters[0], Is.SameAs(_app.SystemTypes.SystemStringType));
        Assert.That(result.Type, Is.SameAs(stringArray));
    }

    [TestCase(true)]
    [TestCase(false)]
    public void AMergedTailJumpBecomesACallInEveryPredecessor(bool differentTargets)
    {
        var owner = _app.SystemTypes.SystemObjectType;
        var intType = _app.SystemTypes.SystemInt32Type;
        var first = new InjectedMethodAnalysisContext(owner, "First", intType, MethodAttributes.Public | MethodAttributes.Static, []);
        var second = new InjectedMethodAnalysisContext(owner, "Second", intType, MethodAttributes.Public | MethodAttributes.Static, []);
        var dispatch = Local("rax");
        var secondArm = new Instruction(3, OpCode.Move, dispatch,
            new RuntimeMethodInfoAnalysisContext(differentTargets ? second : first, owner.DeclaringAssembly));
        var merge = new Instruction(6, OpCode.IndirectJump, dispatch, dispatch, Local("rcx"), Local("rdx"),
            Local("r8"), Local("r9"), Local("xmm0"), Local("xmm1"), Local("xmm2"), Local("xmm3"));
        var caller = Caller([
            new Instruction(0, OpCode.ConditionalJump, secondArm, Local("zf")),
            new Instruction(1, OpCode.Move, dispatch, new RuntimeMethodInfoAnalysisContext(first, owner.DeclaringAssembly)),
            new Instruction(2, OpCode.Jump, merge),
            secondArm,
            new Instruction(4, OpCode.Jump, merge),
            merge,
        ]);

        Assert.That(MetadataResolver.LowerIndirectTailCalls(caller), Is.EqualTo(differentTargets));

        var calls = caller.ControlFlowGraph!.Instructions.Where(i => i.IsCall).ToArray();
        if (!differentTargets)
        {
            Assert.That(calls, Is.Empty);
            return;
        }

        Assert.That(calls.Select(call => call.Operands[0]), Is.EquivalentTo(new MethodAnalysisContext[] { first, second }));
        Assert.That(caller.ControlFlowGraph.Instructions.Any(i => i.OpCode == OpCode.IndirectJump), Is.False);
    }

    private TypeAnalysisContext FindType(string name) =>
        _app.ResolveContextForType(_app.LibCpp2IlContext.ReflectionCache.GetTypeByFullName(name))!;

    private MethodAnalysisContext Caller(List<Instruction> instructions) =>
        new InjectedMethodAnalysisContext(_app.SystemTypes.SystemObjectType, "Caller", _app.SystemTypes.SystemVoidType,
            MethodAttributes.Public | MethodAttributes.Static, [])
        {
            ControlFlowGraph = new ISILControlFlowGraph(instructions),
        };

    private InjectedMethodAnalysisContext Method(TypeAnalysisContext returnType, List<Instruction> instructions,
        params LocalVariable[] locals) =>
        new(_app.SystemTypes.SystemObjectType, "Test", returnType, MethodAttributes.Public | MethodAttributes.Static, [])
        {
            ControlFlowGraph = new ISILControlFlowGraph(instructions),
            Locals = [.. locals],
        };

    private static LocalVariable Local(string register, TypeAnalysisContext? type = null) =>
        new(register, new Register(null, register), type);

    private static LocalVariable Stack(string name, int version) =>
        new(name, new Register(null, name, version));
}
