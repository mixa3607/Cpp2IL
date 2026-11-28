using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests;

public class StaticChainsDelegatesAndSubtypesTests
{
    private ApplicationAnalysisContext _app = null!;

    [SetUp]
    public void SetUp()
    {
        Cpp2IlApi.ResetInternalState();
        _app = TestGameLoader.LoadSimple2022Game();
    }

    [Test]
    public void StaticChainDoesNotReadStorageButInstanceChainStillUsesItsReceiver()
    {
        var ownerType = _app.SystemTypes.SystemObjectType;
        var staticRoot = new InjectedFieldAnalysisContext("StaticRoot", ownerType, FieldAttributes.Static, ownerType);
        var instanceRoot = new InjectedFieldAnalysisContext("InstanceRoot", ownerType, FieldAttributes.Public, ownerType);
        var leaf = new InjectedFieldAnalysisContext("Leaf", ownerType, FieldAttributes.Public, ownerType);
        var storage = Local("rax");
        var receiver = Local("rcx", ownerType);
        var alias = Local("rdx", ownerType);
        var loadStorage = new Instruction(0, OpCode.Move, storage, new MemoryOperand(addend: 0x1000));
        var copy = new Instruction(1, OpCode.Move, alias, receiver);
        var store = new Instruction(2, OpCode.Move, new FieldReference([instanceRoot, leaf], alias, 16),
            new FieldReference([staticRoot, leaf], storage, 16));
        var method = Method([loadStorage, copy, store, new Instruction(3, OpCode.Return)]);
        method.Locals = [storage, receiver, alias];

        DeadCodeEliminator.Run(method);
        Simplifier.Simplify(method);
        LocalVariables.RemoveUnused(method);

        Assert.That(loadStorage.OpCode, Is.EqualTo(OpCode.Nop));
        Assert.That(((FieldReference)store.Operands[0]).Chain, Is.EqualTo(new[] { instanceRoot, leaf }));
        Assert.That(((FieldReference)store.Operands[0]).Local, Is.SameAs(receiver));
        Assert.That(((FieldReference)store.Operands[1]).Chain, Is.EqualTo(new[] { staticRoot, leaf }));
        Assert.That(method.Locals, Is.EqualTo(new[] { receiver }));
    }

    [Test]
    public void ForwardPropagationRefinesAFieldLoadAndTheCommonPhiClass()
    {
        var obj = _app.SystemTypes.SystemObjectType;
        var assembly = obj.DeclaringAssembly;
        var common = new InjectedTypeAnalysisContext(assembly, "Test", "Common", obj, TypeAttributes.Public);
        var left = new InjectedTypeAnalysisContext(assembly, "Test", "Left", common, TypeAttributes.Public);
        var right = new InjectedTypeAnalysisContext(assembly, "Test", "Right", common, TypeAttributes.Public);
        var field = new InjectedFieldAnalysisContext("Field", left, FieldAttributes.Public, obj);
        var parameter = Local("rcx", obj);
        var loaded = Local("rax", obj);
        var join = Local("rdx", obj);
        var method = Method([
            new Instruction(0, OpCode.Move, loaded, new FieldReference(field, parameter, 16)),
            new Instruction(1, OpCode.Move, parameter, loaded),
            new Instruction(2, OpCode.Phi, join, loaded, Local("r8", right)),
            new Instruction(3, OpCode.Return),
        ]);
        method.ParameterLocals = [parameter];

        Assert.That(LocalVariables.PropagateTypesSweep(method), Is.True);
        Assert.That(loaded.Type, Is.SameAs(left));
        Assert.That(join.Type, Is.SameAs(common));
        Assert.That(parameter.Type, Is.SameAs(obj));
        Assert.That(LocalVariables.PropagateTypesSweep(method), Is.False);
    }

    [TestCase(false, false)]
    [TestCase(false, true)]
    [TestCase(true, false)]
    public void InlineDelegateReadsAreRemovedOnlyWhenTheyStayInsideSetup(bool escapingRead, bool lateTargetLoad)
    {
        var obj = _app.SystemTypes.SystemObjectType;
        var targetMethod = new InjectedMethodAnalysisContext(obj, "Handler", _app.SystemTypes.SystemVoidType, MethodAttributes.Public, []);
        var info = new RuntimeMethodInfoAnalysisContext(targetMethod, obj.DeclaringAssembly);
        var action = _app.AllTypes.Single(type => type.FullName == "System.Action");
        var receiver = Local("rax", action);
        var target = Local("rsi", obj);
        var singleton = new InjectedFieldAnalysisContext("Singleton", obj, FieldAttributes.Static, obj);
        var targetField = new FieldReference(singleton, Local("rcx"), 0);
        var infoLocal = Local("r8", info);
        var flags = Local("r9");
        var mask = Local("r10");
        var invoke = Local("r11");
        var previousTarget = Local("rdx");
        var allocation = new Instruction(0, OpCode.Newobj, receiver, action);
        var loadFlags = new Instruction(5, OpCode.Move, flags, new MemoryOperand(infoLocal, addend: 0x4C));
        var loadTarget = new Instruction(8, OpCode.Move, previousTarget, new MemoryOperand(receiver, addend: 0x20));
        var loadPointer = new Instruction(10, OpCode.Move, invoke, new MemoryOperand(receiver, addend: 0x10));
        var storeInvoke = new Instruction(11, OpCode.Move, new MemoryOperand(receiver, addend: 0x18), invoke);
        var storeInterpreter = new Instruction(13, OpCode.Move, new MemoryOperand(receiver, addend: 0x38), new Immediate(99));
        var method = Method([
            allocation,
            new Instruction(1, OpCode.Move, infoLocal, info),
            lateTargetLoad ? new Instruction(1, OpCode.Move, target, targetField) : new Instruction(1, OpCode.Nop),
            new Instruction(2, OpCode.Move, new MemoryOperand(receiver, addend: 0x10), new MemoryOperand(infoLocal, addend: 8)),
            new Instruction(3, OpCode.Move, new MemoryOperand(receiver, addend: 0x28), infoLocal),
            new Instruction(4, OpCode.Move, new MemoryOperand(receiver, addend: 0x20), target),
            loadFlags,
            new Instruction(6, OpCode.And, mask, flags, new Immediate(0x10)),
            new Instruction(7, OpCode.ConditionalJump, loadTarget, mask),
            loadTarget,
            new Instruction(9, OpCode.Move, new MemoryOperand(receiver, addend: 0x40), previousTarget),
            loadPointer,
            storeInvoke,
            new Instruction(12, OpCode.Jump, storeInterpreter),
            storeInterpreter,
            new Instruction(14, OpCode.Return, escapingRead ? invoke : receiver),
        ]);

        DelegateConstructorRecovery.Run(method);
        DeadCodeEliminator.Run(method);

        if (escapingRead)
        {
            Assert.That(allocation.Operands[1], Is.SameAs(action));
            Assert.That(storeInvoke.OpCode, Is.EqualTo(OpCode.Move));
            return;
        }

        Assert.That(allocation.Operands[1], Is.InstanceOf<MethodAnalysisContext>().With.Property("Name").EqualTo(".ctor"));
        Assert.That(allocation.Operands[2], Is.SameAs(lateTargetLoad ? (IOperand)targetField : target));
        Assert.That(allocation.Operands[3], Is.SameAs(info));
        Assert.That(loadFlags.Operands[1], Is.EqualTo(new Immediate((ushort)targetMethod.Attributes)));
        Assert.That(new[] { loadTarget, loadPointer, storeInvoke, storeInterpreter }.Select(i => i.OpCode),
            Is.All.EqualTo(OpCode.Nop));
    }

    [TestCase(false)]
    [TestCase(true)]
    public void MetadataGuardCanCompareAgainstAValueProvenZeroOnTheIncomingEdge(bool bypassIsZero)
    {
        var value = Local("rax");
        var knownTest = Local("rcx");
        var guardTest = Local("rdx");
        var flag = new MemoryOperand(addend: 0x1000);
        var bypass = new Instruction(8, OpCode.Return);
        var store = new Instruction(7, OpCode.Move, flag, new Immediate(1));
        var method = Method([
            new Instruction(0, bypassIsZero ? OpCode.CheckEqual : OpCode.CheckNotEqual, knownTest, value, new Immediate(0)),
            new Instruction(1, OpCode.ConditionalJump, bypass, knownTest),
            new Instruction(2, OpCode.CheckNotEqual, guardTest, flag, value),
            new Instruction(3, OpCode.ConditionalJump, bypass, guardTest),
            new Instruction(4, OpCode.Call, new StringLiteral("il2cpp_codegen_initialize_runtime_metadata"), Local("r8"), new Immediate(0x2000)),
            store,
            bypass,
        ]);
        var graph = method.ControlFlowGraph!;
        var init = graph.FindBlockByInstruction(store);

        MetadataInitGuardRemover.Run(graph, 0x135);

        Assert.That(graph.Blocks.Contains(init!), Is.EqualTo(bypassIsZero));
    }

    private InjectedMethodAnalysisContext Method(System.Collections.Generic.List<Instruction> instructions) =>
        new(_app.SystemTypes.SystemObjectType, "Fixture", _app.SystemTypes.SystemVoidType,
            MethodAttributes.Public | MethodAttributes.Static, [])
        {
            ControlFlowGraph = new ISILControlFlowGraph(instructions),
        };

    private static LocalVariable Local(string register, TypeAnalysisContext? type = null) =>
        new(register, new Register(null, register), type);
}
