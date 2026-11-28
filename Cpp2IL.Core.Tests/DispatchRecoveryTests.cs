using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests;

public class DispatchRecoveryTests
{
    private ApplicationAnalysisContext _app = null!;

    [SetUp]
    public void SetUp()
    {
        Cpp2IlApi.ResetInternalState();
        _app = TestGameLoader.LoadSimple2022Game();
    }

    [TestCase(false)]
    [TestCase(true)]
    public void GenericDelegateRemapsFloatingArgumentBeforeReplacingReceiver(bool tail)
    {
        var single = _app.SystemTypes.SystemSingleType;
        var action = FindType("System.Action`1").MakeGenericInstanceType([single]);
        var receiver = Local("r9", action);
        var target = Local("r11");
        var targetCopy = Local("r10");
        var (call, args) = RawCall(tail ? OpCode.IndirectJump : OpCode.IndirectCall, targetCopy);
        List<Instruction> instructions =
        [
            new(0, OpCode.Move, target, new MemoryOperand(receiver, addend: 0x18)),
            new(1, OpCode.Move, targetCopy, target),
            call,
        ];
        if (!tail)
            instructions.Add(new Instruction(3, OpCode.Return));
        var caller = Caller(_app.SystemTypes.SystemVoidType, instructions);

        DelegateInvokeRecovery.Run(caller);

        Assert.That(call.OpCode, Is.EqualTo(OpCode.CallVoid));
        Assert.That(call.Operands[0], Is.InstanceOf<ConcreteGenericMethodAnalysisContext>());
        Assert.That(((MethodAnalysisContext)call.Operands[0]).Parameters.Single().ParameterType, Is.SameAs(single));
        Assert.That(call.Operands[1], Is.SameAs(receiver));
        Assert.That(call.Operands[2], Is.SameAs(args[5])); // xmm1, not rdx or the original rcx receiver
        Assert.That(call.Operands.Count, Is.EqualTo(4)); // includes trailing MethodInfo
    }

    [TestCase(false)]
    [TestCase(true)]
    public void FloatingDelegateOnlyRecoversWhenItCanDefineTheCorrectResult(bool tail)
    {
        var single = _app.SystemTypes.SystemSingleType;
        var func = FindType("System.Func`1").MakeGenericInstanceType([single]);
        var receiver = Local("rbx", func);
        var (call, _) = RawCall(tail ? OpCode.IndirectJump : OpCode.IndirectCall, new MemoryOperand(receiver, addend: 0x18));
        var caller = Caller(single, [call]);

        DelegateInvokeRecovery.Run(caller);

        if (!tail)
        {
            Assert.That(call.OpCode, Is.EqualTo(OpCode.IndirectCall));
            return;
        }

        var block = caller.ControlFlowGraph!.Blocks.Single(b => b.Instructions.Contains(call));
        Assert.That(block.BlockType, Is.EqualTo(BlockType.Return));
        Assert.That(((LocalVariable)call.Destination!).Register.Name, Is.EqualTo("xmm0"));
        Assert.That(block.Instructions[^1].Operands[0], Is.SameAs(call.Destination));
    }

    [TestCase(false)]
    [TestCase(true)]
    public void InterfaceArmsChaseCopiesAndMustUseTheSameReceiver(bool unrelatedSlowReceiver)
    {
        var iface = FindType("System.Collections.IEnumerator");
        var current = iface.Methods.Single(m => m.Name == "get_Current");
        var slot = current.Definition!.slot;
        var receiver = Local("rbx");
        var slowReceiver = Local("rcx");
        var klass = Local("r11");
        var klassCopy = Local("r10");
        var ifaceArg = Local("rdx");
        var slotArg = Local("r8");
        var slowResult = Local("rax");
        var slowArm = Local("rdx");
        var entryOffset = Local("rax");
        var entryIndex = Local("rax");
        var shifted = Local("rax");
        var sum = Local("rax");
        var fastResult = Local("rax");
        var fastArm = Local("rdx");
        var invokeData = Local("rdx");
        var invokeDataCopy = Local("rdx");
        var (dispatch, args) = RawCall(OpCode.IndirectCall, new MemoryOperand(invokeDataCopy));
        dispatch.Index = 17;
        var fastStart = new Instruction(9, OpCode.Move, entryOffset, new MemoryOperand(Local("r9"), addend: 8));
        var merge = new Instruction(15, OpCode.Phi, invokeData, slowArm, fastArm);
        var caller = Caller(current.ReturnType,
        [
            new(0, OpCode.Move, klass, new MemoryOperand(receiver)),
            new(1, OpCode.Move, klassCopy, klass),
            new(2, OpCode.ConditionalJump, fastStart, Local("zf")),
            new(3, OpCode.Move, slowReceiver, unrelatedSlowReceiver ? Local("rsi") : receiver),
            new(4, OpCode.Move, ifaceArg, iface),
            new(5, OpCode.Move, slotArg, new Immediate(slot)),
            new(6, OpCode.Call, new Immediate(42), slowResult, slowReceiver, ifaceArg, slotArg),
            new(7, OpCode.Move, slowArm, slowResult),
            new(8, OpCode.Jump, merge),
            fastStart,
            new(10, OpCode.Add, entryIndex, entryOffset, new Immediate(slot)),
            new(11, OpCode.ShiftLeft, shifted, entryIndex, new Immediate(4)),
            new(12, OpCode.Add, sum, shifted, new Immediate(0x138)),
            new(13, OpCode.Add, fastResult, sum, klassCopy),
            new(14, OpCode.Move, fastArm, fastResult),
            merge,
            new(16, OpCode.Move, invokeDataCopy, invokeData),
            dispatch,
            new(18, OpCode.Return, dispatch.Operands[1]),
        ]);
        args[0].Type = iface;

        InterfaceDispatchRecovery.Run(caller);

        Assert.That(dispatch.OpCode, Is.EqualTo(unrelatedSlowReceiver ? OpCode.IndirectCall : OpCode.Call));
        if (!unrelatedSlowReceiver)
            Assert.That(dispatch.Operands[0], Is.SameAs(current));
    }

    [Test]
    public void TailVtableDispatchInstantiatesGenericReturnAndNamesMethodInfo()
    {
        var systemObject = _app.SystemTypes.SystemObjectType;
        var list = FindType("System.Collections.Generic.List`1");
        var getItem = list.Methods.Single(m => m.Name == "get_Item");
        var slot = getItem.Definition!.slot;
        var instance = list.MakeGenericInstanceType([systemObject]);
        var klass = Local("r10", new RuntimeClassTypeAnalysisContext(instance, list.DeclaringAssembly));
        var target = Local("rax");
        var targetCopy = Local("r11");
        var (call, args) = RawCall(OpCode.IndirectJump, targetCopy);
        call.Index = 3;
        var offset = 0x138 + slot * 16;
        var caller = Caller(systemObject,
        [
            new(0, OpCode.Move, target, new MemoryOperand(klass, addend: offset)),
            new(1, OpCode.Move, targetCopy, target),
            new(2, OpCode.Move, args[2], new MemoryOperand(klass, addend: offset + 8)),
            call,
        ]);

        Assert.That(MetadataResolver.ResolveVirtualCalls(caller), Is.True);
        var resolved = (MethodAnalysisContext)call.Operands[0];
        Assert.That(resolved.ReturnType, Is.SameAs(systemObject));
        Assert.That(call.Operands[^1], Is.InstanceOf<RuntimeMethodInfoAnalysisContext>());
        Assert.That(((RuntimeMethodInfoAnalysisContext)call.Operands[^1]).RepresentedMethod, Is.SameAs(resolved));
        var block = caller.ControlFlowGraph!.Blocks.Single(b => b.Instructions.Contains(call));
        Assert.That(block.BlockType, Is.EqualTo(BlockType.Return));
        Assert.That(block.Instructions[^1].Operands[0], Is.SameAs(call.Destination));
    }

    [Test]
    public void AbstractGenericVtableDispatchInstantiatesTheDeclaration()
    {
        var systemObject = _app.SystemTypes.SystemObjectType;
        var comparer = FindType("System.Collections.Generic.EqualityComparer`1");
        var equals = comparer.Methods.Single(m => m.Name == "Equals" && m.IsAbstract);
        var instance = comparer.MakeGenericInstanceType([systemObject]);
        var klass = Local("r10", new RuntimeClassTypeAnalysisContext(instance, comparer.DeclaringAssembly));
        var offset = 0x138 + equals.Definition!.slot * 16;
        var (call, _) = RawCall(OpCode.IndirectCall, new MemoryOperand(klass, addend: offset));
        var caller = Caller(equals.ReturnType, [call]);

        Assert.That(MetadataResolver.ResolveVirtualCalls(caller), Is.True);
        var resolved = (ConcreteGenericMethodAnalysisContext)call.Operands[0];
        Assert.That(resolved.BaseMethodContext, Is.SameAs(equals));
        Assert.That(resolved.Parameters.Select(p => p.ParameterType), Is.All.SameAs(systemObject));
    }

    [Test]
    public void AmbiguousCallWithHiddenReturnBufferReadsReceiverFromRdx()
    {
        var systemObject = _app.SystemTypes.SystemObjectType;
        var hiddenResult = FindType("System.Decimal");
        var match = new InjectedMethodAnalysisContext(_app.SystemTypes.SystemStringType, "First", hiddenResult, MethodAttributes.Public, []);
        var other = new InjectedMethodAnalysisContext(systemObject, "Second", hiddenResult, MethodAttributes.Public, []);
        Assert.That(_app.InstructionSet.CallingConventionResolver!.ReturnsViaHiddenBuffer(match), Is.True);
        _app.MethodsByAddress[42] = [match, other];
        var (call, args) = RawCall(OpCode.Call, new Immediate(42));
        args[0].Type = hiddenResult;
        args[1].Type = match.DeclaringType;
        var caller = Caller(hiddenResult, [call]);

        Assert.That(MetadataResolver.ResolveAmbiguousCalls(caller), Is.True);
        Assert.That(call.Operands[0], Is.SameAs(match));
        Assert.That(call.Operands[2], Is.SameAs(args[1]));
    }

    private TypeAnalysisContext FindType(string name) =>
        _app.ResolveContextForType(_app.LibCpp2IlContext.ReflectionCache.GetTypeByFullName(name))!;

    private MethodAnalysisContext Caller(TypeAnalysisContext returnType, List<Instruction> instructions) =>
        new InjectedMethodAnalysisContext(_app.SystemTypes.SystemObjectType, "Caller", returnType, MethodAttributes.Public | MethodAttributes.Static, [])
        {
            ControlFlowGraph = new ISILControlFlowGraph(instructions),
        };

    private static LocalVariable Local(string register, TypeAnalysisContext? type = null) => new(register, new Register(null, register), type);

    private static (Instruction Call, LocalVariable[] Arguments) RawCall(OpCode opCode, IOperand target)
    {
        var args = new[] { "rcx", "rdx", "r8", "r9", "xmm0", "xmm1", "xmm2", "xmm3" }.Select(r => Local(r)).ToArray();
        return (new Instruction(2, opCode, [target, Local("rax"), .. args]), args);
    }
}
