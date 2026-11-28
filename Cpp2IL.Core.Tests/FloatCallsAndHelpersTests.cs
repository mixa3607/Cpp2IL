using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Iced.Intel;
using Instruction = Cpp2IL.Core.ISIL.Instruction;
using MemoryOperand = Cpp2IL.Core.ISIL.MemoryOperand;
using Register = Cpp2IL.Core.ISIL.Register;

namespace Cpp2IL.Core.Tests;

public class FloatCallsAndHelpersTests
{
    private ApplicationAnalysisContext _app = null!;

    [SetUp]
    public void SetUp()
    {
        Cpp2IlApi.ResetInternalState();
        _app = TestGameLoader.LoadSimple2022Game();
    }

    [Test]
    public void LateDirectResolutionDefinesTheFloatRegisterVersionReadAfterTheCall()
    {
        var single = _app.SystemTypes.SystemSingleType;
        var caller = NewMethod("Caller", single);
        var callee = NewMethod("Callee", single);
        var call = Lift("e8fb010000");
        _app.MethodsByAddress.Add(((Immediate)call.Operands[0]).UnsignedValue, [callee, callee]);
        var prior = new Instruction(0, OpCode.Move, Reg("xmm0"), new FloatLiteral(2));
        var ret = new Instruction(2, OpCode.Return, Reg("xmm0"));
        var integerResult = BuildSsa(caller, prior, call, ret);

        Assert.That(MetadataResolver.ResolveAmbiguousCalls(caller), Is.True);
        Assert.That(call.Operands[0], Is.SameAs(callee));
        Assert.That(call.Destination, Is.SameAs(ret.Operands[0]));
        Assert.That(call.Destination, Is.Not.SameAs(prior.Destination).And.Not.SameAs(integerResult));
        Assert.That(((LocalVariable)call.Destination!).Type, Is.SameAs(single));
        Assert.That(call.ImplicitDefinition, Is.Null);
    }

    [Test]
    public void DelegateDispatchBindsTheIncomingArgumentAndTheOutgoingXmm0Separately()
    {
        var single = _app.SystemTypes.SystemSingleType;
        var doubleType = _app.SystemTypes.SystemDoubleType;
        var func = _app.AllTypes.Single(t => t.FullName == "System.Func`2").MakeGenericInstanceType([single, doubleType]);
        var caller = NewMethod("Caller", doubleType, func);
        var call = Lift("ff5318");
        call.SetOperand(0, new MemoryOperand(Reg("rcx"), addend: 0x18));
        call.AddOperands(_app.InstructionSet.CallingConventionResolver!.ResolveForUnmanaged(_app, 0));
        var prior = new Instruction(0, OpCode.Move, Reg("xmm0"), new FloatLiteral(2));
        var arg = new Instruction(1, OpCode.Move, Reg("xmm1"), Reg("xmm0"));
        var ret = new Instruction(3, OpCode.Return, Reg("xmm0"));
        BuildSsa(caller, prior, arg, call, ret);
        caller.ParameterLocals[0].Type = func;

        Assert.That(call.Operands[6], Is.SameAs(prior.Destination));
        DelegateInvokeRecovery.Run(caller);

        Assert.That(call.OpCode, Is.EqualTo(OpCode.Call));
        Assert.That(call.Operands[3], Is.SameAs(arg.Destination));
        Assert.That(call.Destination, Is.SameAs(ret.Operands[0]));
        Assert.That(((LocalVariable)call.Destination!).Type, Is.SameAs(doubleType));
    }

    [Test]
    public void ProbedStackAllocationsKeepDistinctSlotsAndPreserveFrameAliases()
    {
        var method = NewMethod("Caller", _app.SystemTypes.SystemVoidType);
        var rsp = Reg("rsp");
        var rbp = Reg("rbp");
        var first = new Instruction(3, OpCode.Move, Reg("rsi"), new AddressOf(new StackOffset(0x30)));
        var second = new Instruction(5, OpCode.Move, Reg("rdi"), new AddressOf(new StackOffset(0x30)));
        var loadThroughAlias = new Instruction(6, OpCode.Move, Reg("rcx"), new MemoryOperand(Reg("rsi")));
        var loadFrame = new Instruction(7, OpCode.Move, Reg("rdx"), new MemoryOperand(rbp, addend: 0x30));
        method.ControlFlowGraph = new ISILControlFlowGraph([
            new(0, OpCode.ShiftStack, new Immediate(-0x40)),
            new(1, OpCode.Move, rbp, rsp),
            new(2, OpCode.ShiftStack, Reg("rax")),
            first,
            new(4, OpCode.ShiftStack, Reg("rcx")),
            second,
            loadThroughAlias,
            loadFrame,
            new(8, OpCode.Add, rsp, rbp, new Immediate(0x40)),
            new(9, OpCode.Return),
        ]);

        StackAnalyzer.Analyze(method);

        Assert.That(((AddressOf)first.Operands[1]).Target, Is.EqualTo(loadThroughAlias.Operands[1]));
        Assert.That(second.Operands[1], Is.InstanceOf<AddressOf>().And.Not.EqualTo(first.Operands[1]));
        Assert.That(loadFrame.Operands[1], Is.EqualTo(Reg("stack_-10")));
    }

    [Test]
    public void InlinedDelegateUsesTheMethodInfoAndFoldsTheStaticTest()
    {
        var voidType = _app.SystemTypes.SystemVoidType;
        var caller = NewMethod("Caller", voidType);
        var target = NewMethod("Target", voidType);
        var action = _app.AllTypes.Single(t => t.FullName == "System.Action");
        var info = new RuntimeMethodInfoAnalysisContext(target, target.DeclaringType!.DeclaringAssembly);
        var receiver = new LocalVariable("newDelegate", Reg("rbx"), action);
        var pointer = new LocalVariable("method", Reg("r8"), info);
        var flag = new LocalVariable("flag", Reg("rax"));
        var exception = new Instruction(9, OpCode.Throw, _app.AllTypes.Single(t => t.FullName == "System.ArgumentException"));
        var newDelegate = new Instruction(0, OpCode.Newobj, receiver, action);
        var methodPointerStore = new Instruction(2, OpCode.Move, new MemoryOperand(receiver, addend: 0x10), new MemoryOperand(pointer, addend: 8));
        var flagTest = new Instruction(5, OpCode.And, flag, new MemoryOperand(pointer, addend: 0x4C), new Immediate(0x10));
        var invokeStore = new Instruction(7, OpCode.Move, new MemoryOperand(receiver, addend: 0x18), new Immediate(42));
        caller.ControlFlowGraph = new ISILControlFlowGraph([
            newDelegate,
            new(1, OpCode.Move, pointer, info),
            methodPointerStore,
            new(3, OpCode.Move, new MemoryOperand(receiver, addend: 0x28), pointer),
            new(4, OpCode.Move, new MemoryOperand(receiver, addend: 0x20), new Immediate(0)),
            flagTest,
            new(6, OpCode.ConditionalJump, exception, flag),
            invokeStore,
            new(8, OpCode.Return),
            exception,
        ]);

        DelegateConstructorRecovery.Run(caller);

        Assert.That(newDelegate.Operands[1], Is.InstanceOf<MethodAnalysisContext>().With.Property("Name").EqualTo(".ctor"));
        Assert.That(newDelegate.Operands[3], Is.SameAs(info));
        Assert.That(methodPointerStore.OpCode, Is.EqualTo(OpCode.Nop));
        Assert.That(invokeStore.OpCode, Is.EqualTo(OpCode.Nop));
        Assert.That(flagTest.Operands[1], Is.EqualTo(new Immediate(0x10)));
    }

    private LocalVariable BuildSsa(MethodAnalysisContext method, params Instruction[] instructions)
    {
        for (var i = 0; i < instructions.Length; i++)
            instructions[i].Index = i;
        method.ParameterOperands = _app.InstructionSet.GetParameterOperandsFromMethod(method);
        method.ControlFlowGraph = new ISILControlFlowGraph([.. instructions]);
        method.DominatorInfo = new DominatorInfo(method.ControlFlowGraph);
        SsaForm.Build(method);
        LocalVariables.CreateAll(method);
        return (LocalVariable)instructions.Single(i => i.ImplicitDefinition.HasValue).Destination!;
    }

    private InjectedMethodAnalysisContext NewMethod(string name, TypeAnalysisContext returnType, params TypeAnalysisContext[] parameters) =>
        new(_app.SystemTypes.SystemObjectType, name, returnType, MethodAttributes.Public | MethodAttributes.Static, parameters);

    private Instruction Lift(string hex) =>
        ((X86InstructionSet)_app.InstructionSet).GetIsilFromInstruction(
            Decoder.Create(64, new ByteArrayCodeReader(Convert.FromHexString(hex))).Decode()).Single();

    private static Register Reg(string name) => new(null, name);
}
