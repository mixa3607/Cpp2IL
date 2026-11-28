using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests;

public class StackAndAbiTests
{
    private ApplicationAnalysisContext _app = null!;

    [SetUp]
    public void Setup()
    {
        Cpp2IlApi.ResetInternalState();
        _app = TestGameLoader.LoadSimple2019Game();
    }

    [Test]
    public void Win64StackArgumentsMatchOutgoingStoresAndIncomingLoads()
    {
        var intType = _app.SystemTypes.SystemInt32Type;
        var callee = NewMethod("Callee", [intType, intType, intType, intType, intType, intType]);
        var incomingFifth = new Instruction(1, OpCode.Move, Reg("rax"), new StackOffset(0x80));
        var incomingSixth = new Instruction(2, OpCode.Move, Reg("rdx"), new StackOffset(0x88));
        Analyze(callee,
            new(0, OpCode.ShiftStack, Imm(-0x58)),
            incomingFifth,
            incomingSixth,
            new(3, OpCode.ShiftStack, Imm(0x58)),
            new(4, OpCode.Return));

        Assert.That(callee.ParameterOperands.Skip(4), Is.EqualTo(new[] { Reg("stack_28"), Reg("stack_30"), Reg("stack_38") }));
        Assert.That(incomingFifth.Operands[1], Is.EqualTo(callee.ParameterOperands[4]));
        Assert.That(incomingSixth.Operands[1], Is.EqualTo(callee.ParameterOperands[5]));

        var caller = NewMethod("Caller");
        var outgoingFifth = new Instruction(1, OpCode.Move, new StackOffset(0x20), Reg("r12"));
        var outgoingSixth = new Instruction(2, OpCode.Move, new StackOffset(0x28), Reg("r13"));
        var call = new Instruction(3, OpCode.CallVoid, callee);
        call.AddOperands(_app.InstructionSet.CallingConventionResolver!.ResolveForManaged(callee));
        Analyze(caller,
            new(0, OpCode.ShiftStack, Imm(-0x58)),
            outgoingFifth,
            outgoingSixth,
            call,
            new(4, OpCode.ShiftStack, Imm(0x58)),
            new(5, OpCode.Return));

        Assert.That(call.Operands[5], Is.EqualTo(Reg("stack_-38")));
        Assert.That(call.Operands[5], Is.EqualTo(outgoingFifth.Destination));
        Assert.That(call.Operands[6], Is.EqualTo(outgoingSixth.Destination));
    }

    [Test]
    public void FrameAliasesTrackDerivedAddressesAndAnEpilogueAcrossACall()
    {
        var method = NewMethod("Frame");
        var rsp = Reg("rsp");
        var rbp = Reg("rbp");
        var rdx = Reg("rdx");
        var r11 = Reg("r11");
        var address = new Instruction(4, OpCode.Subtract, rdx, rbp, Imm(0x18));
        var beforeCall = new Instruction(5, OpCode.Move, Reg("rcx"), new MemoryOperand(rdx, addend: 8));
        var afterCall = new Instruction(7, OpCode.Move, Reg("rax"), new MemoryOperand(rdx, addend: 8));
        var restore = new Instruction(9, OpCode.Move, rsp, r11);
        var pop = new Instruction(10, OpCode.Move, rbp, new StackOffset(0));
        var afterPop = new Instruction(12, OpCode.Move, Reg("rax"), new MemoryOperand(rbp));

        Analyze(method,
            new(0, OpCode.ShiftStack, Imm(-8)),
            new(1, OpCode.ShiftStack, Imm(-0x40)),
            new(2, OpCode.Move, rbp, new AddressOf(new StackOffset(0x20))),
            new(3, OpCode.Move, Reg("rax"), rsp),
            address,
            beforeCall,
            new(6, OpCode.IndirectCall, Reg("r10"), Reg("rax")),
            afterCall,
            new(8, OpCode.Add, r11, rbp, Imm(0x20)),
            restore,
            pop,
            new(11, OpCode.ShiftStack, Imm(8)),
            afterPop,
            new(13, OpCode.Return));

        Assert.That(address.OpCode, Is.EqualTo(OpCode.Move));
        Assert.That(address.Operands[1], Is.EqualTo(new AddressOf(Reg("stack_-40"))));
        Assert.That(beforeCall.Operands[1], Is.EqualTo(Reg("stack_-38")));
        Assert.That(afterCall.Operands[1], Is.EqualTo(new MemoryOperand(rdx, addend: 8)));
        Assert.That(restore.OpCode, Is.EqualTo(OpCode.Nop));
        Assert.That(pop.Operands[1], Is.EqualTo(Reg("stack_-8")));
        Assert.That(afterPop.Operands[1], Is.EqualTo(new MemoryOperand(rbp)));
        Assert.That(method.AnalysisWarnings, Is.Empty);
    }

    [Test]
    public void CallUsesTheValueStoredAfterTakingItsStackAddress()
    {
        var method = NewMethod("Box");
        var rdx = Reg("rdx");
        var store = new Instruction(2, OpCode.Move, new StackOffset(0x20), Reg("xmm0"));
        var call = new Instruction(3, OpCode.Call, Imm(0x1000), Reg("rax"), Reg("rcx"), rdx);

        Analyze(method,
            new(0, OpCode.ShiftStack, Imm(-0x40)),
            new(1, OpCode.Move, rdx, new AddressOf(new StackOffset(0x20))),
            store,
            call,
            new(4, OpCode.ShiftStack, Imm(0x40)),
            new(5, OpCode.Return));
        var graph = method.ControlFlowGraph!;
        SsaForm.Build(graph, new DominatorInfo(graph));

        var reboundAddress = graph.Instructions.Single(i => i.Index == -1);
        Assert.That(reboundAddress.Operands[1], Is.EqualTo(new AddressOf(store.Destination!)));
        Assert.That(call.Operands[3], Is.EqualTo(reboundAddress.Destination));
    }

    [Test]
    public void LoopDiscardsConflictingStackOffsetsButPreservesAnUnchangedFrameAlias()
    {
        var method = NewMethod("Loop");
        var rbp = Reg("rbp");
        var frameLoad = new Instruction(1, OpCode.Move, Reg("rax"), new MemoryOperand(rbp, addend: -8));
        var stackLoad = new Instruction(2, OpCode.Move, Reg("rdx"), new StackOffset(0x10));

        Analyze(method,
            new(0, OpCode.Move, rbp, Reg("rsp")),
            frameLoad,
            stackLoad,
            new(3, OpCode.ShiftStack, Imm(-8)),
            new(4, OpCode.Jump, frameLoad));

        Assert.That(frameLoad.Operands[1], Is.EqualTo(Reg("stack_-8")));
        Assert.That(stackLoad.Operands[1], Is.EqualTo(new MemoryOperand(Reg("rsp"), addend: 0x10)));
    }

    private InjectedMethodAnalysisContext NewMethod(string name, TypeAnalysisContext[]? parameterTypes = null) =>
        new(_app.SystemTypes.SystemObjectType, name, _app.SystemTypes.SystemVoidType,
            MethodAttributes.Public | MethodAttributes.Static, parameterTypes ?? []);

    private void Analyze(MethodAnalysisContext method, params Instruction[] instructions)
    {
        method.ParameterOperands = _app.InstructionSet.GetParameterOperandsFromMethod(method);
        method.ControlFlowGraph = new ISILControlFlowGraph([.. instructions]);
        StackAnalyzer.Analyze(method);
    }

    private static Register Reg(string name) => new(null, name);
}
