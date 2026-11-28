using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests;

public class CallAbiAndPackedExtractionTests
{
    private ApplicationAnalysisContext _app = null!;

    [SetUp]
    public void SetUp()
    {
        Cpp2IlApi.ResetInternalState();
        _app = TestGameLoader.LoadSimple2019Game();
    }

    [Test]
    public void SharedCallUsesTheFloatSlotAndFindsMethodInfoInTheSixthSlot()
    {
        var integer = _app.SystemTypes.SystemInt32Type;
        var single = _app.SystemTypes.SystemSingleType;
        var integerCallee = NewMethod("IntCallee", integer, integer, integer, integer, integer);
        var floatCallee = NewMethod("FloatCallee", single, integer, integer, integer, integer);
        _app.MethodsByAddress.Add(0x2000, [integerCallee, floatCallee]);

        // sub rsp,48h; mov [rsp+20h],r10; mov [rsp+28h],r11; call 2000h; add rsp,48h; ret
        var caller = NativeMethod("4883ec484c895424204c895c2428e8ed0f00004883c448c3");
        var instructions = _app.InstructionSet.GetIsilFromMethod(caller);
        var call = instructions.Single(i => i.IsCall);
        Assert.That(call.OpCode, Is.EqualTo(OpCode.Call));
        Assert.That(call.Operands[1], Is.EqualTo(new Register(null, "rax")));
        Assert.That(call.Operands[2], Is.EqualTo(new Register(null, "rcx")));
        Assert.That(call.Operands[6], Is.EqualTo(new Register(null, "xmm0")));

        var methodInfo = new RuntimeMethodInfoAnalysisContext(floatCallee, floatCallee.DeclaringType!.DeclaringAssembly);
        var methodInfoStore = instructions.Single(i => i.Destination is StackOffset { Offset: 0x28 });
        methodInfoStore.SetOperand(1, methodInfo);
        caller.ControlFlowGraph = new ISILControlFlowGraph(instructions);
        caller.ParameterOperands = _app.InstructionSet.GetParameterOperandsFromMethod(caller);
        StackAnalyzer.Analyze(caller);
        caller.DominatorInfo = new DominatorInfo(caller.ControlFlowGraph);
        SsaForm.Build(caller);
        LocalVariables.CreateAll(caller);

        var fifth = call.Operands[10];
        var sixth = call.Operands[11];
        Assert.That(sixth, Is.SameAs(methodInfoStore.Destination));

        // After copy propagation the argument can no longer be recognized by register name.
        var angle = new FloatLiteral(20);
        call.SetOperand(6, angle);
        Assert.That(MetadataResolver.ResolveCallsViaMethodInfo(caller), Is.True);
        using (Assert.EnterMultipleScope())
        {
            Assert.That(call.OpCode, Is.EqualTo(OpCode.CallVoid));
            Assert.That(call.Operands[0], Is.SameAs(floatCallee));
            Assert.That(call.Operands[1], Is.EqualTo(angle));
            Assert.That(call.Operands[5], Is.SameAs(fifth));
            Assert.That(call.Operands[6], Is.SameAs(sixth));
            Assert.That(call.Destination, Is.Null);
        }
    }

    [Test]
    public void SharedCallWithMatchingSignaturesKeepsItsManagedLayout()
    {
        var single = _app.SystemTypes.SystemSingleType;
        _app.MethodsByAddress.Add(0x2000, [NewMethod("CalleeA", single), NewMethod("CalleeB", single)]);
        var call = _app.InstructionSet.GetIsilFromMethod(NativeMethod("e8fb0f0000c3")).Single(i => i.IsCall);
        Assert.That(call.OpCode, Is.EqualTo(OpCode.CallVoid));
        Assert.That(call.Operands.Skip(1), Is.EqualTo(new[] { new Register(null, "xmm0"), new Register(null, "rdx") }));
    }

    [Test]
    public void WrapperConsumesStackSlotsOnlyThroughTheFirstMissingStore()
    {
        var integer = _app.SystemTypes.SystemInt32Type;
        var single = _app.SystemTypes.SystemSingleType;
        var resolver = _app.InstructionSet.CallingConventionResolver!;
        var target = NewMethod("Target", single, integer, integer, integer);
        var caller = NewMethod("Caller");
        var entry = new Instruction(0, OpCode.ShiftStack, new Immediate(-0x48));
        var firstStack = new Instruction(1, OpCode.Move, new StackOffset(0x20), new Register(null, "r12"));
        var beyondGap = new Instruction(2, OpCode.Move, new StackOffset(0x30), new Register(null, "r13"));
        var call = new Instruction(3, OpCode.Call, new Immediate(0x2000), new Register(null, "rax"));
        call.AddOperands(resolver.ResolveForUnmanaged(_app, 0x2000));
        caller.ControlFlowGraph = new ISILControlFlowGraph([
            entry, firstStack, beyondGap, call,
            new(4, OpCode.ShiftStack, new Immediate(0x48)), new(5, OpCode.Return),
        ]);
        StackAnalyzer.Analyze(caller);

        Assert.That(call.Operands.Count, Is.EqualTo(11));
        Assert.That(resolver.RemapWrapperArguments(call, target, prefixSlots: 1), Is.True);
        Assert.That(call.OpCode, Is.EqualTo(OpCode.CallVoid));
        Assert.That(call.Operands[1], Is.EqualTo(new Register(null, "xmm1")));
        Assert.That(call.Operands[4], Is.EqualTo(firstStack.Destination));
    }

    [Test]
    public void PackedShiftMergesLoadsFromBothBranchesWithANonAdjacentConsumer()
    {
        // test eax,eax; je alternate; movups xmm0,[rbx+20h]; jmp shift
        // alternate: movups xmm0,[rbx+40h]; shift: psrldq xmm0,8; nop; movq rbx,xmm0; ret
        var instructions = _app.InstructionSet.GetIsilFromMethod(NativeMethod(
            "85c074060f104320eb040f104340660f73d8089066480f7ec3c3"));
        var captures = instructions.Where(i => i.Destination is Register register
            && register.Name.StartsWith("PACKED_SLICE_", StringComparison.Ordinal)).ToArray();
        Assert.That(instructions.Any(i => i.OpCode == OpCode.NotImplemented), Is.False);
        Assert.That(captures.Select(i => ((MemoryOperand)i.Operands[1]).Addend), Is.EqualTo(new long[] { 0x28, 0x48 }));
        Assert.That(captures[0].Destination, Is.EqualTo(captures[1].Destination));
        Assert.That(instructions.Any(i => i is { OpCode: OpCode.Move, Operands: [Register { Name: "xmm0" }, var value] }
            && Equals(value, captures[0].Destination)), Is.True);
    }

    private InjectedMethodAnalysisContext NewMethod(string name, params TypeAnalysisContext[] parameters) =>
        new(_app.SystemTypes.SystemObjectType, name, _app.SystemTypes.SystemVoidType, MethodAttributes.Public | MethodAttributes.Static, parameters);

    private SyntheticMethod NativeMethod(string bytes) =>
        new(_app) { RawBytes = new BinarySlice(Convert.FromHexString(bytes)) };

    private sealed class SyntheticMethod(ApplicationAnalysisContext app) : MethodAnalysisContext(app)
    {
        public override ulong UnderlyingPointer => 0x1000;
        public override TypeAnalysisContext DefaultReturnType => AppContext.SystemTypes.SystemVoidType;
        public override MethodAttributes DefaultAttributes => MethodAttributes.Public | MethodAttributes.Static;
    }
}
