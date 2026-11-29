using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests;

/// <summary>
/// Packed single-precision lane handling: the low lane a <c>shufps</c>/<c>unpcklps</c> leaves in the
/// destination, and the two-<see cref="float"/> pair an 8-byte store consumes.
/// </summary>
public class SimdLanePackingAndIcallStructsTests
{
    private ApplicationAnalysisContext _app = null!;

    [SetUp]
    public void SetUp()
    {
        Cpp2IlApi.ResetInternalState();
        _app = TestGameLoader.LoadSimple2019Game();
    }

    [Test]
    public void ShufpsNamesTheLaneItSelectsFromTheOldDestination()
    {
        // movsd xmm1,[rdx+0DCh]; movsd xmm0,[r8+0DCh]; movaps xmm3,xmm0; shufps xmm3,xmm3,55h
        // subss xmm3,xmm0; movaps xmm4,xmm3; ret
        var instructions = Lift("f20f108adc000000" + "f2410f1080dc000000"
            + "0f28d8" + "0fc6db55" + "f30f5cd8" + "0f28e3" + "c3");

        // SHUFPS xmm3, xmm3, 55h keeps only lane 1 in the low dword, which is the +4 of the
        // 8-byte load the destination came from.
        var slice = instructions.Single(i => i.Destination is Register register
            && register.Name!.StartsWith("PACKED_SLICE_", StringComparison.Ordinal)
            && i.Operands[1] is MemoryOperand);
        Assert.That(((MemoryOperand)slice.Operands[1]).Addend, Is.EqualTo(0xE0));

        // The destination is assigned the traced lane, never a fabricated composite register.
        Assert.That(instructions.Any(i => i is { OpCode: OpCode.Move, Operands: [Register { Name: "xmm3" }, var value] }
            && value is Register { Name: var source } && source!.StartsWith("PACKED_SLICE_", StringComparison.Ordinal)), Is.True);
        Assert.That(RegisterNames(instructions).Any(name => name.Contains("XMM_TEMP", StringComparison.Ordinal)), Is.False);
        Assert.That(instructions.Any(i => i.OpCode == OpCode.NotImplemented), Is.False);
    }

    [Test]
    public void ShufpsWithoutATraceableLaneStillLifts()
    {
        // xorps xmm3,xmm3 leaves no load to trace for shufps xmm3,xmm1,1.
        var instructions = Lift("0f57db" + "0fc6d901" + "c3");

        Assert.That(instructions.Any(i => i.OpCode == OpCode.NotImplemented), Is.False);
        Assert.That(RegisterNames(instructions).Any(name => name.Contains("XMM_TEMP", StringComparison.Ordinal)), Is.False);
        Assert.That(instructions.Any(i => i.OpCode == OpCode.Nop), Is.True);
    }

    [Test]
    public void UnpcklpsPairStoreBecomesTwoSingleLaneStores()
    {
        // movss xmm0,[rcx]; subss xmm0,[rdx]; movss xmm1,[rcx+4]; subss xmm1,[rdx+4]
        // unpcklps xmm0,xmm1; movsd [rsp+20h],xmm0; ret
        var instructions = Lift(
            "f30f1001" + "f30f5c02" + "f30f104904" + "f30f5c4a04" + "0f14c1" + "f20f11442420" + "c3");

        // Both lanes are captured before the packer overwrites its destination.
        var captures = instructions.Where(i => i.OpCode == OpCode.Move
            && i.Destination is Register register
            && register.Name!.StartsWith("PAIR_", StringComparison.Ordinal)).ToArray();
        Assert.That(captures.Select(capture => ((Register)capture.Destination).Name),
            Is.EqualTo(new[] { "PAIR_LO_5_XMM0", "PAIR_HI_5_XMM0" }));
        Assert.That(captures[0].Operands[1], Is.EqualTo(new Register(null, "xmm0")));
        Assert.That(captures[1].Operands[1], Is.EqualTo(new Register(null, "xmm1")));

        // The 8-byte store is split into its two four-byte lanes.
        var stores = instructions.Where(i => i.OpCode == OpCode.Move && i.Operands[0] is StackOffset).ToArray();
        Assert.That(stores, Has.Length.EqualTo(2));
        Assert.That(((StackOffset)stores[1].Operands[0]).Offset - ((StackOffset)stores[0].Operands[0]).Offset,
            Is.EqualTo(4));
        Assert.That(stores[0].Operands[1], Is.EqualTo(captures[0].Destination));
        Assert.That(stores[1].Operands[1], Is.EqualTo(captures[1].Destination));
        Assert.That(instructions.Any(i => i.OpCode == OpCode.NotImplemented), Is.False);
    }

    [Test]
    public void BareEightByteRegisterStoreIsNotSplit()
    {
        // movsd xmm0,[rcx]; movsd [rsp+20h],xmm0; ret - an 8-byte load is as likely a Double or a
        // long as a pair of floats, so it has to stay one store.
        var instructions = Lift("f20f1001" + "f20f11442420" + "c3");

        Assert.That(instructions.Any(i => i is { OpCode: OpCode.Move, Operands: [StackOffset, _] }), Is.True);
        Assert.That(instructions.Any(i => i.Destination is Register register
            && register.Name!.StartsWith("PAIR_", StringComparison.Ordinal)), Is.False);
    }

    [Test]
    public void MovhlpsAndUnpckhpsNameTheirHighSourceLane()
    {
        // movups xmm2,[rcx+10h]; movhlps xmm0,xmm2; movss xmm3,xmm0
        // movups xmm5,[rcx+20h]; unpckhps xmm5,xmm4; movss xmm6,xmm5; ret
        var instructions = Lift("0f105110" + "0f12c2" + "f30f10d8"
            + "0f106920" + "0f15ec" + "f30f10f5" + "c3");

        var slices = instructions.Where(i => i.Destination is Register register
            && register.Name!.StartsWith("PACKED_SLICE_", StringComparison.Ordinal)).ToArray();
        Assert.That(slices, Has.Length.EqualTo(2));
        Assert.That(slices.Select(slice => ((MemoryOperand)slice.Operands[1]).Addend),
            Is.EqualTo(new long[] { 0x18, 0x28 }));
        Assert.That(instructions.Any(i => i.OpCode == OpCode.NotImplemented), Is.False);
    }

    [Test]
    public void PairLanesReachTheFrameSlotTheStructIsReadFrom()
    {
        // The shape NpcManager.GetNearNpcDistance uses: two scalar differences are interleaved into
        // one 8-byte store and a third is appended.
        // movss xmm0,[rcx]; subss xmm0,[rdx]; movss xmm1,[rcx+4]; subss xmm1,[rdx+4]
        // movss xmm2,[rcx+8]; subss xmm2,[rdx+8]
        // unpcklps xmm0,xmm1; movsd [rsp+20h],xmm0; movss [rsp+28h],xmm2; ret
        var instructions = Lift(
            "f30f1001" + "f30f5c02" + "f30f104904" + "f30f5c4a04" + "f30f105108" + "f30f5c5208"
            + "0f14c1" + "f20f11442420" + "f30f11542428" + "c3");

        var writes = instructions.Where(i => i.OpCode == OpCode.Move && i.Operands[0] is StackOffset).ToArray();
        Assert.That(writes, Has.Length.EqualTo(3));
        Assert.That(((StackOffset)writes[0].Operands[0]).Offset, Is.EqualTo(0x20));
        Assert.That(((StackOffset)writes[1].Operands[0]).Offset, Is.EqualTo(0x24));

        // The third lane still comes from its own subtraction, not from a capture.
        Assert.That(((StackOffset)writes[2].Operands[0]).Offset, Is.EqualTo(0x28));
        Assert.That(writes[2].Operands[1], Is.EqualTo(new Register(null, "xmm2")));
        Assert.That(instructions.Any(i => i.OpCode == OpCode.NotImplemented), Is.False);
        Assert.That(RegisterNames(instructions).Any(name => name.Contains("XMM_TEMP", StringComparison.Ordinal)), Is.False);
    }

    private List<Instruction> Lift(string bytes) => _app.InstructionSet.GetIsilFromMethod(NativeMethod(bytes));

    private static IEnumerable<string> RegisterNames(IEnumerable<Instruction> instructions) =>
        instructions.SelectMany(instruction => instruction.Operands).SelectMany(RegisterNames);

    private static IEnumerable<string> RegisterNames(IOperand? operand) => operand switch
    {
        Register register => [register.Name!],
        AddressOf address => RegisterNames(address.Target),
        MemoryOperand memory => RegisterNames(memory.Base).Concat(RegisterNames(memory.Index)),
        FieldReference field => [field.Local.Name],
        ArrayAccess access => RegisterNames(access.Index).Prepend(access.Array.Name),
        ArrayLength length => [length.Array.Name],
        _ => [],
    };

    private SyntheticMethod NativeMethod(string bytes) =>
        new(_app) { RawBytes = new BinarySlice(Convert.FromHexString(bytes)) };

    private sealed class SyntheticMethod(ApplicationAnalysisContext app) : MethodAnalysisContext(app)
    {
        public override ulong UnderlyingPointer => 0x1000;
        public override TypeAnalysisContext DefaultReturnType => AppContext.SystemTypes.SystemVoidType;
        public override MethodAttributes DefaultAttributes => MethodAttributes.Public | MethodAttributes.Static;
    }
}
