using System.Linq;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using static Cpp2IL.Core.Tests.SyntheticIlTestHelpers;

namespace Cpp2IL.Core.Tests;

public class X86LiftingAndNumericOpsTests
{
    private ApplicationAnalysisContext _app = null!;

    [SetUp]
    public void LoadGame()
    {
        Cpp2IlApi.ResetInternalState();
        _app = TestGameLoader.LoadSimple2022Game();
    }

    [Test]
    public void OneOperandImulAndMulUseCanonicalRegistersAndWidenTo64Bit()
    {
        // mov eax, 0x10624DD3; imul ecx; ret
        var imulIsil = LiftMethod(_app, "b8d34d6210" + "f7e9");
        // mov eax, 0xCCCCCCCD; mul ecx; ret
        var mulIsil = LiftMethod(_app, "b8cdcccccc" + "f7e1");

        var imulRegisters = imulIsil.SelectMany(i => i.Operands).OfType<Register>().Select(r => r.Name).ToHashSet();
        var mulRegisters = mulIsil.SelectMany(i => i.Operands).OfType<Register>().Select(r => r.Name).ToHashSet();

        using (Assert.EnterMultipleScope())
        {
            Assert.That(imulRegisters, Does.Not.Contain("eax"));
            Assert.That(imulRegisters, Does.Not.Contain("edx"));
            Assert.That(imulRegisters, Does.Contain("rax"));
            Assert.That(imulRegisters, Does.Contain("rdx"));
            Assert.That(imulIsil.Any(i => i.OpCode == OpCode.NumericConvert
                && i.Operands[1] is TypeAnalysisContext { FullName: "System.Int64" }), Is.True);
            Assert.That(imulIsil.Any(i => i.OpCode == OpCode.ShiftRight
                && i.Operands[2] is Immediate { Value: 32 }), Is.True);

            Assert.That(mulRegisters, Does.Not.Contain("eax"));
            Assert.That(mulRegisters, Does.Not.Contain("edx"));
            Assert.That(mulIsil.Any(i => i.OpCode == OpCode.NumericConvert
                && i.Operands[1] is TypeAnalysisContext { FullName: "System.UInt64" }), Is.True);
            Assert.That(mulIsil.Any(i => i.OpCode == OpCode.ShiftRightUnsigned
                && i.Operands[2] is Immediate { Value: 32 }), Is.True);
        }
    }

    [Test]
    public void UnsignedShiftDivRemEmitUnsignedIsilAndCilOpcodes()
    {
        // shr eax, 2; sar ecx, 2; div r8d; idiv r9d
        var isil = LiftMethod(_app, "c1e802" + "c1f902" + "41f7f0" + "41f7f9");

        using (Assert.EnterMultipleScope())
        {
            Assert.That(isil.Any(i => i.OpCode == OpCode.ShiftRightUnsigned), Is.True);
            Assert.That(isil.Any(i => i.OpCode == OpCode.ShiftRight), Is.True);
            Assert.That(isil.Any(i => i.OpCode == OpCode.DivideUnsigned), Is.True);
            Assert.That(isil.Any(i => i.OpCode == OpCode.ModuloUnsigned), Is.True);
            Assert.That(isil.Any(i => i.OpCode == OpCode.Divide), Is.True);
            Assert.That(isil.Any(i => i.OpCode == OpCode.Modulo), Is.True);
        }

        var module = NewModule();
        var uintType = _app.SystemTypes.SystemUInt32Type;
        var a = Local("a", new Register(1, "rcx", 1), uintType);
        var b = Local("b", new Register(2, "rdx", 1), uintType);
        var r1 = Local("r1", new Register(3, "rax", 1), uintType);
        var r2 = Local("r2", new Register(4, "r8", 1), uintType);
        var r3 = Local("r3", new Register(5, "r9", 1), uintType);

        var method = CreateMethod(_app, uintType, [uintType, uintType], ["a", "b"],
        [
            new Instruction(0, OpCode.ShiftRightUnsigned, r1, a, new Immediate(2)),
            new Instruction(1, OpCode.DivideUnsigned, r2, r1, b),
            new Instruction(2, OpCode.ModuloUnsigned, r3, r2, b),
            new Instruction(3, OpCode.Return, r3),
        ], [a, b], [a, b, r1, r2, r3]);

        var ops = OpCodes(Emit(method, module)).ToList();
        using (Assert.EnterMultipleScope())
        {
            Assert.That(ops, Does.Contain(CilOpCodes.Shr_Un));
            Assert.That(ops, Does.Contain(CilOpCodes.Div_Un));
            Assert.That(ops, Does.Contain(CilOpCodes.Rem_Un));
        }
    }

    [Test]
    public void UnsignedIntegerComparisonsEmitUnsignedCilOpcodesAndDoNotFoldUintMaxForWideOperands()
    {
        var module = NewModule();
        var ulongType = _app.SystemTypes.SystemUInt64Type;
        var boolType = _app.SystemTypes.SystemBooleanType;
        var wide = Local("wide", new Register(1, "rcx", 1), ulongType);
        var cf = Local("CF", new Register(2, "CF", 1));
        var result = Local("result", new Register(3, "rax", 1), boolType);
        var move = new Instruction(1, OpCode.Move, result, cf);

        // Comparing a 64-bit ulong against 4294967295 (uint.MaxValue) must NOT simplify as all-ones!
        var method = CreateMethod(_app, boolType, [ulongType], ["wide"],
        [
            new Instruction(0, OpCode.CheckLessUnsigned, cf, wide, new Immediate(4294967295L)),
            move,
            new Instruction(2, OpCode.Return, result),
        ], [wide], [wide, cf, result]);

        FlagConditionRecovery.Run(method);
        Assert.That(move.OpCode, Is.EqualTo(OpCode.CheckLessUnsigned),
            "4294967295 is not the unsigned maximum of a 64-bit operand");

        DeadCodeEliminator.Run(method);
        var ops = OpCodes(Emit(method, module)).ToList();
        Assert.That(ops, Does.Contain(CilOpCodes.Clt_Un));
    }

    [Test]
    public void LogicalNotAndBitwiseNotFoldAndEmitDistinctly()
    {
        // x86 `not eax` lifts to BitwiseNot
        var notIsil = LiftMethod(_app, "f7d0");
        Assert.That(notIsil.Any(i => i.OpCode == OpCode.BitwiseNot), Is.True);
        Assert.That(notIsil.Any(i => i.OpCode == OpCode.Not), Is.False);

        // ConstantFolder: logical Not(1) == 0, Not(0) == 1; BitwiseNot(1) == -2
        var rLog1 = Local("rLog1", new Register(1, "rax", 1));
        var rLog0 = Local("rLog0", new Register(2, "rcx", 1));
        var rBit1 = Local("rBit1", new Register(3, "rdx", 1));
        var iLog1 = new Instruction(0, OpCode.Not, rLog1, new Immediate(1));
        var iLog0 = new Instruction(1, OpCode.Not, rLog0, new Immediate(0));
        var iBit1 = new Instruction(2, OpCode.BitwiseNot, rBit1, new Immediate(1));
        var foldCfg = new ISILControlFlowGraph([iLog1, iLog0, iBit1, new Instruction(3, OpCode.Return)]);

        ConstantFolder.Run(foldCfg);
        using (Assert.EnterMultipleScope())
        {
            Assert.That(iLog1.Operands[1], Is.EqualTo(new Immediate(0)), "logical !1 must fold to 0, not ~1 (-2)");
            Assert.That(iLog0.Operands[1], Is.EqualTo(new Immediate(1)));
            Assert.That(iBit1.Operands[1], Is.EqualTo(new Immediate(~1L)));
        }

        // IL emission: OpCode.Not emits ceq 0 even on untyped/int local; OpCode.BitwiseNot emits CilOpCodes.Not
        var module = NewModule();
        var intType = _app.SystemTypes.SystemInt32Type;
        var input = Local("input", new Register(1, "rcx", 1), intType);
        var logOut = Local("logOut", new Register(2, "rax", 1), intType);
        var bitOut = Local("bitOut", new Register(3, "rdx", 1), intType);
        var method = CreateMethod(_app, intType, [intType], ["input"],
        [
            new Instruction(0, OpCode.Not, logOut, input),
            new Instruction(1, OpCode.BitwiseNot, bitOut, input),
            new Instruction(2, OpCode.Add, logOut, logOut, bitOut),
            new Instruction(3, OpCode.Return, logOut),
        ], [input], [input, logOut, bitOut]);

        var ops = OpCodes(Emit(method, module)).ToList();
        using (Assert.EnterMultipleScope())
        {
            Assert.That(ops, Does.Contain(CilOpCodes.Ceq));
            Assert.That(ops, Does.Contain(CilOpCodes.Not));
        }
    }

    [Test]
    public void RegisterNarrowingCastsLiftToNumericConvertAndEmitConvOpcodes()
    {
        // movzx eax, cl (0fb6c1); movsx edx, cx (0fbfd1); cbw (6698); cwde (98)
        var isil = LiftMethod(_app, "0fb6c1" + "0fbfd1" + "6698" + "98");
        var convertedTypes = isil
            .Where(i => i.OpCode == OpCode.NumericConvert)
            .Select(i => ((TypeAnalysisContext)i.Operands[1]).FullName)
            .ToList();

        Assert.That(convertedTypes, Is.EqualTo(new[]
        {
            "System.Byte",
            "System.Int16",
            "System.SByte",
            "System.Int16",
        }));

        // Verify BooleanFlagSimplifier collapses movzx(Byte, bool) back to bool
        var boolType = _app.SystemTypes.SystemBooleanType;
        var byteType = _app.SystemTypes.SystemByteType;
        var flag = Local("flag", new Register(1, "rax", 1), boolType);
        var extended = Local("ext", new Register(1, "rax", 2), byteType);
        var conv = new Instruction(0, OpCode.NumericConvert, extended, byteType, flag);
        var boolMethod = Method(_app, [conv, new Instruction(1, OpCode.Return, extended)], flag, extended);

        BooleanFlagSimplifier.Run(boolMethod);
        Assert.That(conv.OpCode, Is.EqualTo(OpCode.Move));
        Assert.That(extended.Type, Is.SameAs(boolType));

        // Verify IL generation emits conv.u1 / conv.i2 / conv.i1
        var module = NewModule();
        var intType = _app.SystemTypes.SystemInt32Type;
        var src = Local("src", new Register(1, "rcx", 1), intType);
        var bOut = Local("bOut", new Register(2, "rax", 1), byteType);
        var sOut = Local("sOut", new Register(3, "rdx", 1), _app.SystemTypes.SystemInt16Type);
        var emitMethod = CreateMethod(_app, intType, [intType], ["src"],
        [
            new Instruction(0, OpCode.NumericConvert, bOut, byteType, src),
            new Instruction(1, OpCode.NumericConvert, sOut, _app.SystemTypes.SystemInt16Type, bOut),
            new Instruction(2, OpCode.Return, sOut),
        ], [src], [src, bOut, sOut]);

        var ops = OpCodes(Emit(emitMethod, module)).ToList();
        using (Assert.EnterMultipleScope())
        {
            Assert.That(ops, Does.Contain(CilOpCodes.Conv_U1));
            Assert.That(ops, Does.Contain(CilOpCodes.Conv_I2));
        }
    }

    [Test]
    public void UnsignedIntToFloatNumericConvertEmitsConvRUnBeforeConvR4()
    {
        var module = NewModule();
        var uintType = _app.SystemTypes.SystemUInt32Type;
        var singleType = _app.SystemTypes.SystemSingleType;
        var uVal = Local("uVal", new Register(1, "rcx", 1), uintType);
        var fVal = Local("fVal", new Register(2, "xmm0", 1), singleType);

        var method = CreateMethod(_app, singleType, [uintType], ["uVal"],
        [
            new Instruction(0, OpCode.NumericConvert, fVal, singleType, uVal),
            new Instruction(1, OpCode.Return, fVal),
        ], [uVal], [uVal, fVal]);

        var ops = OpCodes(Emit(method, module)).ToList();
        var convRUnIndex = ops.IndexOf(CilOpCodes.Conv_R_Un);
        var convR4Index = ops.IndexOf(CilOpCodes.Conv_R4);
        Assert.That(convRUnIndex, Is.GreaterThanOrEqualTo(0));
        Assert.That(convR4Index, Is.EqualTo(convRUnIndex + 1));
    }

    [Test]
    public void SimdLiftsPxorVaddssAndNegatePropagatesFloatType()
    {
        // pxor xmm0, xmm0 (660fefc0); vaddss xmm0, xmm1, xmm2 (c5f258c2); vsubsd xmm0, xmm1, xmm2 (c5f35cc2)
        var isil = LiftMethod(_app, "660fefc0" + "c5f258c2" + "c5f35cc2");
        using (Assert.EnterMultipleScope())
        {
            Assert.That(isil.Any(i => i.OpCode == OpCode.Move && i.Operands[1] is Immediate { Value: 0 }), Is.True);
            Assert.That(isil.Any(i => i.OpCode == OpCode.Add && i.ResultTypeHint?.FullName == "System.Single"), Is.True);
            Assert.That(isil.Any(i => i.OpCode == OpCode.Subtract && i.ResultTypeHint?.FullName == "System.Double"), Is.True);
            Assert.That(isil.Any(i => i.OpCode == OpCode.NotImplemented), Is.False);
        }

        // Unary Negate propagates float type from source to untyped destination
        var floatSrc = Local("f", _app.SystemTypes.SystemSingleType);
        var negDst = Local("neg");
        var method = Method(_app, [new Instruction(0, OpCode.Negate, negDst, floatSrc), new Instruction(1, OpCode.Return, negDst)], floatSrc, negDst);
        LocalVariables.PropagateTypesSweep(method);
        Assert.That(negDst.Type, Is.SameAs(_app.SystemTypes.SystemSingleType));
    }

    [Test]
    public void ComparisonAgainstFloatLiteralTypesZeroSiblingAsFloat()
    {
        var module = NewModule();
        var boolType = _app.SystemTypes.SystemBooleanType;
        var res = Local("res", new Register(1, "rax", 1), boolType);
        var method = CreateMethod(_app, boolType, [], [],
        [
            new Instruction(0, OpCode.CheckLess, res, new Immediate(0), new FloatLiteral(1.5f)),
            new Instruction(1, OpCode.Return, res),
        ], [], [res]);

        var ops = OpCodes(Emit(method, module)).ToList();
        Assert.That(ops.Count(o => o == CilOpCodes.Ldc_R4), Is.EqualTo(2),
            "comparing 0 against FloatLiteral(1.5f) should emit ldc.r4 0.0, not ldc.i4.0");
    }
}
