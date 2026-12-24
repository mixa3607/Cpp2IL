using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Iced.Intel;
using Instruction = Cpp2IL.Core.ISIL.Instruction;
using MemoryOperand = Cpp2IL.Core.ISIL.MemoryOperand;
using Register = Cpp2IL.Core.ISIL.Register;

namespace Cpp2IL.Core.Tests;

public class X86LifterTests
{
    [TestCase(64, "488b44c8f8", "rax", -8)]
    [TestCase(64, "488b44ccf8", "rsp", -8)]
    [TestCase(64, "488b440c00", "rsp", 0, 1)]
    [TestCase(64, "488b04cdf8ffffff", null, -8)]
    [TestCase(32, "8b44c8f8", "rax", -8)]
    public void KeepsIndexAndSignedDisplacement(int bitness, string bytes, string? baseRegister, long displacement, int scale = 8)
    {
        var memory = (MemoryOperand)Lift(bytes, bitness).Single().Operands[1];
        using (Assert.EnterMultipleScope())
        {
            Assert.That(memory.Base?.ToString(), Is.EqualTo(baseRegister));
            Assert.That(memory.Index?.ToString(), Is.EqualTo("rcx"));
            Assert.That(memory.Addend, Is.EqualTo(displacement));
            Assert.That(memory.Scale, Is.EqualTo(scale));
        }
    }

    [Test]
    public void MemoryJumpRetainsItsIndirectTarget()
    {
        var jump = Lift("41ffa108040000").Single(); // jmp qword ptr [r9 + 0x408]
        Assert.That(jump.OpCode, Is.EqualTo(OpCode.IndirectJump));
        Assert.That(jump.Operands[0], Is.EqualTo(new MemoryOperand(new Register(null, "r9"), addend: 0x408)));
    }

    [TestCase("0f2ec1", 4d, 4d, 0, 1, 0)] // UCOMISS
    [TestCase("0f2fc1", 1d, 4d, 0, 0, 1)] // COMISS
    [TestCase("660f2ec1", 4d, 1d, 0, 0, 0)] // UCOMISD
    [TestCase("660f2fc1", double.NaN, 1d, 1, 1, 1)] // COMISD
    [TestCase("0f2ec1", 1d, double.NaN, 1, 1, 1)]
    [TestCase("660f2ec1", double.PositiveInfinity, double.PositiveInfinity, 0, 1, 0)]
    [TestCase("0f2ec1", 0d, -0d, 0, 1, 0)]
    public void FloatingComparisonsMatchFlagsAndParityConsumers(string bytes, double left, double right, int parity, int zero, int carry)
    {
        var values = new Dictionary<string, double> { ["xmm0"] = left, ["xmm1"] = right };
        Evaluate(Lift(bytes), values);

        using (Assert.EnterMultipleScope())
        {
            Assert.That(values["PF"], Is.EqualTo(parity));
            Assert.That(values["ZF"], Is.EqualTo(zero));
            Assert.That(values["CF"], Is.EqualTo(carry));
            Assert.That(values["SF"], Is.Zero);
            Assert.That(values["OF"], Is.Zero);
            Assert.That(Evaluate(Lift("7a04"), values), Is.EqualTo(parity)); // jp
            Assert.That(Evaluate(Lift("7b04"), values), Is.EqualTo(1 - parity)); // jnp
            Evaluate(Lift("0f9ac0"), values); // setp al
            Assert.That(values["rax"], Is.EqualTo(parity));
            Evaluate(Lift("0f9bc0"), values); // setnp al
            Assert.That(values["rax"], Is.EqualTo(1 - parity));
        }
    }

    [TestCase("85c0", 3, 1)] // even parity despite low bit set
    [TestCase("85c0", 2, 0)] // odd parity despite low bit clear
    [TestCase("83f801", 4, 1)] // cmp eax, 1 has even parity for 4 - 1
    public void IntegerParityUsesAllEightResultBits(string bytes, int value, int parity)
    {
        var values = new Dictionary<string, double> { ["rax"] = value };
        Evaluate(Lift(bytes), values);
        Assert.That(values["PF"], Is.EqualTo(parity));
    }

    [Test]
    public void BitTestFeedsCarryBranch()
    {
        var values = new Dictionary<string, double> { ["rax"] = 8 };
        Evaluate(Lift("0fbae003"), values); // bt eax, 3
        Assert.That(Evaluate(Lift("7200"), values), Is.EqualTo(1)); // jb
    }

    [Test]
    public void LockedXaddWritesTheSumAndExchangesTheOldValue()
    {
        var xadd = Lift("f00fc15028"); // lock xadd [rax+28h], edx
        var memory = new MemoryOperand(new Register(null, "rax"), addend: 0x28);
        Assert.That(xadd.Select(instruction => instruction.OpCode), Is.EqualTo(new[] { OpCode.Move, OpCode.Add, OpCode.Move }));
        Assert.That(xadd[0].Operands[1], Is.EqualTo(memory));
        Assert.That(xadd[1].Operands[0], Is.EqualTo(memory));
        Assert.That(xadd[2].Operands, Is.EqualTo(new[] { new Register(null, "rdx"), xadd[0].Operands[0] }));
    }

    [TestCase("f6e3")]
    [TestCase("66f7e3")]
    [TestCase("f7e3")]
    public void OneOperandUnsignedMultiplyUsesAccumulator(string bytes)
    {
        var multiply = Lift(bytes);
        Assert.That(multiply[0].OpCode, Is.EqualTo(OpCode.Multiply));
        Assert.That(multiply.Any(instruction => instruction.OpCode == OpCode.NotImplemented), Is.False);
    }

    [Test]
    public void MatchingParityAndNotEqualBranchesBecomeOneManagedCondition()
    {
        var instructions = LiftMethod("0f2ec17a027500c3"); // ucomiss xmm0,xmm1; jp ret; jne ret; ret
        var branch = instructions.Single(i => i.OpCode == OpCode.ConditionalJump);
        Assert.That(branch.Operands[0], Is.SameAs(instructions[^1]));

        var registers = new Dictionary<string, double> { ["xmm0"] = 5, ["xmm1"] = 5 };
        Assert.That(Evaluate(instructions, registers), Is.Zero);
        registers["xmm1"] = double.NaN;
        Assert.That(Evaluate(instructions, registers), Is.EqualTo(1));
    }

    [Test]
    public void FloatingCompareUsesTypedVectorZeroAcrossBothPaths()
    {
        // xorps xmm7,xmm7; test eax,eax; je compare; nop; compare: ucomiss xmm0,xmm7; ret
        var instructions = LiftMethod("0f57ff85c07401900f2ec7c3");
        var equality = instructions.Single(i => i.Destination is Register { Name: "FLOAT_COMPARE_EQUAL" });
        Assert.That(equality.Operands[2], Is.EqualTo(new FloatLiteral(0)));
    }

    [Test]
    public void PackedExtractionUsesTheMemorySnapshotBeforeAnInterveningStore()
    {
        // movups xmm2,[rbx+50h]; mov dword [rbx+5ch],0; psrldq xmm2,12; movd r8d,xmm2; ret
        var instructions = LiftMethod("0f105350c7435c00000000660f73da0c66410f7ed0c3");
        var memory = new MemoryOperand(new Register(null, "rbx"), addend: 0x5c);
        var capture = instructions[0];

        using (Assert.EnterMultipleScope())
        {
            Assert.That(capture.Operands[1], Is.EqualTo(memory));
            Assert.That(instructions[2].Operands[0], Is.EqualTo(memory));
            Assert.That(instructions[3].Operands, Is.EqualTo(new[] { new Register(null, "xmm2"), capture.Operands[0] }));
            Assert.That(instructions.Any(i => i.OpCode == OpCode.NotImplemented), Is.False);
        }
    }

    [Test]
    public void StackProbePreservesAccumulatorAndProducesLiteralStackShift()
    {
        var hints = NativeHints.Parse("""{"symbols":{"0x1010":"__alloca_probe"}}""");
        // mov eax,2000h; call 1010h; sub rsp,rax; ret
        var instructions = LiftMethod("b800200000e8060000004829c4c3", hints);
        Assert.That(instructions.Select(i => i.OpCode), Is.EqualTo(new[] { OpCode.Move, OpCode.Nop, OpCode.ShiftStack, OpCode.Return }));
        Assert.That(instructions[2].Operands[0], Is.EqualTo(new Immediate(-0x2000)));
    }

    [Test]
    public void DoubleSquareRootUsesManagedMathCall()
    {
        var instructions = LiftMethod("f20f51c1c3"); // sqrtsd xmm0,xmm1; ret
        var call = instructions[0];
        Assert.That(call.OpCode, Is.EqualTo(OpCode.Call));
        var method = (MethodAnalysisContext)call.Operands[0];
        Assert.That(method.DeclaringType?.FullName, Is.EqualTo("System.Math"));
        Assert.That(method.Name, Is.EqualTo("Sqrt"));
        Assert.That(call.Operands[2], Is.EqualTo(new Register(null, "xmm1")));
    }

    private static List<Instruction> LiftMethod(string bytes, NativeHints? hints = null)
    {
        Cpp2IlApi.ResetInternalState();
        var app = TestGameLoader.LoadSimple2019Game();
        app.NativeHints = hints;
        var method = new SyntheticMethod(app) { RawBytes = new BinarySlice(Convert.FromHexString(bytes)) };
        return new X86InstructionSet().GetIsilFromMethod(method);
    }

    private sealed class SyntheticMethod(ApplicationAnalysisContext app) : MethodAnalysisContext(app)
    {
        public override ulong UnderlyingPointer => 0x1000;
        public override TypeAnalysisContext DefaultReturnType => AppContext.SystemTypes.SystemVoidType;
    }

    private static List<Instruction> Lift(string bytes, int bitness = 64)
    {
        var decoder = Decoder.Create(bitness, new ByteArrayCodeReader(Convert.FromHexString(bytes)));
        return new X86InstructionSet().GetIsilFromInstruction(decoder.Decode());
    }

    private static double Evaluate(IEnumerable<Instruction> instructions, Dictionary<string, double> registers)
    {
        double Read(IOperand operand) => operand switch
        {
            Register register => registers[register.Name],
            Immediate immediate => immediate.Value,
            _ => throw new ArgumentException($"Unexpected operand: {operand}")
        };

        foreach (var instruction in instructions)
        {
            if (instruction.OpCode == OpCode.ConditionalJump)
                return Read(instruction.Operands[1]);

            var destination = (Register)instruction.Operands[0];
            var left = Read(instruction.Operands[1]);
            var right = instruction.Operands.Count == 3 ? Read(instruction.Operands[2]) : 0;
            registers[destination.Name] = instruction.OpCode switch
            {
                OpCode.Move => left,
                OpCode.CheckEqual => left == right ? 1 : 0,
                OpCode.CheckNotEqual => left != right ? 1 : 0,
                OpCode.CheckLess => left < right ? 1 : 0,
                OpCode.CheckLessUnsigned => (ulong)(long)left < (ulong)(long)right ? 1 : 0,
                OpCode.Subtract => left - right,
                OpCode.And => (int)left & (int)right,
                OpCode.Or => (int)left | (int)right,
                OpCode.Xor => (int)left ^ (int)right,
                OpCode.Not => left == 0 ? 1 : 0,
                OpCode.BitwiseNot => ~(int)left,
                OpCode.ShiftRight => (int)left >> (int)right,
                OpCode.ShiftRightUnsigned => (int)((uint)(int)left >> (int)right),
                _ => throw new ArgumentException($"Unexpected opcode: {instruction.OpCode}")
            };
        }
        return 0;
    }
}
