using System;
using System.Collections.Generic;
using System.Linq;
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

/// <summary>
/// Integer ALU instructions carry EFLAGS on x86. The lifter has to publish them, or a branch after
/// `sub`/`inc`/`dec`/`xor reg, reg` reads whatever the previous comparison left behind - which is how
/// a peeled switch collapsed into `if (!flag) { if (!flag) ... }` and how an initialised `.data`
/// flag load stayed alive past its guard.
/// </summary>
public class EflagsAndLoopCounterTests
{
    [TestCase("83e901", 1, 0, 1)] // sub ecx, 1
    [TestCase("83e901", 5, 4, 0)]
    [TestCase("83c101", 1, 2, 0)] // add ecx, 1
    [TestCase("ffc9", 1, 0, 1)] // dec ecx
    [TestCase("ffc1", 2, 3, 0)] // inc ecx
    public void IntegerAluInstructionsRewriteTheZeroFlag(string bytes, int input, int result, int zero)
    {
        var registers = new Dictionary<string, double> { ["rcx"] = input };
        Evaluate(Lift(bytes), registers);

        using (Assert.EnterMultipleScope())
        {
            Assert.That(registers["rcx"], Is.EqualTo(result));
            Assert.That(registers["ZF"], Is.EqualTo(zero));
        }
    }

    [TestCase("ffc8")] // dec eax: ZF, SF and OF follow the result
    [TestCase("ffc0")] // inc eax
    public void IncrementAndDecrementLeaveTheCarryFlagAlone(string bytes)
    {
        var registers = new Dictionary<string, double> { ["rax"] = 2 };
        Assert.That(Evaluate(Lift("83f803"), registers), Is.Zero); // cmp eax, 3
        Assert.That(registers["CF"], Is.EqualTo(1));

        Evaluate(Lift(bytes), registers);
        Assert.That(registers["CF"], Is.EqualTo(1), "INC/DEC must not modify CF");
    }

    [Test]
    public void GeneralPurposeSelfXorSetsEveryFlagItReaches()
    {
        var registers = new Dictionary<string, double> { ["ZF"] = 0, ["SF"] = 1, ["CF"] = 1, ["OF"] = 1 };
        Evaluate(Lift("31c0"), registers); // xor eax, eax

        using (Assert.EnterMultipleScope())
        {
            Assert.That(registers["rax"], Is.Zero);
            Assert.That(registers["ZF"], Is.EqualTo(1));
            Assert.That(registers["SF"], Is.Zero);
            Assert.That(registers["CF"], Is.Zero);
            Assert.That(registers["OF"], Is.Zero);
        }
    }

    [TestCase("660fefc0")] // pxor xmm0, xmm0
    [TestCase("0f57c0")] // xorps xmm0, xmm0
    public void VectorZeroingDoesNotTouchTheIntegerFlags(string bytes)
    {
        var instructions = Lift(bytes);
        Assert.That(MentionsFlag(instructions), Is.False, "SSE zeroing leaves EFLAGS untouched");
    }

    [Test]
    public void StackShiftDoesNotProduceFlags()
    {
        Assert.That(MentionsFlag(Lift("4883ec20")), Is.False); // sub rsp, 20h
        Assert.That(MentionsFlag(Lift("4883c420")), Is.False); // add rsp, 20h
    }

    [Test]
    public void BranchAfterSubtractRecoversTheSubtractedOperand()
    {
        // This is the shape MSVC emits for a 3..5 case switch: each `je` hangs off its own `sub`.
        var graph = StraightLineGraph("85c9", "7400", "83e901", "7400");

        var zeroFlags = FlagDefinitions(graph, "ZF").ToList();
        Assert.That(zeroFlags, Has.Count.EqualTo(2), "each branch must own its zero flag");
        Assert.That(zeroFlags[0], Is.Not.SameAs(zeroFlags[1]));

        // The second branch compares the pre-subtraction value with the subtracted constant, so it
        // is `ecx == 1` rather than a second read of the `test ecx, ecx` zero flag.
        Assert.That(zeroFlags[1].OpCode, Is.EqualTo(OpCode.CheckEqual));
        Assert.That(RegisterName(zeroFlags[1].Operands[1]), Is.EqualTo("SUB_LHS"));
        Assert.That(zeroFlags[1].Operands[2], Is.EqualTo(new Immediate(1)));
    }

    [Test]
    public void PeelingCompareAfterSubtractsRecoversEveryArm()
    {
        // test ecx,ecx; je; sub ecx,1; je; sub ecx,1; je; cmp ecx,1; jne
        var graph = StraightLineGraph("85c9", "7400", "83e901", "7400", "83e901", "7400", "83f901", "7500");

        var zeroFlags = FlagDefinitions(graph, "ZF").ToList();
        Assert.That(zeroFlags, Has.Count.EqualTo(4));

        // Each `je` recovers `ecx == 1` on its own subtraction; the final `jne` is the negation.
        for (var arm = 1; arm < 3; arm++)
        {
            Assert.That(zeroFlags[arm].OpCode, Is.EqualTo(OpCode.CheckEqual));
            Assert.That(RegisterName(zeroFlags[arm].Operands[1]), Is.EqualTo("SUB_LHS"));
            Assert.That(zeroFlags[arm].Operands[2], Is.EqualTo(new Immediate(1)));
        }

        Assert.That(zeroFlags[3].OpCode, Is.EqualTo(OpCode.CheckNotEqual));
        Assert.That(RegisterName(zeroFlags[3].Operands[1]), Is.EqualTo("rcx"));
        Assert.That(zeroFlags[3].Operands[2], Is.EqualTo(new Immediate(1)));
    }

    [Test]
    public void ComparingAgainstTheAllOnesConstantKeepsItsUnsignedMeaning()
    {
        // `cmp eax, 0FFFFFFFFh` lifts the immediate zero-extended as 4294967295, the unsigned maximum.
        var graph = StraightLineGraph("3dffffffff", "7200");

        var carry = FlagDefinitions(graph, "CF").Single();
        Assert.That(carry.OpCode, Is.EqualTo(OpCode.CheckNotEqual));
        Assert.That(carry.Operands[2], Is.EqualTo(new Immediate(4294967295L)));
    }

    [Test]
    public void LoopCounterBuiltFromConstantsAndIncrementTypesAsInt32()
    {
        var method = NewMethod(new List<Instruction>(), out var app);
        var phi = Local("i_phi");
        var step = Local("i_step");
        var compare = Local("cmp");
        method.ControlFlowGraph = new ISILControlFlowGraph([
            new(0, OpCode.Phi, phi, new Immediate(0), step),
            new(1, OpCode.Add, step, phi, new Immediate(1)),
            new(2, OpCode.CheckLess, compare, phi, new Immediate(2)),
            new(3, OpCode.Return, compare),
        ]);

        LocalVariables.PropagateTypesSweep(method);

        using (Assert.EnterMultipleScope())
        {
            Assert.That(phi.Type?.FullName, Is.EqualTo("System.Int32"));
            Assert.That(step.Type?.FullName, Is.EqualTo("System.Int32"));
        }

        Assert.That(app.SystemTypes.SystemInt32Type, Is.Not.Null);
    }

    [TestCase(4294967295L, "System.Int32")] // mov eax, -1 lifts as the zero-extended bit pattern
    [TestCase(-1L, "System.Int32")]
    [TestCase(2147483648L, "System.Int32")]
    [TestCase(4294967296L, "System.Int64")]
    public void PhiOfIntegerConstantsTypesByItsWidestArm(long value, string expected)
    {
        var method = NewMethod(new List<Instruction>(), out _);
        var destination = Local("value");
        method.ControlFlowGraph = new ISILControlFlowGraph([
            new(0, OpCode.Phi, destination, new Immediate(0), new Immediate(value)),
            new(1, OpCode.Return, destination),
        ]);

        LocalVariables.PropagateTypesSweep(method);

        Assert.That(destination.Type?.FullName, Is.EqualTo(expected));
    }

    [Test]
    public void OrderedComparisonAgainstArrayLengthTypesItsOperand()
    {
        var method = NewMethod(new List<Instruction>(), out var app);
        var counter = Local("counter");
        var array = Local("array", new SzArrayTypeAnalysisContext(app.SystemTypes.SystemInt32Type));
        var compare = Local("cmp");
        method.ControlFlowGraph = new ISILControlFlowGraph([
            new(0, OpCode.CheckLess, compare, counter, new ArrayLength(array)),
            new(1, OpCode.Return, compare),
        ]);

        LocalVariables.PropagateTypesSweep(method);

        Assert.That(counter.Type?.FullName, Is.EqualTo("System.Int32"));
    }

    [Test]
    public void EqualityAgainstZeroDoesNotTypeANullCheck()
    {
        var method = NewMethod(new List<Instruction>(), out _);
        var reference = Local("reference");
        var compare = Local("cmp");
        method.ControlFlowGraph = new ISILControlFlowGraph([
            new(0, OpCode.CheckEqual, compare, reference, new Immediate(0)),
            new(1, OpCode.Return, compare),
        ]);

        LocalVariables.PropagateTypesSweep(method);

        Assert.That(reference.Type, Is.Null, "comparing with zero is also how a null reference is tested");
    }

    [Test]
    public void EqualityAgainstANonZeroConstantTypesAStateComparison()
    {
        var method = NewMethod(new List<Instruction>(), out _);
        var state = Local("state");
        var compare = Local("cmp");
        method.ControlFlowGraph = new ISILControlFlowGraph([
            new(0, OpCode.CheckEqual, compare, state, new Immediate(5)),
            new(1, OpCode.Return, compare),
        ]);

        LocalVariables.PropagateTypesSweep(method);

        Assert.That(state.Type?.FullName, Is.EqualTo("System.Int32"));
    }

    [Test]
    public void IndexedArrayAccessTypesItsIndex()
    {
        var method = NewMethod(new List<Instruction>(), out var app);
        var array = Local("array", new SzArrayTypeAnalysisContext(app.SystemTypes.SystemInt32Type));
        var index = Local("index");
        var element = Local("element");
        method.ControlFlowGraph = new ISILControlFlowGraph([
            new(0, OpCode.Move, element, new MemoryOperand(array, index, 0, 4)),
            new(1, OpCode.Return, element),
        ]);

        LocalVariables.PropagateTypesSweep(method);

        Assert.That(index.Type?.FullName, Is.EqualTo("System.Int32"));
    }

    [Test]
    public void PointerStepperIsNotTypedAsAnInteger()
    {
        var method = NewMethod(new List<Instruction>(), out var app);
        var pointer = Local("pointer");
        var step = Local("pointer_step");
        var array = Local("array", new SzArrayTypeAnalysisContext(app.SystemTypes.SystemInt32Type));
        method.ControlFlowGraph = new ISILControlFlowGraph([
            new(0, OpCode.Phi, pointer, new Immediate(0), step),
            new(1, OpCode.Add, step, pointer, new Immediate(8)),
            // Walking an array through a raw byte pointer never becomes managed integer arithmetic.
            new(2, OpCode.Move, Local("loaded"), new MemoryOperand(step)),
            new(3, OpCode.Return, array),
        ]);

        LocalVariables.PropagateTypesSweep(method);

        Assert.That(pointer.Type, Is.Null);
    }

    private static bool MentionsFlag(IEnumerable<Instruction> instructions) =>
        instructions.SelectMany(instruction => instruction.Operands)
            .Any(operand => operand is Register register && register.Name is "ZF" or "SF" or "CF" or "OF" or "PF");

    private static string? RegisterName(IOperand operand) => (operand as LocalVariable)?.Register.Name;

    // The flag pseudo-registers own one definition each; the recovery pass rewrites that definition
    // into the relational comparison the branch actually performs.
    private static IEnumerable<Instruction> FlagDefinitions(ISILControlFlowGraph graph, string flag)
    {
        var defs = new Dictionary<LocalVariable, Instruction>();
        foreach (var instruction in graph.Instructions)
            if (instruction.Destination is LocalVariable destination)
                defs[destination] = instruction;

        return graph.Instructions
            .Where(instruction => instruction.OpCode == OpCode.ConditionalJump)
            .Select(instruction => defs[(LocalVariable)instruction.Operands[1]]);
    }

    /// <summary>
    /// Lifts each machine-code fragment, joins them into one straight-line block whose branches all
    /// target a trailing return, and runs the pipeline stages a real method sees before recovery.
    /// </summary>
    private static ISILControlFlowGraph StraightLineGraph(params string[] fragments)
    {
        var instructions = new List<Instruction>();
        foreach (var fragment in fragments)
            instructions.AddRange(Lift(fragment));

        var exit = new Instruction(instructions.Count, OpCode.Return);
        instructions.Add(exit);
        foreach (var jump in instructions.Where(instruction => instruction.OpCode == OpCode.ConditionalJump))
            jump.SetOperand(0, exit);

        var graph = new ISILControlFlowGraph(instructions);
        SsaForm.Build(graph, new DominatorInfo(graph));

        // Mirror LocalVariables.CreateAll: one local per SSA register version.
        var locals = new Dictionary<Register, LocalVariable>();
        foreach (var instruction in graph.Instructions)
            for (var i = 0; i < instruction.Operands.Count; i++)
                if (instruction.Operands[i] is Register register)
                {
                    if (!locals.TryGetValue(register, out var local))
                        locals[register] = local = new LocalVariable(register.Name, register);
                    instruction.SetOperand(i, local);
                }

        FlagConditionRecovery.Run(graph);
        return graph;
    }

    private sealed class SyntheticMethod(ApplicationAnalysisContext app) : MethodAnalysisContext(app)
    {
        public override ulong UnderlyingPointer => 0x1000;
        public override TypeAnalysisContext DefaultReturnType => AppContext.SystemTypes.SystemVoidType;
    }

    private static SyntheticMethod NewMethod(List<Instruction> instructions, out ApplicationAnalysisContext app)
    {
        Cpp2IlApi.ResetInternalState();
        app = TestGameLoader.LoadSimple2019Game();
        var method = new SyntheticMethod(app)
        {
            ControlFlowGraph = new ISILControlFlowGraph(instructions),
            Locals = [],
            ParameterLocals = [],
        };
        return method;
    }

    private static LocalVariable Local(string name, TypeAnalysisContext? type = null) =>
        new(name, new Register(null, name), type);

    private static List<Instruction> Lift(string bytes)
    {
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(Convert.FromHexString(bytes)));
        return new X86InstructionSet().GetIsilFromInstruction(decoder.Decode());
    }

    /// <summary>
    /// Interprets the lifted flag cluster the way the hardware would, so the flag definitions the
    /// lifter publishes are checked for value and not just for shape.
    /// </summary>
    private static double Evaluate(IEnumerable<Instruction> instructions, Dictionary<string, double> registers)
    {
        double Read(IOperand operand) => operand switch
        {
            Register register => registers.TryGetValue(register.Name, out var value) ? value : 0,
            Immediate immediate => immediate.Value,
            _ => throw new ArgumentException($"Unexpected operand: {operand}"),
        };

        foreach (var instruction in instructions)
        {
            if (instruction.OpCode == OpCode.ConditionalJump)
                return Read(instruction.Operands[1]);

            if (instruction.Operands[0] is not Register destination)
                continue;

            var left = Read(instruction.Operands[1]);
            var right = instruction.Operands.Count > 2 ? Read(instruction.Operands[2]) : 0;
            registers[destination.Name] = instruction.OpCode switch
            {
                OpCode.Move => left,
                OpCode.Add => left + right,
                OpCode.Subtract => left - right,
                OpCode.Multiply => left * right,
                OpCode.Negate => -left,
                OpCode.CheckEqual => left == right ? 1 : 0,
                OpCode.CheckNotEqual => left != right ? 1 : 0,
                OpCode.CheckLess => left < right ? 1 : 0,
                OpCode.CheckGreater => left > right ? 1 : 0,
                OpCode.CheckLessOrEqual => left <= right ? 1 : 0,
                OpCode.CheckGreaterOrEqual => left >= right ? 1 : 0,
                OpCode.CheckLessUnsigned => (ulong)(long)left < (ulong)(long)right ? 1 : 0,
                OpCode.CheckGreaterUnsigned => (ulong)(long)left > (ulong)(long)right ? 1 : 0,
                OpCode.CheckLessOrEqualUnsigned => (ulong)(long)left <= (ulong)(long)right ? 1 : 0,
                OpCode.CheckGreaterOrEqualUnsigned => (ulong)(long)left >= (ulong)(long)right ? 1 : 0,
                OpCode.And => (long)left & (long)right,
                OpCode.Or => (long)left | (long)right,
                OpCode.Xor => (long)left ^ (long)right,
                OpCode.Not => left == 0 ? 1 : 0,
                OpCode.BitwiseNot => ~(long)left,
                OpCode.ShiftLeft => (long)left << (int)right,
                OpCode.ShiftRight => (long)left >> (int)right,
                OpCode.ShiftRightUnsigned => unchecked((long)((ulong)(long)left >> (int)right)),
                _ => throw new ArgumentException($"Unexpected opcode: {instruction.OpCode}")
            };
        }

        return 0;
    }
}
