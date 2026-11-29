using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using NUnit.Framework;
using Instruction = Cpp2IL.Core.ISIL.Instruction;
using Register = Cpp2IL.Core.ISIL.Register;

namespace Cpp2IL.Core.Tests;

/// <summary>
/// Scalar operands that the image keeps in a read-only section, and conditional diamonds whose
/// arms hold nothing an execution can observe.
/// </summary>
public class RdataLiteralsAndEmptyBranchesTests
{
    private const int ConstantDistance = 0x200;

    private ApplicationAnalysisContext _app = null!;

    [SetUp]
    public void LoadGame()
    {
        Cpp2IlApi.ResetInternalState();
        _app = TestGameLoader.LoadSimple2019Game();
    }

    [TestCase("f30f5d05", TestName = "MinssReadsTheScalarConstant")]
    [TestCase("f30f5f05", TestName = "MaxssReadsTheScalarConstant")]
    public void ScalarMinMaxReadsItsRoDataOperand(string opcode)
    {
        var isil = LiftAgainstConstant(opcode, 2.5f);

        var assignment = isil.Last(instruction => instruction.OpCode == OpCode.Move);
        using (Assert.EnterMultipleScope())
        {
            Assert.That(assignment.Operands[1], Is.EqualTo(new FloatLiteral(2.5f)),
                "a scalar float constant is a literal, not an unresolved memory load");
            Assert.That(assignment.ResultTypeHint?.FullName, Is.EqualTo("System.Single"));
        }
    }

    [TestCase("f30f5a05", "System.Double", TestName = "ConvertSingleToDoubleReadsTheScalarConstant")]
    [TestCase("f20f5a05", "System.Single", TestName = "ConvertDoubleToSingleReadsTheScalarConstant")]
    public void ScalarConversionsReadTheirRoDataOperand(string opcode, string targetType)
    {
        var conversion = LiftAgainstConstant(opcode, 2.5f)
            .Single(instruction => instruction.OpCode == OpCode.NumericConvert);

        Assert.That(((TypeAnalysisContext)conversion.Operands[1]).FullName, Is.EqualTo(targetType));
        Assert.That(conversion.Operands[2], Is.InstanceOf(targetType == "System.Double"
            ? typeof(FloatLiteral)
            : typeof(DoubleLiteral)), "the source is the constant itself, read at its own width");
    }

    [Test]
    public void AReloadedAbsoluteValueMaskIsRecognisedByAndps()
    {
        var isil = LiftAgainstMask(0x7FFFFFFF, "0f54c8" /* andps xmm1, xmm0 */);

        Assert.That(isil.Any(instruction => instruction.IsCall
                                            && instruction.Operands[0] is MethodAnalysisContext { Name: "Abs" }), Is.True,
            "andps against a register holding the abs mask is an absolute value");
    }

    [Test]
    public void AReloadedSignFlipMaskIsRecognisedByXorps()
    {
        var isil = LiftAgainstMask(0x80000000, "0f57c8" /* xorps xmm1, xmm0 */);

        var negate = isil.SingleOrDefault(instruction => instruction.OpCode == OpCode.Negate);
        Assert.That(negate, Is.Not.Null, "xorps against a register holding the sign mask is a negation");
        Assert.That(negate!.ResultTypeHint?.FullName, Is.EqualTo("System.Single"));
    }

    [Test]
    public void AConditionalWhoseOneArmIsAnEmptyPassThroughBecomesAJump()
    {
        var condition = Local("condition");
        var empty = new Instruction(2, OpCode.Nop);
        var merge = new Instruction(4, OpCode.Return);
        var method = Method(new List<Instruction>
        {
            new(0, OpCode.CheckEqual, condition, Local("left"), Local("right")),
            new(1, OpCode.ConditionalJump, merge, condition),
            empty,
            new(3, OpCode.Jump, merge),
            merge,
        });

        ConstantBranchFolder.Run(method);

        var graph = method.ControlFlowGraph!;
        var branch = graph.Blocks.SelectMany(block => block.Instructions).First(instruction => instruction.Index == 1);
        using (Assert.EnterMultipleScope())
        {
            Assert.That(branch.OpCode, Is.EqualTo(OpCode.Jump));
            Assert.That(graph.FindBlockByInstruction(merge), Is.Not.Null);
            Assert.That(branch.Operands[0], Is.SameAs(graph.FindBlockByInstruction(merge)));
            Assert.That(graph.FindBlockByInstruction(empty), Is.Null, "the empty arm is no longer reachable");
            Assert.That(graph.Blocks.SelectMany(block => block.Instructions)
                .Single(instruction => instruction.Index == 0).OpCode, Is.EqualTo(OpCode.Nop),
                "nothing reads the condition any more");
        }
    }

    [Test]
    public void AConditionalWhoseTwoArmsAreEmptyPassThroughsBecomesAJump()
    {
        var condition = Local("condition");
        var firstArm = new Instruction(2, OpCode.Jump, new Instruction(4, OpCode.Return));
        var merge = (Instruction)firstArm.Operands[0];
        var secondArm = new Instruction(3, OpCode.Jump, merge);
        var method = Method(new List<Instruction>
        {
            new(0, OpCode.CheckEqual, condition, Local("left"), Local("right")),
            new(1, OpCode.ConditionalJump, secondArm, condition),
            firstArm,
            secondArm,
            merge,
        });

        ConstantBranchFolder.Run(method);

        var graph = method.ControlFlowGraph!;
        using (Assert.EnterMultipleScope())
        {
            Assert.That(graph.Blocks.SelectMany(block => block.Instructions).First(instruction => instruction.Index == 1).OpCode,
                Is.EqualTo(OpCode.Jump));
            Assert.That(graph.FindBlockByInstruction(firstArm), Is.Null);
            Assert.That(graph.FindBlockByInstruction(secondArm), Is.Null);
        }
    }

    [Test]
    public void AConditionalWhoseArmHasAnEffectIsKept()
    {
        var condition = Local("condition");
        var merge = new Instruction(4, OpCode.Return);
        var method = Method(new List<Instruction>
        {
            new(0, OpCode.CheckEqual, condition, Local("left"), Local("right")),
            new(1, OpCode.ConditionalJump, merge, condition),
            new(2, OpCode.CallVoid, new Immediate(0x1000)),
            new(3, OpCode.Jump, merge),
            merge,
        });

        ConstantBranchFolder.Run(method);

        var branch = method.ControlFlowGraph!.Blocks.SelectMany(block => block.Instructions)
            .First(instruction => instruction.Index == 1);
        Assert.That(branch.OpCode, Is.EqualTo(OpCode.ConditionalJump), "an arm with a call cannot be skipped");
    }

    private static LocalVariable Local(string name) => new(name, new Register(null, name));

    private InjectedMethodAnalysisContext Method(List<Instruction> instructions) =>
        new(_app.SystemTypes.SystemObjectType, "Test", _app.SystemTypes.SystemVoidType,
            MethodAttributes.Public | MethodAttributes.Static, [])
        {
            ControlFlowGraph = new ISILControlFlowGraph(instructions),
            ParameterLocals = [],
        };

    // A method whose single encoded instruction reads a constant from the image's read-only data,
    // placed so the rip-relative displacement reaches it.
    private List<Instruction> LiftAgainstConstant(string opcode, float value)
    {
        var target = _app.Binary.MapRawAddressToVirtual((uint)RawOffsetOf(BitConverter.GetBytes(value)));
        return Lift(RipRelative(opcode) + "c3", target - ConstantDistance);
    }

    private List<Instruction> LiftAgainstMask(uint lane, string use)
    {
        var bytes = Enumerable.Repeat(BitConverter.GetBytes(lane), 4).SelectMany(word => word).ToArray();
        var target = _app.Binary.MapRawAddressToVirtual((uint)RawOffsetOf(bytes));
        var code = RipRelative("660f6f05" /* movdqa xmm0, [rip+disp] */)
                   + "0f57c9" /* xorps xmm1, xmm1 */ + use + "c3";
        return Lift(code, target - ConstantDistance);
    }

    // The displacement of an 8-byte rip-relative instruction whose method sits ConstantDistance
    // below the constant it reads.
    private static string RipRelative(string opcode)
    {
        var displacement = ConstantDistance - (opcode.Length / 2 + 4);
        return opcode + Convert.ToHexString(BitConverter.GetBytes(displacement).AsSpan(0, 4)).ToLowerInvariant();
    }

    private List<Instruction> Lift(string hex, ulong methodPointer)
    {
        var method = new SyntheticMethod(_app, methodPointer) { RawBytes = new BinarySlice(Convert.FromHexString(hex)) };
        return new X86InstructionSet().GetIsilFromMethod(method);
    }

    private int RawOffsetOf(ReadOnlySpan<byte> pattern)
    {
        var offset = _app.Binary.GetRawBinaryContent().IndexOf(pattern);
        Assert.That(offset, Is.GreaterThan(0), "the test image is expected to contain the constant");
        return offset;
    }

    private sealed class SyntheticMethod(ApplicationAnalysisContext app, ulong pointer) : MethodAnalysisContext(app)
    {
        public override ulong UnderlyingPointer => pointer;
        public override TypeAnalysisContext DefaultReturnType => AppContext.SystemTypes.SystemVoidType;
    }
}
