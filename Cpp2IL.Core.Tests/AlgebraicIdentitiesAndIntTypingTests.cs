using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests;

/// <summary>
/// Algebraic identities that the native code leaves behind: an inlined equality test that compares a
/// subtraction with zero, `test reg, reg` folded as `reg &amp; reg`, and constant arithmetic the
/// generator would otherwise re-emit. Plus the integer types that shifts and multiplies must produce
/// even when nothing else typed their result.
/// </summary>
public class AlgebraicIdentitiesAndIntTypingTests
{
    private ApplicationAnalysisContext _app = null!;

    [SetUp]
    public void LoadGame()
    {
        Cpp2IlApi.ResetInternalState();
        _app = TestGameLoader.LoadSimple2019Game();
    }

    [TestCase(OpCode.CheckEqual)]
    [TestCase(OpCode.CheckNotEqual)]
    public void IntegerDifferenceComparedWithZeroComparesTheOperands(OpCode comparison)
    {
        var left = Local("left");
        var right = Local("right");
        var difference = Local("difference");
        var result = Local("result", _app.SystemTypes.SystemBooleanType);
        var method = Method([
            new(0, OpCode.Subtract, difference, left, right),
            new(1, comparison, result, difference, new Immediate(0)),
            new(2, OpCode.Return, result),
        ], left, right, difference, result);

        Assert.That(ConstantFolder.Run(method), Is.True);

        var compare = method.ControlFlowGraph!.Instructions[1];
        using (Assert.EnterMultipleScope())
        {
            Assert.That(compare.OpCode, Is.EqualTo(comparison));
            Assert.That(compare.Operands, Is.EqualTo(new IOperand[] { result, left, right }));
        }
    }

    [Test]
    public void DifferenceComparedWithZeroFoldsWhenTheZeroIsOnTheLeft()
    {
        var left = Local("left");
        var right = Local("right");
        var difference = Local("difference");
        var result = Local("result", _app.SystemTypes.SystemBooleanType);
        var method = Method([
            new(0, OpCode.Subtract, difference, left, right),
            new(1, OpCode.CheckEqual, result, new Immediate(0), difference),
            new(2, OpCode.Return, result),
        ], left, right, difference, result);

        Assert.That(ConstantFolder.Run(method), Is.True);
        Assert.That(method.ControlFlowGraph!.Instructions[1].Operands,
            Is.EqualTo(new IOperand[] { result, left, right }));
    }

    [Test]
    public void FloatingPointDifferenceComparedWithZeroKeepsItsSubtraction()
    {
        // NaN - NaN is not zero, so `(a - b) == 0` is not `a == b` for a float.
        var doubleType = _app.SystemTypes.SystemDoubleType;
        var left = Local("left", doubleType);
        var right = Local("right", doubleType);
        var difference = Local("difference", doubleType);
        var result = Local("result", _app.SystemTypes.SystemBooleanType);
        var method = Method([
            new(0, OpCode.Subtract, difference, left, right),
            new(1, OpCode.CheckEqual, result, difference, new Immediate(0)),
            new(2, OpCode.Return, result),
        ], left, right, difference, result);

        Assert.That(ConstantFolder.Run(method), Is.False);
        Assert.That(method.ControlFlowGraph!.Instructions[1].Operands[1], Is.SameAs(difference));
    }

    [Test]
    public void DifferenceWithMoreThanOneDefinitionIsNotRewritten()
    {
        var left = Local("left");
        var other = Local("other");
        var difference = Local("difference");
        var result = Local("result", _app.SystemTypes.SystemBooleanType);
        var method = Method([
            new(0, OpCode.Subtract, difference, left, other),
            new(1, OpCode.Subtract, difference, other, left),
            new(2, OpCode.CheckEqual, result, difference, new Immediate(0)),
            new(3, OpCode.Return, result),
        ], left, other, difference, result);

        Assert.That(ConstantFolder.Run(method), Is.False);
        Assert.That(method.ControlFlowGraph!.Instructions[2].Operands[1], Is.SameAs(difference));
    }

    [TestCase(OpCode.Add, 2, 3, 5)]
    [TestCase(OpCode.Subtract, 7, 3, 4)]
    [TestCase(OpCode.Multiply, 6, 7, 42)]
    [TestCase(OpCode.Multiply, 6, 0, 0)]
    public void IntegerConstantsFold(OpCode arithmetic, long left, long right, long expected)
    {
        var result = Local("result", _app.SystemTypes.SystemInt32Type);
        var method = Method([
            new(0, arithmetic, result, new Immediate(left), new Immediate(right)),
            new(1, OpCode.Return, result),
        ], result);

        Assert.That(ConstantFolder.Run(method), Is.True);

        var folded = method.ControlFlowGraph!.Instructions[0];
        using (Assert.EnterMultipleScope())
        {
            Assert.That(folded.OpCode, Is.EqualTo(OpCode.Move));
            Assert.That(folded.Operands[1], Is.EqualTo(new Immediate(expected)));
        }
    }

    [TestCase(OpCode.Add)]
    [TestCase(OpCode.Multiply)]
    public void FloatConstantsDoNotFoldAsIntegers(OpCode arithmetic)
    {
        var single = _app.SystemTypes.SystemSingleType;
        var result = Local("result", single);
        var folded = new Instruction(0, arithmetic, result, new Immediate(2), new Immediate(3))
            { ResultTypeHint = single };
        var method = Method([folded, new(1, OpCode.Return, result)], result);

        Assert.That(ConstantFolder.Run(method), Is.False);
        Assert.That(folded.OpCode, Is.EqualTo(arithmetic));
    }

    [TestCase(OpCode.Multiply, 0, 6, 0)]
    [TestCase(OpCode.Multiply, 6, 0, 0)]
    public void MultiplicationByZeroIsZero(OpCode arithmetic, long left, long right, long expected)
    {
        var value = Local("value", _app.SystemTypes.SystemInt32Type);
        var result = Local("result", _app.SystemTypes.SystemInt32Type);
        var multiply = new Instruction(0, arithmetic, result,
            left == 0 ? new Immediate(left) : value, right == 0 ? new Immediate(right) : value);
        var method = Method([multiply, new(1, OpCode.Return, result)], value, result);

        Assert.That(ConstantFolder.Run(method), Is.True);
        using (Assert.EnterMultipleScope())
        {
            Assert.That(multiply.OpCode, Is.EqualTo(OpCode.Move));
            Assert.That(multiply.Operands[1], Is.EqualTo(new Immediate(expected)));
        }
    }

    [TestCase(OpCode.And)]
    [TestCase(OpCode.Or)]
    public void SelfFoldedBitwiseOperationIsItsOperand(OpCode arithmetic)
    {
        // `test reg, reg` and `or reg, reg` lift to an operation on the same value twice.
        var value = Local("value", _app.SystemTypes.SystemInt32Type);
        var result = Local("result");
        var instruction = new Instruction(0, arithmetic, result, value, value);
        var method = Method([instruction, new(1, OpCode.Return, result)], value, result);

        Assert.That(ConstantFolder.Run(method), Is.True);
        using (Assert.EnterMultipleScope())
        {
            Assert.That(instruction.OpCode, Is.EqualTo(OpCode.Move));
            Assert.That(instruction.Operands, Is.EqualTo(new IOperand[] { result, value }));
        }
    }

    [TestCase(OpCode.Xor)]
    [TestCase(OpCode.Subtract)]
    public void SelfCancellingIntegerOperationIsZero(OpCode arithmetic)
    {
        var value = Local("value");
        var result = Local("result");
        var instruction = new Instruction(0, arithmetic, result, value, value);
        var method = Method([instruction, new(1, OpCode.Return, result)], value, result);

        Assert.That(ConstantFolder.Run(method), Is.True);
        using (Assert.EnterMultipleScope())
        {
            Assert.That(instruction.OpCode, Is.EqualTo(OpCode.Move));
            Assert.That(instruction.Operands[1], Is.EqualTo(new Immediate(0)));
        }
    }

    [Test]
    public void SelfSubtractionOfAFloatIsNotZero()
    {
        var doubleType = _app.SystemTypes.SystemDoubleType;
        var value = Local("value", doubleType);
        var result = Local("result", doubleType);
        var subtract = new Instruction(0, OpCode.Subtract, result, value, value);
        var method = Method([subtract, new(1, OpCode.Return, result)], value, result);

        Assert.That(ConstantFolder.Run(method), Is.False);
        Assert.That(subtract.OpCode, Is.EqualTo(OpCode.Subtract));
    }

    [Test]
    public void ShiftingANativeIntegerYieldsA64BitInteger()
    {
        var source = Local("source", FindType("System.IntPtr"));
        var result = Local("result");
        var method = Method([
            new(0, OpCode.ShiftRight, result, source, new Immediate(12)),
            new(1, OpCode.Return, result),
        ], source, result);

        LocalVariables.PropagateTypesSweep(method);

        Assert.That(result.Type, Is.SameAs(_app.SystemTypes.SystemInt64Type));
    }

    [Test]
    public void UntypedShiftResultDefaultsToInt32()
    {
        var source = Local("source");
        var result = Local("result");
        var method = Method([
            new(0, OpCode.ShiftRight, result, source, new Immediate(12)),
            new(1, OpCode.Return),
        ], source, result);

        LocalVariables.ResolveTypesAndFields(method);

        Assert.That(result.Type, Is.SameAs(_app.SystemTypes.SystemInt32Type));
    }

    [Test]
    public void UntypedMultiplyResultDefaultsToInt32()
    {
        var source = Local("source");
        var result = Local("result");
        var method = Method([
            new(0, OpCode.Multiply, result, source, new Immediate(8)),
            new(1, OpCode.Return),
        ], source, result);

        LocalVariables.ResolveTypesAndFields(method);

        Assert.That(result.Type, Is.SameAs(_app.SystemTypes.SystemInt32Type));
    }

    [Test]
    public void ShiftResultUsedAsAnAddressStaysUntyped()
    {
        // The shifted value is also a base pointer, so its arithmetic is pointer arithmetic.
        var source = Local("source");
        var result = Local("result");
        var value = Local("value");
        var method = Method([
            new(0, OpCode.ShiftRight, result, source, new Immediate(12)),
            new(1, OpCode.Move, value, new MemoryOperand(result, addend: 8)),
            new(2, OpCode.Return),
        ], source, result, value);

        LocalVariables.ResolveTypesAndFields(method);

        Assert.That(result.Type, Is.Null);
    }

    private TypeAnalysisContext FindType(string name)
        => _app.Assemblies.Select(assembly => assembly.GetTypeByFullName(name)).First(type => type != null)!;

    private static LocalVariable Local(string name, TypeAnalysisContext? type = null)
        => new(name, new Register(null, name), type);

    private InjectedMethodAnalysisContext Method(List<Instruction> instructions, params LocalVariable[] locals)
        => new(_app.SystemTypes.SystemObjectType, "Test", _app.SystemTypes.SystemVoidType,
            MethodAttributes.Public | MethodAttributes.Static, [])
        {
            ControlFlowGraph = new ISILControlFlowGraph(instructions),
            Locals = [.. locals],
        };
}
