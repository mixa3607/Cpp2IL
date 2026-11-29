using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests;

public class StackStructWritesAndCoalescingTests
{
    private ApplicationAnalysisContext _app = null!;

    [SetUp]
    public void LoadGame()
    {
        Cpp2IlApi.ResetInternalState();
        _app = TestGameLoader.LoadSimple2022Game();
    }

    [Test]
    public void AFloatValueInAGeneralPurposeRegisterIsNotCoalescedWithAnUntypedVersion()
    {
        var doubleType = _app.SystemTypes.SystemDoubleType;
        var counter = Local("counter", new Register(1, "rdx", 1));
        var floating = Local("floating", new Register(1, "rdx", 2), doubleType);
        var copy = new Instruction(0, OpCode.Move, counter, floating);
        var cfg = new ISILControlFlowGraph([copy, new Instruction(1, OpCode.Return)]);

        CopyCoalescer.Run(cfg);

        Assert.That(copy.OpCode, Is.EqualTo(OpCode.Move),
            "the integer counter must keep its own storage instead of becoming the double");
        Assert.That(copy.Operands[0], Is.SameAs(counter));
        Assert.That(copy.Operands[1], Is.SameAs(floating));
    }

    [Test]
    public void AFloatValueInAnXmmRegisterMayShareStorageWithItsUntypedVersion()
    {
        var doubleType = _app.SystemTypes.SystemDoubleType;
        var untyped = Local("untyped", new Register(2, "xmm0", 1));
        var floating = Local("floating", new Register(2, "xmm0", 2), doubleType);
        var copy = new Instruction(0, OpCode.Move, untyped, floating);
        var cfg = new ISILControlFlowGraph([copy, new Instruction(1, OpCode.Return)]);

        CopyCoalescer.Run(cfg);

        Assert.That(copy.OpCode, Is.EqualTo(OpCode.Nop),
            "two versions of one XMM register hold the same value, so the copy can share storage");
    }

    [Test]
    public void SimultaneouslyLiveVersionsOfAnEscapedStackSlotKeepSeparateStorage()
    {
        var vector3 = FindType("UnityEngine.Vector3");
        var first = Local("stack_-40", new Register(9, "stack_-40", 1), vector3);
        var second = Local("stack_-40", new Register(9, "stack_-40", 2), vector3);
        var result = Local("result", vector3);
        var carrier = Local("carrier", new Register(3, "rdx"));
        var read = new Instruction(2, OpCode.Move, result, first);
        var cfg = new ISILControlFlowGraph([
            new Instruction(0, OpCode.Move, first, new Immediate(0)),
            new Instruction(1, OpCode.Move, second, new Immediate(0)),
            read,
            new Instruction(3, OpCode.Move, carrier, new AddressOf(second)),
            new Instruction(4, OpCode.Return),
        ]);

        CopyCoalescer.Run(cfg);

        Assert.That(read.Operands[1], Is.SameAs(first),
            "the version read here is live at the same time as the addressed one");
        var addressed = cfg.Instructions.SelectMany(instruction => instruction.Operands).OfType<AddressOf>().Single();
        Assert.That(addressed.Target, Is.SameAs(second));
    }

    [Test]
    public void ALaneWriteBeforeARefStructCallBecomesAFieldStore()
    {
        var vector3 = FindType("UnityEngine.Vector3");
        var laneZ = Local("stack_-20");
        var value = Local("value", _app.SystemTypes.SystemSingleType);
        var slot = Local("stack_-28", vector3);
        var setter = Writer(vector3, [ParameterAttributes.None]);
        var call = new Instruction(3, OpCode.CallVoid, setter, new AddressOf(slot));
        var laneWrite = new Instruction(2, OpCode.Move, laneZ, value);
        var method = Method([
            new Instruction(0, OpCode.Move, slot, new Immediate(0)),
            laneWrite,
            call,
            new Instruction(4, OpCode.Return),
        ], slot, laneZ, value);

        StackStructRecovery.Run(method);

        Assert.That(laneWrite.Operands[0], Is.TypeOf<FieldReference>());
        var field = (FieldReference)laneWrite.Operands[0]!;
        Assert.That(field.Local, Is.SameAs(slot));
        Assert.That(field.Field.Name, Is.EqualTo("z"));
    }

    [Test]
    public void ALaneWriteBeforeAnOutStructCallStaysStorageInitialisation()
    {
        var vector3 = FindType("UnityEngine.Vector3");
        var laneZ = Local("stack_-20");
        var value = Local("value", _app.SystemTypes.SystemSingleType);
        var slot = Local("stack_-28", vector3);
        var setter = Writer(vector3, [ParameterAttributes.Out]);
        var call = new Instruction(3, OpCode.CallVoid, setter, new AddressOf(slot));
        var laneWrite = new Instruction(2, OpCode.Move, laneZ, value);
        var method = Method([
            new Instruction(0, OpCode.Move, slot, new Immediate(0)),
            laneWrite,
            call,
            new Instruction(4, OpCode.Return),
        ], slot, laneZ, value);

        StackStructRecovery.Run(method);

        Assert.That(laneWrite.Operands[0], Is.SameAs(laneZ),
            "the callee writes the whole struct, so the pre-call lane is not a value it reads");
    }

    [Test]
    public void ASlotTypedFromItsLeadingFieldBecomesTheWholeStructTheCalleeReceives()
    {
        var vector3 = FindType("UnityEngine.Vector3");
        var slot = Local("stack_-28", _app.SystemTypes.SystemSingleType);
        var setter = Writer(vector3, [ParameterAttributes.None]);
        var call = new Instruction(1, OpCode.CallVoid, setter, new AddressOf(slot));
        var method = Method([call, new Instruction(2, OpCode.Return)], slot);

        StackStructRecovery.Run(method);

        Assert.That(slot.Type, Is.SameAs(vector3));
    }

    [Test]
    public void RegisterEliminationKeepsStackWritesButDropsDeadRegisters()
    {
        var slot = Local("stack_-20");
        var register = Local("dead", new Register(4, "rax", 1));
        var stackWrite = new Instruction(0, OpCode.Move, slot, new Immediate(0));
        var registerWrite = new Instruction(1, OpCode.Move, register, new Immediate(1));
        var cfg = new ISILControlFlowGraph([stackWrite, registerWrite, new Instruction(2, OpCode.Return)]);

        DeadCodeEliminator.EliminateDeadRegisters(cfg);

        Assert.That(stackWrite.OpCode, Is.EqualTo(OpCode.Move),
            "an addressed struct can still be written through another name for the same slot");
        Assert.That(registerWrite.OpCode, Is.EqualTo(OpCode.Nop));
    }

    private InjectedMethodAnalysisContext Writer(TypeAnalysisContext valueType, ParameterAttributes[] attributes)
    {
        var owner = new InjectedTypeAnalysisContext(valueType.DeclaringAssembly, "Tests", "Writer",
            _app.SystemTypes.SystemObjectType, TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed);
        return new InjectedMethodAnalysisContext(owner, "Set", _app.SystemTypes.SystemVoidType,
            MethodAttributes.Public | MethodAttributes.Static, [new ByRefTypeAnalysisContext(valueType)],
            ["value"], attributes);
    }

    private TypeAnalysisContext FindType(string name)
        => _app.Assemblies.Select(assembly => assembly.GetTypeByFullName(name)).First(type => type != null)!;

    private static LocalVariable Local(string name, TypeAnalysisContext? type = null) => new(name, new Register(null, name), type);

    private static LocalVariable Local(string name, Register register, TypeAnalysisContext? type = null) => new(name, register, type);

    private InjectedMethodAnalysisContext Method(List<Instruction> instructions, params LocalVariable[] locals)
        => new(_app.SystemTypes.SystemObjectType, "Test", _app.SystemTypes.SystemVoidType,
            MethodAttributes.Public | MethodAttributes.Static, [])
        {
            ControlFlowGraph = new ISILControlFlowGraph(instructions),
            Locals = [.. locals]
        };
}
