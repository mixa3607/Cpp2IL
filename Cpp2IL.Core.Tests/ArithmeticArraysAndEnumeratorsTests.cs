using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests;

public class ArithmeticArraysAndEnumeratorsTests
{
    private ApplicationAnalysisContext _app = null!;

    [SetUp]
    public void LoadGame()
    {
        Cpp2IlApi.ResetInternalState();
        _app = TestGameLoader.LoadSimple2019Game();
    }

    [TestCase(OpCode.Add)]
    [TestCase(OpCode.Subtract)]
    [TestCase(OpCode.Multiply)]
    public void ArithmeticTypesOnlyProvenIntegerPairs(OpCode opCode)
    {
        var int32 = _app.SystemTypes.SystemInt32Type;
        var int64 = _app.SystemTypes.SystemInt64Type;
        var enumBase = FindType("System.Enum");
        var smallEnum = new InjectedTypeAnalysisContext(enumBase.DeclaringAssembly, "Tests", "SmallEnum", enumBase, TypeAttributes.Public)
            { EnumUnderlyingType = _app.SystemTypes.SystemByteType };
        var wideEnum = new InjectedTypeAnalysisContext(enumBase.DeclaringAssembly, "Tests", "WideEnum", enumBase, TypeAttributes.Public)
            { EnumUnderlyingType = _app.SystemTypes.SystemUInt64Type };
        var small = Local("small", smallEnum);
        var wide = Local("wide", wideEnum);
        var array = Local("array", new SzArrayTypeAnalysisContext(int32));
        var unknown = Local("unknown");
        var narrowResult = Local("narrowResult");
        var wideResult = Local("wideResult");
        var lengthResult = Local("lengthResult");
        var referenceResult = Local("referenceResult");
        var unknownResult = Local("unknownResult");
        var literalsResult = Local("literalsResult");
        var method = Method([
            new(0, opCode, narrowResult, new Immediate(1), small),
            new(1, opCode, wideResult, small, wide),
            new(2, opCode, lengthResult, new ArrayLength(array), new Immediate(1)),
            new(3, opCode, referenceResult, array, new Immediate(32)),
            new(4, opCode, unknownResult, unknown, small),
            new(5, opCode, literalsResult, new Immediate(1), new Immediate(2)),
            new(6, OpCode.Return),
        ]);

        LocalVariables.PropagateTypesSweep(method);

        Assert.Multiple(() =>
        {
            Assert.That(narrowResult.Type, Is.SameAs(int32));
            Assert.That(wideResult.Type, Is.SameAs(int64));
            Assert.That(lengthResult.Type, Is.SameAs(int32));
            Assert.That(referenceResult.Type, Is.Null);
            Assert.That(unknownResult.Type, Is.Null);
            Assert.That(literalsResult.Type, Is.Null);
        });
    }

    [Test]
    public void CallTypesRefineAnImplementedInterfaceAndSeedSharedResults()
    {
        var contract = FindType("System.IDisposable");
        var owner = _app.SystemTypes.SystemObjectType;
        var concrete = new InjectedTypeAnalysisContext(owner.DeclaringAssembly, "Tests", "Item", owner, TypeAttributes.Public);
        concrete.InterfaceContexts.Add(contract);
        var make = concrete.InjectMethodContext("Make", concrete, MethodAttributes.Public | MethodAttributes.Static);
        var refined = Local("refined", contract);
        var shared = Local("shared");
        var method = Method([
            new(0, OpCode.Call, make, refined),
            new(1, OpCode.Move, shared, new Immediate(0)),
            new(2, OpCode.Call, make, shared),
            new(3, OpCode.Return),
        ], refined, shared);

        LocalVariables.PropagateTypesSweep(method);

        Assert.That(refined.Type, Is.SameAs(concrete));
        Assert.That(shared.Type, Is.SameAs(concrete));
    }

    [Test]
    public void SwappedArrayBaseRecognizesACursorAndArrayLength()
    {
        var owner = _app.SystemTypes.SystemObjectType;
        var array = Local("array", new SzArrayTypeAnalysisContext(owner));
        var cursor = Local("cursor");
        var next = Local("next");
        var length = Local("length");
        var item = Local("item");
        var pointerSize = _app.Binary.PointerSizeBytes;
        var readLength = new Instruction(1, OpCode.Move, length, new MemoryOperand(array, addend: 3 * pointerSize));
        var readItem = new Instruction(2, OpCode.Move, item, new MemoryOperand(cursor, array, scale: 1));
        var method = Method([
            new(0, OpCode.Move, cursor, new Immediate(4 * pointerSize)),
            readLength, readItem,
            new(3, OpCode.Add, next, cursor, new Immediate(pointerSize)),
            new(4, OpCode.Move, cursor, next),
            new(5, OpCode.Return),
        ], array, cursor, next, length, item);

        ArrayRecovery.Run(method);

        Assert.That(((ArrayLength)readLength.Operands[1]).Array, Is.SameAs(array));
        var access = (ArrayAccess)readItem.Operands[1];
        Assert.That(access.Array, Is.SameAs(array));
        Assert.That(access.Index, Is.SameAs(cursor));
        Assert.That(item.Type, Is.SameAs(owner));
    }

    [TestCase(false)]
    [TestCase(true)]
    public void StructArrayStrideCombinesOnlyTermsWithTheSameRoot(bool distinctRoots)
    {
        var elementType = FindType("UnityEngine.Vector3");
        var array = Local("array", new SzArrayTypeAnalysisContext(elementType));
        var index = Local("index", _app.SystemTypes.SystemInt32Type);
        var other = distinctRoots ? Local("other", index.Type) : index;
        var twice = Local("twice");
        var triple = Local("triple");
        var item = Local("item", elementType);
        var read = new Instruction(2, OpCode.Move, item,
            new MemoryOperand(array, triple, addend: 4 * _app.Binary.PointerSizeBytes, scale: 4));
        var method = Method([
            new(0, OpCode.ShiftLeft, twice, other, new Immediate(1)),
            new(1, OpCode.Add, triple, index, twice),
            read,
            new(3, OpCode.Return),
        ], array, index, other, twice, triple, item);

        ArrayRecovery.Run(method);

        if (distinctRoots)
            Assert.That(read.Operands[1], Is.TypeOf<MemoryOperand>());
        else
            Assert.That(((ArrayAccess)read.Operands[1]).Index, Is.SameAs(index));
    }

    [TestCase(false, false)]
    [TestCase(false, true)]
    [TestCase(true, false)]
    [TestCase(true, true)]
    public void ConditionalLoadRequiresFieldsOfExactlyTheSameType(bool incompatible, bool inSsa)
    {
        var obj = _app.SystemTypes.SystemObjectType;
        var owner = new InjectedTypeAnalysisContext(obj.DeclaringAssembly, "Tests", "Item", obj, TypeAttributes.Public);
        var first = owner.InjectFieldContext("First", obj, FieldAttributes.Public);
        first.Offset = 0x80;
        var second = owner.InjectFieldContext("Second", incompatible ? _app.SystemTypes.SystemStringType : obj, FieldAttributes.Public);
        second.Offset = 0x88;
        var receiver = Local("receiver", owner);
        var offset = Local("offset");
        var flag = Local("flag", _app.SystemTypes.SystemBooleanType);
        var result = Local("result");
        var load = new Instruction(4, OpCode.Move, result, new MemoryOperand(offset, receiver, scale: 1));
        var right = new Instruction(3, OpCode.Move, offset, new Immediate(second.Offset));
        var method = Method([
            new(0, OpCode.ConditionalJump, right, flag),
            new(1, OpCode.Move, offset, new Immediate(first.Offset)),
            new(2, OpCode.Jump, load),
            right, load,
            new(5, OpCode.Return),
        ], receiver, offset, flag, result);

        if (inSsa)
        {
            var join = method.ControlFlowGraph!.FindBlockByInstruction(load)!;
            var inputs = new List<IOperand>();
            foreach (var predecessor in join.Predecessors)
            {
                var assignment = predecessor.Instructions.Single(i => i.Destination == offset);
                var constant = Local($"constant{predecessor.ID}");
                var arm = Local($"arm{predecessor.ID}");
                predecessor.Instructions.Insert(predecessor.Instructions.IndexOf(assignment),
                    new Instruction(-1, OpCode.Move, constant, assignment.Operands[1]));
                assignment.SetOperands(arm, constant);
                inputs.Add(arm);
            }
            join.Instructions.Insert(0, new Instruction(-1, OpCode.Phi, [offset, .. inputs]));
            MetadataResolver.ResolveConditionalFieldLoads(method, inSsa: true);
            SsaForm.Remove(method);
        }
        else
            MetadataResolver.ResolveFieldOffsets(method, includeNested: true);

        if (incompatible)
            Assert.That(load.Operands[1], Is.TypeOf<MemoryOperand>());
        else
        {
            var selected = (LocalVariable)load.Operands[1];
            var fields = method.ControlFlowGraph!.Instructions.Where(i => i.Destination == selected)
                .Select(i => ((FieldReference)i.Operands[1]).Field);
            Assert.That(fields, Is.EquivalentTo(new[] { first, second }));
        }
    }

    [TestCase(false)]
    [TestCase(true)]
    public void BulkEnumeratorCopyPreservesTheDictionaryAndScalarLanesUnlessItsAddressEscapes(bool escapes)
    {
        var obj = _app.SystemTypes.SystemObjectType;
        var int32 = _app.SystemTypes.SystemInt32Type;
        var owner = new InjectedTypeAnalysisContext(obj.DeclaringAssembly, "Tests", "Dictionary", obj, TypeAttributes.Public);
        var versionField = owner.InjectFieldContext("_version", int32, FieldAttributes.Public);
        versionField.Offset = 0x2C;
        var dictionary = Local("dictionary", owner);
        var version = Local("version");
        var zeroIndex = Local("zeroIndex");
        var zeroCurrent = Local("zeroCurrent");
        var xmm0 = Local("xmm0");
        var xmm1 = Local("xmm1");
        var source = Stack("stack_-40", 1);
        var tail = Stack("stack_-30", 1);
        var copy = Stack("stack_-28", 1);
        var addressed = Stack("stack_-28", 2);
        var copiedIndex = Local("stack_-20");
        var copiedVersion = Local("stack_-1C");
        var pointer = Local("pointer");
        var read = new Instruction(15, OpCode.Move, Local("observedVersion"), new MemoryOperand(addressed, addend: 0x2C));
        var method = Method([
            new(0, OpCode.Move, source, dictionary),
            new(1, OpCode.Move, version, new MemoryOperand(dictionary, addend: 0x2C)),
            new(2, OpCode.Move, Stack("stack_-34", 1), version),
            new(3, OpCode.Move, zeroIndex, new Immediate(0)),
            new(4, OpCode.Move, Stack("stack_-38", 1), zeroIndex),
            new(5, OpCode.Move, zeroCurrent, new Immediate(0)),
            new(6, OpCode.Move, tail, zeroCurrent),
            new(7, OpCode.Move, xmm0, source),
            new(8, OpCode.Move, copy, xmm0),
            new(9, OpCode.Move, xmm1, tail),
            new(10, OpCode.Move, Stack("stack_-18", 1), xmm1),
            new(11, OpCode.Move, Stack("stack_-40", 2), zeroIndex),
            new(12, OpCode.Move, pointer, new AddressOf(addressed)),
            new(13, OpCode.Move, Stack("stack_-38", 2), pointer),
            escapes ? new Instruction(14, OpCode.CallVoid, new Immediate(0x1234), pointer) : new Instruction(14, OpCode.Nop),
            read,
            new(16, OpCode.CheckEqual, Local("equal"), copiedVersion, copiedIndex),
            new(17, OpCode.Return),
        ], copiedIndex, copiedVersion, addressed);
        method.DominatorInfo = new DominatorInfo(method.ControlFlowGraph!);

        StackStructRecovery.CaptureStackCopies(method);
        LocalVariables.PropagateTypesSweep(method);
        MetadataResolver.ResolveFieldOffsets(method, includeNested: true);

        if (escapes)
        {
            Assert.That(read.Operands[1], Is.TypeOf<MemoryOperand>());
            return;
        }

        var instructions = method.ControlFlowGraph!.Instructions;
        var field = (FieldReference)read.Operands[1];
        Assert.That(field.Local, Is.SameAs(addressed));
        Assert.That(field.Field, Is.SameAs(versionField));
        Assert.That(instructions.Single(i => i.Destination == copiedIndex).Operands[1], Is.SameAs(zeroIndex));
        Assert.That(instructions.Single(i => i.Destination == copiedVersion).Operands[1], Is.SameAs(version));

        static LocalVariable Stack(string name, int version) => new(name, new Register(null, name, version));
    }

    private TypeAnalysisContext FindType(string name)
        => _app.Assemblies.Select(assembly => assembly.GetTypeByFullName(name)).First(type => type != null)!;

    private static LocalVariable Local(string name, TypeAnalysisContext? type = null) => new(name, new Register(null, name), type);

    private InjectedMethodAnalysisContext Method(List<Instruction> instructions, params LocalVariable[] locals)
        => new(_app.SystemTypes.SystemObjectType, "Test", _app.SystemTypes.SystemVoidType, MethodAttributes.Public | MethodAttributes.Static, [])
        {
            ControlFlowGraph = new ISILControlFlowGraph(instructions),
            Locals = [.. locals]
        };
}
