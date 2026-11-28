using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests;

public class FieldsArraysUnboxTests
{
    private ApplicationAnalysisContext _app = null!;

    [SetUp]
    public void LoadGame()
    {
        Cpp2IlApi.ResetInternalState();
        _app = TestGameLoader.LoadSimple2019Game();
    }

    [Test]
    public void ByRefFieldStoreResolvesAgainstReferent()
    {
        var vector = FindType("UnityEngine.Vector3");
        var receiver = Local("receiver", new ByRefTypeAnalysisContext(vector));
        var store = new Instruction(0, OpCode.Move, new MemoryOperand(receiver, addend: 8), new FloatLiteral(42));
        var method = Method(_app.SystemTypes.SystemVoidType, [store, new Instruction(1, OpCode.Return)], receiver);

        Assert.That(MetadataResolver.ResolveFieldOffsets(method), Is.True);
        Assert.That(((FieldReference)store.Operands[0]).Field.Name, Is.EqualTo("z"));
    }

    [Test]
    public void StaticStructInteriorResolvesWithoutChangingItsExactOffset()
    {
        var vector = FindType("UnityEngine.Vector3");
        var owner = new InjectedTypeAnalysisContext(vector.DeclaringAssembly, "Tests", "Owner", null, TypeAttributes.Public);
        var field = owner.InjectFieldContext("Vector", vector, FieldAttributes.Public | FieldAttributes.Static);
        field.Offset = 16;
        var storage = Local("storage", new StaticFieldStorageTypeAnalysisContext(owner, owner.DeclaringAssembly));
        var whole = new Instruction(0, OpCode.Move, Local("whole", vector), new MemoryOperand(storage, addend: 16));
        var part = new Instruction(1, OpCode.Return, new MemoryOperand(storage, addend: 24));
        var method = Method(_app.SystemTypes.SystemSingleType, [whole, part], storage);

        MetadataResolver.ResolveFieldOffsets(method, includeNested: true);

        Assert.That(((FieldReference)whole.Operands[1]).Chain, Is.EqualTo(new[] { field }));
        var reference = (FieldReference)part.Operands[0];
        Assert.That(reference.RootField, Is.SameAs(field));
        Assert.That(reference.Field.Name, Is.EqualTo("z"));
    }

    [Test]
    public void SwappedArrayWithSteppingByteOffsetProducesManagedIndex()
    {
        var array = Local("array", new SzArrayTypeAnalysisContext(_app.SystemTypes.SystemObjectType));
        var cursor = new LocalVariable("cursor", new Register(null, "cursor"));
        var stride = _app.Binary.PointerSizeBytes;
        var read = new Instruction(2, OpCode.Return, new MemoryOperand(cursor, array, scale: 1));
        var method = Method(_app.SystemTypes.SystemObjectType,
        [
            new Instruction(0, OpCode.Move, cursor, new Immediate(4 * stride)),
            new Instruction(1, OpCode.Add, cursor, cursor, new Immediate(stride)),
            read
        ], array, cursor);

        ArrayRecovery.Run(method);

        var access = (ArrayAccess)read.Operands[0];
        Assert.That(access.Array, Is.SameAs(array));
        Assert.That(access.Index, Is.SameAs(cursor));
    }

    [Test]
    public void StructArrayInteriorUsesManagedElementAddress()
    {
        var vector = FindType("UnityEngine.Vector3");
        var array = Local("array", new SzArrayTypeAnalysisContext(vector));
        var index = Local("index", _app.SystemTypes.SystemInt32Type);
        var offset = new LocalVariable("offset", new Register(null, "offset"));
        var result = Local("result", _app.SystemTypes.SystemSingleType);
        var read = new Instruction(1, OpCode.Move, result,
            new MemoryOperand(array, offset, addend: 4 * _app.Binary.PointerSizeBytes + 8, scale: 1));
        var method = Method(result.Type!,
        [
            new Instruction(0, OpCode.Multiply, offset, index, new Immediate(12)),
            read,
            new Instruction(2, OpCode.Return, result)
        ], array, index, offset, result);

        ArrayRecovery.Run(method);

        var field = (FieldReference)read.Operands[1];
        Assert.That(field.Field.Name, Is.EqualTo("z"));
        var address = method.ControlFlowGraph!.Instructions.Single(instruction => instruction.Destination == field.Local);
        var element = (ArrayAccess)((AddressOf)address.Operands[1]).Target;
        Assert.That(element.Array, Is.SameAs(array));
        Assert.That(element.Index, Is.SameAs(index));
        Assert.That(((ByRefTypeAnalysisContext)field.Local.Type!).ElementType, Is.SameAs(vector));
    }

    [Test]
    public void StackStructOffsetUsesTheAddressedSlot()
    {
        var vector = FindType("UnityEngine.Vector3");
        var slot = Local("stack_-10", vector);
        var address = new LocalVariable("pointer", new Register(null, "pointer"));
        var read = new Instruction(1, OpCode.Return, new MemoryOperand(address, addend: 8));
        var method = Method(_app.SystemTypes.SystemSingleType,
            [new Instruction(0, OpCode.Move, address, new AddressOf(slot)), read], slot, address);

        StackStructRecovery.Run(method);

        var field = (FieldReference)read.Operands[0];
        Assert.That(field.Local, Is.SameAs(slot));
        Assert.That(field.Field.Name, Is.EqualTo("z"));
    }

    [TestCase(true)]
    [TestCase(false)]
    public void OnlyInvalidCastGuardProvesBoxedPayload(bool invalidCast)
    {
        var type = _app.SystemTypes.SystemInt32Type;
        var boxed = Local("boxed", _app.SystemTypes.SystemObjectType);
        var actualClass = Local("actualClass", new RuntimeClassTypeAnalysisContext(boxed.Type!, type.DeclaringAssembly));
        var targetClass = Local("targetClass", new RuntimeClassTypeAnalysisContext(type, type.DeclaringAssembly));
        var condition = Local("condition", _app.SystemTypes.SystemBooleanType);
        var failure = new Instruction(4, OpCode.Throw, FindType(invalidCast ? "System.InvalidCastException" : "System.NullReferenceException"));
        var payload = new Instruction(3, OpCode.Return, new MemoryOperand(boxed, addend: 0x10));
        var method = Method(type,
        [
            new Instruction(0, OpCode.Move, actualClass, new MemoryOperand(boxed)),
            new Instruction(1, OpCode.CheckNotEqual, condition,
                new MemoryOperand(actualClass, addend: 0x40), new MemoryOperand(targetClass, addend: 0x40)),
            new Instruction(2, OpCode.ConditionalJump, failure, condition),
            payload,
            failure
        ], boxed, actualClass, targetClass, condition);

        UnboxRecovery.Run(method);

        Assert.That(method.ControlFlowGraph!.Instructions.Any(instruction => instruction.OpCode == OpCode.Unbox), Is.EqualTo(invalidCast));
        Assert.That(payload.Operands[0] is MemoryOperand, Is.Not.EqualTo(invalidCast));
        if (!invalidCast)
            return;

        var module = new ModuleDefinition("Test.dll", new AssemblyReference("mscorlib", new System.Version(4, 0, 0, 0)));
        var testType = new TypeDefinition("Tests", "TestType", AsmResolver.PE.DotNet.Metadata.Tables.TypeAttributes.Public);
        module.TopLevelTypes.Add(testType);
        var definition = new MethodDefinition("Test", AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Int32));
        testType.Methods.Add(definition);
        _app.SystemTypes.SystemObjectType.PutExtraData("AsmResolverType", new TypeDefinition("System", "Object",
            AsmResolver.PE.DotNet.Metadata.Tables.TypeAttributes.Public));
        type.PutExtraData("AsmResolverType", new TypeDefinition("System", "Int32",
            AsmResolver.PE.DotNet.Metadata.Tables.TypeAttributes.Public));

        LocalVariables.RemoveUnused(method);
        IlGenerator.GenerateIl(method, definition);

        Assert.That(definition.CilMethodBody!.Instructions.Select(instruction => instruction.OpCode), Does.Contain(CilOpCodes.Unbox_Any));
    }

    private TypeAnalysisContext FindType(string name)
        => _app.Assemblies.Select(assembly => assembly.GetTypeByFullName(name)).First(type => type != null)!;

    private static LocalVariable Local(string name, TypeAnalysisContext type) => new(name, new Register(null, name), type);

    private InjectedMethodAnalysisContext Method(TypeAnalysisContext returnType, List<Instruction> instructions,
        params LocalVariable[] locals)
        => new(_app.SystemTypes.SystemObjectType, "Test", returnType, MethodAttributes.Public | MethodAttributes.Static, [])
        {
            ControlFlowGraph = new ISILControlFlowGraph(instructions),
            Locals = [.. locals]
        };
}
