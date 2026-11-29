using System;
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
using Cpp2IL.Core.Utils.AsmResolver;
using AsmMethodAttributes = AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes;
using AsmTypeAttributes = AsmResolver.PE.DotNet.Metadata.Tables.TypeAttributes;

namespace Cpp2IL.Core.Tests;

public class BarriersCovarianceAndScalarFieldsTests
{
    private ApplicationAnalysisContext _app = null!;

    [SetUp]
    public void SetUp()
    {
        Cpp2IlApi.ResetInternalState();
        _app = TestGameLoader.LoadSimple2022Game();
    }

    // il2cpp checks a reference value against the array's runtime element class before storing it. The
    // check only exists because the store follows, so a store of that value into that array folds it -
    // including when the store stayed a helper call and the class load sits in the block before the test.
    [TestCase(true, TestName = "CovarianceCheckFoldsIntoAnArrayStoreHelperCall")]
    [TestCase(false, TestName = "CovarianceCheckStaysWhenTheValueGoesElsewhere")]
    public void CovarianceCheckFoldsOnlyWhenTheValueIsStoredIntoTheCheckedArray(bool storesTheValue)
    {
        var array = Local("array", new SzArrayTypeAnalysisContext(_app.SystemTypes.SystemStringType));
        var value = Local("value", _app.SystemTypes.SystemObjectType);
        var klass = Local("klass");
        var elementClass = Local("elementClass");
        var result = Local("result", _app.SystemTypes.SystemObjectType);
        var condition = Local("ZF", _app.SystemTypes.SystemBooleanType);
        var index = Local("index", _app.SystemTypes.SystemInt32Type);

        var loadClass = new Block();
        var guard = new Block();
        var failure = new Block();
        var store = new Block();
        var graph = new ISILControlFlowGraph([]);

        loadClass.Instructions = [
            new(1, OpCode.Move, klass, new MemoryOperand(array)),
            new(2, OpCode.Move, elementClass, new MemoryOperand(klass, addend: 0x40)),
            new(3, OpCode.Call, new StringLiteral("il2cpp_vm_object_is_inst"), result, value, elementClass),
            new(4, OpCode.Jump, guard),
        ];
        guard.Instructions = [
            new(10, OpCode.CheckEqual, condition, result, new Immediate(0)),
            new(11, OpCode.ConditionalJump, failure, condition),
        ];
        failure.Instructions = [
            new(20, OpCode.Throw, _app.ResolveContextForType(
                _app.LibCpp2IlContext.ReflectionCache.GetTypeByFullName("System.ArrayTypeMismatchException"))!),
        ];
        var storedValue = Local("stored");
        store.Instructions = [
            new(30, OpCode.Move, index, new Immediate(0)),
            new(31, OpCode.Move, storedValue, storesTheValue ? value : new Immediate(0)),
            new(32, OpCode.Call, new Immediate(0x180002CD0), Local("ignored"), array, index, storedValue),
            new(33, OpCode.Return),
        ];

        foreach (var block in new[] { loadClass, guard, failure, store })
            block.CalculateBlockType();

        graph.Blocks.AddRange([loadClass, guard, failure, store]);
        Connect(graph.EntryBlock, loadClass);
        Connect(loadClass, guard);
        Connect(guard, failure);
        Connect(guard, store);
        Connect(failure, graph.ExitBlock);
        Connect(store, graph.ExitBlock);

        InjectedCheckRemover.Run(graph, _app.Binary.PointerSizeBytes);

        var call = loadClass.Instructions[2];
        Assert.Multiple(() =>
        {
            if (storesTheValue)
            {
                Assert.That(call.OpCode, Is.AnyOf(OpCode.Move, OpCode.Nop), "the check is gone and the store replaces it");
                Assert.That(graph.Blocks, Does.Not.Contain(failure));
            }
            else
            {
                Assert.That(call.OpCode, Is.EqualTo(OpCode.Call));
                Assert.That(graph.Blocks, Does.Contain(failure));
            }
        });
    }

    // An element read from a reference array is that element type, even when something already typed
    // the destination as the interface or base class the value was passed to.
    [Test]
    public void ArrayElementReadRefinesTheDestinationToTheElementType()
    {
        var array = Local("parts", new SzArrayTypeAnalysisContext(_app.SystemTypes.SystemStringType));
        var element = Local("element", _app.SystemTypes.SystemObjectType);
        var index = Local("index", _app.SystemTypes.SystemInt32Type);
        var load = new Instruction(1, OpCode.Move, element, new MemoryOperand(array, index, 0x20, 8));
        var method = Method(_app.SystemTypes.SystemVoidType, [load, new(2, OpCode.Return)], index);

        LocalVariables.PropagateTypesSweep(method);

        Assert.That(element.Type, Is.SameAs(_app.SystemTypes.SystemStringType));
    }

    // A 32-bit comparison operand decides how its sibling is emitted: next to an int, 0xFFFFFF9C is
    // the int -100 rather than a widened long, and a struct is read through its offset-0 int field.
    [Test]
    public void IntegerComparisonOperandsAgreeOnInt32()
    {
        var value = Local("value", _app.SystemTypes.SystemInt32Type);
        var condition = Local("condition", _app.SystemTypes.SystemBooleanType);
        var compare = new Instruction(0, OpCode.CheckLessOrEqual, condition, value, new Immediate(0xFFFFFF9C));
        var (context, definition) = Caller([compare, new(1, OpCode.Return)], condition, value);

        IlGenerator.GenerateIl(context, definition);

        var il = definition.CilMethodBody!.Instructions;
        Assert.Multiple(() =>
        {
            Assert.That(il.Any(i => i.OpCode == CilOpCodes.Ldc_I4 && i.Operand is -100), Is.True);
            Assert.That(il.Any(i => i.OpCode == CilOpCodes.Ldc_I8), Is.False);
        });
    }

    [Test]
    public void StructComparedAgainstAnIntLiteralIsReadThroughItsLeadingIntField()
    {
        var structType = new InjectedTypeAnalysisContext(_app.SystemTypes.SystemObjectType.DeclaringAssembly,
            "Tests", "SumReinforceEffectData", _app.SystemTypes.SystemValueTypeType, TypeAttributes.Public);
        var scale = structType.InjectFieldContext("MentalDecreaseScale100", _app.SystemTypes.SystemInt32Type, FieldAttributes.Public);
        scale.Offset = 0;

        var value = Local("value", structType);
        var condition = Local("condition", _app.SystemTypes.SystemBooleanType);
        var compare = new Instruction(0, OpCode.CheckGreaterOrEqual, condition, value, new Immediate(30));
        var (context, definition) = Caller([compare, new(1, OpCode.Return)], [scale], condition, value);

        IlGenerator.GenerateIl(context, definition);

        var il = definition.CilMethodBody!.Instructions;
        Assert.Multiple(() =>
        {
            Assert.That(il.Any(i => i.OpCode == CilOpCodes.Ldfld && i.Operand is IFieldDescriptor field && field.Name == "MentalDecreaseScale100"), Is.True);
            Assert.That(il.Any(i => i.OpCode == CilOpCodes.Ldc_I4 && i.Operand is 30), Is.True);
        });
    }

    private static LocalVariable Local(string name, TypeAnalysisContext? type = null) => new(name, new Register(null, name), type);

    private static void Connect(Block from, Block to)
    {
        from.Successors.Add(to);
        to.Predecessors.Add(from);
    }

    private InjectedMethodAnalysisContext Method(TypeAnalysisContext returnType, List<Instruction> instructions,
        params LocalVariable[] locals)
        => new(_app.SystemTypes.SystemObjectType, "Test", returnType, MethodAttributes.Public | MethodAttributes.Static, [])
        {
            ControlFlowGraph = new ISILControlFlowGraph(instructions),
            Locals = [.. locals],
        };

    private (InjectedMethodAnalysisContext Context, MethodDefinition Definition) Caller(List<Instruction> instructions,
        params LocalVariable[] locals)
        => Caller(instructions, [], locals);

    private (InjectedMethodAnalysisContext Context, MethodDefinition Definition) Caller(List<Instruction> instructions,
        IReadOnlyList<FieldAnalysisContext> fields, params LocalVariable[] locals)
    {
        var module = new ModuleDefinition("Test.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        var type = new TypeDefinition("Tests", "Caller", AsmTypeAttributes.Public | AsmTypeAttributes.Sealed);
        module.TopLevelTypes.Add(type);
        var definition = new MethodDefinition("Test", AsmMethodAttributes.Public | AsmMethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Void));
        type.Methods.Add(definition);

        var needed = locals.Select(local => local.Type)
            .Concat(fields.Select(field => field.DeclaringType))
            .Concat(fields.Select(field => field.FieldType))
            .Concat(instructions.SelectMany(instruction => instruction.Operands)
                .OfType<MethodAnalysisContext>()
                .SelectMany(method => method.Parameters.Select(parameter => parameter.ParameterType)));
        foreach (var typeContext in needed)
            RegisterType(module, typeContext, []);

        foreach (var field in fields)
        {
            var owner = (TypeDefinition)field.DeclaringType.GetExtraData<TypeDefinition>("AsmResolverType")!;
            var fieldDefinition = new FieldDefinition(field.Name,
                AsmResolver.PE.DotNet.Metadata.Tables.FieldAttributes.Public, field.FieldType.ToTypeSignature());
            owner.Fields.Add(fieldDefinition);
            field.PutExtraData("AsmResolverField", fieldDefinition);
        }

        var context = new InjectedMethodAnalysisContext(_app.SystemTypes.SystemObjectType, "Test",
            _app.SystemTypes.SystemVoidType, MethodAttributes.Public | MethodAttributes.Static, [])
        {
            ControlFlowGraph = new ISILControlFlowGraph(instructions),
            Locals = [.. locals],
        };

        return (context, definition);
    }

    private static void RegisterType(ModuleDefinition module, TypeAnalysisContext? type, HashSet<TypeAnalysisContext> visited)
    {
        if (type == null || !visited.Add(type))
            return;

        switch (type)
        {
            case ByRefTypeAnalysisContext byRef:
                RegisterType(module, byRef.ElementType, visited);
                return;
            case SzArrayTypeAnalysisContext array:
                RegisterType(module, array.ElementType, visited);
                return;
            case PointerTypeAnalysisContext pointer:
                RegisterType(module, pointer.ElementType, visited);
                return;
        }

        var definition = new TypeDefinition(type.Namespace, type.Name, AsmTypeAttributes.Public | AsmTypeAttributes.Sealed);
        module.TopLevelTypes.Add(definition);
        type.PutExtraData("AsmResolverType", definition);
    }
}
