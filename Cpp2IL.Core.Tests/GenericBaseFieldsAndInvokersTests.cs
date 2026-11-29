using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using LibCpp2IL.BinaryStructures;

namespace Cpp2IL.Core.Tests;

public class GenericBaseFieldsAndInvokersTests
{
    private ApplicationAnalysisContext _app = null!;

    [SetUp]
    public void SetUp()
    {
        Cpp2IlApi.ResetInternalState();
        _app = TestGameLoader.LoadSimple2022Game();
    }

    [Test]
    public void FieldOfAGenericBaseIsPlacedAfterTheBasesInstanceSize()
    {
        // UnityEngine.Rendering.PostProcessing.FloatParameter is an ordinary class whose base is
        // ParameterOverride<float>, and the native stores go to +0x18: the end of the 0x18-byte
        // base, not the 0x14 that laying the field out from the object header would give.
        var assembly = _app.SystemTypes.SystemObjectType.DeclaringAssembly;
        var floatType = _app.SystemTypes.SystemSingleType;

        var baseType = new InjectedTypeAnalysisContext(assembly, "Tests", "ParameterOverride",
            _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var flag = baseType.InjectFieldContext("overrideState", _app.SystemTypes.SystemBooleanType, FieldAttributes.Public);
        flag.Offset = 0x10;

        var genericBase = new InjectedTypeAnalysisContext(assembly, "Tests", "ParameterOverride`1",
            baseType, TypeAttributes.Public);
        var parameter = new GenericParameterTypeAnalysisContext("T", 0, Il2CppTypeEnum.IL2CPP_TYPE_VAR,
            GenericParameterAttributes.None, genericBase);
        var value = new InjectedFieldAnalysisContext("value", parameter, FieldAttributes.Public, genericBase);
        genericBase.Fields.Add(value);

        var instance = new GenericInstanceTypeAnalysisContext(genericBase, [floatType]);
        var derived = new InjectedTypeAnalysisContext(assembly, "Tests", "FloatParameter", instance, TypeAttributes.Public);

        var chain = MetadataResolver.FindFieldChain(derived, false, 0x18);
        Assert.Multiple(() =>
        {
            Assert.That(chain, Is.Not.Null);
            Assert.That(chain!.Select(field => field.Name), Is.EqualTo(new[] { "value" }));
            Assert.That(chain[0].FieldType, Is.SameAs(floatType));
            // Nothing lives at the offset the base's padded size ruled out.
            Assert.That(MetadataResolver.FindFieldChain(derived, false, 0x14), Is.Null);
        });
    }

    [Test]
    public void StructValueStandingForItsOffsetZeroReferenceResolvesThroughIt()
    {
        // il2cpp loads a whole struct into a register, moves the reference at offset 0 out of it,
        // and copy propagation then reads [struct + 0x11] for [reference + 0x11].
        var assembly = _app.SystemTypes.SystemObjectType.DeclaringAssembly;

        var dropData = new InjectedTypeAnalysisContext(assembly, "Tests", "DropData",
            _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var isReserve = dropData.InjectFieldContext("IsReserve", _app.SystemTypes.SystemBooleanType, FieldAttributes.Public);
        isReserve.Offset = 0x11;

        var frame = new InjectedTypeAnalysisContext(assembly, "Tests", "TargetModel",
            _app.SystemTypes.SystemValueTypeType, TypeAttributes.Public);
        var data = frame.InjectFieldContext("DropData", dropData, FieldAttributes.Public);
        data.Offset = 0;
        var icon = frame.InjectFieldContext("IconObject", dropData, FieldAttributes.Public);
        icon.Offset = 8;

        var structValue = Local("xmm7", frame);
        var result = Local("result", _app.SystemTypes.SystemBooleanType);
        var load = new Instruction(0, OpCode.Move, result, new MemoryOperand(structValue, addend: 0x11));
        var method = Method([load, new(1, OpCode.Return)], structValue, result);

        Assert.That(MetadataResolver.ResolveFieldOffsets(method), Is.True);

        Assert.That(load.Operands[1], Is.TypeOf<FieldReference>());
        var reference = (FieldReference)load.Operands[1]!;
        Assert.Multiple(() =>
        {
            Assert.That(reference.Chain.Select(field => field.Name), Is.EqualTo(new[] { "IsReserve" }));
            Assert.That(reference.Local.Type, Is.SameAs(dropData));

            // The reference is read from the struct immediately before the use.
            var instructions = method.ControlFlowGraph!.Blocks.First(block => block.Instructions.Contains(load)).Instructions;
            Assert.That(instructions[0], Is.Not.SameAs(load));
            Assert.That(instructions[0].Operands[0], Is.SameAs(reference.Local));
            Assert.That(instructions[0].Operands[1], Is.TypeOf<FieldReference>());
            Assert.That(((FieldReference)instructions[0].Operands[1]!).Local, Is.SameAs(structValue));
        });
    }

    [Test]
    public void StructValueWithoutAReferenceFieldAtOffsetZeroIsLeftAlone()
    {
        var assembly = _app.SystemTypes.SystemObjectType.DeclaringAssembly;
        var frame = new InjectedTypeAnalysisContext(assembly, "Tests", "Plain",
            _app.SystemTypes.SystemValueTypeType, TypeAttributes.Public);
        var count = frame.InjectFieldContext("Count", _app.SystemTypes.SystemInt32Type, FieldAttributes.Public);
        count.Offset = 0;

        var structValue = Local("xmm7", frame);
        var result = Local("result", _app.SystemTypes.SystemBooleanType);
        var load = new Instruction(0, OpCode.Move, result, new MemoryOperand(structValue, addend: 0x11));
        var method = Method([load, new(1, OpCode.Return)], structValue, result);

        Assert.That(MetadataResolver.ResolveFieldOffsets(method), Is.False);
        Assert.That(load.Operands[1], Is.TypeOf<MemoryOperand>());
    }

    private static LocalVariable Local(string name, TypeAnalysisContext? type = null) =>
        new(name, new Register(null, name), type);

    private InjectedMethodAnalysisContext Method(System.Collections.Generic.List<Instruction> instructions,
        params LocalVariable[] locals) =>
        new(_app.SystemTypes.SystemObjectType, "Test", _app.SystemTypes.SystemVoidType,
            MethodAttributes.Public | MethodAttributes.Static, [])
        {
            ControlFlowGraph = new ISILControlFlowGraph(instructions),
            Locals = [.. locals],
        };
}
