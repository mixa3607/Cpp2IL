using System;
using System.Collections.Generic;
using System.Linq;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils.AsmResolver;
using AsmMethodAttributes = AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes;
using ReflectionMethodAttributes = System.Reflection.MethodAttributes;
using AsmTypeAttributes = AsmResolver.PE.DotNet.Metadata.Tables.TypeAttributes;
using Instruction = Cpp2IL.Core.ISIL.Instruction;
using Register = Cpp2IL.Core.ISIL.Register;

namespace Cpp2IL.Core.Tests;

public class ScalarFloatAndConversionTests
{
    private ApplicationAnalysisContext _app = null!;

    [SetUp]
    public void LoadGame()
    {
        Cpp2IlApi.ResetInternalState();
        _app = TestGameLoader.LoadSimple2019Game();
    }

    [TestCase("f30f2ac0", "System.Single", TestName = "ConvertInt32ToSingle")]
    [TestCase("f3480f2ac0", "System.Single", TestName = "ConvertInt64ToSingle")]
    [TestCase("f30f5ac1", "System.Double", TestName = "ConvertSingleToDouble")]
    [TestCase("f20f5ac1", "System.Single", TestName = "ConvertDoubleToSingle")]
    public void FloatConversionsKeepTheirTargetType(string bytes, string targetType)
    {
        var conversion = LiftMethod(bytes).Single(instruction => instruction.OpCode == OpCode.NumericConvert);

        Assert.That(((TypeAnalysisContext)conversion.Operands[1]).FullName, Is.EqualTo(targetType));
    }

    [TestCase("f30f2cc1", "System.Int32", TestName = "TruncateSingleToInt32")]
    [TestCase("f3480f2cc1", "System.Int64", TestName = "TruncateSingleToInt64")]
    [TestCase("f20f2cc1", "System.Int32", TestName = "TruncateDoubleToInt32")]
    public void TruncationsTargetTheDestinationRegisterWidth(string bytes, string targetType)
    {
        var conversion = LiftMethod(bytes).Single(instruction => instruction.OpCode == OpCode.NumericConvert);

        Assert.That(((TypeAnalysisContext)conversion.Operands[1]).FullName, Is.EqualTo(targetType));
    }

    [Test]
    public void AConversionReadsItsSourceAndWritesItsDestination()
    {
        var destination = Local("destination");
        var source = Local("source");
        var conversion = new Instruction(0, OpCode.NumericConvert, destination, _app.SystemTypes.SystemDoubleType, source);

        using (Assert.EnterMultipleScope())
        {
            Assert.That(conversion.Destination, Is.SameAs(destination));
            Assert.That(conversion.Sources, Is.EqualTo(new IOperand[] { source }));
            Assert.That(conversion.IsAssignment, Is.True);
        }
    }

    [Test]
    public void AConversionResultKeepsItsTargetType()
    {
        var destination = Local("destination");
        var integer = Local("integer", _app.SystemTypes.SystemInt32Type);
        var conversion = new Instruction(0, OpCode.NumericConvert, destination, _app.SystemTypes.SystemSingleType, integer);
        var method = Method([conversion, new(1, OpCode.Return)], destination, integer);

        LocalVariables.PropagateTypesSweep(method);

        Assert.That(destination.Type, Is.SameAs(_app.SystemTypes.SystemSingleType),
            "a conversion's result type is its target, never its source's type");
    }

    [TestCase("f30f58c1", "System.Single", TestName = "AddssProducesAScalarSingle")]
    [TestCase("f20f58c1", "System.Double", TestName = "AddsdProducesAScalarDouble")]
    [TestCase("f30f59c1", "System.Single", TestName = "MulssProducesAScalarSingle")]
    [TestCase("f20f59c1", "System.Double", TestName = "MulsdProducesAScalarDouble")]
    [TestCase("f30f5ec1", "System.Single", TestName = "DivssProducesAScalarSingle")]
    [TestCase("f20f5ec1", "System.Double", TestName = "DivsdProducesAScalarDouble")]
    [TestCase("f30f5dc1", "System.Single", TestName = "MinssProducesAScalarSingle")]
    [TestCase("f30f5fc1", "System.Single", TestName = "MaxssProducesAScalarSingle")]
    public void ScalarArithmeticHintsItsResultType(string bytes, string resultType)
    {
        var arithmetic = LiftMethod(bytes).Last(instruction => instruction.Destination is Register);

        Assert.That(arithmetic.ResultTypeHint?.FullName, Is.EqualTo(resultType));
    }

    [Test]
    public void TheLeadingScalarFieldOfAStructSlotIsReadInsteadOfTheStruct()
    {
        var vector = FindType("UnityEngine.Vector3");
        var single = _app.SystemTypes.SystemSingleType;
        var slot = Local("vector", vector);
        var (context, definition) = Caller([new(0, OpCode.CallVoid, Callee(single), slot), new(1, OpCode.Return)], slot);
        RegisterField(vector, MetadataResolver.FindFieldChainForAccess(vector, 0, single)!.Single());

        IlGenerator.GenerateIl(context, definition);

        var opCodes = OpCodes(definition);
        using (Assert.EnterMultipleScope())
        {
            Assert.That(opCodes, Does.Contain(CilOpCodes.Ldfld), "offset 0 of a struct is its first scalar field");
            Assert.That(opCodes, Does.Not.Contain(CilOpCodes.Ldloc), "the whole struct must not reach the float consumer");
        }
    }

    [Test]
    public void AConversionEmitsTheMatchingConvInstruction()
    {
        var value = Local("value", _app.SystemTypes.SystemInt32Type);
        var destination = Local("destination", _app.SystemTypes.SystemSingleType);
        var conversion = new Instruction(0, OpCode.NumericConvert, destination, _app.SystemTypes.SystemSingleType, value);
        var (context, definition) = Caller([conversion, new(1, OpCode.Return)], destination, value);

        IlGenerator.GenerateIl(context, definition);

        Assert.That(OpCodes(definition), Does.Contain(CilOpCodes.Conv_R4));
    }

    private static LocalVariable Local(string name, TypeAnalysisContext? type = null) => new(name, new Register(null, name), type);

    private static IEnumerable<CilOpCode> OpCodes(MethodDefinition definition) =>
        definition.CilMethodBody!.Instructions.Select(instruction => instruction.OpCode);

    private List<Instruction> LiftMethod(string bytes)
    {
        var method = new SyntheticMethod(_app) { RawBytes = new BinarySlice(Convert.FromHexString(bytes + "c3")) };
        return new X86InstructionSet().GetIsilFromMethod(method);
    }

    private sealed class SyntheticMethod(ApplicationAnalysisContext app) : MethodAnalysisContext(app)
    {
        public override ulong UnderlyingPointer => 0x1000;
        public override TypeAnalysisContext DefaultReturnType => AppContext.SystemTypes.SystemVoidType;
    }

    private TypeAnalysisContext FindType(string name)
        => _app.Assemblies.Select(assembly => assembly.GetTypeByFullName(name)).First(type => type != null)!;

    private InjectedMethodAnalysisContext Method(List<Instruction> instructions, params LocalVariable[] locals) =>
        Method(_app.SystemTypes.SystemVoidType, instructions, locals);

    private InjectedMethodAnalysisContext Method(TypeAnalysisContext returnType, List<Instruction> instructions,
        params LocalVariable[] locals)
        => new(_app.SystemTypes.SystemObjectType, "Test", returnType,
            ReflectionMethodAttributes.Public | ReflectionMethodAttributes.Static, [])
        {
            ControlFlowGraph = new ISILControlFlowGraph(instructions),
            Locals = [.. locals],
            ParameterLocals = [],
        };

    // A caller whose generated body can be inspected, with every type it names registered as an
    // AsmResolver definition like the DLL output stage does before regenerating a method.
    private (InjectedMethodAnalysisContext Context, MethodDefinition Definition) Caller(List<Instruction> instructions,
        params LocalVariable[] locals)
    {
        var module = new ModuleDefinition("Test.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        var type = new TypeDefinition("Tests", "Caller", AsmTypeAttributes.Public | AsmTypeAttributes.Sealed);
        module.TopLevelTypes.Add(type);
        var definition = new MethodDefinition("Test", AsmMethodAttributes.Public | AsmMethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Void));
        type.Methods.Add(definition);

        var needed = locals.Select(local => local.Type)
            .Concat(instructions.SelectMany(instruction => instruction.Operands).OfType<MethodAnalysisContext>()
                .SelectMany(method => method.Parameters.Select(parameter => parameter.ParameterType)));
        foreach (var typeContext in needed)
            RegisterType(module, typeContext, []);

        return (Method(instructions, locals), definition);
    }

    // A callee whose managed signature takes one parameter. Only the descriptor is needed, so the
    // definition stays a bare stub with matching arity.
    private InjectedMethodAnalysisContext Callee(TypeAnalysisContext parameterType)
    {
        var owner = new InjectedTypeAnalysisContext(_app.SystemTypes.SystemObjectType.DeclaringAssembly, "Tests", "Callee",
            null, System.Reflection.TypeAttributes.Public | System.Reflection.TypeAttributes.Sealed);
        var callee = owner.InjectMethodContext("Take", _app.SystemTypes.SystemVoidType,
            ReflectionMethodAttributes.Public | ReflectionMethodAttributes.Static, [parameterType]);

        var module = new ModuleDefinition("Callee.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        var type = new TypeDefinition("Tests", "Callee", AsmTypeAttributes.Public | AsmTypeAttributes.Sealed);
        module.TopLevelTypes.Add(type);
        var definition = new MethodDefinition("Take", AsmMethodAttributes.Public | AsmMethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Void, [module.CorLibTypeFactory.Object]));
        type.Methods.Add(definition);
        callee.PutExtraData("AsmResolverMethod", definition);

        return callee;
    }

    private static void RegisterField(TypeAnalysisContext owner, FieldAnalysisContext field)
    {
        var type = owner.GetExtraData<TypeDefinition>("AsmResolverType")!;
        var definition = new FieldDefinition(field.Name, AsmResolver.PE.DotNet.Metadata.Tables.FieldAttributes.Public,
            new FieldSignature(field.FieldType.ToTypeSignature()));
        type.Fields.Add(definition);
        field.PutExtraData("AsmResolverField", definition);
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
