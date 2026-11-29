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
using AsmMethodAttributes = AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes;
using AsmTypeAttributes = AsmResolver.PE.DotNet.Metadata.Tables.TypeAttributes;

namespace Cpp2IL.Core.Tests;

public class ByValueStructsAndFloatLiteralsTests
{
    private ApplicationAnalysisContext _app = null!;

    [SetUp]
    public void LoadGame()
    {
        Cpp2IlApi.ResetInternalState();
        _app = TestGameLoader.LoadSimple2019Game();
    }

    [TestCase("UnityEngine.Vector3", true, TestName = "AddressOfTwelveByteStructTypesTheSlot")]
    [TestCase("UnityEngine.Color", true, TestName = "AddressOfSixteenByteStructTypesTheSlot")]
    [TestCase("UnityEngine.Vector2", false, TestName = "AddressOfEightByteStructLeavesTheSlotUntyped")]
    public void AddressedByValueStructParameterTypesTheSlot(string structName, bool expectTyped)
    {
        var structType = FindType(structName);
        var callee = Callee(structType);
        var slot = Local("slot");
        var method = Method([new(0, OpCode.CallVoid, callee, new AddressOf(slot)), new(1, OpCode.Return)], slot);

        var changed = LocalVariables.TypeAddressedLocals(method);

        Assert.That(changed, Is.EqualTo(expectTyped));
        Assert.That(slot.Type, expectTyped ? Is.SameAs(structType) : Is.Null);
    }

    [Test]
    public void AddressedByRefParameterStillTypesTheReferent()
    {
        var vector = FindType("UnityEngine.Vector3");
        var callee = Callee(new ByRefTypeAnalysisContext(vector));
        var slot = Local("slot");
        var method = Method([new(0, OpCode.CallVoid, callee, new AddressOf(slot)), new(1, OpCode.Return)], slot);

        Assert.That(LocalVariables.TypeAddressedLocals(method), Is.True);
        Assert.That(slot.Type, Is.SameAs(vector));
    }

    [Test]
    public void StructArgumentPassedByAddressIsLoadedAsAValue()
    {
        var vector = FindType("UnityEngine.Vector3");
        var slot = Local("slot", vector);
        var (context, definition) = Caller([new(0, OpCode.CallVoid, Callee(vector), new AddressOf(slot)), new(1, OpCode.Return)], slot);

        IlGenerator.GenerateIl(context, definition);

        var opCodes = OpCodes(definition);
        Assert.That(opCodes, Does.Contain(CilOpCodes.Ldloc));
        Assert.That(opCodes, Does.Not.Contain(CilOpCodes.Ldloca));
    }

    [Test]
    public void AddressedStructArrayElementIsLoadedAsAValue()
    {
        var vector = FindType("UnityEngine.Vector3");
        var array = Local("array", new SzArrayTypeAnalysisContext(vector));
        var index = Local("index", _app.SystemTypes.SystemInt32Type);
        var (context, definition) = Caller(
            [new(0, OpCode.CallVoid, Callee(vector), new AddressOf(new ArrayAccess(array, index))), new(1, OpCode.Return)],
            array, index);

        IlGenerator.GenerateIl(context, definition);

        var opCodes = OpCodes(definition);
        Assert.That(opCodes, Does.Contain(CilOpCodes.Ldelem));
        Assert.That(opCodes, Does.Not.Contain(CilOpCodes.Ldelema));
    }

    [Test]
    public void ByRefLocalArgumentIsDereferencedToTheValue()
    {
        var vector = FindType("UnityEngine.Vector3");
        var pointer = Local("pointer", new ByRefTypeAnalysisContext(vector));
        var (context, definition) = Caller([new(0, OpCode.CallVoid, Callee(vector), pointer), new(1, OpCode.Return)], pointer);

        IlGenerator.GenerateIl(context, definition);

        Assert.That(OpCodes(definition), Does.Contain(CilOpCodes.Ldobj));
    }

    [Test]
    public void ZeroArgumentForAStructBecomesADefaultValue()
    {
        var vector = FindType("UnityEngine.Vector3");
        var (context, definition) = Caller([new(0, OpCode.CallVoid, Callee(vector), new Immediate(0)), new(1, OpCode.Return)]);

        IlGenerator.GenerateIl(context, definition);

        var opCodes = OpCodes(definition);
        Assert.That(opCodes, Does.Contain(CilOpCodes.Initobj));
        Assert.That(opCodes, Does.Contain(CilOpCodes.Ldloc));
    }

    [Test]
    public void IntegerWidthsAreConvertedToTheExpectedType()
    {
        var conversions = new (string Source, string Target, CilOpCode Expected)[]
        {
            ("System.Int32", "System.Int64", CilOpCodes.Conv_I8),
            ("System.UInt32", "System.Int64", CilOpCodes.Conv_U8),
            ("System.Boolean", "System.Int64", CilOpCodes.Conv_U8),
            ("System.Int64", "System.Int32", CilOpCodes.Conv_I4),
            ("System.Int64", "System.UInt32", CilOpCodes.Conv_U4),
        };

        Assert.Multiple(() =>
        {
            foreach (var (source, target, expected) in conversions)
            {
                var value = Local("value", FindType(source));
                var (context, definition) = Caller([new(0, OpCode.CallVoid, Callee(FindType(target)), value), new(1, OpCode.Return)], value);

                IlGenerator.GenerateIl(context, definition);

                Assert.That(OpCodes(definition), Does.Contain(expected), $"{source} passed as {target}");
            }
        });
    }

    [Test]
    public void MatchingIntegerWidthsNeedNoConversion()
    {
        var int32 = _app.SystemTypes.SystemInt32Type;
        var value = Local("value", int32);
        var (context, definition) = Caller([new(0, OpCode.CallVoid, Callee(int32), value), new(1, OpCode.Return)], value);

        IlGenerator.GenerateIl(context, definition);

        var opCodes = OpCodes(definition);
        Assert.That(opCodes, Does.Not.Contain(CilOpCodes.Conv_I4));
        Assert.That(opCodes, Does.Not.Contain(CilOpCodes.Conv_I8));
    }

    [Test]
    public void ZeroStoredIntoASingleLocalBecomesAFloatLiteral()
    {
        var destination = Local("destination", _app.SystemTypes.SystemSingleType);
        var move = new Instruction(0, OpCode.Move, destination, new Immediate(0));
        var method = Method([move, new(1, OpCode.Return)], destination);

        FloatLiteralRecovery.Run(method);

        Assert.That(move.Operands[1], Is.EqualTo(new FloatLiteral(0f)));
    }

    [Test]
    public void BitPatternStoredIntoADoubleLocalBecomesADoubleLiteral()
    {
        var destination = Local("destination", _app.SystemTypes.SystemDoubleType);
        var move = new Instruction(0, OpCode.Move, destination, new Immediate(BitConverter.DoubleToInt64Bits(1.5)));
        var method = Method([move, new(1, OpCode.Return)], destination);

        FloatLiteralRecovery.Run(method);

        Assert.That(move.Operands[1], Is.EqualTo(new DoubleLiteral(1.5)));
    }

    [Test]
    public void FloatReturnRecoversTheBitPattern()
    {
        var move = new Instruction(0, OpCode.Return, new Immediate(BitConverter.SingleToInt32Bits(2.5f)));
        var method = Method([move], _app.SystemTypes.SystemSingleType);

        FloatLiteralRecovery.Run(method);

        Assert.That(move.Operands[0], Is.EqualTo(new FloatLiteral(2.5f)));
    }

    [Test]
    public void FloatConstructorArgumentRecoversTheBitPattern()
    {
        var single = _app.SystemTypes.SystemSingleType;
        var constructor = Callee(single, ".ctor");
        var destination = Local("destination", _app.SystemTypes.SystemObjectType);
        var newobj = new Instruction(0, OpCode.Newobj, destination, constructor, new Immediate(BitConverter.SingleToInt32Bits(3.5f)));
        var method = Method([newobj, new(1, OpCode.Return)], destination);

        FloatLiteralRecovery.Run(method);

        Assert.That(newobj.Operands[2], Is.EqualTo(new FloatLiteral(3.5f)));
    }

    [TestCase(OpCode.Add)]
    [TestCase(OpCode.Divide)]
    [TestCase(OpCode.CheckLessOrEqual)]
    public void PromotedIntegerOperandBecomesAFloatLiteral(OpCode opCode)
    {
        var destination = Local("destination", _app.SystemTypes.SystemSingleType);
        var value = Local("value", _app.SystemTypes.SystemSingleType);
        var instruction = new Instruction(0, opCode, destination, value, new Immediate(BitConverter.SingleToInt32Bits(2f)));
        var method = Method([instruction, new(1, OpCode.Return)], destination, value);

        FloatLiteralRecovery.Run(method);

        Assert.That(instruction.Operands[2], Is.EqualTo(new FloatLiteral(2f)));
    }

    private TypeAnalysisContext FindType(string name)
        => _app.Assemblies.Select(assembly => assembly.GetTypeByFullName(name)).First(type => type != null)!;

    private static LocalVariable Local(string name, TypeAnalysisContext? type = null) => new(name, new Register(null, name), type);

    private static IEnumerable<CilOpCode> OpCodes(MethodDefinition definition) =>
        definition.CilMethodBody!.Instructions.Select(instruction => instruction.OpCode);

    private InjectedMethodAnalysisContext Method(List<Instruction> instructions, params LocalVariable[] locals) =>
        Method(instructions, _app.SystemTypes.SystemVoidType, locals);

    private InjectedMethodAnalysisContext Method(List<Instruction> instructions, TypeAnalysisContext returnType,
        params LocalVariable[] locals)
        => new(_app.SystemTypes.SystemObjectType, "Test", returnType, MethodAttributes.Public | MethodAttributes.Static, [])
        {
            ControlFlowGraph = new ISILControlFlowGraph(instructions),
            Locals = [.. locals]
        };

    // A callee whose managed signature takes the given parameter type. Only the descriptor is needed, so
    // the definition stays a bare stub with matching arity.
    private InjectedMethodAnalysisContext Callee(TypeAnalysisContext parameterType, string name = "Take")
    {
        var owner = new InjectedTypeAnalysisContext(_app.SystemTypes.SystemObjectType.DeclaringAssembly, "Tests", "Callee", null, TypeAttributes.Public);
        var callee = owner.InjectMethodContext(name, _app.SystemTypes.SystemVoidType, MethodAttributes.Public | MethodAttributes.Static, [parameterType]);

        var module = new ModuleDefinition("Callee.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        var type = new TypeDefinition("Tests", "Callee", AsmTypeAttributes.Public | AsmTypeAttributes.Sealed);
        module.TopLevelTypes.Add(type);
        var definition = new MethodDefinition(name, AsmMethodAttributes.Public | AsmMethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Void, [module.CorLibTypeFactory.Object]));
        type.Methods.Add(definition);
        callee.PutExtraData("AsmResolverMethod", definition);

        return callee;
    }

    // A caller whose generated body can be inspected, with every type the generator needs to lower
    // registered as an AsmResolver definition like the DLL output format does.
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
            .Concat(instructions.SelectMany(instruction => instruction.Operands)
                .OfType<MethodAnalysisContext>()
                .SelectMany(method => method.Parameters.Select(parameter => parameter.ParameterType)));
        foreach (var typeContext in needed)
            RegisterType(module, typeContext, []);

        var context = new InjectedMethodAnalysisContext(_app.SystemTypes.SystemObjectType, "Test",
            _app.SystemTypes.SystemVoidType, MethodAttributes.Public | MethodAttributes.Static, [])
        {
            ControlFlowGraph = new ISILControlFlowGraph(instructions),
            Locals = [.. locals]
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
