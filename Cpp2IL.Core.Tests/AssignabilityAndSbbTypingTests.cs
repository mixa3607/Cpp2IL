using System.Collections.Generic;
using System.Linq;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils.AsmResolver;
using ReflectionFieldAttributes = System.Reflection.FieldAttributes;
using ReflectionMethodAttributes = System.Reflection.MethodAttributes;
using ReflectionTypeAttributes = System.Reflection.TypeAttributes;

namespace Cpp2IL.Core.Tests;

// A field reached through an access type that is a base class, the integer a lifted bool mask
// (sbb/and) produces, and the allocation of a type whose only known constructor is abstract.
public class AssignabilityAndSbbTypingTests
{
    private ApplicationAnalysisContext _app = null!;

    [SetUp]
    public void SetUp()
    {
        Cpp2IlApi.ResetInternalState();
        _app = TestGameLoader.LoadSimple2022Game();
    }

    [Test]
    public void AReferenceFieldIsAcceptedThroughItsBaseAccessType()
    {
        var assembly = _app.SystemTypes.SystemObjectType.DeclaringAssembly;
        var renderer = new InjectedTypeAnalysisContext(assembly, "Tests", "Renderer",
            _app.SystemTypes.SystemObjectType, ReflectionTypeAttributes.Public);
        var skinnedMeshRenderer = new InjectedTypeAnalysisContext(assembly, "Tests", "SkinnedMeshRenderer",
            renderer, ReflectionTypeAttributes.Public);
        var owner = new InjectedTypeAnalysisContext(assembly, "Tests", "Holder",
            _app.SystemTypes.SystemObjectType, ReflectionTypeAttributes.Public);
        var field = owner.InjectFieldContext("renderer", skinnedMeshRenderer, ReflectionFieldAttributes.Public);
        field.Offset = 0x10;

        var chain = MetadataResolver.FindFieldChainForAccess(owner, 0x10, renderer);

        Assert.That(chain, Is.Not.Null, "SkinnedMeshRenderer can be read as its base class Renderer");
        Assert.That(chain![^1], Is.SameAs(field));
    }

    [Test]
    public void AnUnrelatedReferenceAccessTypeIsStillRejected()
    {
        var assembly = _app.SystemTypes.SystemObjectType.DeclaringAssembly;
        var renderer = new InjectedTypeAnalysisContext(assembly, "Tests", "Renderer",
            _app.SystemTypes.SystemObjectType, ReflectionTypeAttributes.Public);
        var skinnedMeshRenderer = new InjectedTypeAnalysisContext(assembly, "Tests", "SkinnedMeshRenderer",
            renderer, ReflectionTypeAttributes.Public);
        var unrelated = new InjectedTypeAnalysisContext(assembly, "Tests", "Collider",
            _app.SystemTypes.SystemObjectType, ReflectionTypeAttributes.Public);
        var owner = new InjectedTypeAnalysisContext(assembly, "Tests", "Holder",
            _app.SystemTypes.SystemObjectType, ReflectionTypeAttributes.Public);
        var field = owner.InjectFieldContext("renderer", skinnedMeshRenderer, ReflectionFieldAttributes.Public);
        field.Offset = 0x10;

        Assert.That(MetadataResolver.FindFieldChainForAccess(owner, 0x10, unrelated), Is.Null);
    }

    [Test]
    public void TheBorrowFromABoolPlusAMaskIsAnInt32()
    {
        // sbb eax,eax; and eax,64h - the borrow is 0 - flag, and the mask keeps it an int.
        var option = Local("option", _app.SystemTypes.SystemBooleanType);
        var borrow = Local("borrow");
        var mask = Local("mask");
        var method = Method([
            new Instruction(0, OpCode.Subtract, borrow, new Immediate(0), option),
            new Instruction(1, OpCode.And, mask, borrow, new Immediate(0x64)),
            new Instruction(2, OpCode.Return, mask),
        ], option, borrow, mask);

        LocalVariables.PropagateTypesSweep(method);

        using (Assert.EnterMultipleScope())
        {
            Assert.That(borrow.Type?.FullName, Is.EqualTo("System.Int32"));
            Assert.That(mask.Type?.FullName, Is.EqualTo("System.Int32"));
        }
    }

    [Test]
    public void PureBooleanLogicStaysBoolean()
    {
        var left = Local("left", _app.SystemTypes.SystemBooleanType);
        var right = Local("right", _app.SystemTypes.SystemBooleanType);
        var anded = Local("anded");
        var ored = Local("ored");
        var method = Method([
            new Instruction(0, OpCode.And, anded, left, right),
            new Instruction(1, OpCode.Or, ored, anded, new Immediate(1)),
            new Instruction(2, OpCode.Return, ored),
        ], left, right, anded, ored);

        LocalVariables.PropagateTypesSweep(method);

        using (Assert.EnterMultipleScope())
        {
            Assert.That(anded.Type?.FullName, Is.EqualTo("System.Boolean"));
            Assert.That(ored.Type?.FullName, Is.EqualTo("System.Boolean"));
        }
    }

    [Test]
    public void ABooleanMaskedWithANonBooleanConstantIsAnInt32()
    {
        var option = Local("option", _app.SystemTypes.SystemBooleanType);
        var masked = Local("masked");
        var method = Method([
            new Instruction(0, OpCode.And, masked, option, new Immediate(2)),
            new Instruction(1, OpCode.Return, masked),
        ], option, masked);

        LocalVariables.PropagateTypesSweep(method);

        Assert.That(masked.Type?.FullName, Is.EqualTo("System.Int32"));
    }

    [Test]
    public void AllocatingAValueTypeEmitsABoxedDefault()
    {
        var (module, valueType) = ValueType("Pair");
        var il = GenerateAllocation(valueType, typedDestination: false, module);

        using (Assert.EnterMultipleScope())
        {
            Assert.That(il.Any(instruction => instruction.OpCode == CilOpCodes.Initobj), Is.True);
            Assert.That(il.Any(instruction => instruction.OpCode == CilOpCodes.Box), Is.True,
                "the destination holds a reference, so the zeroed value has to be boxed");
            Assert.That(il.Any(instruction => instruction.OpCode == CilOpCodes.Ldnull), Is.False);
            Assert.That(il.Any(instruction => instruction.OpCode == CilOpCodes.Ldstr
                                              && instruction.Operand?.ToString()?.Contains("Unresolved Newobj") == true), Is.False);
        }
    }

    [Test]
    public void AllocatingAValueTypeIntoItsOwnSlotDoesNotBox()
    {
        var (module, valueType) = ValueType("Pair");
        var il = GenerateAllocation(valueType, typedDestination: true, module);

        using (Assert.EnterMultipleScope())
        {
            Assert.That(il.Any(instruction => instruction.OpCode == CilOpCodes.Initobj), Is.True);
            Assert.That(il.Any(instruction => instruction.OpCode == CilOpCodes.Box), Is.False,
                "a value-type destination takes the default value directly");
        }
    }

    [Test]
    public void AnAbstractTypeWithAParameterlessConstructorIsNotConstructed()
    {
        var (module, type) = AbstractType("AbstractWithCtor");

        var il = GenerateAllocation(type, typedDestination: false, module);

        using (Assert.EnterMultipleScope())
        {
            Assert.That(il.Any(instruction => instruction.OpCode == CilOpCodes.Newobj), Is.False,
                "an abstract type has no instance to construct");
            Assert.That(il.Any(instruction => instruction.OpCode == CilOpCodes.Call
                                              && instruction.Operand?.ToString()?.Contains("GetUninitializedObject") == true), Is.True);
        }
    }

    [Test]
    public void AFusedBaseConstructorBuildsTheConcreteAllocationType()
    {
        var assembly = _app.SystemTypes.SystemObjectType.DeclaringAssembly;
        var module = NewModule();
        var abstractBase = new InjectedTypeAnalysisContext(assembly, "Tests", "AbstractBase",
            _app.SystemTypes.SystemObjectType, ReflectionTypeAttributes.Public | ReflectionTypeAttributes.Abstract);
        var concrete = new InjectedTypeAnalysisContext(assembly, "Tests", "Concrete",
            abstractBase, ReflectionTypeAttributes.Public);
        var baseCtor = abstractBase.InjectMethodContext(".ctor", _app.SystemTypes.SystemVoidType,
            ReflectionMethodAttributes.Public, [abstractBase]);
        var concreteCtor = concrete.InjectMethodContext(".ctor", _app.SystemTypes.SystemVoidType,
            ReflectionMethodAttributes.Public, [abstractBase]);
        AddAsmResolverType(module, abstractBase, "AbstractBase", TypeAttributes.Public | TypeAttributes.Abstract,
            [baseCtor]);
        AddAsmResolverType(module, concrete, "Concrete", TypeAttributes.Public, [concreteCtor]);

        var instance = Local("instance", concrete);
        var argument = Local("argument", abstractBase);
        var method = Method([
            new Instruction(0, OpCode.Newobj, instance, concrete),
            new Instruction(1, OpCode.CallVoid, baseCtor, instance, argument, new Immediate(0)),
            new Instruction(2, OpCode.Return),
        ], instance, argument);

        var definition = Emit(method, module);

        var newobj = definition.CilMethodBody!.Instructions.Single(instruction => instruction.OpCode == CilOpCodes.Newobj);
        var constructed = newobj.Operand as IMethodDefOrRef;
        Assert.That(constructed?.DeclaringType?.Name?.ToString(), Is.EqualTo("Concrete"),
            "the allocation names the concrete class, so its own constructor has to be emitted");
        Assert.That(constructed?.Name?.ToString(), Is.EqualTo(".ctor"));
    }

    private (ModuleDefinition Module, TypeAnalysisContext Type) AbstractType(string name)
    {
        var module = NewModule();
        var assembly = _app.SystemTypes.SystemObjectType.DeclaringAssembly;
        var type = new InjectedTypeAnalysisContext(assembly, "Tests", name,
            _app.SystemTypes.SystemObjectType, ReflectionTypeAttributes.Public | ReflectionTypeAttributes.Abstract);
        var ctors = new List<MethodAnalysisContext>
        {
            type.InjectMethodContext(".ctor", _app.SystemTypes.SystemVoidType, ReflectionMethodAttributes.Public),
        };
        AddAsmResolverType(module, type, name, TypeAttributes.Public | TypeAttributes.Abstract, ctors);
        return (module, type);
    }

    private (ModuleDefinition Module, TypeAnalysisContext Type) ValueType(string name)
    {
        var module = NewModule();
        var assembly = _app.SystemTypes.SystemObjectType.DeclaringAssembly;
        var valueTypeBase = new InjectedTypeAnalysisContext(assembly, "System", "ValueType",
            _app.SystemTypes.SystemObjectType, ReflectionTypeAttributes.Public | ReflectionTypeAttributes.Abstract);
        var type = new InjectedTypeAnalysisContext(assembly, "Tests", name, valueTypeBase,
            ReflectionTypeAttributes.Public | ReflectionTypeAttributes.Sealed);
        AddAsmResolverType(module, type, name, TypeAttributes.Public | TypeAttributes.Sealed, []);
        return (module, type);
    }

    private CilInstructionCollection GenerateAllocation(TypeAnalysisContext allocatedType, bool typedDestination,
        ModuleDefinition? module = null)
    {
        module ??= NewModule();
        var allocated = Local("instance", typedDestination && allocatedType.IsValueType ? allocatedType : null);
        var method = Method([new Instruction(0, OpCode.Newobj, allocated, allocatedType), new Instruction(1, OpCode.Return)], allocated);
        var definition = Emit(method, module);
        return definition.CilMethodBody!.Instructions;
    }

    private MethodDefinition Emit(MethodAnalysisContext method, ModuleDefinition module)
    {
        var typeDefinition = new TypeDefinition("Cpp2IL.Core.Tests", "AllocationTestType",
            TypeAttributes.Class | TypeAttributes.Public);
        module.TopLevelTypes.Add(typeDefinition);
        var definition = new MethodDefinition("Allocate", MethodAttributes.Public | MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Void));
        typeDefinition.Methods.Add(definition);

        IlGenerator.GenerateIl(method, definition);
        return definition;
    }

    private static ModuleDefinition NewModule() =>
        new("Test.dll", new AssemblyReference("mscorlib", new System.Version(4, 0, 0, 0)));

    // Give an injected type the AsmResolver definition the IL writer names, with the instance
    // constructors written out.
    private static void AddAsmResolverType(ModuleDefinition module, TypeAnalysisContext type, string name,
        TypeAttributes attributes, List<MethodAnalysisContext> constructors)
    {
        var typeDefinition = new TypeDefinition("Tests", name, attributes);
        module.TopLevelTypes.Add(typeDefinition);
        type.PutExtraData("AsmResolverType", typeDefinition);

        foreach (var constructor in constructors)
        {
            var definition = new MethodDefinition(constructor.Name,
                MethodAttributes.Public | MethodAttributes.HideBySig,
                MethodSignature.CreateInstance(module.CorLibTypeFactory.Void,
                    constructor.Parameters.Select(parameter => parameter.ParameterType.ToTypeSignature()).ToArray()));
            typeDefinition.Methods.Add(definition);
            constructor.PutExtraData("AsmResolverMethod", definition);
        }
    }

    private static LocalVariable Local(string name, TypeAnalysisContext? type = null) =>
        new(name, new Register(null, name), type);

    private InjectedMethodAnalysisContext Method(List<Instruction> instructions, params LocalVariable[] locals)
    {
        var method = new InjectedMethodAnalysisContext(_app.SystemTypes.SystemObjectType, "Tests", _app.SystemTypes.SystemVoidType,
            ReflectionMethodAttributes.Public | ReflectionMethodAttributes.Static, [])
        {
            ControlFlowGraph = new ISILControlFlowGraph(instructions),
            Locals = [.. locals]
        };
        return method;
    }
}
