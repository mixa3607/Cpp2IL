using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests;

public class GenericAndVirtualCallRecoveryTests
{
    private ApplicationAnalysisContext _app = null!;

    [SetUp]
    public void SetUp()
    {
        Cpp2IlApi.ResetInternalState();
        _app = TestGameLoader.LoadSimple2022Game();
    }

    [Test]
    public void CanonicalOutTypeRefinesWhenReceiverBecomesKnown()
    {
        var dictionary = FindType("System.Collections.Generic.Dictionary`2");
        var lookup = dictionary.Methods.Single(m => m.Name == "TryGetValue");
        var objectType = _app.SystemTypes.SystemObjectType;
        var stringType = _app.SystemTypes.SystemStringType;
        var canonical = new ConcreteGenericMethodAnalysisContext(lookup, [_app.SystemTypes.SystemInt32Type, objectType], []);
        var receiver = Local("rcx");
        var addressed = Local("out", objectType);
        var result = Local("rax", lookup.ReturnType);
        var call = new Instruction(0, OpCode.Call, canonical, result, receiver, new Immediate(7), new AddressOf(addressed));
        var caller = Caller([call]);

        Assert.That(MetadataResolver.ResolveCallsViaMethodInfo(caller), Is.False);
        receiver.Type = dictionary.MakeGenericInstanceType([_app.SystemTypes.SystemInt32Type, stringType]);
        Assert.That(MetadataResolver.ResolveCallsViaMethodInfo(caller), Is.True);
        Assert.That(addressed.Type, Is.SameAs(stringType));
        Assert.That(((ConcreteGenericMethodAnalysisContext)call.Operands[0]).TypeGenericParameters[1], Is.SameAs(stringType));
        Assert.That(MetadataResolver.ResolveCallsViaMethodInfo(caller), Is.False);
    }

    [Test]
    public void SharedGetItemWithoutMethodInfoUsesReceiverAndRetypesResult()
    {
        var list = FindType("System.Collections.Generic.List`1");
        var getItem = list.Methods.Single(m => m.Name == "get_Item");
        var objectType = _app.SystemTypes.SystemObjectType;
        var stringType = _app.SystemTypes.SystemStringType;
        var canonical = new ConcreteGenericMethodAnalysisContext(getItem, [objectType], []);
        var expected = new ConcreteGenericMethodAnalysisContext(getItem, [stringType], []);
        _app.MethodsByAddress[42] = [canonical, expected];
        var receiver = Local("rcx", expected.DeclaringType);
        var result = Local("rax", objectType);
        var call = new Instruction(0, OpCode.Call, new Immediate(42), result, receiver, new Immediate(0), new Immediate(0));
        var caller = Caller([call]);

        Assert.That(MetadataResolver.ResolveAmbiguousCalls(caller), Is.True);
        Assert.That(((MethodAnalysisContext)call.Operands[0]).ReturnType, Is.SameAs(stringType));

        call.SetOperand(0, canonical);
        Assert.That(MetadataResolver.ResolveCallsViaMethodInfo(caller), Is.True);
        Assert.That(result.Type, Is.SameAs(stringType));
    }

    [TestCase(false)]
    [TestCase(true)]
    public void MergedVtableCallsRequireEveryArmToResolveToTheSameMethod(bool differentSlot)
    {
        var objectType = _app.SystemTypes.SystemObjectType;
        var toString = objectType.Methods.Single(m => m.Name == "ToString");
        var offset = 0x138 + toString.Definition!.slot * 16;
        var klassA = Local("r10", new RuntimeClassTypeAnalysisContext(objectType, objectType.DeclaringAssembly));
        var klassB = Local("r11", klassA.Type);
        var functionA = Local("rax");
        var functionB = Local("rax");
        var infoA = Local("rdx");
        var infoB = Local("rdx");
        var function = Local("rax");
        var info = Local("rdx");
        var startB = new Instruction(4, OpCode.Move, functionB, new MemoryOperand(klassB, addend: differentSlot ? offset - 16 : offset));
        var merge = new Instruction(6, OpCode.Phi, function, functionA, functionB);
        var call = new Instruction(8, OpCode.IndirectCall, function, Local("rax"), Local("rcx", objectType),
            info, Local("r8"), Local("r9"), Local("xmm0"), Local("xmm1"), Local("xmm2"), Local("xmm3"));
        var caller = Caller([
            new(0, OpCode.ConditionalJump, startB, Local("zf")),
            new(1, OpCode.Move, functionA, new MemoryOperand(klassA, addend: offset)),
            new(2, OpCode.Move, infoA, new MemoryOperand(klassA, addend: offset + 8)),
            new(3, OpCode.Jump, merge),
            startB,
            new(5, OpCode.Move, infoB, new MemoryOperand(klassB, addend: offset + 8)),
            merge,
            new(7, OpCode.Phi, info, infoA, infoB),
            call,
        ]);

        Assert.That(MetadataResolver.ResolveVirtualCalls(caller), Is.EqualTo(!differentSlot));
        if (!differentSlot)
        {
            Assert.That(call.Operands[0], Is.SameAs(toString));
            Assert.That(((RuntimeMethodInfoAnalysisContext)call.Operands[^1]).RepresentedMethod, Is.SameAs(toString));
        }
    }

    [Test]
    public void StackMethodInfoChasesCopiesToMetadata()
    {
        var owner = _app.SystemTypes.SystemObjectType;
        var intType = _app.SystemTypes.SystemInt32Type;
        var target = new InjectedMethodAnalysisContext(owner, "Target", intType, MethodAttributes.Public, [intType, intType, intType]);
        var other = new InjectedMethodAnalysisContext(owner, "Another", intType, MethodAttributes.Public, [intType, intType, intType]);
        _app.MethodsByAddress[42] = [other, target];
        var info = new RuntimeMethodInfoAnalysisContext(target, owner.DeclaringAssembly);
        var loaded = Local("rax");
        var stackSlot = Local("stack_-20");
        var call = new Instruction(2, OpCode.Call, new Immediate(42), Local("rax"), Local("rcx"),
            Local("rdx"), Local("r8"), Local("r9"), stackSlot);
        var caller = Caller([new Instruction(0, OpCode.Move, loaded, info), new Instruction(1, OpCode.Move, stackSlot, loaded), call]);

        Assert.That(MetadataResolver.ResolveCallsViaMethodInfo(caller), Is.True);
        Assert.That(call.Operands[0], Is.SameAs(target));
    }

    [Test]
    public void SharedConstructorUsesTheTypeOfTheAllocation()
    {
        var exception = FindType("System.Exception");
        var invalidOperation = FindType("System.InvalidOperationException");
        var stringType = _app.SystemTypes.SystemStringType;
        MethodAnalysisContext Constructor(TypeAnalysisContext type) => type.Methods.Single(m =>
            m.Name == ".ctor" && m.Parameters is [{ ParameterType: var parameter }] && parameter == stringType);
        var ctor = Constructor(invalidOperation);
        _app.MethodsByAddress[42] = [Constructor(exception), ctor];
        var allocated = Local("rax");
        var receiver = Local("rcx");
        var call = new Instruction(2, OpCode.CallVoid, new Immediate(42), receiver, new StringLiteral("message"));
        var caller = Caller([
            new Instruction(0, OpCode.Newobj, allocated, invalidOperation),
            new Instruction(1, OpCode.Move, receiver, allocated),
            call,
        ]);

        Assert.That(MetadataResolver.ResolveConstructorCalls(caller), Is.True);
        Assert.That(call.Operands[0], Is.SameAs(ctor));
    }

    private TypeAnalysisContext FindType(string name) =>
        _app.ResolveContextForType(_app.LibCpp2IlContext.ReflectionCache.GetTypeByFullName(name))!;

    private MethodAnalysisContext Caller(List<Instruction> instructions) =>
        new InjectedMethodAnalysisContext(_app.SystemTypes.SystemObjectType, "Caller", _app.SystemTypes.SystemVoidType,
            MethodAttributes.Public | MethodAttributes.Static, [])
        {
            ControlFlowGraph = new ISILControlFlowGraph(instructions),
        };

    private static LocalVariable Local(string register, TypeAnalysisContext? type = null) =>
        new(register, new Register(null, register), type);
}
