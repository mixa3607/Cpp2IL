using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests;

public class TypeNarrowingAndGuardsTests
{
    private ApplicationAnalysisContext _app = null!;

    [SetUp]
    public void SetUp()
    {
        Cpp2IlApi.ResetInternalState();
        _app = TestGameLoader.LoadSimple2022Game();
    }

    [TestCase(false)]
    [TestCase(true)]
    public void ExactCastNarrowsOnlyTheProvenPhiArm(bool bypassCarriesOriginal)
    {
        var obj = Local("rcx", _app.SystemTypes.SystemObjectType);
        var type = _app.SystemTypes.SystemStringType;
        var klass = Local("rax", new RuntimeClassTypeAnalysisContext(_app.SystemTypes.SystemObjectType, type.DeclaringAssembly));
        var copy = Local("rdi");
        var condition = Local("TEMP");
        var result = Local("rdx", obj.Type);
        var method = Method();
        var graph = method.ControlFlowGraph!;
        var success = new Block();
        var merge = new Block();
        var guard = BlockWith(
            new Instruction(1, OpCode.Move, copy, obj),
            new Instruction(2, OpCode.Move, klass, new MemoryOperand(obj)),
            new Instruction(3, OpCode.CheckNotEqual, condition, klass, type),
            new Instruction(4, OpCode.ConditionalJump, merge, condition));
        success.Instructions.Add(new Instruction(5, OpCode.Jump, merge));
        var phi = new Instruction(6, OpCode.Phi, result, bypassCarriesOriginal ? obj : new Immediate(0), copy);
        merge.Instructions.AddRange([phi, new Instruction(7, OpCode.Return, result)]);
        graph.Blocks.AddRange([guard, success, merge]);
        Connect(graph.EntryBlock, guard);
        Connect(guard, merge);
        Connect(guard, success);
        Connect(success, merge);
        Connect(merge, graph.ExitBlock);

        ExactTypeCastRecovery.Run(method);

        var cast = guard.Instructions.Single(i => i.OpCode == OpCode.IsInst);
        Assert.That(cast.Operands[2], Is.SameAs(obj));
        Assert.That(obj.Type, Is.SameAs(_app.SystemTypes.SystemObjectType));
        Assert.That(phi.Operands[1], Is.EqualTo(bypassCarriesOriginal ? obj : new Immediate(0)));
        Assert.That(phi.Operands[2], Is.SameAs(cast.Destination));
        Assert.That(result.Type, Is.SameAs(bypassCarriesOriginal ? obj.Type : type));
    }

    [Test]
    public void ResolvesReflectionAndBoxingThroughDistinctRuntimeHandles()
    {
        var type = _app.SystemTypes.SystemInt32Type;
        var handle = Local("rcx", new RuntimeTypeAnalysisContext(type));
        var klass = Local("rax");
        var byval = Local("rdx");
        var result = Local("r8");
        var managedResult = Local("r11");
        var managedGetType = _app.SystemTypes.SystemTypeType.Methods.Single(m => m.Name == "GetTypeFromHandle"
            && m.Parameters is [{ ParameterType.FullName: "System.RuntimeTypeHandle" }]);
        var fromType = new Instruction(1, OpCode.Call, new StringLiteral("il2cpp_vm_class_from_il2cpp_type"), klass, handle);
        var getObject = new Instruction(3, OpCode.Call, new StringLiteral("il2cpp_vm_reflection_get_type_object"), result, byval);
        var getManagedObject = new Instruction(4, OpCode.Call, managedGetType, managedResult, handle);
        var box = new Instruction(4, OpCode.Call, new StringLiteral("il2cpp_value_box"), Local("r9"), klass, Local("r10"));
        var method = Method();
        var graph = method.ControlFlowGraph!;
        var block = BlockWith(fromType, new Instruction(2, OpCode.Add, byval, klass, new Immediate(0x20)), getObject, getManagedObject, box,
            new Instruction(5, OpCode.Return, managedResult));
        graph.Blocks.Add(block);
        Connect(graph.EntryBlock, block);
        Connect(block, graph.ExitBlock);

        KeyFunctionRecovery.Run(method);

        Assert.That(klass.Type, Is.InstanceOf<RuntimeClassTypeAnalysisContext>());
        Assert.That(((RuntimeClassTypeAnalysisContext)klass.Type!).RepresentedType, Is.SameAs(type));
        Assert.That(getObject.OpCode, Is.EqualTo(OpCode.Move));
        Assert.That(getObject.Operands[1], Is.SameAs(type));
        Assert.That(result.Type, Is.SameAs(_app.SystemTypes.SystemTypeType));
        Assert.That(getManagedObject.OpCode, Is.EqualTo(OpCode.Move));
        Assert.That(getManagedObject.Operands[1], Is.SameAs(type));
        Assert.That(box.OpCode, Is.EqualTo(OpCode.Box));
        Assert.That(box.Operands[1], Is.SameAs(type));
    }

    [TestCase(false)]
    [TestCase(true)]
    public void MatchesOnlyTheTestedMetadataFlag(bool wrongAddress)
    {
        var condition = Local("TEMP");
        var flag = new MemoryOperand(addend: 0x182EB7476);
        var store = new MemoryOperand(addend: flag.Addend + (wrongAddress ? 1 : 0));
        var graph = Method().ControlFlowGraph!;
        var merge = BlockWith(new Instruction(6, OpCode.Return));
        var init = BlockWith(
            new Instruction(2, OpCode.Move, Local("rax"), new StringLiteral("metadata string")),
            new Instruction(3, OpCode.Move, store, new Immediate(1)),
            new Instruction(4, OpCode.Jump, merge));
        var guard = BlockWith(
            new Instruction(0, OpCode.CheckNotEqual, condition, flag, new Immediate(0)),
            new Instruction(1, OpCode.ConditionalJump, merge, condition));
        graph.Blocks.AddRange([guard, init, merge]);
        Connect(graph.EntryBlock, guard);
        Connect(guard, init);
        Connect(guard, merge);
        Connect(init, merge);
        Connect(merge, graph.ExitBlock);

        MetadataInitGuardRemover.Run(graph, 0x135);

        Assert.That(graph.Blocks.Contains(init), Is.EqualTo(wrongAddress));
        Assert.That(guard.Successors.Count, Is.EqualTo(wrongAddress ? 2 : 1));
    }

    [Test]
    public void RemovesFallthroughNullThrow()
    {
        var obj = Local("rcx", _app.SystemTypes.SystemObjectType);
        var condition = Local("TEMP");
        var exception = _app.ResolveContextForType(_app.LibCpp2IlContext.ReflectionCache.GetTypeByFullName("System.NullReferenceException"))!;
        var graph = Method().ControlFlowGraph!;
        var normal = BlockWith(new Instruction(3, OpCode.Return, new MemoryOperand(obj, addend: 0x10)));
        var failure = BlockWith(new Instruction(2, OpCode.Throw, exception));
        var guard = BlockWith(
            new Instruction(0, OpCode.CheckNotEqual, condition, obj, new Immediate(0)),
            new Instruction(1, OpCode.ConditionalJump, normal, condition));
        graph.Blocks.AddRange([guard, failure, normal]);
        Connect(graph.EntryBlock, guard);
        Connect(guard, failure);
        Connect(guard, normal);
        Connect(failure, graph.ExitBlock);
        Connect(normal, graph.ExitBlock);

        InjectedCheckRemover.Run(graph);

        Assert.That(graph.Blocks, Does.Not.Contain(failure));
        Assert.That(guard.Instructions[^1].OpCode, Is.EqualTo(OpCode.Jump));
        Assert.That(guard.Instructions[^1].Operands[0], Is.SameAs(normal));
    }

    [TestCase(false)]
    [TestCase(true)]
    public void RemovesCovarianceHelperOnlyForTheMatchingStore(bool otherArray)
    {
        var arrayType = new SzArrayTypeAnalysisContext(_app.SystemTypes.SystemObjectType);
        var array = Local("rbx", arrayType);
        var destination = otherArray ? Local("rsi", arrayType) : array;
        var value = Local("rcx", _app.SystemTypes.SystemObjectType);
        var klass = Local("rdx");
        var elementClass = Local("rdx");
        var result = Local("rax");
        var condition = Local("TEMP");
        var exception = _app.ResolveContextForType(_app.LibCpp2IlContext.ReflectionCache.GetTypeByFullName("System.ArrayTypeMismatchException"))!;
        var normal = BlockWith(new Instruction(6, OpCode.Move, new MemoryOperand(destination, new Immediate(0), 0x20, 8), value),
            new Instruction(7, OpCode.Return));
        var failure = BlockWith(new Instruction(8, OpCode.Throw, exception));
        var helper = new Instruction(3, OpCode.Call, new StringLiteral("il2cpp_vm_object_is_inst"), result, value, elementClass);
        var guard = BlockWith(
            new Instruction(1, OpCode.Move, klass, new MemoryOperand(array)),
            new Instruction(2, OpCode.Move, elementClass, new MemoryOperand(klass, addend: 0x40)),
            helper,
            new Instruction(4, OpCode.CheckEqual, condition, result, new Immediate(0)),
            new Instruction(5, OpCode.ConditionalJump, failure, condition));
        var graph = Method().ControlFlowGraph!;
        graph.Blocks.AddRange([guard, failure, normal]);
        Connect(graph.EntryBlock, guard);
        Connect(guard, failure);
        Connect(guard, normal);
        Connect(failure, graph.ExitBlock);
        Connect(normal, graph.ExitBlock);

        InjectedCheckRemover.Run(graph, 8);

        Assert.That(graph.Blocks.Contains(failure), Is.EqualTo(otherArray));
        Assert.That(helper.OpCode, Is.EqualTo(otherArray ? OpCode.Call : OpCode.Nop));
    }

    [TestCase(false)]
    [TestCase(true)]
    public void RemovesRgctxGuardAfterLoadingThroughAnSsaCopy(bool resolved)
    {
        var method = Method();
        var graph = method.ControlFlowGraph!;
        var methodInfo = Local("rcx", new RuntimeMethodInfoAnalysisContext(method, method.CustomAttributeAssembly));
        var table = Local("rax");
        var copy = Local("rdi");
        var condition = Local("TEMP");
        var merge = BlockWith(new Instruction(5, OpCode.Return));
        var init = BlockWith(new Instruction(4, OpCode.CallVoid, new Immediate(0x1803204F0), methodInfo));
        var guard = BlockWith(
            new Instruction(0, OpCode.Move, table, resolved ? new MethodRgctxTableTypeAnalysisContext(method, method.CustomAttributeAssembly)
                : new MemoryOperand(methodInfo, addend: 0x38)),
            new Instruction(1, OpCode.Move, copy, table),
            new Instruction(2, OpCode.CheckNotEqual, condition, copy, new Immediate(0)),
            new Instruction(3, OpCode.ConditionalJump, merge, condition));
        graph.Blocks.AddRange([guard, init, merge]);
        Connect(graph.EntryBlock, guard);
        Connect(guard, init);
        Connect(guard, merge);
        Connect(init, merge);
        Connect(merge, graph.ExitBlock);

        MetadataInitGuardRemover.RunRgctx(method);

        Assert.That(graph.Blocks, Does.Not.Contain(init));
        Assert.That(guard.Successors, Is.EqualTo(new[] { merge }));
    }

    private MethodAnalysisContext Method() =>
        new InjectedMethodAnalysisContext(_app.SystemTypes.SystemObjectType, "Caller", _app.SystemTypes.SystemVoidType,
            MethodAttributes.Static, [])
        {
            ControlFlowGraph = new ISILControlFlowGraph([]),
        };

    private static LocalVariable Local(string register, TypeAnalysisContext? type = null) => new(register, new Register(null, register), type);

    private static Block BlockWith(params Instruction[] instructions)
    {
        var block = new Block { Instructions = [.. instructions] };
        block.CalculateBlockType();
        return block;
    }

    private static void Connect(Block from, Block to)
    {
        from.Successors.Add(to);
        to.Predecessors.Add(from);
    }
}
