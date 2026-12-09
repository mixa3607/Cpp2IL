using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using LibCpp2IL.BinaryStructures;

namespace Cpp2IL.Core.Tests;

public class GSharedVtAndRgctxTests
{
    private ApplicationAnalysisContext _app = null!;

    [SetUp]
    public void SetUp()
    {
        Cpp2IlApi.ResetInternalState();
        _app = TestGameLoader.LoadSimple2019Game();
    }

    [Test]
    public void SharedGenericBodyReceivesItsReturnBufferAfterTheParameters()
    {
        // cmp qword ptr [r9+38h],0 ; ret - the rgctx null test reads the MethodInfo, which the body
        // found one slot later than the declared parameters.
        var method = SharedGenericMethod("Load", ["key", "filePath"], "4983793800c3");
        var resolver = _app.InstructionSet.CallingConventionResolver!;

        Assert.That(resolver.TakesSharedGenericReturnBuffer(method), Is.True);
        Assert.That(resolver.ResolveForManaged(method), Is.EqualTo(new[]
        {
            new Register(null, "rcx"), new Register(null, "rdx"), new Register(null, "r9")
        }));
        Assert.That(resolver.SharedGenericReturnBufferRegister(method), Is.EqualTo(new Register(null, "r8")));
    }

    [Test]
    public void ReferenceSharedGenericBodyKeepsTheMethodInfoInItsLastSlot()
    {
        // cmp qword ptr [r8+38h],0 ; ret - the same signature, but this body reads the MethodInfo
        // where the signature puts it, so it returns the value in a register instead.
        var method = SharedGenericMethod("Load", ["key", "filePath"], "4983783800c3");
        var resolver = _app.InstructionSet.CallingConventionResolver!;

        Assert.That(resolver.TakesSharedGenericReturnBuffer(method), Is.False);
        Assert.That(resolver.ResolveForManaged(method).Last(), Is.EqualTo(new Register(null, "r8")));
        Assert.That(resolver.SharedGenericReturnBufferRegister(method), Is.Null);
    }

    [Test]
    public void ClassConstrainedGenericParameterIsAlwaysReturnedInARegister()
    {
        var method = SharedGenericMethod("Load", ["key"], "4983783800c3");
        var parameter = method.GenericParameters[0];
        parameter.Attributes = GenericParameterAttributes.ReferenceTypeConstraint;
        var resolver = _app.InstructionSet.CallingConventionResolver!;

        Assert.That(resolver.TakesSharedGenericReturnBuffer(method), Is.False);
        Assert.That(resolver.SharedGenericReturnBufferRegister(method), Is.Null);
    }

    [Test]
    public void ReturnBufferSlotIsNamedInTheCalleeFrame()
    {
        var method = SharedGenericMethod("Load", ["key", "filePath"], "4983793800c3");
        method.ParameterOperands = [.. _app.InstructionSet.CallingConventionResolver!.ResolveForManaged(method)];
        method.ControlFlowGraph = new ISILControlFlowGraph(
        [
            new Instruction(0, OpCode.Move, Reg("rax"), Reg("rcx")),
            new Instruction(1, OpCode.Move, Reg("rax"), Reg("rdx")),
            new Instruction(2, OpCode.Move, Reg("rax"), Reg("r8")),
            new Instruction(3, OpCode.Move, Reg("rax"), Reg("r9")),
            new Instruction(4, OpCode.Return, Reg("rax")),
        ]);

        LocalVariables.CreateAll(method);

        using (Assert.EnterMultipleScope())
        {
            Assert.That(method.Locals.Single(local => local.Register.Name == "r8").Name, Is.EqualTo("returnBuffer"));
            Assert.That(method.ParameterLocals.Select(local => local.Name), Is.EqualTo(new[] { "key", "filePath", "methodInfo" }));
        }
    }

    [TestCase(false)]
    [TestCase(true)]
    public void MethodInfoFieldsResolveToTheOwningClassAndItsRgctxTable(bool v29OrNewer)
    {
        var app = v29OrNewer ? TestGameLoader.LoadSimple2022Game() : _app;
        var klassOffset = v29OrNewer ? 0x20 : 0x18;
        var rgctxOffset = v29OrNewer ? 0x38 : 0x30;
        var method = SharedGenericMethod("Load", ["key"], "c3", app);
        var methodInfo = new RuntimeMethodInfoAnalysisContext(method, method.DeclaringType!.DeclaringAssembly);
        var info = new LocalVariable("methodInfo", new Register(null, "r9"), methodInfo);
        var klass = new LocalVariable("klass", Reg("rax"));
        var table = new LocalVariable("table", Reg("rcx"));
        var klassLoad = new Instruction(0, OpCode.Move, klass, new MemoryOperand(info, addend: klassOffset));
        var tableLoad = new Instruction(1, OpCode.Move, table, new MemoryOperand(info, addend: rgctxOffset));
        method.ControlFlowGraph = new ISILControlFlowGraph([klassLoad, tableLoad, new Instruction(2, OpCode.Return)]);

        Assert.That(RgctxResolver.Run(method), Is.True);

        using (Assert.EnterMultipleScope())
        {
            Assert.That(klassLoad.Operands[1], Is.InstanceOf<RuntimeClassTypeAnalysisContext>());
            Assert.That(((RuntimeClassTypeAnalysisContext)klassLoad.Operands[1]).RepresentedType, Is.SameAs(methodInfo.RepresentedMethod.DeclaringType));
            Assert.That(tableLoad.Operands[1], Is.InstanceOf<MethodRgctxTableTypeAnalysisContext>());
            Assert.That(((MethodRgctxTableTypeAnalysisContext)tableLoad.Operands[1]).OwnerMethod, Is.SameAs(methodInfo.RepresentedMethod));
        }
    }

    /// <summary>
    /// A generic method whose return value is an open method parameter, so the runtime size of the
    /// result is only known per instantiation.
    /// </summary>
    private SharedGenericSyntheticMethod SharedGenericMethod(string name, string[] parameterNames, string bodyHex, ApplicationAnalysisContext? appOverride = null)
    {
        var app = appOverride ?? _app;
        var method = new SharedGenericSyntheticMethod(app)
        {
            DefaultNameOverride = name,
            RawBytes = new BinarySlice(Convert.FromHexString(bodyHex)),
        };

        var parameter = new GenericParameterTypeAnalysisContext("T", 0, Il2CppTypeEnum.IL2CPP_TYPE_MVAR,
            GenericParameterAttributes.None, method);
        method.GenericParameters.Add(parameter);
        method.ReturnType = parameter;

        for (var i = 0; i < parameterNames.Length; i++)
            method.Parameters.Add(new InjectedParameterAnalysisContext(parameterNames[i], app.SystemTypes.SystemStringType,
                ParameterAttributes.None, i, method));

        return method;
    }

    private static Register Reg(string name) => new(null, name);

    private sealed class SharedGenericSyntheticMethod(ApplicationAnalysisContext app)
        : MethodAnalysisContext(null, app.SystemTypes.SystemObjectType)
    {
        public string DefaultNameOverride = "";
        public override ulong UnderlyingPointer => 0x1000;
        public override string DefaultName => DefaultNameOverride;
        public override TypeAnalysisContext DefaultReturnType => AppContext.SystemTypes.SystemVoidType;
        public override MethodAttributes DefaultAttributes => MethodAttributes.Public | MethodAttributes.Static;
    }
}
