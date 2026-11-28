using System;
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
using ReflectionMethodAttributes = System.Reflection.MethodAttributes;

namespace Cpp2IL.Core.Tests;

public class SsaAndIlGenTests
{
    private ApplicationAnalysisContext App => Cpp2IlApi.CurrentAppContext!;

    [SetUp]
    public void Setup()
    {
        Cpp2IlApi.ResetInternalState();
        TestGameLoader.LoadSimple2019Game();
    }

    [TestCase(true, false)]
    [TestCase(true, true)]
    [TestCase(false, false)]
    public void PhiCopiesExecuteOnlyOnTheirOwnEdge(bool taken, bool instructionTarget)
    {
        var destination = new LocalVariable("destination", new Register(null, "r"));
        var ret = new Instruction(2, OpCode.Return);
        var otherJump = new Instruction(1, OpCode.Jump, ret);
        var conditional = new Instruction(0, OpCode.ConditionalJump, taken ? ret : otherJump, Imm(0));
        var method = MakeMethod(App.SystemTypes.SystemVoidType,
            [conditional, taken ? otherJump : ret, taken ? ret : otherJump], destination);
        var cfg = method.ControlFlowGraph!;
        var predecessor = cfg.FindBlockByInstruction(conditional)!;
        var join = cfg.FindBlockByInstruction(ret)!;
        var other = cfg.FindBlockByInstruction(otherJump)!;
        var sources = join.Predecessors.Select<Block, IOperand>(block => block == predecessor ? Imm(42) : destination);
        join.Instructions.Insert(0, new Instruction(-1, OpCode.Phi, [destination, ..sources]));
        if (instructionTarget)
            conditional.SetOperand(0, ret);

        SsaForm.Remove(method);

        var edge = predecessor.Successors.Single(block => block != other);
        Assert.That(edge, Is.Not.SameAs(join));
        Assert.That(predecessor.Instructions, Is.EqualTo(new[] { conditional }));
        Assert.That(edge.Predecessors, Is.EqualTo(new[] { predecessor }));
        Assert.That(edge.Successors, Is.EqualTo(new[] { join }));
        Assert.That(join.Predecessors, Is.EquivalentTo(new[] { other, edge }));
        Assert.That(conditional.Operands[0], Is.SameAs(taken ? edge : other));
        Assert.That(edge.Instructions.Select(instruction => instruction.OpCode), Is.EqualTo(new[] { OpCode.Move, OpCode.Jump }));
        Assert.That(edge.Instructions[0].Operands[1], Is.EqualTo(Imm(42)));
        Assert.That(edge.Instructions[^1].Operands[0], Is.SameAs(join));
    }

    [TestCase(false)]
    [TestCase(true)]
    public void PhiCopiesUseOldValuesAcrossAChainOrCycle(bool cycle)
    {
        var type = App.SystemTypes.SystemInt32Type;
        var a = new LocalVariable("a", new Register(null, "a"), type);
        var b = new LocalVariable("b", new Register(null, "b"), type);
        var observe = new Instruction(1, OpCode.CallVoid, new StringLiteral("Observe"), a, b);
        var jump = new Instruction(0, OpCode.Jump, observe);
        var method = MakeMethod(App.SystemTypes.SystemVoidType, [jump, observe, new Instruction(2, OpCode.Return)], a, b);
        var cfg = method.ControlFlowGraph!;
        var join = cfg.FindBlockByInstruction(observe)!;
        join.Instructions.InsertRange(0,
        [
            new Instruction(-1, OpCode.Phi, b, cycle ? a : Imm(3)),
            new Instruction(-1, OpCode.Phi, a, b)
        ]);

        SsaForm.Remove(method);

        if (cycle)
        {
            var temporary = method.Locals.Single(local => local != a && local != b);
            Assert.That(temporary.Type, Is.SameAs(type));
            Assert.That(temporary.Register.Number, Is.Not.EqualTo(a.Register.Number).And.Not.EqualTo(b.Register.Number));
        }

        AssertObservedValues();
        CopyCoalescer.Run(method);
        Simplifier.Simplify(method);
        AssertObservedValues();

        void AssertObservedValues()
        {
            var values = new Dictionary<LocalVariable, long> { [a] = 1, [b] = 2 };
            long Read(IOperand operand) => operand is Immediate constant
                ? constant.Value : values[(LocalVariable)operand];

            foreach (var move in cfg.Instructions.TakeWhile(instruction => instruction != observe))
                if (move.OpCode == OpCode.Move)
                    values[(LocalVariable)move.Operands[0]] = Read(move.Operands[1]);

            Assert.That(Read(observe.Operands[1]), Is.EqualTo(2));
            Assert.That(Read(observe.Operands[2]), Is.EqualTo(cycle ? 1 : 3));
        }
    }

    [Test]
    public void SimplifierRewritesReadsBeforeReassignmentAndContinuesAlongSibling()
    {
        var source = new LocalVariable("source", new Register(null, "source"));
        var snapshot = new LocalVariable("snapshot", new Register(null, "snapshot"));
        var change = new Instruction(4, OpCode.Add, snapshot, snapshot, Imm(1));
        var siblingUse = new Instruction(2, OpCode.Return, snapshot);
        var useAfterChange = new Instruction(5, OpCode.Return, snapshot);
        var method = MakeMethod(App.SystemTypes.SystemInt32Type,
        [
            new Instruction(0, OpCode.Move, snapshot, source),
            new Instruction(1, OpCode.ConditionalJump, change, Imm(0)),
            siblingUse,
            change,
            useAfterChange
        ], source, snapshot);

        Simplifier.Simplify(method);

        Assert.That(change.Operands[0], Is.SameAs(snapshot));
        Assert.That(change.Operands[1], Is.SameAs(source));
        Assert.That(siblingUse.Operands[0], Is.SameAs(source));
        Assert.That(useAfterChange.Operands[0], Is.SameAs(snapshot));
    }

    [TestCase(0)]
    [TestCase(1)]
    [TestCase(2)]
    public void SimplifierForwardsThroughAJoinOnlyWhenTheSourceReachesBothEdges(int sourceDefinitions)
    {
        var source = new LocalVariable("source", new Register(null, "source"));
        var snapshot = new LocalVariable("snapshot", new Register(null, "snapshot"));
        var copy = new Instruction(1, OpCode.Move, snapshot, source);
        var join = new Instruction(5, OpCode.Return, snapshot);
        var taken = sourceDefinitions == 0
            ? new Instruction(4, OpCode.Jump, join)
            : new Instruction(4, OpCode.Add, source, source, Imm(1));
        var method = MakeMethod(App.SystemTypes.SystemInt32Type,
        [
            ..sourceDefinitions == 2 ? new[] { new Instruction(0, OpCode.Add, source, source, Imm(2)) } : [],
            copy,
            new Instruction(2, OpCode.ConditionalJump, taken, Imm(0)),
            new Instruction(3, OpCode.Jump, join),
            taken,
            join
        ], source, snapshot);

        Simplifier.Simplify(method);

        Assert.That(copy.OpCode, Is.EqualTo(sourceDefinitions == 0 ? OpCode.Nop : OpCode.Move));
        Assert.That(join.Operands[0], Is.SameAs(sourceDefinitions == 0 ? source : snapshot));
    }

    [TestCase(false)]
    [TestCase(true)]
    public void SimplifierKeepsValuesReadThroughAddressesBeforeClobber(bool implicitDefinition)
    {
        var array = new LocalVariable("array", new Register(null, "array"));
        var index = new LocalVariable("index", new Register(null, "index"));
        var snapshot = new LocalVariable("snapshot", new Register(null, "snapshot"));
        var copy = new Instruction(0, OpCode.Move, snapshot, new AddressOf(new ArrayAccess(array, index)));
        var clobber = implicitDefinition
            ? new Instruction(1, OpCode.CallVoid, new StringLiteral("Clobber")) { ImplicitDefinition = index.Register }
            : new Instruction(1, OpCode.Add, index, index, Imm(1));
        var use = new Instruction(2, OpCode.Return, snapshot);
        var method = MakeMethod(App.SystemTypes.SystemInt32Type, [copy, clobber, use], array, index, snapshot);

        Simplifier.Simplify(method);

        Assert.That(copy.OpCode, Is.EqualTo(OpCode.Move));
        Assert.That(use.Operands[0], Is.SameAs(snapshot));
    }

    [Test]
    public void SimplifierRewritesStoreAddressWithoutChangingAddressOfStorage()
    {
        var source = new LocalVariable("source", new Register(null, "source"));
        var snapshot = new LocalVariable("snapshot", new Register(null, "snapshot"));
        var copy = new Instruction(0, OpCode.Move, snapshot, source);
        var store = new Instruction(1, OpCode.Move, new MemoryOperand(snapshot, snapshot, scale: 1), Imm(42));
        var takeAddress = new Instruction(2, OpCode.CallVoid, new StringLiteral("TakeAddress"), new AddressOf(snapshot));
        var method = MakeMethod(App.SystemTypes.SystemVoidType, [copy, store, takeAddress, new Instruction(3, OpCode.Return)],
            source, snapshot);

        Simplifier.Simplify(method);

        var memory = (MemoryOperand)store.Operands[0];
        Assert.That(memory.Base, Is.SameAs(source));
        Assert.That(memory.Index, Is.SameAs(source));
        Assert.That(((AddressOf)takeAddress.Operands[1]).Target, Is.SameAs(snapshot));
        Assert.That(copy.OpCode, Is.EqualTo(OpCode.Move));
    }

    [TestCase(false)]
    [TestCase(true)]
    public void PhiAndCoalescingDoNotSpreadPointerTypesToUntypedLocals(bool unmanaged)
    {
        var referent = App.SystemTypes.SystemInt32Type;
        TypeAnalysisContext MakePointerType() => unmanaged
            ? new PointerTypeAnalysisContext(referent) : new ByRefTypeAnalysisContext(referent);
        var slot = new Register(null, "r");
        var untyped = new LocalVariable("untyped", slot);
        var interior = new LocalVariable("interior", slot.Copy(1), MakePointerType());
        var second = new LocalVariable("second", slot.Copy(2), MakePointerType());
        var mixed = new LocalVariable("mixed", slot.Copy(3));
        var matching = new LocalVariable("matching", slot.Copy(4));
        var copy = new Instruction(2, OpCode.Move, untyped, interior);
        var method = MakeMethod(App.SystemTypes.SystemVoidType,
        [
            new Instruction(0, OpCode.Phi, mixed, untyped, interior),
            new Instruction(1, OpCode.Phi, matching, interior, second, Imm(0)),
            new Instruction(3, OpCode.Return)
        ], untyped, interior, second, mixed, matching);

        LocalVariables.PropagateTypesSweep(method);
        var block = method.ControlFlowGraph!.EntryBlock.Successors.Single();
        block.Instructions.Insert(block.Instructions.Count - 1, copy);
        CopyCoalescer.Run(method);

        Assert.That(mixed.Type, Is.Null);
        Assert.That(matching.Type, Is.SameAs(interior.Type));
        Assert.That(untyped.Type, Is.Null);
        Assert.That(copy.OpCode, Is.EqualTo(OpCode.Move));
    }

    [TestCase(false)]
    [TestCase(true)]
    public void MoveThroughByRefStoresThePointee(bool valueType)
    {
        var referent = valueType ? App.SystemTypes.SystemInt32Type : App.SystemTypes.SystemStringType;
        var pointer = new LocalVariable("pointer", new Register(null, "pointer"), new ByRefTypeAnalysisContext(referent));
        var method = MakeMethod(App.SystemTypes.SystemVoidType,
        [
            new Instruction(0, OpCode.Move, new MemoryOperand(pointer), Imm(0)),
            new Instruction(1, OpCode.Return)
        ], pointer);
        var definition = MakeDefinition();
        referent.PutExtraData("AsmResolverType", new TypeDefinition("System", valueType ? "Int32" : "String", TypeAttributes.Public));
        var expectedStore = valueType ? CilOpCodes.Stobj : CilOpCodes.Stind_Ref;

        IlGenerator.GenerateIl(method, definition);

        var body = definition.CilMethodBody!;
        Assert.That(body.Instructions.Select(instruction => instruction.OpCode),
            Is.EqualTo(new[] { CilOpCodes.Ldloc, valueType ? CilOpCodes.Ldc_I4 : CilOpCodes.Ldnull, expectedStore, CilOpCodes.Ret }));
        Assert.That(body.MaxStack, Is.EqualTo(2));
    }

    [Test]
    public void CallResultStoredThroughByRefUsesAScratchLocal()
    {
        var referent = App.SystemTypes.SystemInt32Type;
        var pointer = new LocalVariable("pointer", new Register(null, "pointer"), new ByRefTypeAnalysisContext(referent));
        var (pointeeDefinition, callerDefinition) = (MakeDefinition(returnsInt: true), MakeDefinition());
        referent.PutExtraData("AsmResolverType", new TypeDefinition("System", "Int32", TypeAttributes.Public));
        var callee = MakeMethod(referent, [new Instruction(0, OpCode.Return, Imm(42))]);
        callee.PutExtraData("AsmResolverMethod", pointeeDefinition);
        var caller = MakeMethod(App.SystemTypes.SystemVoidType,
        [
            new Instruction(0, OpCode.Call, callee, new MemoryOperand(pointer)),
            new Instruction(1, OpCode.Return)
        ], pointer);

        IlGenerator.GenerateIl(caller, callerDefinition);

        var body = callerDefinition.CilMethodBody!;
        var il = body.Instructions;
        Assert.That(il.Select(instruction => instruction.OpCode), Is.EqualTo(new[]
            { CilOpCodes.Call, CilOpCodes.Stloc, CilOpCodes.Ldloc, CilOpCodes.Ldloc, CilOpCodes.Stobj, CilOpCodes.Br, CilOpCodes.Ret }));
        Assert.That(il[1].Operand, Is.SameAs(body.LocalVariables[1]));
        Assert.That(il[2].Operand, Is.SameAs(body.LocalVariables[0]));
        Assert.That(il[3].Operand, Is.SameAs(body.LocalVariables[1]));
    }

    [Test]
    public void UnmanagedStoreEmitsADiagnosticAndDiscardsOnlyTheValue()
    {
        var address = new LocalVariable("address", new Register(null, "address"));
        var method = MakeMethod(App.SystemTypes.SystemVoidType,
        [
            new Instruction(0, OpCode.Move, new MemoryOperand(address), Imm(42)),
            new Instruction(1, OpCode.Return)
        ], address);
        var definition = MakeDefinition();

        IlGenerator.GenerateIl(method, definition);

        var il = definition.CilMethodBody!.Instructions;
        Assert.That(il.Select(instruction => instruction.OpCode),
            Is.EqualTo(new[] { CilOpCodes.Ldc_I4, CilOpCodes.Ldstr, CilOpCodes.Call, CilOpCodes.Pop, CilOpCodes.Ret }));
        Assert.That(il[1].Operand, Does.StartWith("Unmanaged memory store:"));
    }

    [TestCase(false)]
    [TestCase(true)]
    public void ConditionalAtEndOfBodyBranchesOnBothArms(bool falseEdgeExits)
    {
        var target = new Instruction(1, OpCode.Return);
        var conditional = new Instruction(2, OpCode.ConditionalJump, target, Imm(0));
        var jump = new Instruction(0, OpCode.Jump, conditional);
        var method = MakeMethod(App.SystemTypes.SystemVoidType, [jump, target, conditional]);
        var cfg = method.ControlFlowGraph!;
        var block = cfg.FindBlockByInstruction(conditional)!;
        var targetBlock = cfg.FindBlockByInstruction(target)!;
        conditional.SetOperand(0, targetBlock);
        block.Successors = falseEdgeExits ? [targetBlock, cfg.ExitBlock] : [targetBlock];
        var definition = MakeDefinition();

        IlGenerator.GenerateIl(method, definition);

        var body = definition.CilMethodBody!;
        var il = body.Instructions;
        var taken = il.Single(instruction => instruction.OpCode == CilOpCodes.Brtrue);
        var fallenThrough = il[il.IndexOf(taken) + 1];
        Assert.That(fallenThrough.OpCode, Is.EqualTo(CilOpCodes.Br));
        var takenLabel = (CilInstructionLabel)taken.Operand!;
        var fallenThroughLabel = (CilInstructionLabel)fallenThrough.Operand!;
        Assert.That(takenLabel.Instruction!.OpCode, Is.EqualTo(CilOpCodes.Ret));
        Assert.That(fallenThroughLabel.Instruction!.OpCode, Is.EqualTo(CilOpCodes.Ret));
        Assert.That(fallenThroughLabel.Instruction == takenLabel.Instruction, Is.EqualTo(!falseEdgeExits));
        Assert.That(conditional.Operands[0], Is.SameAs(targetBlock));
        Assert.That(body.MaxStack, Is.EqualTo(1));
    }

    [Test]
    public void IndirectJumpReturnsADefaultValue()
    {
        var method = MakeMethod(App.SystemTypes.SystemInt32Type, [new Instruction(0, OpCode.IndirectJump, Imm(1))]);
        var definition = MakeDefinition(returnsInt: true);

        IlGenerator.GenerateIl(method, definition);

        var body = definition.CilMethodBody!;
        Assert.That(body.Instructions.Select(instruction => instruction.OpCode),
            Is.EqualTo(new[] { CilOpCodes.Ldstr, CilOpCodes.Call, CilOpCodes.Ldloc, CilOpCodes.Ret }));
        Assert.That(body.MaxStack, Is.EqualTo(1));
    }

    private InjectedMethodAnalysisContext MakeMethod(TypeAnalysisContext returnType, List<Instruction> instructions,
        params LocalVariable[] locals)
    {
        return new InjectedMethodAnalysisContext(App.SystemTypes.SystemObjectType, "Test", returnType,
            ReflectionMethodAttributes.Public | ReflectionMethodAttributes.Static, [])
        {
            ControlFlowGraph = new ISILControlFlowGraph(instructions),
            Locals = [..locals]
        };
    }

    private static MethodDefinition MakeDefinition(bool returnsInt = false)
    {
        var module = new ModuleDefinition("Test.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        var type = new TypeDefinition("Cpp2IL.Core.Tests", "TestType", TypeAttributes.Class | TypeAttributes.Public);
        module.TopLevelTypes.Add(type);
        var factory = module.CorLibTypeFactory;
        var definition = new MethodDefinition("Test", MethodAttributes.Public | MethodAttributes.Static,
            MethodSignature.CreateStatic(returnsInt ? factory.Int32 : factory.Void));
        type.Methods.Add(definition);
        return definition;
    }
}
