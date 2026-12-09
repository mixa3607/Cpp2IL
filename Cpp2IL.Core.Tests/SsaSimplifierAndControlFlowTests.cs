using System.Linq;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using ReflectionFieldAttributes = System.Reflection.FieldAttributes;
using ReflectionMethodAttributes = System.Reflection.MethodAttributes;
using ReflectionTypeAttributes = System.Reflection.TypeAttributes;
using static Cpp2IL.Core.Tests.SyntheticIlTestHelpers;

namespace Cpp2IL.Core.Tests;

public class SsaSimplifierAndControlFlowTests
{
    private ApplicationAnalysisContext _app = null!;

    [SetUp]
    public void LoadGame()
    {
        Cpp2IlApi.ResetInternalState();
        _app = TestGameLoader.LoadSimple2022Game();
    }

    [Test]
    public void ArrayAccessWithFieldReferenceIndexSurvivesDceSsaCoalesceAndIlGen()
    {
        var module = NewModule();
        var intType = _app.SystemTypes.SystemInt32Type;
        var arrType = intType.MakeSzArrayType();
        var holderType = new InjectedTypeAnalysisContext(_app.SystemTypes.SystemObjectType.DeclaringAssembly,
            "Tests", "Holder", _app.SystemTypes.SystemObjectType, ReflectionTypeAttributes.Public);
        var indexField = new InjectedFieldAnalysisContext("index", intType, ReflectionFieldAttributes.Public, holderType, 0x10);
        holderType.Fields.Add(indexField);

        RegisterType(module, intType);
        RegisterType(module, holderType);
        RegisterField(holderType, indexField);

        var arrParam = Local("arr", new Register(1, "rcx", 1), arrType);
        var holderParam = Local("holder", new Register(2, "rdx", 1), holderType);
        var holderCopy = Local("holderCopy", new Register(2, "rdx", 2), holderType);
        var elem = Local("elem", new Register(3, "rax", 1), intType);

        var fieldIndex = new FieldReference(indexField, holderCopy, 0x10);
        var copyMove = new Instruction(0, OpCode.Move, holderCopy, holderParam);
        var loadElem = new Instruction(1, OpCode.Move, elem, new ArrayAccess(arrParam, fieldIndex));
        var ret = new Instruction(2, OpCode.Return, elem);

        var method = CreateMethod(_app, intType, [arrType, holderType], ["arr", "holder"],
            [copyMove, loadElem, ret], [arrParam, holderParam], [arrParam, holderParam, holderCopy, elem]);

        DeadCodeEliminator.Run(method);
        Assert.That(copyMove.OpCode, Is.EqualTo(OpCode.Move),
            "DCE must see holderCopy inside ArrayAccess.Index (FieldReference)");

        SsaSimplifier.Run(method);
        Assert.That(((FieldReference)((ArrayAccess)loadElem.Operands[1]).Index).Local, Is.SameAs(holderParam));

        // Reset to test CopyCoalescer + IlGenerator with a non-forwarded local inside ArrayAccess.Index
        var otherHolder = Local("otherHolder", new Register(4, "r8", 1), holderType);
        loadElem.SetOperand(1, new ArrayAccess(arrParam, new FieldReference(indexField, otherHolder, 0x10)));
        method.Locals.Remove(otherHolder); // deliberately omitted from context.Locals to verify MapLocals finds it

        CopyCoalescer.Run(method);
        var definition = Emit(method, module);

        Assert.That(OpCodes(definition), Does.Contain(CilOpCodes.Ldelem));
        Assert.That(OpCodes(definition), Does.Contain(CilOpCodes.Ldfld));
    }

    [Test]
    public void UnreachableBlockWithUnmappedLocalDoesNotCrashIlGen()
    {
        var module = NewModule();
        var intType = _app.SystemTypes.SystemInt32Type;
        var live = Local("live", new Register(1, "rax", 1), intType);
        var orphan = Local("orphan", new Register(2, "rcx", 1), intType);

        var cfg = new ISILControlFlowGraph([
            new Instruction(0, OpCode.Move, live, new Immediate(7)),
            new Instruction(1, OpCode.Return, live),
        ]);

        // Manually add a detached unreachable block referencing a local not in context.Locals.
        var unreachable = new Block
        {
            ID = 99,
            Instructions = [new Instruction(2, OpCode.Return, orphan)]
        };
        unreachable.CalculateBlockType();
        cfg.Blocks.Add(unreachable);

        var method = new InjectedMethodAnalysisContext(_app.SystemTypes.SystemObjectType, "Test", intType,
            ReflectionMethodAttributes.Public | ReflectionMethodAttributes.Static, [])
        {
            ControlFlowGraph = cfg,
            Locals = [live],
            ParameterLocals = [],
        };

        var definition = Emit(method, module);
        Assert.That(OpCodes(definition), Does.Contain(CilOpCodes.Ret));
    }

    [Test]
    public void ParameterReassignmentEmitsStargAndCoalescerPreservesParameterIdentity()
    {
        var module = NewModule();
        var intType = _app.SystemTypes.SystemInt32Type;
        var pCount = Local("count", new Register(1, "rcx", 1), intType);
        var temp = Local("v1", new Register(1, "rcx", 2), intType);
        var pOther = Local("other", new Register(1, "rcx", 3), intType);

        var copyFromParam = new Instruction(0, OpCode.Move, temp, pCount);
        var addOne = new Instruction(1, OpCode.Add, temp, temp, new Immediate(1));
        var copyBetweenParams = new Instruction(2, OpCode.Move, pOther, temp);
        var ret = new Instruction(3, OpCode.Return, pOther);

        var method = CreateMethod(_app, intType, [intType, intType], ["count", "other"],
            [copyFromParam, addOne, copyBetweenParams, ret], [pCount, pOther], [pCount, temp, pOther]);

        CopyCoalescer.Run(method);

        // `temp` coalesces into `pCount` keeping parameter `count` as representative,
        // while `pOther` (a second parameter) is NOT merged into `pCount`.
        Assert.That(addOne.Destination, Is.SameAs(pCount));
        Assert.That(copyBetweenParams.Destination, Is.SameAs(pOther));
        Assert.That(copyBetweenParams.Operands[1], Is.SameAs(pCount));

        var definition = Emit(method, module);
        var stargs = definition.CilMethodBody!.Instructions.Where(i => i.OpCode == CilOpCodes.Starg).ToList();
        Assert.That(stargs.Count, Is.GreaterThanOrEqualTo(2),
            "reassignments to parameter locals must emit starg, not dead stloc");
    }

    [Test]
    public void RemoveUnreachableBlocksSyncsPhiOperands()
    {
        var a = Local("a", new Register(1, "rax", 1));
        var b = Local("b", new Register(1, "rax", 2));
        var merged = Local("merged", new Register(1, "rax", 3));

        var cfg = new ISILControlFlowGraph([]);
        var livePred = new Block { ID = 10, Instructions = [new Instruction(0, OpCode.Move, a, new Immediate(1))] };
        var deadPred = new Block { ID = 11, Instructions = [new Instruction(1, OpCode.Move, b, new Immediate(2))] };
        var phi = new Instruction(2, OpCode.Phi, merged, b, a);
        var join = new Block { ID = 12, Instructions = [phi, new Instruction(3, OpCode.Return, merged)] };

        cfg.Blocks.AddRange([livePred, deadPred, join]);
        cfg.EntryBlock.Successors.Add(livePred);
        livePred.Predecessors.Add(cfg.EntryBlock);
        livePred.Successors.Add(join);
        deadPred.Successors.Add(join);
        // deadPred is predecessor 0, livePred is predecessor 1
        join.Predecessors.AddRange([deadPred, livePred]);
        join.Successors.Add(cfg.ExitBlock);
        cfg.ExitBlock.Predecessors.Add(join);

        cfg.RemoveUnreachableBlocks();

        Assert.That(join.Predecessors, Is.EqualTo(new[] { livePred }));
        Assert.That(phi.Operands.Count, Is.EqualTo(2), "phi must drop operand for removed dead predecessor");
        Assert.That(phi.Operands[1], Is.SameAs(a), "remaining phi operand must match remaining live predecessor");
    }

    [Test]
    public void InstructionMetadataRecognizesFieldReferenceNewArrAndUnbox()
    {
        var vector3 = FindType(_app, "UnityEngine.Vector3");
        var xField = MetadataResolver.FindFieldChain(vector3, false, 0)!.Single();
        var holder = Local("v", vector3);
        var fieldRef = new FieldReference(xField, holder, 0);

        Assert.That(Instruction.IsConstantValue(fieldRef), Is.False);

        var dest = Local("dest");
        var len = Local("len", _app.SystemTypes.SystemInt32Type);
        var box = Local("box", _app.SystemTypes.SystemObjectType);
        var arrType = _app.SystemTypes.SystemInt32Type.MakeSzArrayType();

        var newArr = new Instruction(0, OpCode.NewArr, dest, arrType, len);
        var unbox = new Instruction(1, OpCode.Unbox, dest, vector3, box);
        var loadField = new Instruction(2, OpCode.Move, dest, fieldRef);

        using (Assert.EnterMultipleScope())
        {
            Assert.That(newArr.Destination, Is.SameAs(dest));
            Assert.That(newArr.Sources, Is.EqualTo(new IOperand[] { len }));
            Assert.That(unbox.Destination, Is.SameAs(dest));
            Assert.That(unbox.Sources, Is.EqualTo(new IOperand[] { box }));
            Assert.That(loadField.Sources, Is.EqualTo(new IOperand[] { fieldRef }));
        }
    }

    [Test]
    public void SimplifierDoesNotForwardMutableFieldReadPastStoreOrCall()
    {
        var intType = _app.SystemTypes.SystemInt32Type;
        var owner = new InjectedTypeAnalysisContext(_app.SystemTypes.SystemObjectType.DeclaringAssembly,
            "Tests", "Counter", _app.SystemTypes.SystemObjectType, ReflectionTypeAttributes.Public);
        var counterField = new InjectedFieldAnalysisContext("_next", intType, ReflectionFieldAttributes.Public, owner, 0x10);
        var self = Local("rcx", owner);
        var saved = Local("saved", intType);
        var next = Local("next", intType);
        var ret = new Instruction(3, OpCode.Return, saved);

        // saved = self._next; next = saved + 1; self._next = next; return saved;
        var method = CreateMethod(_app, intType, [owner], ["self"],
        [
            new Instruction(0, OpCode.Move, saved, new FieldReference([counterField], self, 0x10)),
            new Instruction(1, OpCode.Add, next, saved, new Immediate(1)),
            new Instruction(2, OpCode.Move, new FieldReference([counterField], self, 0x10), next),
            ret,
        ], [self], [self, saved, next]);

        Simplifier.Simplify(method);

        Assert.That(ret.Operands[0], Is.SameAs(saved),
            "Field read must not be forwarded past a subsequent store to the same field");
        Assert.That(method.ControlFlowGraph!.Instructions.Any(i => i.Destination == saved), Is.True,
            "Pre-increment snapshot move must remain alive");
    }

    [Test]
    public void SsaSimplifierDoesNotSubstituteReferenceLocalIntoValueTypeFieldReference()
    {
        var listDef = FindType(_app, "System.Collections.Generic.List`1");
        var listOfObj = listDef.MakeGenericInstanceType([_app.SystemTypes.SystemObjectType]);
        var enumDef = listDef.NestedTypes.Single(t => t.Name == "Enumerator");
        var enumOfObj = enumDef.MakeGenericInstanceType([_app.SystemTypes.SystemObjectType]);
        var listField = enumDef.Fields.First(f => !f.IsStatic && f.Name.TrimStart('_') == "list");

        var listLocal = Local("r9", listOfObj);
        var slotLocal = Local("stack_-30", enumOfObj);
        var dst = Local("rax", listOfObj);
        var read = new Instruction(1, OpCode.Move, dst, new FieldReference([listField], slotLocal, 0));

        var cfg = new ISILControlFlowGraph([
            new Instruction(0, OpCode.Move, slotLocal, listLocal),
            read,
            new Instruction(2, OpCode.Return, dst),
        ]);

        SsaSimplifier.Run(cfg, [listLocal]);

        var field = (FieldReference)read.Operands[1];
        Assert.That(field.Local, Is.SameAs(slotLocal),
            "SsaSimplifier must not replace a ValueType FieldReference receiver with a reference-type local");
    }
}
