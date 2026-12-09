using System.Collections.Generic;
using System.Linq;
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
using ReflectionFieldAttributes = System.Reflection.FieldAttributes;
using ReflectionMethodAttributes = System.Reflection.MethodAttributes;
using ReflectionParameterAttributes = System.Reflection.ParameterAttributes;
using ReflectionTypeAttributes = System.Reflection.TypeAttributes;
using static Cpp2IL.Core.Tests.SyntheticIlTestHelpers;

namespace Cpp2IL.Core.Tests;

public class StackStructsAndFieldRecoveryTests
{
    private ApplicationAnalysisContext _app = null!;

    [SetUp]
    public void LoadGame()
    {
        Cpp2IlApi.ResetInternalState();
        _app = TestGameLoader.LoadSimple2022Game();
    }

    [Test]
    public void LoadLocalAddressOfValueTypeThisEmitsLdarg0()
    {
        var module = NewModule();
        var vector3 = FindType(_app, "UnityEngine.Vector3");
        var self = Local("this", new Register(1, "rcx", 1), vector3);
        self.IsThis = true;

        var helperOwner = new InjectedTypeAnalysisContext(vector3.DeclaringAssembly, "Tests", "RefHelper",
            _app.SystemTypes.SystemObjectType, ReflectionTypeAttributes.Public | ReflectionTypeAttributes.Abstract | ReflectionTypeAttributes.Sealed);
        var refCallee = new InjectedMethodAnalysisContext(helperOwner, "Touch", _app.SystemTypes.SystemVoidType,
            ReflectionMethodAttributes.Public | ReflectionMethodAttributes.Static, [new ByRefTypeAnalysisContext(vector3)], ["v"]);

        RegisterType(module, vector3);
        var helperDef = new TypeDefinition("Tests", "RefHelper", AsmTypeAttributes.Public | AsmTypeAttributes.Abstract | AsmTypeAttributes.Sealed);
        module.TopLevelTypes.Add(helperDef);
        var refCalleeDef = new MethodDefinition("Touch", AsmMethodAttributes.Public | AsmMethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Void, [vector3.ToTypeSignature().MakeByReferenceType()]));
        helperDef.Methods.Add(refCalleeDef);
        refCallee.PutExtraData("AsmResolverMethod", refCalleeDef);

        var method = new InjectedMethodAnalysisContext(vector3, "InstanceTouch", _app.SystemTypes.SystemVoidType,
            ReflectionMethodAttributes.Public, [])
        {
            ControlFlowGraph = new ISILControlFlowGraph([
                new Instruction(0, OpCode.CallVoid, refCallee, new AddressOf(self)),
                new Instruction(1, OpCode.Return),
            ]),
            Locals = [self],
            ParameterLocals = [self],
        };

        var ownerDef = new TypeDefinition("Tests", "VecHost", AsmTypeAttributes.Public);
        module.TopLevelTypes.Add(ownerDef);
        var def = new MethodDefinition("InstanceTouch", AsmMethodAttributes.Public,
            MethodSignature.CreateInstance(module.CorLibTypeFactory.Void));
        ownerDef.Methods.Add(def);

        IlGenerator.GenerateIl(method, def);
        var ops = OpCodes(def).ToList();
        using (Assert.EnterMultipleScope())
        {
            Assert.That(ops, Does.Contain(CilOpCodes.Ldarg_0), "value-type this is already a managed pointer");
            Assert.That(ops, Does.Not.Contain(CilOpCodes.Ldloca));
        }
    }

    [Test]
    public void CollapsePiecewiseCopyPreservesDistinctZWriteAndNopsMatchingSourceZ()
    {
        var vector3 = FindType(_app, "UnityEngine.Vector3");
        var single = _app.SystemTypes.SystemSingleType;
        var zField = MetadataResolver.FindFieldChain(vector3, false, 8)!.Single();

        // Case A: distinct float written to +8 must NOT be deleted!
        {
            var source = Local("source", new Register(1, "xmm0", 1), vector3);
            var customZ = Local("customZ", new Register(2, "xmm1", 1), single);
            var slot = Local("stack_-28", vector3);
            var laneZ = Local("stack_-20");
            var callee = ByRefCallee(_app, vector3, ReflectionParameterAttributes.None);

            var head = new Instruction(10, OpCode.Move, slot, source);
            var tail = new Instruction(11, OpCode.Move, laneZ, customZ);
            var call = new Instruction(12, OpCode.CallVoid, callee, new AddressOf(slot));
            var method = CreateMethod(_app, _app.SystemTypes.SystemVoidType, [vector3, single], ["source", "customZ"],
                [head, tail, call, new Instruction(13, OpCode.Return)], [source, customZ], [source, customZ, slot, laneZ]);
            method.PutExtraData("MetadataResolver.NativeAccessWidths", new Dictionary<int, int> { [10] = 8, [11] = 4 });

            StackStructRecovery.Run(method);

            using (Assert.EnterMultipleScope())
            {
                Assert.That(head.OpCode, Is.EqualTo(OpCode.Move));
                Assert.That(head.Operands[0], Is.SameAs(slot));
                Assert.That(head.Operands[1], Is.SameAs(source));
                Assert.That(tail.OpCode, Is.EqualTo(OpCode.Move), "distinct .z write must never be deleted");
                Assert.That(tail.Operands[0], Is.TypeOf<FieldReference>());
                Assert.That(((FieldReference)tail.Operands[0]).Field.Name, Is.EqualTo("z"));
                Assert.That(tail.Operands[1], Is.SameAs(customZ));
            }
        }

        // Case B: source.z written to +8 IS redundant with whole-struct copy and should be nopped.
        {
            var source = Local("source", new Register(1, "xmm0", 1), vector3);
            var slot = Local("stack_-28", vector3);
            var laneZ = Local("stack_-20");
            var callee = ByRefCallee(_app, vector3, ReflectionParameterAttributes.None);

            var head = new Instruction(20, OpCode.Move, slot, source);
            var tail = new Instruction(21, OpCode.Move, laneZ, new FieldReference(zField, source, 8));
            var call = new Instruction(22, OpCode.CallVoid, callee, new AddressOf(slot));
            var method = CreateMethod(_app, _app.SystemTypes.SystemVoidType, [vector3], ["source"],
                [head, tail, call, new Instruction(23, OpCode.Return)], [source], [source, slot, laneZ]);
            method.PutExtraData("MetadataResolver.NativeAccessWidths", new Dictionary<int, int> { [20] = 8, [21] = 4 });

            StackStructRecovery.Run(method);

            using (Assert.EnterMultipleScope())
            {
                Assert.That(head.OpCode, Is.EqualTo(OpCode.Move));
                Assert.That(head.Operands[0], Is.SameAs(slot));
                Assert.That(head.Operands[1], Is.SameAs(source));
                Assert.That(tail.OpCode, Is.EqualTo(OpCode.Nop), "redundant copy of source.z should collapse");
            }
        }
    }

    [Test]
    public void CollapsePiecewiseCopyReplacesSyntheticZeroInitFromEarlierPass()
    {
        var vector3 = FindType(_app, "UnityEngine.Vector3");
        var zField = MetadataResolver.FindFieldChain(vector3, false, 8)!.Single();
        var source = Local("source", new Register(1, "xmm0", 1), vector3);
        var slot = Local("stack_-28", vector3);
        var callee = ByRefCallee(_app, vector3, ReflectionParameterAttributes.None);

        // Simulates pass 2 after pass 1 inserted synthetic `[-1] Move slot, 0` and rewrote
        // the +8 store into `slot.z = source.z` while `source` was still untyped.
        var head = new Instruction(20, OpCode.Move, slot, source);
        var syntheticZero = new Instruction(-1, OpCode.Move, slot, new Immediate(0));
        var tail = new Instruction(21, OpCode.Move, new FieldReference([zField], slot, 8), new FieldReference([zField], source, 8));
        var call = new Instruction(22, OpCode.CallVoid, callee, new AddressOf(slot));
        var method = CreateMethod(_app, _app.SystemTypes.SystemVoidType, [vector3], ["source"],
            [head, syntheticZero, tail, call, new Instruction(23, OpCode.Return)], [source], [source, slot]);
        method.PutExtraData("MetadataResolver.NativeAccessWidths", new Dictionary<int, int> { [20] = 8, [21] = 4 });

        StackStructRecovery.Run(method);

        using (Assert.EnterMultipleScope())
        {
            Assert.That(syntheticZero.OpCode, Is.EqualTo(OpCode.Nop), "synthetic zero-init must be nopped when piecewise copy collapses");
            Assert.That(head.OpCode, Is.EqualTo(OpCode.Move));
            Assert.That(head.Operands[0], Is.SameAs(slot));
            Assert.That(head.Operands[1], Is.SameAs(source));
            Assert.That(tail.OpCode, Is.EqualTo(OpCode.Nop), "redundant slot.z = source.z must collapse");
        }
    }

    [Test]
    public void RecoverSubSlotWritesPreservesOutParamCopySourceAndDoesNotHoistZeroInitAcrossBlocks()
    {
        var vector3 = FindType(_app, "UnityEngine.Vector3");
        var single = _app.SystemTypes.SystemSingleType;

        // Case A (DropReward.OnStateEnter): an out-param stack slot (`&retSlot`) passed to an
        // unresolved icall is defined by address; copying `retSlot` into `argSlot` before a `.z`
        // lane write must NOT be clobbered to `argSlot = 0` by ReplaceUndefinedCopySource.
        {
            var retSlot = Local("stack_-40"); // untyped before icall resolution, defined via AddressOf
            var tmpXmm = Local("xmm0");
            var argSlot = Local("stack_-28", vector3);
            var argZ = Local("stack_-20");
            var zVal = Local("eax", single);
            var callee = ByRefCallee(_app, vector3, ReflectionParameterAttributes.None);

            var headCopy = new Instruction(12, OpCode.Move, argSlot, tmpXmm);
            var tailWrite = new Instruction(13, OpCode.Move, argZ, zVal);
            var method = Method(_app,
            [
                new Instruction(10, OpCode.CallVoid, new Immediate(0x180001234), new AddressOf(retSlot)),
                new Instruction(11, OpCode.Move, tmpXmm, retSlot),
                headCopy,
                tailWrite,
                new Instruction(14, OpCode.CallVoid, callee, new AddressOf(argSlot)),
                new Instruction(15, OpCode.Return),
            ], retSlot, tmpXmm, argSlot, argZ, zVal);
            method.PutExtraData("MetadataResolver.NativeAccessWidths", new Dictionary<int, int> { [12] = 8, [13] = 4 });

            StackStructRecovery.Run(method);

            Assert.That(headCopy.Operands[1], Is.SameAs(tmpXmm),
                "Copy from an address-taken out-parameter slot must never be replaced with 0");
        }

        // Case B (DropReward.DropOneReward): when `slot`'s only definition is a lane write in
        // producerBlock, an earlier block's stale write to an overlapping sub-slot (reused stack
        // address) must not pull `slot = 0` back into that earlier block.
        {
            var cond = Local("cond", _app.SystemTypes.SystemBooleanType);
            var xVal = Local("xVal", single);
            var zVal = Local("zVal", single);
            var slot = Local("stack_-28", vector3);
            var staleZ = Local("stack_-20_v0");
            var realZ = Local("stack_-20_v1");
            var callee = ByRefCallee(_app, vector3, ReflectionParameterAttributes.None);

            var staleWrite = new Instruction(1, OpCode.Move, staleZ, new Immediate(0));
            var xWrite = new Instruction(10, OpCode.Move, slot, xVal);
            var zWrite = new Instruction(11, OpCode.Move, realZ, zVal);
            var call = new Instruction(12, OpCode.CallVoid, callee, new AddressOf(slot));

            var cfg = new ISILControlFlowGraph([]);
            var entry = new Block
            {
                ID = 10,
                Instructions = [staleWrite, new Instruction(2, OpCode.ConditionalJump, new Immediate(0), cond)],
            };
            var producer = new Block
            {
                ID = 11,
                Instructions = [xWrite, zWrite, call, new Instruction(13, OpCode.Return)],
            };
            var alt = new Block
            {
                ID = 12,
                Instructions = [new Instruction(20, OpCode.Return)],
            };
            entry.Instructions[^1].SetOperand(0, alt);
            cfg.Blocks.AddRange([entry, producer, alt]);
            cfg.EntryBlock.Successors.Add(entry);
            entry.Predecessors.Add(cfg.EntryBlock);
            entry.Successors.AddRange([producer, alt]);
            producer.Predecessors.Add(entry);
            alt.Predecessors.Add(entry);
            producer.Successors.Add(cfg.ExitBlock);
            alt.Successors.Add(cfg.ExitBlock);
            cfg.ExitBlock.Predecessors.AddRange([producer, alt]);

            var method = new InjectedMethodAnalysisContext(_app.SystemTypes.SystemObjectType, "Test",
                _app.SystemTypes.SystemVoidType, ReflectionMethodAttributes.Public | ReflectionMethodAttributes.Static, [])
            {
                ControlFlowGraph = cfg,
                Locals = [cond, xVal, zVal, slot, staleZ, realZ],
                ParameterLocals = [cond, xVal, zVal],
            };
            method.PutExtraData("MetadataResolver.NativeAccessWidths",
                new Dictionary<int, int> { [1] = 4, [10] = 4, [11] = 4 });

            StackStructRecovery.Run(method);

            using (Assert.EnterMultipleScope())
            {
                Assert.That(entry.Instructions.Any(i => i.Destination == slot), Is.False,
                    "Zero-init for producerBlock's slot must not be hoisted into an earlier block");
                Assert.That(staleWrite.Operands[0], Is.SameAs(staleZ),
                    "Earlier block's overlapping write from a prior occupant must stay untouched");
                Assert.That(producer.Instructions.Any(i => i is { Index: -1, OpCode: OpCode.Move, Operands: [var dst, Immediate { Value: 0 }] } && dst == slot),
                    Is.True, "Zero-init must be inserted in producerBlock before its lane writes");
            }
        }
    }

    [Test]
    public void RecoverSubSlotWritesKeepsFullNestedFieldChain()
    {
        var bounds = FindType(_app, "UnityEngine.Bounds");
        var single = _app.SystemTypes.SystemSingleType;
        var slot = Local("stack_-40", bounds);
        var laneY = Local("stack_-3C"); // offset +4 -> Bounds.m_Center.y
        var value = Local("yVal", single);
        var callee = ByRefCallee(_app, bounds, ReflectionParameterAttributes.None);

        var laneWrite = new Instruction(1, OpCode.Move, laneY, value);
        var method = Method(_app, [
            new Instruction(0, OpCode.Move, slot, new Immediate(0)),
            laneWrite,
            new Instruction(2, OpCode.CallVoid, callee, new AddressOf(slot)),
            new Instruction(3, OpCode.Return),
        ], slot, laneY, value);

        StackStructRecovery.Run(method);

        Assert.That(laneWrite.Operands[0], Is.TypeOf<FieldReference>());
        var fieldRef = (FieldReference)laneWrite.Operands[0];
        Assert.That(fieldRef.Chain.Count, Is.EqualTo(2),
            "nested struct write must preserve full field chain (m_Center.y), not truncate to leaf y");
        Assert.That(fieldRef.Chain[0].Name, Is.EqualTo("m_Center"));
        Assert.That(fieldRef.Chain[1].Name, Is.EqualTo("y"));
    }

    [Test]
    public void SsaSimplifierDoesNotForwardZeroInitIntoSubSlotOverlappingAddressedStackSlot()
    {
        var baseSlot = Local("stack_-28", new Register(1, "stack_-28", 1));
        var subSlotZ = Local("stack_-20", new Register(2, "stack_-20", 1));
        var carrier = Local("rdx", new Register(3, "rdx", 1));
        var readZ = Local("eax", new Register(4, "rax", 1));

        var zeroBase = new Instruction(0, OpCode.Move, baseSlot, new Immediate(0));
        var zeroZ = new Instruction(1, OpCode.Move, subSlotZ, new Immediate(0));
        var takeAddr = new Instruction(2, OpCode.Move, carrier, new AddressOf(baseSlot));
        var readBack = new Instruction(3, OpCode.Move, readZ, subSlotZ);
        var ret = new Instruction(4, OpCode.Return, readZ);
        var cfg = new ISILControlFlowGraph([zeroBase, zeroZ, takeAddr, readBack, ret]);

        SsaSimplifier.Run(cfg, []);

        Assert.That(ret.Operands[0], Is.SameAs(subSlotZ),
            "sub-slot overlapping an earlier addressed stack slot must not have pre-call 0 forwarded into post-call reads");
    }

    [Test]
    public void TryEmitStructFieldStoreSupportsFloatLiteralAndNestedChains()
    {
        var module = NewModule();
        var bounds = FindType(_app, "UnityEngine.Bounds");
        var vector3 = FindType(_app, "UnityEngine.Vector3");
        var single = _app.SystemTypes.SystemSingleType;

        var centerChain = MetadataResolver.FindFieldChainForAccess(bounds, 0, single)!;
        Assert.That(centerChain.Count, Is.EqualTo(2));
        RegisterType(module, bounds);
        RegisterType(module, vector3);
        RegisterType(module, single);
        RegisterField(bounds, centerChain[0]);
        RegisterField(vector3, centerChain[1]);

        var slot = Local("boundsSlot", new Register(1, "stack_-40", 1), bounds);
        var method = CreateMethod(_app, _app.SystemTypes.SystemVoidType, [], [],
        [
            new Instruction(0, OpCode.Move, slot, new Immediate(0)),
            new Instruction(1, OpCode.Move, slot, new FloatLiteral(1.5f)),
            new Instruction(2, OpCode.Return),
        ], [], [slot]);

        var ops = OpCodes(Emit(method, module)).ToList();
        using (Assert.EnterMultipleScope())
        {
            Assert.That(ops, Does.Contain(CilOpCodes.Initobj), "Move slot, 0 stays whole-struct initobj");
            Assert.That(ops, Does.Contain(CilOpCodes.Ldflda), "nested chain loads intermediate field address");
            Assert.That(ops, Does.Contain(CilOpCodes.Ldc_R4));
            Assert.That(ops, Does.Contain(CilOpCodes.Stfld));
        }
    }

    [Test]
    public void InjectedCheckRemoverPreservesUnreadStackSubSlotWritesForStackStructRecovery()
    {
        var obj = Local("rcx", _app.SystemTypes.SystemObjectType);
        var flag = Local("zf", _app.SystemTypes.SystemBooleanType);
        var subSlot = Local("stack_-30");
        var val = Local("rsi", _app.SystemTypes.SystemObjectType);
        var throwInsn = new Instruction(4, OpCode.Throw, FindType(_app, "System.NullReferenceException"));
        var subSlotWrite = new Instruction(2, OpCode.Move, subSlot, val);

        var cfg = new ISILControlFlowGraph([
            new Instruction(0, OpCode.CheckEqual, flag, obj, new Immediate(0)),
            new Instruction(1, OpCode.ConditionalJump, throwInsn, flag),
            subSlotWrite,
            new Instruction(3, OpCode.Return),
            throwInsn,
        ]);

        InjectedCheckRemover.Run(cfg, 8);

        Assert.That(subSlotWrite.OpCode, Is.EqualTo(OpCode.Move),
            "InjectedCheckRemover must keep stack-slot writes alive until StackStructRecovery runs");
    }

    [Test]
    public void RestoreLaneWriteTargetsPreservesDistinctStructArguments()
    {
        var intType = _app.SystemTypes.SystemInt32Type;
        var vecType = new InjectedTypeAnalysisContext(_app.SystemTypes.SystemObjectType.DeclaringAssembly,
            "Tests", "PairStruct", FindType(_app, "System.ValueType"),
            ReflectionTypeAttributes.Public | ReflectionTypeAttributes.SequentialLayout | ReflectionTypeAttributes.Sealed);
        var xField = new InjectedFieldAnalysisContext("x", intType, ReflectionFieldAttributes.Public, vecType, 0);
        var byRefVec = new ByRefTypeAnalysisContext(vecType);
        var drawCallee = new InjectedMethodAnalysisContext(vecType, "DrawTwo", _app.SystemTypes.SystemVoidType,
            ReflectionMethodAttributes.Public | ReflectionMethodAttributes.Static, [byRefVec, byRefVec], ["center", "size"]);

        var center = Local("stack_-30", vecType);
        var size = Local("stack_-20", vecType);
        var sizeCopy = Local("tmpSize", vecType);
        var laneWrite = new Instruction(2, OpCode.Move, new FieldReference([xField], sizeCopy, 0), new Immediate(42));
        var call = new Instruction(3, OpCode.CallVoid, drawCallee, new AddressOf(center), new AddressOf(size));

        var caller = Method(_app, [
            new Instruction(0, OpCode.Move, center, new Immediate(0)),
            new Instruction(1, OpCode.Move, size, new Immediate(0)),
            laneWrite,
            call,
            new Instruction(4, OpCode.Return),
        ], center, size, sizeCopy);

        // Simulate recorded lane write belonging to argument index 2 (`size`), not argument index 1 (`center`).
        caller.PutExtraData("StackStructRecovery.LaneWrites",
            new List<(Instruction, Instruction, int)> { (laneWrite, call, 2) });

        StackStructRecovery.RestoreLaneWriteTargets(caller);

        Assert.That(((FieldReference)laneWrite.Operands[0]).Local, Is.SameAs(size),
            "RestoreLaneWriteTargets must restore lane writes to their own struct argument, not the first AddressOf argument");
    }
}
