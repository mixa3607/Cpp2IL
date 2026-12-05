using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Cpp2IL.Core.Utils.AsmResolver;
using LibCpp2IL.BinaryStructures;
using AsmMethodAttributes = AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes;
using AsmTypeAttributes = AsmResolver.PE.DotNet.Metadata.Tables.TypeAttributes;
using ReflectionFieldAttributes = System.Reflection.FieldAttributes;
using ReflectionMethodAttributes = System.Reflection.MethodAttributes;
using ReflectionParameterAttributes = System.Reflection.ParameterAttributes;
using ReflectionTypeAttributes = System.Reflection.TypeAttributes;

namespace Cpp2IL.Core.Tests;

public class AuditBugFixesTests
{
    private ApplicationAnalysisContext _app = null!;

    [SetUp]
    public void LoadGame()
    {
        Cpp2IlApi.ResetInternalState();
        _app = TestGameLoader.LoadSimple2022Game();
    }

    // --- 1. EnumerateLocals & MapLocals/EmitBlocks alignment ---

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

        var method = CreateMethod(intType, [arrType, holderType], ["arr", "holder"],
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

    // --- 2. 1-operand mul/imul canonical registers & 64-bit widening ---

    [Test]
    public void OneOperandImulAndMulUseCanonicalRegistersAndWidenTo64Bit()
    {
        // mov eax, 0x10624DD3; imul ecx; ret
        var imulIsil = LiftMethod("b8d34d6210" + "f7e9");
        // mov eax, 0xCCCCCCCD; mul ecx; ret
        var mulIsil = LiftMethod("b8cdcccccc" + "f7e1");

        var imulRegisters = imulIsil.SelectMany(i => i.Operands).OfType<Register>().Select(r => r.Name).ToHashSet();
        var mulRegisters = mulIsil.SelectMany(i => i.Operands).OfType<Register>().Select(r => r.Name).ToHashSet();

        using (Assert.EnterMultipleScope())
        {
            Assert.That(imulRegisters, Does.Not.Contain("eax"));
            Assert.That(imulRegisters, Does.Not.Contain("edx"));
            Assert.That(imulRegisters, Does.Contain("rax"));
            Assert.That(imulRegisters, Does.Contain("rdx"));
            Assert.That(imulIsil.Any(i => i.OpCode == OpCode.NumericConvert
                && i.Operands[1] is TypeAnalysisContext { FullName: "System.Int64" }), Is.True);
            Assert.That(imulIsil.Any(i => i.OpCode == OpCode.ShiftRight
                && i.Operands[2] is Immediate { Value: 32 }), Is.True);

            Assert.That(mulRegisters, Does.Not.Contain("eax"));
            Assert.That(mulRegisters, Does.Not.Contain("edx"));
            Assert.That(mulIsil.Any(i => i.OpCode == OpCode.NumericConvert
                && i.Operands[1] is TypeAnalysisContext { FullName: "System.UInt64" }), Is.True);
            Assert.That(mulIsil.Any(i => i.OpCode == OpCode.ShiftRightUnsigned
                && i.Operands[2] is Immediate { Value: 32 }), Is.True);
        }
    }

    // --- 3. Unsigned shr/div/rem & unsigned integer comparisons ---

    [Test]
    public void UnsignedShiftDivRemEmitUnsignedIsilAndCilOpcodes()
    {
        // shr eax, 2; sar ecx, 2; div r8d; idiv r9d
        var isil = LiftMethod("c1e802" + "c1f902" + "41f7f0" + "41f7f9");

        using (Assert.EnterMultipleScope())
        {
            Assert.That(isil.Any(i => i.OpCode == OpCode.ShiftRightUnsigned), Is.True);
            Assert.That(isil.Any(i => i.OpCode == OpCode.ShiftRight), Is.True);
            Assert.That(isil.Any(i => i.OpCode == OpCode.DivideUnsigned), Is.True);
            Assert.That(isil.Any(i => i.OpCode == OpCode.ModuloUnsigned), Is.True);
            Assert.That(isil.Any(i => i.OpCode == OpCode.Divide), Is.True);
            Assert.That(isil.Any(i => i.OpCode == OpCode.Modulo), Is.True);
        }

        var module = NewModule();
        var uintType = _app.SystemTypes.SystemUInt32Type;
        var a = Local("a", new Register(1, "rcx", 1), uintType);
        var b = Local("b", new Register(2, "rdx", 1), uintType);
        var r1 = Local("r1", new Register(3, "rax", 1), uintType);
        var r2 = Local("r2", new Register(4, "r8", 1), uintType);
        var r3 = Local("r3", new Register(5, "r9", 1), uintType);

        var method = CreateMethod(uintType, [uintType, uintType], ["a", "b"],
        [
            new Instruction(0, OpCode.ShiftRightUnsigned, r1, a, new Immediate(2)),
            new Instruction(1, OpCode.DivideUnsigned, r2, r1, b),
            new Instruction(2, OpCode.ModuloUnsigned, r3, r2, b),
            new Instruction(3, OpCode.Return, r3),
        ], [a, b], [a, b, r1, r2, r3]);

        var ops = OpCodes(Emit(method, module)).ToList();
        using (Assert.EnterMultipleScope())
        {
            Assert.That(ops, Does.Contain(CilOpCodes.Shr_Un));
            Assert.That(ops, Does.Contain(CilOpCodes.Div_Un));
            Assert.That(ops, Does.Contain(CilOpCodes.Rem_Un));
        }
    }

    [Test]
    public void UnsignedIntegerComparisonsEmitUnsignedCilOpcodesAndDoNotFoldUintMaxForWideOperands()
    {
        var module = NewModule();
        var ulongType = _app.SystemTypes.SystemUInt64Type;
        var boolType = _app.SystemTypes.SystemBooleanType;
        var wide = Local("wide", new Register(1, "rcx", 1), ulongType);
        var cf = Local("CF", new Register(2, "CF", 1));
        var result = Local("result", new Register(3, "rax", 1), boolType);
        var move = new Instruction(1, OpCode.Move, result, cf);

        // Comparing a 64-bit ulong against 4294967295 (uint.MaxValue) must NOT simplify as all-ones!
        var method = CreateMethod(boolType, [ulongType], ["wide"],
        [
            new Instruction(0, OpCode.CheckLessUnsigned, cf, wide, new Immediate(4294967295L)),
            move,
            new Instruction(2, OpCode.Return, result),
        ], [wide], [wide, cf, result]);

        FlagConditionRecovery.Run(method);
        Assert.That(move.OpCode, Is.EqualTo(OpCode.CheckLessUnsigned),
            "4294967295 is not the unsigned maximum of a 64-bit operand");

        DeadCodeEliminator.Run(method);
        var ops = OpCodes(Emit(method, module)).ToList();
        Assert.That(ops, Does.Contain(CilOpCodes.Clt_Un));
    }

    // --- 4. OpCode.Not (logical !) vs OpCode.BitwiseNot (~) ---

    [Test]
    public void LogicalNotAndBitwiseNotFoldAndEmitDistinctly()
    {
        // x86 `not eax` lifts to BitwiseNot
        var notIsil = LiftMethod("f7d0");
        Assert.That(notIsil.Any(i => i.OpCode == OpCode.BitwiseNot), Is.True);
        Assert.That(notIsil.Any(i => i.OpCode == OpCode.Not), Is.False);

        // ConstantFolder: logical Not(1) == 0, Not(0) == 1; BitwiseNot(1) == -2
        var rLog1 = Local("rLog1", new Register(1, "rax", 1));
        var rLog0 = Local("rLog0", new Register(2, "rcx", 1));
        var rBit1 = Local("rBit1", new Register(3, "rdx", 1));
        var iLog1 = new Instruction(0, OpCode.Not, rLog1, new Immediate(1));
        var iLog0 = new Instruction(1, OpCode.Not, rLog0, new Immediate(0));
        var iBit1 = new Instruction(2, OpCode.BitwiseNot, rBit1, new Immediate(1));
        var foldCfg = new ISILControlFlowGraph([iLog1, iLog0, iBit1, new Instruction(3, OpCode.Return)]);

        ConstantFolder.Run(foldCfg);
        using (Assert.EnterMultipleScope())
        {
            Assert.That(iLog1.Operands[1], Is.EqualTo(new Immediate(0)), "logical !1 must fold to 0, not ~1 (-2)");
            Assert.That(iLog0.Operands[1], Is.EqualTo(new Immediate(1)));
            Assert.That(iBit1.Operands[1], Is.EqualTo(new Immediate(~1L)));
        }

        // IL emission: OpCode.Not emits ceq 0 even on untyped/int local; OpCode.BitwiseNot emits CilOpCodes.Not
        var module = NewModule();
        var intType = _app.SystemTypes.SystemInt32Type;
        var input = Local("input", new Register(1, "rcx", 1), intType);
        var logOut = Local("logOut", new Register(2, "rax", 1), intType);
        var bitOut = Local("bitOut", new Register(3, "rdx", 1), intType);
        var method = CreateMethod(intType, [intType], ["input"],
        [
            new Instruction(0, OpCode.Not, logOut, input),
            new Instruction(1, OpCode.BitwiseNot, bitOut, input),
            new Instruction(2, OpCode.Add, logOut, logOut, bitOut),
            new Instruction(3, OpCode.Return, logOut),
        ], [input], [input, logOut, bitOut]);

        var ops = OpCodes(Emit(method, module)).ToList();
        using (Assert.EnterMultipleScope())
        {
            Assert.That(ops, Does.Contain(CilOpCodes.Ceq));
            Assert.That(ops, Does.Contain(CilOpCodes.Not));
        }
    }

    // --- 5. Parameter reassignment, CopyCoalescer, LoadLocalAddress(this) ---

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

        var method = CreateMethod(intType, [intType, intType], ["count", "other"],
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
    public void LoadLocalAddressOfValueTypeThisEmitsLdarg0()
    {
        var module = NewModule();
        var vector3 = FindType("UnityEngine.Vector3");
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

    // --- 6. Vector3 / value-type partial copies, nested chains, SsaSimplifier sub-slot guard, TryEmitStructFieldStore ---

    [Test]
    public void CollapsePiecewiseCopyPreservesDistinctZWriteAndNopsMatchingSourceZ()
    {
        var vector3 = FindType("UnityEngine.Vector3");
        var single = _app.SystemTypes.SystemSingleType;
        var zField = MetadataResolver.FindFieldChain(vector3, false, 8)!.Single();

        // Case A: distinct float written to +8 must NOT be deleted!
        {
            var source = Local("source", new Register(1, "xmm0", 1), vector3);
            var customZ = Local("customZ", new Register(2, "xmm1", 1), single);
            var slot = Local("stack_-28", vector3);
            var laneZ = Local("stack_-20");
            var callee = ByRefCallee(vector3, ReflectionParameterAttributes.None);

            var head = new Instruction(10, OpCode.Move, slot, source);
            var tail = new Instruction(11, OpCode.Move, laneZ, customZ);
            var call = new Instruction(12, OpCode.CallVoid, callee, new AddressOf(slot));
            var method = CreateMethod(_app.SystemTypes.SystemVoidType, [vector3, single], ["source", "customZ"],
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
            var callee = ByRefCallee(vector3, ReflectionParameterAttributes.None);

            var head = new Instruction(20, OpCode.Move, slot, source);
            var tail = new Instruction(21, OpCode.Move, laneZ, new FieldReference(zField, source, 8));
            var call = new Instruction(22, OpCode.CallVoid, callee, new AddressOf(slot));
            var method = CreateMethod(_app.SystemTypes.SystemVoidType, [vector3], ["source"],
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
    public void RecoverSubSlotWritesKeepsFullNestedFieldChain()
    {
        var bounds = FindType("UnityEngine.Bounds");
        var single = _app.SystemTypes.SystemSingleType;
        var slot = Local("stack_-40", bounds);
        var laneY = Local("stack_-3C"); // offset +4 -> Bounds.m_Center.y
        var value = Local("yVal", single);
        var callee = ByRefCallee(bounds, ReflectionParameterAttributes.None);

        var laneWrite = new Instruction(1, OpCode.Move, laneY, value);
        var method = Method([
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
        var bounds = FindType("UnityEngine.Bounds");
        var vector3 = FindType("UnityEngine.Vector3");
        var single = _app.SystemTypes.SystemSingleType;

        var centerChain = MetadataResolver.FindFieldChainForAccess(bounds, 0, single)!;
        Assert.That(centerChain.Count, Is.EqualTo(2));
        RegisterType(module, bounds);
        RegisterType(module, vector3);
        RegisterType(module, single);
        RegisterField(bounds, centerChain[0]);
        RegisterField(vector3, centerChain[1]);

        var slot = Local("boundsSlot", new Register(1, "stack_-40", 1), bounds);
        var method = CreateMethod(_app.SystemTypes.SystemVoidType, [], [],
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

    // --- 7. Narrowing casts, Conv_R_Un, SIMD, Newobj guard, RemoveUnreachableBlocks phi sync,
    //        ComparisonSiblingType, Instruction metadata, SwitchHints, IDA fallthrough ---

    [Test]
    public void RegisterNarrowingCastsLiftToNumericConvertAndEmitConvOpcodes()
    {
        // movzx eax, cl (0fb6c1); movsx edx, cx (0fbfd1); cbw (6698); cwde (98)
        var isil = LiftMethod("0fb6c1" + "0fbfd1" + "6698" + "98");
        var convertedTypes = isil
            .Where(i => i.OpCode == OpCode.NumericConvert)
            .Select(i => ((TypeAnalysisContext)i.Operands[1]).FullName)
            .ToList();

        Assert.That(convertedTypes, Is.EqualTo(new[]
        {
            "System.Byte",
            "System.Int16",
            "System.SByte",
            "System.Int16",
        }));

        // Verify BooleanFlagSimplifier collapses movzx(Byte, bool) back to bool
        var boolType = _app.SystemTypes.SystemBooleanType;
        var byteType = _app.SystemTypes.SystemByteType;
        var flag = Local("flag", new Register(1, "rax", 1), boolType);
        var extended = Local("ext", new Register(1, "rax", 2), byteType);
        var conv = new Instruction(0, OpCode.NumericConvert, extended, byteType, flag);
        var boolMethod = Method([conv, new Instruction(1, OpCode.Return, extended)], flag, extended);

        BooleanFlagSimplifier.Run(boolMethod);
        Assert.That(conv.OpCode, Is.EqualTo(OpCode.Move));
        Assert.That(extended.Type, Is.SameAs(boolType));

        // Verify IL generation emits conv.u1 / conv.i2 / conv.i1
        var module = NewModule();
        var intType = _app.SystemTypes.SystemInt32Type;
        var src = Local("src", new Register(1, "rcx", 1), intType);
        var bOut = Local("bOut", new Register(2, "rax", 1), byteType);
        var sOut = Local("sOut", new Register(3, "rdx", 1), _app.SystemTypes.SystemInt16Type);
        var emitMethod = CreateMethod(intType, [intType], ["src"],
        [
            new Instruction(0, OpCode.NumericConvert, bOut, byteType, src),
            new Instruction(1, OpCode.NumericConvert, sOut, _app.SystemTypes.SystemInt16Type, bOut),
            new Instruction(2, OpCode.Return, sOut),
        ], [src], [src, bOut, sOut]);

        var ops = OpCodes(Emit(emitMethod, module)).ToList();
        using (Assert.EnterMultipleScope())
        {
            Assert.That(ops, Does.Contain(CilOpCodes.Conv_U1));
            Assert.That(ops, Does.Contain(CilOpCodes.Conv_I2));
        }
    }

    [Test]
    public void UnsignedIntToFloatNumericConvertEmitsConvRUnBeforeConvR4()
    {
        var module = NewModule();
        var uintType = _app.SystemTypes.SystemUInt32Type;
        var singleType = _app.SystemTypes.SystemSingleType;
        var uVal = Local("uVal", new Register(1, "rcx", 1), uintType);
        var fVal = Local("fVal", new Register(2, "xmm0", 1), singleType);

        var method = CreateMethod(singleType, [uintType], ["uVal"],
        [
            new Instruction(0, OpCode.NumericConvert, fVal, singleType, uVal),
            new Instruction(1, OpCode.Return, fVal),
        ], [uVal], [uVal, fVal]);

        var ops = OpCodes(Emit(method, module)).ToList();
        var convRUnIndex = ops.IndexOf(CilOpCodes.Conv_R_Un);
        var convR4Index = ops.IndexOf(CilOpCodes.Conv_R4);
        Assert.That(convRUnIndex, Is.GreaterThanOrEqualTo(0));
        Assert.That(convR4Index, Is.EqualTo(convRUnIndex + 1));
    }

    [Test]
    public void SimdLiftsPxorVaddssAndNegatePropagatesFloatType()
    {
        // pxor xmm0, xmm0 (660fefc0); vaddss xmm0, xmm1, xmm2 (c5f258c2); vsubsd xmm0, xmm1, xmm2 (c5f35cc2)
        var isil = LiftMethod("660fefc0" + "c5f258c2" + "c5f35cc2");
        using (Assert.EnterMultipleScope())
        {
            Assert.That(isil.Any(i => i.OpCode == OpCode.Move && i.Operands[1] is Immediate { Value: 0 }), Is.True);
            Assert.That(isil.Any(i => i.OpCode == OpCode.Add && i.ResultTypeHint?.FullName == "System.Single"), Is.True);
            Assert.That(isil.Any(i => i.OpCode == OpCode.Subtract && i.ResultTypeHint?.FullName == "System.Double"), Is.True);
            Assert.That(isil.Any(i => i.OpCode == OpCode.NotImplemented), Is.False);
        }

        // Unary Negate propagates float type from source to untyped destination
        var floatSrc = Local("f", _app.SystemTypes.SystemSingleType);
        var negDst = Local("neg");
        var method = Method([new Instruction(0, OpCode.Negate, negDst, floatSrc), new Instruction(1, OpCode.Return, negDst)], floatSrc, negDst);
        LocalVariables.PropagateTypesSweep(method);
        Assert.That(negDst.Type, Is.SameAs(_app.SystemTypes.SystemSingleType));
    }

    [Test]
    public void NewobjWithInterveningArgComputationSinksInsteadOfHoisting()
    {
        var module = NewModule();
        var intType = _app.SystemTypes.SystemInt32Type;
        var fooType = new InjectedTypeAnalysisContext(_app.SystemTypes.SystemObjectType.DeclaringAssembly,
            "Tests", "Foo", _app.SystemTypes.SystemObjectType, ReflectionTypeAttributes.Public);
        var fooCtor = fooType.InjectMethodContext(".ctor", _app.SystemTypes.SystemVoidType,
            ReflectionMethodAttributes.Public, [intType]);
        var helperType = new InjectedTypeAnalysisContext(_app.SystemTypes.SystemObjectType.DeclaringAssembly,
            "Tests", "Producer", _app.SystemTypes.SystemObjectType, ReflectionTypeAttributes.Public | ReflectionTypeAttributes.Abstract | ReflectionTypeAttributes.Sealed);
        var compute = helperType.InjectMethodContext("Compute", intType,
            ReflectionMethodAttributes.Public | ReflectionMethodAttributes.Static, []);

        var fooDef = RegisterType(module, fooType);
        var fooCtorDef = new MethodDefinition(".ctor", AsmMethodAttributes.Public | AsmMethodAttributes.SpecialName | AsmMethodAttributes.RuntimeSpecialName,
            MethodSignature.CreateInstance(module.CorLibTypeFactory.Void, [module.CorLibTypeFactory.Int32]));
        fooDef.Methods.Add(fooCtorDef);
        fooCtor.PutExtraData("AsmResolverMethod", fooCtorDef);

        var helperDef = RegisterType(module, helperType);
        var computeDef = new MethodDefinition("Compute", AsmMethodAttributes.Public | AsmMethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Int32));
        helperDef.Methods.Add(computeDef);
        compute.PutExtraData("AsmResolverMethod", computeDef);

        var obj = Local("obj", new Register(1, "rax", 1), fooType);
        var arg = Local("arg", new Register(2, "rcx", 1), intType);
        var method = CreateMethod(fooType, [], [],
        [
            new Instruction(0, OpCode.Newobj, obj, fooType),
            new Instruction(1, OpCode.Call, compute, arg),
            new Instruction(2, OpCode.CallVoid, fooCtor, obj, arg),
            new Instruction(3, OpCode.Return, obj),
        ], [], [obj, arg]);

        var def = Emit(method, module);
        var ops = OpCodes(def).ToList();
        var callIdx = ops.IndexOf(CilOpCodes.Call);
        var newobjIdx = ops.IndexOf(CilOpCodes.Newobj);

        Assert.That(callIdx, Is.GreaterThanOrEqualTo(0));
        Assert.That(newobjIdx, Is.GreaterThan(callIdx),
            "Compute() must run BEFORE newobj Foo(arg), never hoisted past it");
    }

    [Test]
    public void NewobjDoesNotFuseAcrossConditionalBranch()
    {
        var module = NewModule();
        var intType = _app.SystemTypes.SystemInt32Type;
        var boolType = _app.SystemTypes.SystemBooleanType;
        var fooType = new InjectedTypeAnalysisContext(_app.SystemTypes.SystemObjectType.DeclaringAssembly,
            "Tests", "BranchFoo", _app.SystemTypes.SystemObjectType, ReflectionTypeAttributes.Public);
        var fooCtor = fooType.InjectMethodContext(".ctor", _app.SystemTypes.SystemVoidType,
            ReflectionMethodAttributes.Public, [intType]);

        var fooDef = RegisterType(module, fooType);
        var fooCtorDef = new MethodDefinition(".ctor", AsmMethodAttributes.Public | AsmMethodAttributes.SpecialName | AsmMethodAttributes.RuntimeSpecialName,
            MethodSignature.CreateInstance(module.CorLibTypeFactory.Void, [module.CorLibTypeFactory.Int32]));
        fooDef.Methods.Add(fooCtorDef);
        fooCtor.PutExtraData("AsmResolverMethod", fooCtorDef);

        var cond = Local("cond", new Register(1, "rcx", 1), boolType);
        var arg = Local("arg", new Register(2, "rdx", 1), intType);
        var obj = Local("obj", new Register(3, "rax", 1), fooType);
        var ret = new Instruction(3, OpCode.Return, obj);
        var method = CreateMethod(fooType, [boolType, intType], ["cond", "arg"],
        [
            new Instruction(0, OpCode.Newobj, obj, fooType),
            new Instruction(1, OpCode.ConditionalJump, ret, cond),
            new Instruction(2, OpCode.CallVoid, fooCtor, obj, arg),
            ret,
        ], [cond, arg], [cond, arg, obj]);

        var ops = OpCodes(Emit(method, module)).ToList();
        Assert.That(ops, Does.Not.Contain(CilOpCodes.Newobj),
            "must not hoist a conditional branch's .ctor out of the branch onto the Newobj");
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
    public void ComparisonAgainstFloatLiteralTypesZeroSiblingAsFloat()
    {
        var module = NewModule();
        var boolType = _app.SystemTypes.SystemBooleanType;
        var res = Local("res", new Register(1, "rax", 1), boolType);
        var method = CreateMethod(boolType, [], [],
        [
            new Instruction(0, OpCode.CheckLess, res, new Immediate(0), new FloatLiteral(1.5f)),
            new Instruction(1, OpCode.Return, res),
        ], [], [res]);

        var ops = OpCodes(Emit(method, module)).ToList();
        Assert.That(ops.Count(o => o == CilOpCodes.Ldc_R4), Is.EqualTo(2),
            "comparing 0 against FloatLiteral(1.5f) should emit ldc.r4 0.0, not ldc.i4.0");
    }

    [Test]
    public void InstructionMetadataRecognizesFieldReferenceNewArrAndUnbox()
    {
        var vector3 = FindType("UnityEngine.Vector3");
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
    public void SwitchHintRegisterNamesNormalizeToCanonical64Bit()
    {
        using (Assert.EnterMultipleScope())
        {
            Assert.That(X86InstructionSet.NormalizeSwitchRegister("eax"), Is.EqualTo("rax"));
            Assert.That(X86InstructionSet.NormalizeSwitchRegister("ecx"), Is.EqualTo("rcx"));
            Assert.That(X86InstructionSet.NormalizeSwitchRegister("r8d"), Is.EqualTo("r8"));
            Assert.That(X86InstructionSet.NormalizeSwitchRegister("r12b"), Is.EqualTo("r12"));
            Assert.That(X86InstructionSet.NormalizeSwitchRegister("sil"), Is.EqualTo("rsi"));
            Assert.That(X86InstructionSet.NormalizeSwitchRegister("rax"), Is.EqualTo("rax"));
        }
    }

    [Test]
    public void IdaFunctionSliceCheckRejectsHotpatchNopFallthroughAndAcceptsRet()
    {
        var hints = IdaHints.Parse("{}");
        // 66 90 = 2-byte hotpatch nop (falls through into next function!)
        var hotpatchOnly = Convert.FromHexString("6690");
        // 66 90 48 8B 41 28 C3 = CombinedDecalsGroup.get_References full body
        var fullGetter = Convert.FromHexString("6690488B4128C3");
        // 48 8B 41 28 C3 90 90 = ret followed by alignment nops
        var retWithTrailingNops = Convert.FromHexString("488B4128C39090");

        using (Assert.EnterMultipleScope())
        {
            Assert.That(X86Utils.SliceTerminatesControlFlow(hotpatchOnly, 0x180663B30, false, hints), Is.False,
                "a 2-byte hotpatch NOP falls through and must not truncate the method");
            Assert.That(X86Utils.SliceTerminatesControlFlow(fullGetter, 0x180663B30, false, hints), Is.True);
            Assert.That(X86Utils.SliceTerminatesControlFlow(retWithTrailingNops, 0x180663B30, false, hints), Is.True);
        }
    }

    // --- Helpers ---

    private List<Instruction> LiftMethod(string hexBytes)
    {
        var method = new SyntheticMethod(_app) { RawBytes = new BinarySlice(Convert.FromHexString(hexBytes + "c3")) };
        return new X86InstructionSet().GetIsilFromMethod(method);
    }

    private sealed class SyntheticMethod(ApplicationAnalysisContext app) : MethodAnalysisContext(app)
    {
        public override ulong UnderlyingPointer => 0x1000;
        public override TypeAnalysisContext DefaultReturnType => AppContext.SystemTypes.SystemVoidType;
    }

    private TypeAnalysisContext FindType(string name)
        => _app.Assemblies.Select(a => a.GetTypeByFullName(name)).First(t => t != null)!;

    private static LocalVariable Local(string name, TypeAnalysisContext? type = null) =>
        new(name, new Register(null, name), type);

    private static LocalVariable Local(string name, Register register, TypeAnalysisContext? type = null) =>
        new(name, register, type);

    private InjectedMethodAnalysisContext Method(List<Instruction> instructions, params LocalVariable[] locals) =>
        new(_app.SystemTypes.SystemObjectType, "Test", _app.SystemTypes.SystemVoidType,
            ReflectionMethodAttributes.Public | ReflectionMethodAttributes.Static, [])
        {
            ControlFlowGraph = new ISILControlFlowGraph(instructions),
            Locals = [.. locals],
            ParameterLocals = [],
        };

    private InjectedMethodAnalysisContext CreateMethod(TypeAnalysisContext returnType, TypeAnalysisContext[] paramTypes,
        string[] paramNames, List<Instruction> instructions, LocalVariable[] paramLocals, LocalVariable[] locals) =>
        new(_app.SystemTypes.SystemObjectType, "Test", returnType,
            ReflectionMethodAttributes.Public | ReflectionMethodAttributes.Static, paramTypes, paramNames)
        {
            ControlFlowGraph = new ISILControlFlowGraph(instructions),
            Locals = [.. locals],
            ParameterLocals = [.. paramLocals],
        };

    private InjectedMethodAnalysisContext ByRefCallee(TypeAnalysisContext valueType, ReflectionParameterAttributes attributes)
    {
        var owner = new InjectedTypeAnalysisContext(valueType.DeclaringAssembly, "Tests", "CalleeHost",
            _app.SystemTypes.SystemObjectType, ReflectionTypeAttributes.Public | ReflectionTypeAttributes.Abstract | ReflectionTypeAttributes.Sealed);
        return new InjectedMethodAnalysisContext(owner, "Use", _app.SystemTypes.SystemVoidType,
            ReflectionMethodAttributes.Public | ReflectionMethodAttributes.Static,
            [new ByRefTypeAnalysisContext(valueType)], ["v"], [attributes]);
    }

    private static ModuleDefinition NewModule()
    {
        var assembly = new AssemblyDefinition("AuditTests", new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("AuditTests.dll", KnownCorLibs.SystemRuntime_v6_0_0_0);
        assembly.Modules.Add(module);
        return module;
    }

    private static MethodDefinition Emit(MethodAnalysisContext context, ModuleDefinition module)
    {
        RegisterType(module, context.ReturnType);
        foreach (var p in context.Parameters)
            RegisterType(module, p.ParameterType);
        foreach (var l in context.Locals)
            if (l.Type != null)
                RegisterType(module, l.Type);

        var typeDef = new TypeDefinition("Tests", "Host_" + module.TopLevelTypes.Count, AsmTypeAttributes.Public);
        module.TopLevelTypes.Add(typeDef);
        var paramSigs = context.Parameters.Select(p => p.ParameterType.ToTypeSignature()).ToArray();
        var methodDef = new MethodDefinition(context.Name, AsmMethodAttributes.Public | AsmMethodAttributes.Static,
            MethodSignature.CreateStatic(context.ReturnType.ToTypeSignature(), paramSigs));
        for (var i = 0; i < context.Parameters.Count; i++)
            methodDef.ParameterDefinitions.Add(new ParameterDefinition((ushort)(i + 1), context.Parameters[i].Name, 0));
        methodDef.Parameters.PullUpdatesFromMethodSignature();
        typeDef.Methods.Add(methodDef);

        IlGenerator.GenerateIl(context, methodDef);
        return methodDef;
    }

    private static TypeDefinition RegisterType(ModuleDefinition module, TypeAnalysisContext type)
    {
        switch (type)
        {
            case ByRefTypeAnalysisContext byRef:
                return RegisterType(module, byRef.ElementType);
            case SzArrayTypeAnalysisContext array:
                return RegisterType(module, array.ElementType);
            case PointerTypeAnalysisContext pointer:
                return RegisterType(module, pointer.ElementType);
        }

        if (type.GetExtraData<TypeDefinition>("AsmResolverType") is { } existing && existing.DeclaringModule == module)
            return existing;

        var definition = new TypeDefinition(type.Namespace, type.Name, AsmTypeAttributes.Public | AsmTypeAttributes.Sealed);
        module.TopLevelTypes.Add(definition);
        type.PutExtraData("AsmResolverType", definition);
        return definition;
    }

    private static void RegisterField(TypeAnalysisContext owner, FieldAnalysisContext field)
    {
        var ownerDef = owner.GetExtraData<TypeDefinition>("AsmResolverType")!;
        var fieldDef = new FieldDefinition(field.Name, AsmResolver.PE.DotNet.Metadata.Tables.FieldAttributes.Public,
            new FieldSignature(field.FieldType.ToTypeSignature()));
        ownerDef.Fields.Add(fieldDef);
        field.PutExtraData("AsmResolverField", fieldDef);
    }

    private static IEnumerable<CilOpCode> OpCodes(MethodDefinition definition) =>
        definition.CilMethodBody!.Instructions.Select(i => i.OpCode);
}
