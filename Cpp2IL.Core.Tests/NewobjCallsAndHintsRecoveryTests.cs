using System;
using System.Linq;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using AsmMethodAttributes = AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes;
using ReflectionMethodAttributes = System.Reflection.MethodAttributes;
using ReflectionTypeAttributes = System.Reflection.TypeAttributes;
using static Cpp2IL.Core.Tests.SyntheticIlTestHelpers;

namespace Cpp2IL.Core.Tests;

public class NewobjCallsAndHintsRecoveryTests
{
    private ApplicationAnalysisContext _app = null!;

    [SetUp]
    public void LoadGame()
    {
        Cpp2IlApi.ResetInternalState();
        _app = TestGameLoader.LoadSimple2022Game();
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
        var method = CreateMethod(_app, fooType, [], [],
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
        var method = CreateMethod(_app, fooType, [boolType, intType], ["cond", "arg"],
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
    public void HintedFunctionSliceCheckRejectsHotpatchNopFallthroughAndAcceptsRet()
    {
        var hints = NativeHints.Parse("{}");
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

    [Test]
    public void FindMethodInfoTargetRejectsStaleVolatileRegisterOnUnknownNativeCall()
    {
        var dictDef = FindType(_app, "System.Collections.Generic.Dictionary`2");
        var findEntryDef = dictDef.Methods.Single(m => m.Name == "FindEntry");
        var findEntry = new ConcreteGenericMethodAnalysisContext(findEntryDef,
            [_app.SystemTypes.SystemObjectType, _app.SystemTypes.SystemObjectType], []);
        var methodInfo = new RuntimeMethodInfoAnalysisContext(findEntry, dictDef.DeclaringAssembly);

        var r8 = Local("r8", methodInfo);
        var otherCallResult = Local("rax");
        var unknownCallResult = Local("rax2");
        var unknownCall = new Instruction(2, OpCode.Call, new Immediate(0x18023EE90), unknownCallResult,
            Local("rcx"), Local("rdx"), r8, Local("r9"));

        // r8 holds FindEntry's MethodInfo from before an intervening call; 0x18023EE90 is not in MethodsByAddress.
        var caller = Method(_app, [
            new Instruction(0, OpCode.Move, r8, methodInfo),
            new Instruction(1, OpCode.Call, new Immediate(0x180220D60), otherCallResult, Local("rcx")),
            unknownCall,
            new Instruction(3, OpCode.Return),
        ], r8, otherCallResult, unknownCallResult);

        Assert.That(MetadataResolver.ResolveCallsViaMethodInfo(caller), Is.False);
        Assert.That(unknownCall.Operands[0], Is.EqualTo(new Immediate(0x18023EE90)),
            "Unknown native runtime call must not be mis-resolved via a stale volatile MethodInfo register");
    }

    [Test]
    public void BindCallsToResolvedPointersResolvesMethodInfoMethodPointerDereference()
    {
        var dictDef = FindType(_app, "System.Collections.Generic.Dictionary`2");
        var findEntryDef = dictDef.Methods.Single(m => m.Name == "FindEntry");
        var findEntry = new ConcreteGenericMethodAnalysisContext(findEntryDef,
            [_app.SystemTypes.SystemObjectType, _app.SystemTypes.SystemObjectType], []);
        var methodInfo = new RuntimeMethodInfoAnalysisContext(findEntry, dictDef.DeclaringAssembly);

        var r9 = Local("r9", methodInfo);
        var res = Local("rax", _app.SystemTypes.SystemInt32Type);
        var receiver = Local("rcx", findEntry.DeclaringType);
        var key = Local("rdx", _app.SystemTypes.SystemObjectType);
        var call = new Instruction(1, OpCode.IndirectCall, new MemoryOperand(r9, addend: 0), res, receiver, key, r9, r9);

        var caller = Method(_app, [
            new Instruction(0, OpCode.Move, r9, methodInfo),
            call,
            new Instruction(2, OpCode.Return, res),
        ], r9, res, receiver, key);

        InternalCallGuardRemover.Run(caller);

        Assert.That(call.OpCode, Is.EqualTo(OpCode.Call));
        Assert.That(call.Operands[0], Is.SameAs(findEntry));
    }

    [Test]
    public void ThrowHelperRecoveryIsDeterministicUnderConcurrentLookups()
    {
        // Locate a real throw helper call target in the loaded Simple2022 binary (e.g. from System.Array).
        var arrayType = FindType(_app, "System.Array");
        ulong throwHelperAddr = 0;
        TypeAnalysisContext? expectedException = null;

        foreach (var method in arrayType.Methods)
        {
            if (method.UnderlyingPointer == 0)
                continue;

            var (_, callTargets) = _app.InstructionSet.InspectPotentialThrowHelper(_app, method.UnderlyingPointer);
            foreach (var target in callTargets)
            {
                if (target == 0 || _app.MethodsByAddress.ContainsKey(target))
                    continue;

                var thrown = ThrowHelperRecovery.GetThrownException(_app, target);
                if (thrown != null)
                {
                    throwHelperAddr = target;
                    expectedException = thrown;
                    break;
                }
            }

            if (expectedException != null)
                break;
        }

        Assert.That(throwHelperAddr, Is.Not.EqualTo(0UL), "Simple2022 System.Array should call at least one native throw helper");
        Assert.That(expectedException, Is.Not.Null);

        // Hammer the real entry point concurrently after clearing the cache to reproduce the old
        // transient-null cycle-guard race in ThrowHelperNamesByAddress.
        const int rounds = 40;
        const int workers = 8;
        for (var round = 0; round < rounds; round++)
        {
            _app.ThrowHelperNamesByAddress.Clear();
            var results = new TypeAnalysisContext?[workers];
            System.Threading.Tasks.Parallel.For(0, workers, i =>
            {
                results[i] = ThrowHelperRecovery.GetThrownException(_app, throwHelperAddr);
            });

            foreach (var result in results)
                Assert.That(result, Is.SameAs(expectedException), $"Round {round}: concurrent lookup observed transient null or wrong exception");
        }
    }

    [Test]
    public void SsaFormTreatsHiddenReturnBufferAddressCaptureBeforeCallAsClobbering()
    {
        // Reproduces Win64 hidden struct return buffer (`lea rcx, [rsp+0x20]; call GetEnumerator`)
        // where `Call` omits `rcx` from its explicit operands: SsaForm must still treat
        // `Move rcx, &slot` as clobbering `slot`, not connect the post-call read back to an earlier
        // write of `slot`.
        var rdi = new Register(1, "rdi");
        var rcx = new Register(2, "rcx");
        var rax = new Register(3, "rax");
        var rdx = new Register(4, "rdx");
        var slot = new Register(5, "stack_-B8");
        var xmm0 = new Register(6, "xmm0");

        var instructions = new System.Collections.Generic.List<Instruction>
        {
            new(0, OpCode.Move, rdi, new Immediate(0)),
            new(1, OpCode.Move, slot, rdi),
            new(2, OpCode.Move, rcx, new AddressOf(slot)),
            new(3, OpCode.Call, new Immediate(0x1804308F0), rax, rdx),
            new(4, OpCode.Move, xmm0, slot),
            new(5, OpCode.Return, xmm0),
        };

        var cfg = new Cpp2IL.Core.Graphs.ISILControlFlowGraph(instructions);
        var dom = new Cpp2IL.Core.Graphs.DominatorInfo(cfg);
        SsaForm.Build(cfg, dom);

        var preCallDef = (Register)instructions[1].Operands[0];
        var postCallRead = (Register)instructions[4].Operands[1];
        Assert.That(postCallRead.Version, Is.Not.EqualTo(preCallDef.Version),
            "post-call read of hidden return buffer slot must not alias pre-call write");
    }
}
