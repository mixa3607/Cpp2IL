using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Text.Json;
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
using ReflectionTypeAttributes = System.Reflection.TypeAttributes;
using static Cpp2IL.Core.Tests.SyntheticIlTestHelpers;

namespace Cpp2IL.Core.Tests;

public class SilentCorruptionAndTelemetryTests
{
    private ApplicationAnalysisContext _app = null!;

    [SetUp]
    public void LoadGame()
    {
        Cpp2IlApi.ResetInternalState();
        _app = TestGameLoader.LoadSimple2022Game();
    }

    [Test]
    public void ArrayRecoveryDoesNotFoldFieldReadAcrossFieldWrite()
    {
        var intType = _app.SystemTypes.SystemInt32Type;
        var intArrayType = new SzArrayTypeAnalysisContext(intType);
        var listType = new InjectedTypeAnalysisContext(intType.DeclaringAssembly, "Tests", "FakeList",
            _app.SystemTypes.SystemObjectType, ReflectionTypeAttributes.Public);
        var sizeField = new InjectedFieldAnalysisContext("_size", intType, ReflectionFieldAttributes.Public, listType)
        {
            OverrideOffset = 0x18,
        };
        listType.Fields.Add(sizeField);

        var list = Local("list", listType);
        var items = Local("items", intArrayType);
        var oldSize = Local("oldSize", intType);
        var nextSize = Local("nextSize", intType);
        var value = Local("value", intType);

        // Mirrors List<T>.Add: oldSize = list._size; list._size = oldSize + 1; items[oldSize] = value;
        var store = new Instruction(3, OpCode.Move, new MemoryOperand(items, oldSize, 0x20, 4), value);
        var method = new InjectedMethodAnalysisContext(listType, "Add", _app.SystemTypes.SystemVoidType,
            ReflectionMethodAttributes.Public, [intType], ["value"])
        {
            ControlFlowGraph = new ISILControlFlowGraph([
                new Instruction(0, OpCode.Move, oldSize, new FieldReference(sizeField, list, 0x18)),
                new Instruction(1, OpCode.Add, nextSize, oldSize, new Immediate(1)),
                new Instruction(2, OpCode.Move, new FieldReference(sizeField, list, 0x18), nextSize),
                store,
                new Instruction(4, OpCode.Return),
            ]),
            Locals = [list, items, oldSize, nextSize, value],
            ParameterLocals = [list, value],
        };

        ArrayRecovery.Run(method);

        Assert.That(store.Operands[0], Is.InstanceOf<ArrayAccess>());
        var access = (ArrayAccess)store.Operands[0];
        Assert.That(access.Index, Is.SameAs(oldSize),
            "must keep the pre-increment snapshot local instead of re-reading list._size after mutation");
    }

    [Test]
    public void CoalescedConstantMultiFieldStoreSplitsIntoIndividualFields()
    {
        var boolType = _app.SystemTypes.SystemBooleanType;
        var hostType = new InjectedTypeAnalysisContext(boolType.DeclaringAssembly, "Tests", "FlagsHost",
            _app.SystemTypes.SystemObjectType, ReflectionTypeAttributes.Public);
        var f0 = new InjectedFieldAnalysisContext("Flag0", boolType, ReflectionFieldAttributes.Public, hostType) { OverrideOffset = 0x10 };
        var f1 = new InjectedFieldAnalysisContext("Flag1", boolType, ReflectionFieldAttributes.Public, hostType) { OverrideOffset = 0x11 };
        var f2 = new InjectedFieldAnalysisContext("Flag2", boolType, ReflectionFieldAttributes.Public, hostType) { OverrideOffset = 0x12 };
        var f3 = new InjectedFieldAnalysisContext("Flag3", boolType, ReflectionFieldAttributes.Public, hostType) { OverrideOffset = 0x13 };
        hostType.Fields.AddRange([f0, f1, f2, f3]);

        var self = Local("this", hostType);
        self.IsThis = true;

        // 4-byte coalesced store writing Flag0=true, Flag1=false, Flag2=true, Flag3=true (0x01010001).
        var coalesced = new Instruction(10, OpCode.Move, new MemoryOperand(self, addend: 0x10), new Immediate(0x01010001));
        var method = new InjectedMethodAnalysisContext(hostType, "InitFlags", _app.SystemTypes.SystemVoidType,
            ReflectionMethodAttributes.Public, [])
        {
            ControlFlowGraph = new ISILControlFlowGraph([coalesced, new Instruction(11, OpCode.Return)]),
            Locals = [self],
            ParameterLocals = [self],
        };
        method.PutExtraData("MetadataResolver.NativeAccessWidths", new Dictionary<int, int> { [10] = 4 });

        var changed = MetadataResolver.ResolveFieldOffsets(method, includeNested: true);

        Assert.That(changed, Is.True);
        var stores = method.ControlFlowGraph!.Instructions
            .Where(i => i is { OpCode: OpCode.Move, Operands: [FieldReference, Immediate] })
            .Select(i => (((FieldReference)i.Operands[0]).Field.Name, ((Immediate)i.Operands[1]).Value))
            .ToArray();
        Assert.That(stores, Is.EqualTo(new (string, long)[]
        {
            ("Flag0", 1),
            ("Flag1", 0),
            ("Flag2", 1),
            ("Flag3", 1),
        }));
        Assert.That(method.RecoveryIssues, Is.Empty);
    }

    [Test]
    public void CoalescedNonConstantMultiFieldStoreRecordsRecoveryIssue()
    {
        var intType = _app.SystemTypes.SystemInt32Type;
        var hostType = new InjectedTypeAnalysisContext(intType.DeclaringAssembly, "Tests", "PairHost",
            _app.SystemTypes.SystemObjectType, ReflectionTypeAttributes.Public);
        var first = new InjectedFieldAnalysisContext("First", intType, ReflectionFieldAttributes.Public, hostType) { OverrideOffset = 0x10 };
        var second = new InjectedFieldAnalysisContext("Second", intType, ReflectionFieldAttributes.Public, hostType) { OverrideOffset = 0x14 };
        hostType.Fields.AddRange([first, second]);

        var self = Local("this", hostType);
        self.IsThis = true;
        var packed = Local("packed", _app.SystemTypes.SystemInt64Type);

        var coalesced = new Instruction(20, OpCode.Move, new MemoryOperand(self, addend: 0x10), packed);
        var method = new InjectedMethodAnalysisContext(hostType, "SetPair", _app.SystemTypes.SystemVoidType,
            ReflectionMethodAttributes.Public, [_app.SystemTypes.SystemInt64Type], ["packed"])
        {
            ControlFlowGraph = new ISILControlFlowGraph([coalesced, new Instruction(21, OpCode.Return)]),
            Locals = [self, packed],
            ParameterLocals = [self, packed],
        };
        method.PutExtraData("MetadataResolver.NativeAccessWidths", new Dictionary<int, int> { [20] = 8 });

        MetadataResolver.ResolveFieldOffsets(method, includeNested: true);

        Assert.That(method.RecoveryIssues.Any(i => i.Code == "CoalescedMultiFieldStore"
            && i.Message.Contains("First", StringComparison.Ordinal)
            && i.Message.Contains("Second", StringComparison.Ordinal)), Is.True);
    }

    [Test]
    public void UnconsumedUnpcklpsEmitsNotImplementedInsteadOfSilentNop()
    {
        // unpcklps xmm0, xmm1; ret (no paired 64-bit store consumes xmm0)
        var bytes = Convert.FromHexString("0f14c1c3");
        var owner = _app.SystemTypes.SystemObjectType;
        var method = new InjectedMethodAnalysisContext(owner, "UnconsumedPack", _app.SystemTypes.SystemVoidType,
            ReflectionMethodAttributes.Public | ReflectionMethodAttributes.Static, [])
        {
            RawBytes = new BinarySlice(bytes),
        };

        var instructions = _app.InstructionSet.GetIsilFromMethod(method);

        Assert.That(instructions.Any(i => i.OpCode == OpCode.NotImplemented), Is.True);
    }

    [Test]
    public void MissingCallArgumentEmitsNoteDecompilerIssueAndRecordsDiagnostic()
    {
        var module = NewModule();
        var intType = _app.SystemTypes.SystemInt32Type;
        var hostType = new InjectedTypeAnalysisContext(intType.DeclaringAssembly, "Tests", "CallHost",
            _app.SystemTypes.SystemObjectType, ReflectionTypeAttributes.Public);
        var callee = new InjectedMethodAnalysisContext(hostType, "TwoArgs", _app.SystemTypes.SystemVoidType,
            ReflectionMethodAttributes.Public | ReflectionMethodAttributes.Static, [intType, intType], ["a", "b"]);

        var hostDef = new TypeDefinition("Tests", "CallHost", AsmTypeAttributes.Public);
        module.TopLevelTypes.Add(hostDef);
        var calleeDef = new MethodDefinition("TwoArgs", AsmMethodAttributes.Public | AsmMethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Void, [module.CorLibTypeFactory.Int32, module.CorLibTypeFactory.Int32]));
        hostDef.Methods.Add(calleeDef);
        callee.PutExtraData("AsmResolverMethod", calleeDef);

        var caller = new InjectedMethodAnalysisContext(hostType, "Caller", _app.SystemTypes.SystemVoidType,
            ReflectionMethodAttributes.Public | ReflectionMethodAttributes.Static, [])
        {
            ControlFlowGraph = new ISILControlFlowGraph([
                // Only 1 argument supplied for a 2-parameter callee
                new Instruction(0, OpCode.CallVoid, callee, new Immediate(7)),
                new Instruction(1, OpCode.Return),
            ]),
        };

        var callerDef = new MethodDefinition("Caller", AsmMethodAttributes.Public | AsmMethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Void));
        hostDef.Methods.Add(callerDef);

        IlGenerator.GenerateIl(caller, callerDef);

        var diagnostics = callerDef.CilMethodBody!.Instructions
            .Where(i => i.OpCode == CilOpCodes.Ldstr)
            .Select(i => (string)i.Operand!)
            .ToArray();
        Assert.That(diagnostics.Any(d => d.StartsWith("Missing call argument", StringComparison.Ordinal)), Is.True);
        Assert.That(caller.RecoveryIssues.Any(i => i.Code == "MissingCallArgument"), Is.True);
    }

    [Test]
    public void UninitializedLocalReadEmitsDiagnosticWhileCtorAndParametersDoNot()
    {
        var module = NewModule();
        var vector3 = FindType(_app, "UnityEngine.Vector3");
        RegisterType(module, vector3);

        var hostType = new InjectedTypeAnalysisContext(vector3.DeclaringAssembly, "Tests", "UninitHost",
            _app.SystemTypes.SystemObjectType, ReflectionTypeAttributes.Public);
        var hostDef = new TypeDefinition("Tests", "UninitHost", AsmTypeAttributes.Public);
        module.TopLevelTypes.Add(hostDef);

        var vecMethod = new InjectedMethodAnalysisContext(vector3, "Normalize", _app.SystemTypes.SystemVoidType,
            ReflectionMethodAttributes.Public, []);
        var vecDef = new MethodDefinition("Normalize", AsmMethodAttributes.Public,
            MethodSignature.CreateInstance(module.CorLibTypeFactory.Void));
        hostDef.Methods.Add(vecDef);
        vecMethod.PutExtraData("AsmResolverMethod", vecDef);

        // Case 1: uninitialized struct local passed as `this` to non-.ctor instance method
        var uninit = Local("v", vector3);
        var badMethod = new InjectedMethodAnalysisContext(hostType, "Bad", _app.SystemTypes.SystemVoidType,
            ReflectionMethodAttributes.Public | ReflectionMethodAttributes.Static, [])
        {
            ControlFlowGraph = new ISILControlFlowGraph([
                new Instruction(0, OpCode.CallVoid, vecMethod, new AddressOf(uninit)),
                new Instruction(1, OpCode.Return),
            ]),
            Locals = [uninit],
        };
        var badDef = new MethodDefinition("Bad", AsmMethodAttributes.Public | AsmMethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Void));
        hostDef.Methods.Add(badDef);

        IlGenerator.GenerateIl(badMethod, badDef);
        Assert.That(badMethod.RecoveryIssues.Any(i => i.Code == "UninitializedLocalRead"), Is.True);

        // Case 2: parameter local passed to the same method must NOT be flagged
        var param = Local("p", vector3);
        var goodMethod = new InjectedMethodAnalysisContext(hostType, "Good", _app.SystemTypes.SystemVoidType,
            ReflectionMethodAttributes.Public | ReflectionMethodAttributes.Static, [vector3], ["p"])
        {
            ControlFlowGraph = new ISILControlFlowGraph([
                new Instruction(0, OpCode.CallVoid, vecMethod, new AddressOf(param)),
                new Instruction(1, OpCode.Return),
            ]),
            Locals = [param],
            ParameterLocals = [param],
        };
        var goodDef = new MethodDefinition("Good", AsmMethodAttributes.Public | AsmMethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Void, [vector3.ToTypeSignature()]));
        hostDef.Methods.Add(goodDef);

        IlGenerator.GenerateIl(goodMethod, goodDef);
        Assert.That(goodMethod.RecoveryIssues, Is.Empty);
    }

    [Test]
    public void RecoveryReportWriterEmitsValidDeterministicJson()
    {
        var tempPath = Path.Combine(Path.GetTempPath(), $"cpp2il-recovery-report-{Guid.NewGuid():N}.json");
        try
        {
            var records = new[]
            {
                new MethodRecoveryRecord
                {
                    Assembly = "Assembly-CSharp.dll",
                    Type = "Game.Alpha",
                    Method = "CleanMethod",
                    Signature = "System.Void Game.Alpha::CleanMethod()",
                    Token = 0x06000001,
                    Rva = 0x1000,
                    NativeBytes = 16,
                    IlInstructions = 3,
                    Status = "ok",
                },
                new MethodRecoveryRecord
                {
                    Assembly = "Assembly-CSharp.dll",
                    Type = "Game.Beta",
                    Method = "FlaggedMethod",
                    Signature = "System.Void Game.Beta::FlaggedMethod()",
                    Token = 0x06000002,
                    Rva = 0x2000,
                    NativeBytes = 128,
                    IlInstructions = 24,
                    Status = "ok",
                    HasNativeEhHandler = true,
                    Issues =
                    [
                        new RecoveryIssue("NativeExceptionHandler", "Native exception handler (try/catch/finally not recovered)"),
                        new RecoveryIssue("CoalescedMultiFieldStore", "Coalesced multi-field store (4 bytes at +0x10 on Beta: a, b)"),
                    ],
                },
            };

            RecoveryReportWriter.WriteJson(tempPath, records);

            using var doc = JsonDocument.Parse(File.ReadAllText(tempPath));
            var root = doc.RootElement;
            Assert.That(root.GetProperty("schemaVersion").GetInt32(), Is.EqualTo(1));
            var summary = root.GetProperty("summary");
            Assert.That(summary.GetProperty("totalMethods").GetInt32(), Is.EqualTo(2));
            Assert.That(summary.GetProperty("cleanMethods").GetInt32(), Is.EqualTo(1));
            Assert.That(summary.GetProperty("flaggedMethods").GetInt32(), Is.EqualTo(1));
            Assert.That(summary.GetProperty("nativeEhHandlers").GetInt32(), Is.EqualTo(1));
            Assert.That(summary.GetProperty("issueCountsByCode").GetProperty("CoalescedMultiFieldStore").GetInt32(), Is.EqualTo(1));
            Assert.That(root.GetProperty("flaggedMethods").GetArrayLength(), Is.EqualTo(1));
            Assert.That(root.GetProperty("flaggedMethods")[0].GetProperty("method").GetString(), Is.EqualTo("FlaggedMethod"));
        }
        finally
        {
            if (File.Exists(tempPath))
                File.Delete(tempPath);
        }
    }

    [Test]
    public void TypeStructCopySlotDoesNotOscillateOnReusedEqualSizedStructSlot()
    {
        var color = FindType(_app, "UnityEngine.Color");
        var vector4 = FindType(_app, "UnityEngine.Vector4");
        var hostType = new InjectedTypeAnalysisContext(color.DeclaringAssembly, "Tests", "ReusedSlotHost",
            _app.SystemTypes.SystemObjectType, ReflectionTypeAttributes.Public);
        var takeColor = new InjectedMethodAnalysisContext(hostType, "TakeColor", _app.SystemTypes.SystemVoidType,
            ReflectionMethodAttributes.Public | ReflectionMethodAttributes.Static, [color], ["c"]);
        var takeVec4 = new InjectedMethodAnalysisContext(hostType, "TakeVec4", _app.SystemTypes.SystemVoidType,
            ReflectionMethodAttributes.Public | ReflectionMethodAttributes.Static, [vector4], ["v"]);

        var slot = Local("stack_-20", new Register(1, "stack_-20", 1));
        var caller = new InjectedMethodAnalysisContext(hostType, "Caller", _app.SystemTypes.SystemVoidType,
            ReflectionMethodAttributes.Public | ReflectionMethodAttributes.Static, [])
        {
            ControlFlowGraph = new ISILControlFlowGraph([
                new Instruction(0, OpCode.CallVoid, takeColor, new AddressOf(slot)),
                new Instruction(1, OpCode.CallVoid, takeVec4, new AddressOf(slot)),
                new Instruction(2, OpCode.Return),
            ]),
            Locals = [slot],
        };

        Assert.DoesNotThrow(() => LocalVariables.ResolveTypesAndFields(caller));
        Assert.That(slot.Type, Is.Not.Null);
    }

    [Test]
    public void NewobjWithSystemObjectCtorEmitsUninitializedSubtypeNotSystemObject()
    {
        var objType = _app.SystemTypes.SystemObjectType;
        var intType = _app.SystemTypes.SystemInt32Type;
        var objCtor = objType.Methods.First(m => m is { Name: ".ctor", IsStatic: false, Parameters.Count: 0 });

        var stateMachineType = new InjectedTypeAnalysisContext(objType.DeclaringAssembly, "Tests", "IteratorStateMachine",
            objType, ReflectionTypeAttributes.Public);
        // Only has a 1-arg constructor (just like C# iterator state machines), NO 0-arg constructor.
        stateMachineType.Methods.Add(new InjectedMethodAnalysisContext(stateMachineType, ".ctor", _app.SystemTypes.SystemVoidType,
            ReflectionMethodAttributes.Public, [intType], ["state"]));

        var allocated = Local("sm", stateMachineType);
        var host = new InjectedMethodAnalysisContext(stateMachineType, "Make", stateMachineType,
            ReflectionMethodAttributes.Public | ReflectionMethodAttributes.Static, [])
        {
            ControlFlowGraph = new ISILControlFlowGraph([
                new Instruction(0, OpCode.Newobj, allocated, stateMachineType),
                new Instruction(1, OpCode.CallVoid, objCtor, allocated),
                new Instruction(2, OpCode.Return, allocated),
            ]),
            Locals = [allocated],
        };

        var module = NewModule();
        var def = Emit(host, module);
        var newobjs = def.CilMethodBody!.Instructions
            .Where(i => i.OpCode == CilOpCodes.Newobj)
            .Select(i => i.Operand?.ToString())
            .ToArray();

        Assert.That(newobjs, Is.Empty);
        Assert.That(def.CilMethodBody.Instructions.Any(i =>
            i.OpCode == CilOpCodes.Call && i.Operand is IMethodDescriptor md && md.Name == "GetUninitializedObject"), Is.True);
        Assert.That(host.RecoveryIssues, Is.Empty);
    }

    [Test]
    public void UnresolvedNewArrEmitsDiagnosticInsteadOfSilentNull()
    {
        var intType = _app.SystemTypes.SystemInt32Type;
        var objType = _app.SystemTypes.SystemObjectType;
        var hostType = new InjectedTypeAnalysisContext(objType.DeclaringAssembly, "Tests", "NewArrHost",
            objType, ReflectionTypeAttributes.Public);

        var dest = Local("arr", objType);
        var len = Local("len", intType);
        var method = new InjectedMethodAnalysisContext(hostType, "Build", objType,
            ReflectionMethodAttributes.Public | ReflectionMethodAttributes.Static, [intType], ["len"])
        {
            ControlFlowGraph = new ISILControlFlowGraph([
                new Instruction(0, OpCode.NewArr, dest, new Immediate(0x1234), len),
                new Instruction(1, OpCode.Return, dest),
            ]),
            Locals = [dest, len],
            ParameterLocals = [len],
        };

        var module = NewModule();
        Emit(method, module);

        Assert.That(method.RecoveryIssues.Select(i => i.Code), Does.Contain("UnresolvedNewArr"));
    }

    [Test]
    public void CilIntegrityVerifierFlagsFloatBitwiseOpAndInvalidStore()
    {
        var floatType = _app.SystemTypes.SystemSingleType;
        var intType = _app.SystemTypes.SystemInt32Type;
        var hostType = new InjectedTypeAnalysisContext(floatType.DeclaringAssembly, "Tests", "VerifierHost",
            _app.SystemTypes.SystemObjectType, ReflectionTypeAttributes.Public);

        var input = Local("f", floatType);
        var res = Local("r", floatType);
        var method = new InjectedMethodAnalysisContext(hostType, "BadBitPun", intType,
            ReflectionMethodAttributes.Public | ReflectionMethodAttributes.Static, [floatType], ["f"])
        {
            ControlFlowGraph = new ISILControlFlowGraph([
                new Instruction(0, OpCode.ShiftRight, res, input, new Immediate(24)),
                new Instruction(1, OpCode.Return, res),
            ]),
            Locals = [input, res],
            ParameterLocals = [input],
        };

        var module = NewModule();
        Emit(method, module);

        Assert.That(method.RecoveryIssues.Select(i => i.Code), Does.Contain("InvalidOperandType"));
    }
}
