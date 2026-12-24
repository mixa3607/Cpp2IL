using System.Collections.Generic;
using System.Collections.Concurrent;
using System.Linq;
using System.Runtime.CompilerServices;
using Cpp2IL.Core.Extensions;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using LibCpp2IL.BinaryStructures;
using NativeCode = Iced.Intel.Code;
using NativeInstruction = Iced.Intel.Instruction;
using NativeMnemonic = Iced.Intel.Mnemonic;
using NativeOperandKind = Iced.Intel.OpKind;
using NativeRegister = Iced.Intel.Register;

namespace Cpp2IL.Core.Analysis;

public static partial class MetadataResolver
{
    // IL2CPP may specialize a generic body by cloning it: the clone inlines a specific
    // instantiation's array/receiver, so the call site no longer names its MethodInfo. Matching the
    // native body against the recorded specializations recovers which method the clone implements.
    private sealed class GenericCloneTemplates
    {
        public readonly List<(MethodAnalysisContext Method, NativeInstruction[] Body)> Templates;
        public readonly List<(MethodAnalysisContext Method, NativeInstruction[] Body)> ContainsTemplates;
        public readonly List<(MethodAnalysisContext Method, NativeInstruction[] Body)> DictionaryGetterTemplates;
        public readonly (MethodAnalysisContext Method, NativeInstruction[] Body)? Quaternion;
        public readonly ConcurrentDictionary<ulong, NativeInstruction[]?> Bodies = new();

        public GenericCloneTemplates(ApplicationAnalysisContext app)
        {
            // Open generic definitions may have no address. Compare the actual specialized
            // body, then use the caller's array/receiver to instantiate the shared definition.
            var templates = app.MethodsByAddress.Values.SelectMany(methods => methods)
                .Where(m => m.UnderlyingPointer != 0 && (IsGenericCloneTemplate(BaseMethodOf(m))
                    || IsEnumerableContains(BaseMethodOf(m)) || IsDictionaryGetter(BaseMethodOf(m))))
                .Select(m => (Method: m, Body: ReadClonedGenericBody(app, m.UnderlyingPointer)))
                .Where(entry => entry.Body != null)
                .Select(entry => (entry.Method, entry.Body!))
                .ToList();
            Templates = templates.Where(entry => IsGenericCloneTemplate(BaseMethodOf(entry.Method))).ToList();
            ContainsTemplates = templates.Where(entry => IsEnumerableContains(BaseMethodOf(entry.Method))).ToList();
            DictionaryGetterTemplates = templates.Where(entry => IsDictionaryGetter(BaseMethodOf(entry.Method))).ToList();

            const string quaternion = "UnityEngine.Quaternion";
            if (app.LibCpp2IlContext.ReflectionCache.GetTypeByFullName(quaternion) is { } type
                && app.ResolveContextForType(type) is { } owner
                && owner.Methods.Find(m => m is
                {
                    Name: "RotateTowards", IsStatic: true, ReturnType.FullName: quaternion,
                    Parameters: [{ ParameterType.FullName: quaternion }, { ParameterType.FullName: quaternion }, { ParameterType.FullName: "System.Single" }]
                }) is { UnderlyingPointer: not 0 } method
                && ReadClonedGenericBody(app, method.UnderlyingPointer) is { } body)
                Quaternion = (method, body);
        }
    }

    private static readonly ConditionalWeakTable<ApplicationAnalysisContext, GenericCloneTemplates> GenericMethodBodies = new();

    private static bool IsGenericCloneTemplate(MethodAnalysisContext definition) => definition is
        { IsStatic: true, GenericParameters.Count: 1, Parameters: [{ ParameterType: SzArrayTypeAnalysisContext array }] }
        && ReferenceEquals(definition.ReturnType, definition.GenericParameters[0])
        && ReferenceEquals(definition.ReturnType, array.ElementType)
        || definition is { IsStatic: true, DeclaringType.FullName: "System.Array", Name: "IndexOf", GenericParameters.Count: 1, Parameters.Count: 4 }
        || definition is { IsStatic: false, DeclaringType.FullName: "System.Collections.Generic.Dictionary`2", Name: "GetEnumerator", Parameters.Count: 0 };

    private static bool IsEnumerableContains(MethodAnalysisContext method) =>
        method is { Name: "Contains", DeclaringType.FullName: "System.Linq.Enumerable", IsStatic: true, Parameters.Count: 2 };

    private static bool IsDictionaryGetter(MethodAnalysisContext method) =>
        method is { Name: "get_Item", DeclaringType.FullName: "System.Collections.Generic.Dictionary`2", IsStatic: false, Parameters.Count: 1 };

    private static MethodAnalysisContext? MatchClonedGenericMethod(MethodAnalysisContext caller, Instruction call, ulong address,
        Dictionary<LocalVariable, Instruction> definitions)
    {
        var app = caller.AppContext;
        var convention = app.InstructionSet.CallingConventionResolver;
        if (!NativeHelperRecovery.IsWin64(app) || convention?.HasRawArgumentLayout(call, app) != true)
            return null;

        var first = FirstArgument(call);
        var array = OperandType(call.Operands[first], definitions) as SzArrayTypeAnalysisContext;
        var dictionary = OperandType(call.Operands[first + 1], definitions) as GenericInstanceTypeAnalysisContext;
        if (dictionary?.GenericType.FullName != "System.Collections.Generic.Dictionary`2")
            dictionary = null;
        var bodies = GenericMethodBodies.GetValue(app, application => new(application));
        if (bodies.Bodies.GetOrAdd(address, start => ReadClonedGenericBody(app, start)) is not { } body)
            return null;
        if (MatchSpecializedContains(app, body, bodies.ContainsTemplates) is { } contains
            && CompatibleCall(call, contains, ManagedCallArguments(call, contains), definitions))
            return contains;

        if (MatchSpecializedDictionaryGetter(app, body, bodies.DictionaryGetterTemplates) is { } getter
            && CompatibleCall(call, getter, ManagedCallArguments(call, getter), definitions))
            return getter;

        if (MatchSpecializedGenericVirtualInvoker(app, body) is { } virtualMethod
            && CompatibleCall(call, virtualMethod, [call.Operands[first + 1], call.Operands[first + 2]], definitions)
            && convention.RemapWrapperArguments(call, virtualMethod, prefixSlots: 1))
        {
            call.IsVirtualCall = true;
            return virtualMethod;
        }

        if (bodies.Quaternion is { } quaternion && MatchesQuaternionClone(body, quaternion.Body)
            && TryBindQuaternionClone(caller, call, quaternion.Method, definitions))
            return quaternion.Method;

        MethodAnalysisContext? match = null;
        foreach (var (method, template) in bodies.Templates)
        {
            if (!body.SequenceEqual(template))
                continue;

            var definition = BaseMethodOf(method);
            ConcreteGenericMethodAnalysisContext candidate;
            if (definition.IsStatic)
            {
                if (method is not ConcreteGenericMethodAnalysisContext { MethodGenericParameters: [var canonical] })
                    continue;
                var element = array?.ElementType;
                if (element == null && definition.Parameters.Count == 1 && !canonical.IsValueType)
                    element = GetReturnConstraint(caller, call, definitions) ?? canonical;
                if (element == null || !IsSameType(canonical, element) && !CanRefine(canonical, element))
                    continue;
                candidate = new(definition, [], [element]);
            }
            else
            {
                // The entire body (including its fixed-offset value stores) matches a real
                // GetEnumerator specialization. Its key/value payload must use the same layout.
                if (dictionary == null || !ReferenceEquals(definition.DeclaringType, dictionary.GenericType)
                    || method is not ConcreteGenericMethodAnalysisContext { TypeGenericParameters: [var key, var value] }
                    || ClonePayloadSize(key) != ClonePayloadSize(dictionary.GenericArguments[0])
                    || ClonePayloadSize(value) != ClonePayloadSize(dictionary.GenericArguments[1]))
                    continue;
                candidate = new(definition, dictionary.GenericArguments, []);
                var size = GenericInstanceFieldLayout.ValueTypeSize(candidate.ReturnType, 8);
                if (size == 0 || size != GenericInstanceFieldLayout.ValueTypeSize(method.ReturnType, 8))
                    continue;
            }

            if (!CompatibleCall(call, candidate, ManagedCallArguments(call, candidate), definitions))
                continue;
            if (match != null && !IsSameMethod(match, candidate))
                return null;
            match = candidate;
        }

        if (match != null && convention.ReturnsViaHiddenBuffer(match)
            && !RecordClonedReturnBuffer(caller, call, match, definitions))
            return null;
        return match;

        static long ClonePayloadSize(TypeAnalysisContext type)
            => type.IsValueType ? GenericInstanceFieldLayout.ValueTypeSize(type, 8) : 8;
    }

    // MSVC outlines a second copy of a small generated static-property setter and calls it
    // directly from every site it was originally inlined into. The copy has no method-table
    // entry, but it still names its owner's TypeInfo global and stores one pointer into that
    // type's static storage, which identifies the setter it implements.
    private static MethodAnalysisContext? MatchOutlinedStaticSetter(MethodAnalysisContext caller, ulong address)
    {
        var app = caller.AppContext;
        if (!NativeHelperRecovery.IsWin64(app) || app.NativeHints?.Functions.TryGetValue(address, out var end) != true
            || end <= address || end - address > 0x100)
            return null;

        var body = NativeHelperRecovery.ReadInstructions(app, address, (int)(end - address)).ToArray();
        NativeRegister argument = NativeRegister.None;
        ulong typeInfoAddress = 0;
        NativeInstruction? loadTypeInfo = null;
        NativeRegister? pendingStorage = null;
        var stored = false;
        var metadataInit = false;

        foreach (var instruction in body)
        {
            if (instruction.Mnemonic is NativeMnemonic.INVALID)
                return null;

            if (instruction.Mnemonic == NativeMnemonic.Call)
            {
                if (stored || instruction.Op0Kind != NativeOperandKind.NearBranch64
                    || !IsMetadataInit(app, instruction.NearBranch64))
                    return null;
                metadataInit = true;
                continue;
            }

            if (pendingStorage is { } storage)
            {
                // The identity of the clone is the single store into the type's static storage.
                if (instruction is not { Mnemonic: NativeMnemonic.Mov, Op0Kind: NativeOperandKind.Memory,
                        Op1Kind: NativeOperandKind.Register, MemoryDisplacement64: 0, MemoryIndex: NativeRegister.None }
                    || instruction.MemoryBase != storage || instruction.Op1Register != argument)
                    return null;
                pendingStorage = null;
                stored = true;
                continue;
            }

            if (instruction is { Mnemonic: NativeMnemonic.Mov, Op0Kind: NativeOperandKind.Register,
                    Op1Kind: NativeOperandKind.Register, Op1Register: NativeRegister.RCX, MemoryBase: NativeRegister.None })
            {
                argument = instruction.Op0Register;
                continue;
            }

            // Everything after the store is the write barrier; the call check above bounds it.
            if (stored)
                continue;

            if (instruction is { Mnemonic: NativeMnemonic.Mov, Op0Kind: NativeOperandKind.Register,
                    Op1Kind: NativeOperandKind.Memory, IsIPRelativeMemoryOperand: true, MemoryIndex: NativeRegister.None } load
                && app.LibCpp2IlContext.GetTypeGlobalByAddress(load.IPRelativeMemoryAddress) != null)
            {
                if (typeInfoAddress != 0 && typeInfoAddress != load.IPRelativeMemoryAddress)
                    return null;
                typeInfoAddress = load.IPRelativeMemoryAddress;
                loadTypeInfo = load;
                continue;
            }

            if (loadTypeInfo is { } source && instruction is { Mnemonic: NativeMnemonic.Mov, Op0Kind: NativeOperandKind.Register,
                    Op1Kind: NativeOperandKind.Memory, MemoryIndex: NativeRegister.None } staticFields
                && staticFields.MemoryDisplacement64 == (ulong)Il2CppRuntimeOffsets.ClassStaticFields(app)
                && staticFields.MemoryBase == source.Op0Register)
            {
                pendingStorage = staticFields.Op0Register;
                continue;
            }

            // `if (klass->cctor_finished == 0) il2cpp_runtime_class_init(klass)`
            if (instruction is { Mnemonic: NativeMnemonic.Cmp, Op0Kind: NativeOperandKind.Memory,
                    MemoryIndex: NativeRegister.None } guard
                && guard.MemoryDisplacement64 == (ulong)Il2CppRuntimeOffsets.ClassCctorFinished(app)
                && IsZeroImmediate(guard) && loadTypeInfo is { } guarded && guard.MemoryBase == guarded.Op0Register)
                continue;

            if (instruction.Op0Kind == NativeOperandKind.Memory && instruction.MemoryBase != NativeRegister.RSP
                && !instruction.IsIPRelativeMemoryOperand)
                return null;
        }

        if (!stored || !metadataInit || typeInfoAddress == 0 || argument == NativeRegister.None
            || app.LibCpp2IlContext.GetTypeGlobalByAddress(typeInfoAddress) is not { } typeGlobal
            || app.ResolveIl2CppType(typeGlobal) is not { } ownerType)
            return null;

        var field = ownerType.Fields.FirstOrDefault(candidate => candidate.IsStatic
            && (candidate.Attributes & System.Reflection.FieldAttributes.Literal) == 0
            && candidate.BackingData?.FieldOffset == 0);
        if (field?.Name is not { } fieldName || AutoPropertyName(fieldName) is not { } propertyName)
            return null;

        return ownerType.Methods.FirstOrDefault(candidate => candidate is { IsStatic: true, IsVoid: true, Parameters.Count: 1 }
            && candidate.Name == $"set_{propertyName}"
            && IsSameType(candidate.Parameters[0].ParameterType, field.FieldType));
    }

    // A generated accessor's backing field keeps its source name, which may already have had the
    // angle brackets that cannot appear in a sanitized name rewritten as underscores.
    private static string? AutoPropertyName(string fieldName)
    {
        const string generated = ">k__BackingField";
        if (fieldName.Length > generated.Length + 1 && fieldName[0] == '<'
            && fieldName.EndsWith(generated, System.StringComparison.Ordinal))
            return fieldName[1..^generated.Length];

        const string sanitized = "__BackingField";
        return fieldName.Length > sanitized.Length && fieldName[0] != '<'
                                                && fieldName.EndsWith(sanitized, System.StringComparison.Ordinal)
            ? fieldName[..^sanitized.Length]
            : null;
    }

    private static bool IsZeroImmediate(NativeInstruction instruction) =>
        instruction.Op1Kind.IsImmediate() && instruction.GetImmediateSafe(1) == 0;

    private static bool IsMetadataInit(ApplicationAnalysisContext app, ulong address)
    {
        var keys = app.GetOrCreateKeyFunctionAddresses();
        return address == keys.il2cpp_codegen_initialize_runtime_metadata
            || address == keys.il2cpp_codegen_initialize_runtime_metadata_inline
            || address == keys.il2cpp_codegen_initialize_method
            || address == keys.il2cpp_runtime_class_init_export
            || address == keys.il2cpp_runtime_class_init_actual
            || address == keys.il2cpp_codegen_runtime_class_init;
    }

    private static MethodAnalysisContext? MatchSpecializedGenericVirtualInvoker(ApplicationAnalysisContext app, NativeInstruction[] body)
    {
        // Generic virtual dispatch uses the declaration's slot, then inflates the
        // implementation's MethodInfo with that declaration's generic arguments.
        // This outlined invoker embeds the declaration instead of reading slot 0.
        if (body is not
            [
                { Code: NativeCode.Mov_rm64_r64, MemoryBase: NativeRegister.RSP, MemoryDisplacement64: 8, Op1Register: NativeRegister.RBX },
                { Code: NativeCode.Push_r64, Op0Register: NativeRegister.RDI },
                { Code: NativeCode.Sub_rm64_imm8, Op0Register: NativeRegister.RSP, Immediate8: 0x40 },
                { Mnemonic: NativeMnemonic.Mov, Op0Register: NativeRegister.RBX, Op1Register: NativeRegister.RDX },
                { Mnemonic: NativeMnemonic.Mov, Op0Register: NativeRegister.RDI, Op1Register: NativeRegister.R8 },
                { Code: NativeCode.Mov_r64_rm64, Op0Register: NativeRegister.RDX, IsIPRelativeMemoryOperand: true } declaration,
                { Code: NativeCode.Mov_r64_rm64, Op0Register: NativeRegister.RAX, MemoryBase: NativeRegister.RBX, MemoryDisplacement64: 0, MemoryIndex: NativeRegister.None },
                { Code: NativeCode.Movzx_r32_rm16, Op0Register: NativeRegister.ECX, MemoryBase: NativeRegister.RDX, MemoryDisplacement64: 0x50, MemoryIndex: NativeRegister.None },
                { Code: NativeCode.Add_rm64_imm8, Op0Register: NativeRegister.RCX, Immediate8: 0x14 },
                { Mnemonic: NativeMnemonic.Add, Op0Register: NativeRegister.RCX, Op1Register: NativeRegister.RCX },
                { Code: NativeCode.Mov_r64_rm64, Op0Register: NativeRegister.R9, MemoryBase: NativeRegister.RAX, MemoryDisplacement64: 0, MemoryIndex: NativeRegister.RCX, MemoryIndexScale: 8 },
                { Mnemonic: NativeMnemonic.Xor, Op0Register: NativeRegister.ECX, Op1Register: NativeRegister.ECX },
                { Code: NativeCode.Test_rm8_imm8, MemoryBase: NativeRegister.R9, MemoryDisplacement64: 0x53, Immediate8: 2 },
                { Mnemonic: NativeMnemonic.Je, NearBranch64: 17 },
                { Code: NativeCode.Mov_r64_rm64, Op0Register: NativeRegister.RAX, MemoryBase: NativeRegister.R9, MemoryDisplacement64: 0x40 },
                { Code: NativeCode.Mov_r64_rm64, Op0Register: NativeRegister.RCX, MemoryBase: NativeRegister.RAX, MemoryDisplacement64: 8 },
                { Code: NativeCode.Mov_r64_rm64, Op0Register: NativeRegister.R9, MemoryBase: NativeRegister.RAX, MemoryDisplacement64: 0 },
                { Code: NativeCode.Mov_r64_rm64, Op0Register: NativeRegister.RAX, MemoryBase: NativeRegister.RDX, MemoryDisplacement64: 0x40 },
                { Code: NativeCode.Mov_r8_imm8, Op0Register: NativeRegister.DL, Immediate8: 1 },
                { Code: NativeCode.Mov_rm64_r64, MemoryBase: NativeRegister.RSP, MemoryDisplacement64: 0x28, Op1Register: NativeRegister.RCX },
                { Code: NativeCode.Mov_rm64_r64, MemoryBase: NativeRegister.RSP, MemoryDisplacement64: 0x20, Op1Register: NativeRegister.R9 },
                { Code: NativeCode.Mov_r64_rm64, Op0Register: NativeRegister.RCX, MemoryBase: NativeRegister.RAX, MemoryDisplacement64: 0x10 },
                { Code: NativeCode.Mov_rm64_r64, MemoryBase: NativeRegister.RSP, MemoryDisplacement64: 0x30, Op1Register: NativeRegister.RCX },
                { Code: NativeCode.Lea_r64_m, Op0Register: NativeRegister.RCX, MemoryBase: NativeRegister.RSP, MemoryDisplacement64: 0x20 },
                { Code: NativeCode.Call_rel32_64, NearBranch64: var inflate },
                { Mnemonic: NativeMnemonic.Mov, Op0Register: NativeRegister.R8, Op1Register: NativeRegister.RAX },
                { Mnemonic: NativeMnemonic.Mov, Op0Register: NativeRegister.RDX, Op1Register: NativeRegister.RDI },
                { Mnemonic: NativeMnemonic.Mov, Op0Register: NativeRegister.RCX, Op1Register: NativeRegister.RBX },
                { Code: NativeCode.Mov_r64_rm64, Op0Register: NativeRegister.R9, MemoryBase: NativeRegister.RAX, MemoryDisplacement64: 8 },
                { Code: NativeCode.Call_rm64, Op0Register: NativeRegister.R9 },
                { Code: NativeCode.Mov_r64_rm64, Op0Register: NativeRegister.RBX, MemoryBase: NativeRegister.RSP, MemoryDisplacement64: 0x50 },
                { Code: NativeCode.Add_rm64_imm8, Op0Register: NativeRegister.RSP, Immediate8: 0x40 },
                { Code: NativeCode.Pop_r64, Op0Register: NativeRegister.RDI },
                { Mnemonic: NativeMnemonic.Ret }
            ] || ReadEmbeddedMethodInfo(app, declaration) is not
            {
                IsVirtual: true, IsStatic: false, Parameters.Count: 1, ReturnType.IsValueType: false,
                MethodGenericParameters.Count: > 0
            } method || method.IsVoid || !IsGenericVirtualMethodInflationHelper(app, inflate))
            return null;

        return method;
    }

    private static bool IsGenericVirtualMethodInflationHelper(ApplicationAnalysisContext app, ulong address)
        => NativeHelperRecovery.ReadInstructions(app, address, 0x48).ToArray() is
        [
            { Code: NativeCode.Mov_rm64_r64, MemoryBase: NativeRegister.RSP, MemoryDisplacement64: 8, Op1Register: NativeRegister.RBX },
            { Code: NativeCode.Mov_rm64_r64, MemoryBase: NativeRegister.RSP, MemoryDisplacement64: 0x10, Op1Register: NativeRegister.RSI },
            { Code: NativeCode.Push_r64, Op0Register: NativeRegister.RDI },
            { Code: NativeCode.Sub_rm64_imm8, Op0Register: NativeRegister.RSP, Immediate8: 0x40 },
            { Code: NativeCode.Movzx_r32_rm8, Op0Register: NativeRegister.ESI, Op1Register: NativeRegister.DL },
            { Mnemonic: NativeMnemonic.Mov, Op0Register: NativeRegister.RBX, Op1Register: NativeRegister.RCX },
            { Mnemonic: NativeMnemonic.Test, Op0Register: NativeRegister.RCX, Op1Register: NativeRegister.RCX },
            { Mnemonic: NativeMnemonic.Jne },
            { Code: NativeCode.Mov_r32_imm32, Op0Register: NativeRegister.EAX, Immediate32: 0x70 },
            { Code: NativeCode.Mov_r32_imm32, Op0Register: NativeRegister.R8D, Immediate32: 0x58 },
            { Mnemonic: NativeMnemonic.Cmp, IsIPRelativeMemoryOperand: true },
            { Mnemonic: NativeMnemonic.Cmovne, Op0Register: NativeRegister.R8D, Op1Register: NativeRegister.EAX },
            { Code: NativeCode.Mov_r32_imm32, Op0Register: NativeRegister.EDX, Immediate32: 1 },
            { Code: NativeCode.Mov_r64_rm64, Op0Register: NativeRegister.RCX, IsIPRelativeMemoryOperand: true },
            { Code: NativeCode.Call_rel32_64 },
            ..
        ];

    private static MethodAnalysisContext? MatchSpecializedDictionaryGetter(ApplicationAnalysisContext app, NativeInstruction[] body,
        List<(MethodAnalysisContext Method, NativeInstruction[] Body)> templates)
    {
        // The outlined getter embeds its MethodInfo and swaps the roles of RSI and
        // RDI, which hold MethodInfo and the key. Compare the complete getter,
        // including the shared FindEntry, bounds, and key-not-found paths.
        if (body is not { Length: 39 } || body[4] is not
            {
                Code: NativeCode.Mov_r64_rm64, Op0Register: NativeRegister.RSI,
                Op1Kind: NativeOperandKind.Memory, IsIPRelativeMemoryOperand: true
            } load || body[5] is not { Mnemonic: NativeMnemonic.Mov, Op0Register: NativeRegister.EDI, Op1Register: NativeRegister.EDX }
            || ReadEmbeddedMethodInfo(app, load) is not
                { ReturnType.FullName: "System.Int32", TypeGenericParameters: [{ FullName: "System.Int32" }, { FullName: "System.Int32" }] } resolved
            || !IsDictionaryGetter(resolved.BaseMethodContext))
            return null;

        foreach (var (method, template) in templates)
        {
            if (!ReferenceEquals(BaseMethodOf(method), resolved.BaseMethodContext) || template.Length != body.Length
                || method.Parameters is not [{ ParameterType.FullName: "System.Int32" }]
                || template[5] is not { Mnemonic: NativeMnemonic.Mov, Op0Register: NativeRegister.RDI, Op1Register: NativeRegister.R8 }
                || template[6] is not { Mnemonic: NativeMnemonic.Mov, Op0Register: NativeRegister.ESI, Op1Register: NativeRegister.EDX })
                continue;

            var getClass = template[4];
            getClass.MemoryBase = NativeRegister.RSI;
            var getValue = template[22];
            if (getValue is { Code: NativeCode.Movss_xmm_xmmm32, Op0Register: NativeRegister.XMM0 })
            {
                getValue.Code = NativeCode.Mov_r32_rm32;
                getValue.Op0Register = NativeRegister.EAX;
            }
            var exceptionClass = template[27];
            exceptionClass.MemoryBase = NativeRegister.RSI;
            var saveKey = template[29];
            saveKey.Op1Register = NativeRegister.EDI;

            if (body.Take(4).SequenceEqual(template.Take(4)) && body[6].Equals(template[7]) && body[7].Equals(getClass)
                && body.Skip(8).Take(14).SequenceEqual(template.Skip(8).Take(14)) && body[22].Equals(getValue)
                && body.Skip(23).Take(4).SequenceEqual(template.Skip(23).Take(4)) && body[27].Equals(exceptionClass)
                && body[28].Equals(template[28]) && body[29].Equals(saveKey) && body.Skip(30).SequenceEqual(template.Skip(30)))
                return resolved;
        }
        return null;
    }

    private static ConcreteGenericMethodAnalysisContext? ReadEmbeddedMethodInfo(ApplicationAnalysisContext app, NativeInstruction load)
    {
        var usage = app.LibCpp2IlContext.GetMethodGlobalByAddress(load.IPRelativeMemoryAddress);
        return usage?.Type is LibCpp2IL.MetadataUsageType.MethodDef or LibCpp2IL.MetadataUsageType.MethodRef
            ? app.ResolveContextForMethod(usage) as ConcreteGenericMethodAnalysisContext
            : null;
    }

    private static bool MatchesQuaternionClone(NativeInstruction[] body, NativeInstruction[] template)
    {
        // The clone reorders callee-save spills and independent argument copies in the
        // prologue, and uses aligned loads for the caller's Quaternion temporaries.
        const int prologueStart = 4;
        const int prologueEnd = 12;
        return body.Length == template.Length && body.Length > prologueEnd
            && body[prologueEnd] is { Mnemonic: NativeMnemonic.Movaps, Op0Register: NativeRegister.XMM7, Op1Register: NativeRegister.XMM3 }
            && body.Take(prologueStart).SequenceEqual(template.Take(prologueStart))
            && Prologue(body).SequenceEqual(Prologue(template))
            && body.Skip(prologueEnd).Select(NormalizeLoad).SequenceEqual(template.Skip(prologueEnd).Select(NormalizeLoad));

        static IEnumerable<NativeInstruction> Prologue(NativeInstruction[] instructions)
            => instructions.Skip(prologueStart).Take(prologueEnd - prologueStart).Select(NormalizeLoad)
                .OrderBy(i => i.Code).ThenBy(i => i.Op0Register).ThenBy(i => i.Op1Register);

        static NativeInstruction NormalizeLoad(NativeInstruction instruction)
        {
            if (instruction is { Code: NativeCode.Movaps_xmm_xmmm128, Op1Kind: NativeOperandKind.Memory,
                MemoryBase: NativeRegister.R8 or NativeRegister.RDX or NativeRegister.RDI or NativeRegister.RSI })
                instruction.Code = NativeCode.Movups_xmm_xmmm128;
            return instruction;
        }
    }

    private static bool TryBindQuaternionClone(MethodAnalysisContext caller, Instruction call, MethodAnalysisContext method,
        Dictionary<LocalVariable, Instruction> definitions)
    {
        var first = FirstArgument(call);
        if (call.Destination is not LocalVariable result
            || ChaseCallCopies(definitions, call.Operands[first]) is not AddressOf { Target: LocalVariable destination }
            || StackStructRecovery.StackOffsetOf(destination) is not { } destinationOffset
            || ChaseCallCopies(definitions, call.Operands[first + 1]) is not AddressOf { Target: LocalVariable from }
            || StackStructRecovery.StackOffsetOf(from) is not { } fromOffset
            || ChaseCallCopies(definitions, call.Operands[first + 2]) is not AddressOf { Target: LocalVariable to }
            || StackStructRecovery.StackOffsetOf(to) is not { } toOffset
            || System.Math.Abs(fromOffset - destinationOffset) < 16 || System.Math.Abs(toOffset - destinationOffset) < 16
            || caller.ControlFlowGraph!.Instructions.Where(i => DeadCodeEliminator.UsedLocals(i).Contains(result)).ToArray()
                is not [{ OpCode: OpCode.Move, Operands: [_, MemoryOperand { Base: LocalVariable address, Index: null, Scale: 0, Addend: 0 }] } load]
            || !ReferenceEquals(address, result))
            return false;

        // Both managed parameters are by value; native Win64 passes them by pointer.
        from.Type = method.ReturnType;
        to.Type = method.ReturnType;
        result.Type = method.ReturnType;
        call.SetOperand(first + 1, from);
        call.SetOperand(first + 2, to);
        load.SetOperand(1, result);
        return true;
    }

    private static MethodAnalysisContext? MatchSpecializedContains(ApplicationAnalysisContext app, NativeInstruction[] body,
        List<(MethodAnalysisContext Method, NativeInstruction[] Body)> templates)
    {
        // The optimizer replaces the incoming MethodInfo with a direct global load
        // and moves its null-rgctx test past the independent argument saves.
        if (body.Length < 10 || body[5] is not
            {
                Code: NativeCode.Mov_r64_rm64, Op0Register: NativeRegister.RBX,
                Op1Kind: NativeOperandKind.Memory, IsIPRelativeMemoryOperand: true
            } load || body[8] is not
            {
                Code: NativeCode.Cmp_rm64_imm8, MemoryBase: NativeRegister.RBX, MemoryIndex: NativeRegister.None,
                MemoryDisplacement64: 0x38, Immediate8: 0,
            } compare)
            return null;

        if (ReadEmbeddedMethodInfo(app, load) is not { } resolved || !IsEnumerableContains(resolved.BaseMethodContext))
            return null;

        compare.MemoryBase = NativeRegister.R8;
        foreach (var (method, template) in templates)
            if (body.Length == template.Length && IsSameMethod(resolved, method)
                && template[6] is { Mnemonic: NativeMnemonic.Mov, Op0Register: NativeRegister.RBX, Op1Register: NativeRegister.R8 }
                && compare.Equals(template[5]) && body[6].Equals(template[7]) && body[7].Equals(template[8])
                && body.Take(5).SequenceEqual(template.Take(5)) && body.Skip(9).SequenceEqual(template.Skip(9)))
                return resolved;
        return null;
    }

    // The slot-only virtual invoker reads VirtualInvokeData at a fixed vtable index, which names the
    // same method the metadata vtable holds at that index.
    internal static MethodAnalysisContext? ResolveVirtualSlot(TypeAnalysisContext receiver, int slot)
    {
        for (TypeAnalysisContext? type = receiver; type != null; type = DispatchBaseType(type))
        {
            if (type is GenericParameterTypeAnalysisContext parameter)
                type = parameter.AppContext.SystemTypes.SystemObjectType;

            if (ResolveVTableSlot(type, slot) is { IsStatic: false } method)
                return method;
        }

        return null;
    }

    // Resolved late: naming a shared generic body's instantiation types its arguments, which must
    // not pre-empt the static-field-storage typing of the metadata globals those arguments read.
    internal static bool ResolveEmbeddedMethodInfoCall(MethodAnalysisContext caller, Instruction call)
    {
        if (call.Operands[0] is not Immediate target
            || MatchEmbeddedMethodInfoBody(caller, call, target.UnsignedValue) is not { } method)
            return false;

        var definitions = GetSsaDefinitions(caller.ControlFlowGraph!);
        if (!CompatibleCall(call, method, ManagedCallArguments(call, method), definitions)
            || !call.TrySelectFloatingCallResult(method))
            return false;

        call.SetOperand(0, method);
        method.AppContext.InstructionSet.CallingConventionResolver?.RemapRawArguments(call, method);
        return true;
    }

    // Outlining can also specialize a shared generic body: the copy embeds the instantiation's
    // MethodInfo as a fixed global load instead of reading it from the caller's MethodInfo slot.
    // That global names the exact method the specialization implements, so the body only has to
    // be shown to use it as a method handle.
    private static MethodAnalysisContext? MatchEmbeddedMethodInfoBody(MethodAnalysisContext caller, Instruction call, ulong address)
    {
        var app = caller.AppContext;
        if (!NativeHelperRecovery.IsWin64(app) || app.NativeHints?.Functions.TryGetValue(address, out var end) != true
            || end <= address || end - address > 0x200)
            return null;

        var body = NativeHelperRecovery.ReadInstructions(app, address, (int)(end - address)).ToArray();
        if (body.Length < 6 || body.Any(i => i.Mnemonic is NativeMnemonic.INVALID))
            return null;

        MethodAnalysisContext? embedded = null;
        var handleRegister = NativeRegister.None;
        foreach (var instruction in body)
        {
            if (instruction is not { Mnemonic: NativeMnemonic.Mov, Op0Kind: NativeOperandKind.Register,
                    Op1Kind: NativeOperandKind.Memory, IsIPRelativeMemoryOperand: true, MemoryIndex: NativeRegister.None })
                continue;
            if (app.LibCpp2IlContext.GetMethodGlobalByAddress(instruction.IPRelativeMemoryAddress) is not { } usage
                || app.ResolveContextForMethod(usage) is not { } method)
                continue;

            // One method handle identifies the body; a second, different one makes it ambiguous.
            if (embedded != null && !IsSameMethod(embedded, method))
                return null;

            embedded = method;
            handleRegister = instruction.Op0Register;
        }

        // Only a fully instantiated signature can be named. An open definition would have to be
        // inferred from the call site, which is what the other clone matchers do instead.
        if (embedded is not ConcreteGenericMethodAnalysisContext { IsPartialInstantiation: false } concrete
            || concrete.TypeGenericParameters.Any(t => t.HasAnyGenericParameters())
            || concrete.MethodGenericParameters.Any(t => t.HasAnyGenericParameters()))
            return null;

        // The specialization must actually consume the handle: read a member of the MethodInfo
        // (its rgctx or its method pointer) or dispatch through it.
        var used = body.Any(i => i.MemoryBase == handleRegister && i.MemoryDisplacement64 > 0
                                 && i.MemoryIndex == NativeRegister.None
                             || i.Mnemonic is NativeMnemonic.Call or NativeMnemonic.Jmp && i.Op0Kind == NativeOperandKind.Register
                                 && i.Op0Register == handleRegister);
        if (!used || app.InstructionSet.CallingConventionResolver?.HasRawArgumentLayout(call, app) != true)
            return null;

        return embedded;
    }

    // MSVC may move the spill of a nonvolatile register into or out of a branch
    // while outlining a specialized reference-array method. Match the entire
    // bounded body, including external call targets and metadata addresses.
    private static NativeInstruction[]? ReadClonedGenericBody(ApplicationAnalysisContext app, ulong start)
    {
        if (app.NativeHints?.Functions.TryGetValue(start, out var end) != true || end <= start || end - start > 0x180)
            return null;

        var code = NativeHelperRecovery.ReadInstructions(app, start, (int)(end - start));
        var hasOptionalRdiSpill = code.Count >= 4
            && code[0] is { Code: NativeCode.Push_r64, Op0Register: NativeRegister.RBX }
            && code[1] is { Code: NativeCode.Sub_rm64_imm8, Op0Register: NativeRegister.RSP, Immediate8: 0x20 }
            && code[2] is { Mnemonic: NativeMnemonic.Mov, Op0Register: NativeRegister.RBX, Op1Register: NativeRegister.RCX }
            && code[3] is { Mnemonic: NativeMnemonic.Test, Op0Register: NativeRegister.RCX, Op1Register: NativeRegister.RCX };
        var body = code.Where(i => i.Mnemonic is not (NativeMnemonic.Nop or NativeMnemonic.Int3)
            && !(hasOptionalRdiSpill && IsSavedRegisterMove(i))).ToArray();
        if (body.Length == 0 || body.Any(i => i.Mnemonic == NativeMnemonic.INVALID))
            return null;

        var positions = new Dictionary<ulong, int>();
        var nextKept = body.Length;
        for (var index = code.Count - 1; index >= 0; index--)
        {
            if (nextKept > 0 && body[nextKept - 1].IP == code[index].IP)
                nextKept--;
            if (nextKept < body.Length && code[index].Mnemonic != NativeMnemonic.Int3)
                positions[code[index].IP] = nextKept;
        }
        for (var index = 0; index < body.Length; index++)
        {
            var instruction = body[index];
            if (instruction.Op0Kind == NativeOperandKind.NearBranch64 && instruction.NearBranch64 >= start && instruction.NearBranch64 < end)
            {
                if (!positions.TryGetValue(instruction.NearBranch64, out var branchIndex))
                    return null;
                instruction.NearBranch64 = (ulong)branchIndex;
            }
            instruction.NextIP = 0;
            body[index] = instruction;
        }
        return body;

        static bool IsSavedRegisterMove(NativeInstruction i) =>
            i.MemoryBase == NativeRegister.RSP && i.MemoryIndex == NativeRegister.None && i.MemoryDisplacement64 == 0x30
            && (i.Code == NativeCode.Mov_rm64_r64 && i.Op0Kind == NativeOperandKind.Memory && i.Op1Register == NativeRegister.RDI
                || i.Code == NativeCode.Mov_r64_rm64 && i.Op1Kind == NativeOperandKind.Memory && i.Op0Register == NativeRegister.RDI);
    }
}
