using System.Collections.Generic;
using System.Collections.Concurrent;
using System.Linq;
using System.Runtime.CompilerServices;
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
    /// <summary>
    /// Resolves hidden MethodInfo arguments and revisits canonical calls as exact operand types become known.
    /// </summary>
    public static bool ResolveCallsViaMethodInfo(MethodAnalysisContext method)
    {
        var changed = false;
        Dictionary<LocalVariable, Instruction>? definitions = null;

        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (!instruction.IsCall)
                continue;

            if (instruction.Operands[0] is Immediate target)
            {
                method.AppContext.MethodsByAddress.TryGetValue(target.UnsignedValue, out var candidates);
                if (candidates == null && DelegateConstructorRecovery.IsOutlinedHelper(method.AppContext, target.UnsignedValue))
                    continue;

                definitions ??= GetSsaDefinitions(method.ControlFlowGraph);
                var resolved = FindMethodInfoTarget(method, instruction, candidates, definitions)
                    ?? (candidates == null ? MatchClonedGenericMethod(method, instruction, target.UnsignedValue, definitions) : null);
                if (resolved == null || !instruction.TrySelectFloatingCallResult(resolved))
                    continue;

                instruction.SetOperand(0, resolved);
                resolved.AppContext.InstructionSet.CallingConventionResolver?.RemapRawArguments(instruction, resolved);
                changed = true;
            }

            if (instruction.Operands[0] is not ConcreteGenericMethodAnalysisContext original
                || (!original.TypeGenericParameters.Any(IsCanonical) && !original.MethodGenericParameters.Any(IsCanonical)))
                continue;

            definitions ??= GetSsaDefinitions(method.ControlFlowGraph);
            var refined = RefineCanonicalCall(instruction, original, definitions);
            if (ReferenceEquals(original, refined))
                continue;

            ApplyRefinedCall(instruction, original, refined, definitions);
            changed = true;
        }

        return changed;
    }

    private static MethodAnalysisContext? FindMethodInfoTarget(MethodAnalysisContext caller, Instruction call,
        List<MethodAnalysisContext>? candidates, Dictionary<LocalVariable, Instruction> definitions)
    {
        MethodAnalysisContext? match = null;
        for (var i = FirstArgument(call); i < call.Operands.Count; i++)
        {
            var operand = call.Operands[i];
            if ((AsMethodInfo(operand) ?? (ChaseCallCopies(definitions, operand) is { } copy ? AsMethodInfo(copy) : null))
                is not { RepresentedMethod: var represented })
                continue;

            // Only a MethodInfo in the candidate's metadata slot identifies this call.
            // A different MethodInfo can be present in a normal argument or stale raw register.
            var position = (represented.IsStatic ? 0 : 1) + represented.Parameters.Count;
            var arguments = ManagedCallArguments(call, represented);
            if (position >= arguments.Count || !ReferenceEquals(operand, arguments[position]))
                continue;

            if (candidates != null)
            {
                if (!candidates.Any(candidate => ReferenceEquals(BaseMethodOf(candidate), BaseMethodOf(represented))))
                    continue;
            }
            else if (ReferenceEquals(caller, represented))
                continue;

            if (match != null && !IsSameMethod(match, represented))
                return null;
            match = represented;
        }

        return match;
    }

    private static RuntimeMethodInfoAnalysisContext? AsMethodInfo(IOperand operand) =>
        operand switch
        {
            RuntimeMethodInfoAnalysisContext methodInfo => methodInfo,
            LocalVariable { Type: RuntimeMethodInfoAnalysisContext methodInfoLocal } => methodInfoLocal,
            _ => null,
        };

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

    // MSVC may move the spill of a nonvolatile register into or out of a branch
    // while outlining a specialized reference-array method. Match the entire
    // bounded body, including external call targets and metadata addresses.
    private static NativeInstruction[]? ReadClonedGenericBody(ApplicationAnalysisContext app, ulong start)
    {
        if (app.IdaHints?.Functions.TryGetValue(start, out var end) != true || end <= start || end - start > 0x180)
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

    private static MethodAnalysisContext BaseMethodOf(MethodAnalysisContext method) =>
        method is ConcreteGenericMethodAnalysisContext { BaseMethodContext: { } baseMethod } ? baseMethod : method;

    private static bool IsSameMethod(MethodAnalysisContext a, MethodAnalysisContext b) =>
        ReferenceEquals(a, b)
        || a is ConcreteGenericMethodAnalysisContext left && b is ConcreteGenericMethodAnalysisContext right
            && ReferenceEquals(left.BaseMethodContext, right.BaseMethodContext)
            && SameTypes(left.TypeGenericParameters, right.TypeGenericParameters)
            && SameTypes(left.MethodGenericParameters, right.MethodGenericParameters);

    private static bool SameTypes(IReadOnlyList<TypeAnalysisContext> left, IReadOnlyList<TypeAnalysisContext> right) =>
        left.Count == right.Count && left.Zip(right, IsSameType).All(equal => equal);

    private static bool IsSameType(TypeAnalysisContext? a, TypeAnalysisContext? b) =>
        ReferenceEquals(a, b) || (a, b) switch
        {
            (GenericInstanceTypeAnalysisContext left, GenericInstanceTypeAnalysisContext right) =>
                ReferenceEquals(left.GenericType, right.GenericType) && SameTypes(left.GenericArguments, right.GenericArguments),
            (ArrayTypeAnalysisContext left, ArrayTypeAnalysisContext right) =>
                left.Rank == right.Rank && IsSameType(left.ElementType, right.ElementType),
            (SzArrayTypeAnalysisContext left, SzArrayTypeAnalysisContext right) => IsSameType(left.ElementType, right.ElementType),
            (ByRefTypeAnalysisContext left, ByRefTypeAnalysisContext right) => IsSameType(left.ElementType, right.ElementType),
            _ => false,
        };

    private static bool IsCanonical(TypeAnalysisContext type) =>
        type == type.AppContext.SystemTypes.SystemObjectType || type.DefaultFullName == "System.Int32Enum";

    private static bool CanRefine(TypeAnalysisContext canonical, TypeAnalysisContext actual)
    {
        if (IsCanonical(actual) || actual is GenericParameterTypeAnalysisContext)
            return false;

        if (canonical == canonical.AppContext.SystemTypes.SystemObjectType)
            return !actual.IsValueType && actual is not (ByRefTypeAnalysisContext or PointerTypeAnalysisContext
                or RuntimeClassTypeAnalysisContext or RuntimeTypeAnalysisContext or RuntimeMethodInfoAnalysisContext);

        return canonical.DefaultFullName == "System.Int32Enum"
            && actual.IsEnumType && actual.EnumUnderlyingType?.Type is Il2CppTypeEnum.IL2CPP_TYPE_I4 or Il2CppTypeEnum.IL2CPP_TYPE_U4;
    }

    private static ConcreteGenericMethodAnalysisContext RefineCanonicalCall(Instruction call, ConcreteGenericMethodAnalysisContext original,
        Dictionary<LocalVariable, Instruction> definitions)
    {
        if (!original.TypeGenericParameters.Any(IsCanonical) && !original.MethodGenericParameters.Any(IsCanonical))
            return original;

        var arguments = ManagedCallArguments(call, original);
        var bindings = InferGenericArguments(original.BaseMethodContext, arguments, definitions);
        var typeArguments = Refine(original.BaseMethodContext.DeclaringType!.GenericParameters, original.TypeGenericParameters);
        var methodArguments = Refine(original.BaseMethodContext.GenericParameters, original.MethodGenericParameters);
        return SameTypes(typeArguments, original.TypeGenericParameters) && SameTypes(methodArguments, original.MethodGenericParameters)
            ? original
            : new ConcreteGenericMethodAnalysisContext(original.BaseMethodContext, typeArguments, methodArguments);

        TypeAnalysisContext[] Refine(IReadOnlyList<TypeAnalysisContext> parameters, IReadOnlyList<TypeAnalysisContext> oldArguments) =>
            oldArguments.Select((old, i) => bindings.TryGetValue((GenericParameterTypeAnalysisContext)parameters[i], out var exact)
                && exact != null && CanRefine(old, exact) ? exact : old).ToArray();
    }

    private static void ApplyRefinedCall(Instruction call, ConcreteGenericMethodAnalysisContext original, ConcreteGenericMethodAnalysisContext refined,
        Dictionary<LocalVariable, Instruction> definitions)
    {
        if (call.Destination is LocalVariable destination && IsSameType(destination.Type, original.ReturnType)
            && !IsSameType(original.ReturnType, refined.ReturnType))
            RefineLocalAndCopies(destination, original.ReturnType, refined.ReturnType);

        if (!refined.IsStatic && original.DeclaringType is { } oldOwner
            && GetReceiver(call) is { } receiver && IsSameType(receiver.Type, oldOwner)
            && OperandType(receiver, definitions) is { } exactOwner && !IsSameType(oldOwner, exactOwner))
        {
            // A register copy can already carry the exact type while the original field
            // load was typed from the canonical signature (or the reverse).
            var source = receiver;
            while (definitions.TryGetValue(source, out var definition)
                && definition is { OpCode: OpCode.Move, Operands: [_, LocalVariable previous] }
                && !ReferenceEquals(source, previous) && IsSameType(previous.Type, oldOwner))
            {
                previous.Type = exactOwner;
                source = previous;
            }
            RefineLocalAndCopies(receiver, oldOwner, exactOwner);
        }

        var first = FirstArgument(call) + (refined.IsStatic ? 0 : 1);
        for (var i = 0; i < refined.Parameters.Count && first + i < call.Operands.Count; i++)
        {
            if (ChaseCallCopies(definitions, call.Operands[first + i]) is AddressOf { Target: LocalVariable addressed }
                && original.Parameters[i].ParameterType is ByRefTypeAnalysisContext oldType
                && refined.Parameters[i].ParameterType is ByRefTypeAnalysisContext newType
                && IsSameType(addressed.Type, oldType.ElementType) && !IsSameType(oldType, newType))
                RefineLocalAndCopies(addressed, oldType.ElementType, newType.ElementType);
        }

        call.SetOperand(0, refined);

        void RefineLocalAndCopies(LocalVariable local, TypeAnalysisContext before, TypeAnalysisContext after)
        {
            local.Type = after;
            bool changed;
            do
            {
                changed = false;
                foreach (var (copy, definition) in definitions)
                {
                    if (!IsSameType(copy.Type, before))
                        continue;

                    var exact = definition.OpCode switch
                    {
                        OpCode.Move => IsSameType(OperandType(definition.Operands[1], definitions), after),
                        OpCode.Phi => definition.Operands.Count > 1
                            && definition.Operands.Skip(1).All(arm => IsSameType(OperandType(arm, definitions), after)),
                        _ => false,
                    };
                    if (!exact)
                        continue;

                    copy.Type = after;
                    changed = true;
                }
            } while (changed);
        }
    }

    private static Dictionary<GenericParameterTypeAnalysisContext, TypeAnalysisContext?> InferGenericArguments(MethodAnalysisContext definition,
        List<IOperand> arguments, Dictionary<LocalVariable, Instruction>? definitions)
    {
        var bindings = new Dictionary<GenericParameterTypeAnalysisContext, TypeAnalysisContext?>();
        var receiverBindings = new HashSet<GenericParameterTypeAnalysisContext>();
        var first = definition.IsStatic ? 0 : 1;
        if (first != 0 && arguments.Count != 0 && definition.DeclaringType is { GenericParameters.Count: > 0 } owner
            && OperandType(arguments[0], definitions, unwrapAddress: true) is { } receiver
            && FindTypeShape(receiver, owner) is GenericInstanceTypeAnalysisContext instance)
        {
            for (var i = 0; i < instance.GenericArguments.Count && i < owner.GenericParameters.Count; i++)
            {
                var parameter = (GenericParameterTypeAnalysisContext)owner.GenericParameters[i];
                bindings[parameter] = instance.GenericArguments[i];
                receiverBindings.Add(parameter);
            }
        }

        for (var i = 0; i < definition.Parameters.Count && first + i < arguments.Count; i++)
        {
            var pattern = definition.Parameters[i].ParameterType;
            var byRef = pattern as ByRefTypeAnalysisContext;
            if (OperandType(arguments[first + i], definitions, unwrapAddress: byRef != null) is not { } actual)
                continue;

            UnifyType(byRef?.ElementType ?? pattern, byRef != null && actual is ByRefTypeAnalysisContext addressed
                ? addressed.ElementType : actual, Bind);
        }

        return bindings;

        void Bind(GenericParameterTypeAnalysisContext parameter, TypeAnalysisContext type)
        {
            if (receiverBindings.Contains(parameter) || IsCanonical(type))
                return;

            if (!bindings.TryGetValue(parameter, out var previous))
                bindings.Add(parameter, type);
            else if (!IsSameType(previous, type))
                bindings[parameter] = null;
        }
    }

    private static void UnifyType(TypeAnalysisContext pattern, TypeAnalysisContext actual,
        System.Action<GenericParameterTypeAnalysisContext, TypeAnalysisContext> bind)
    {
        if (pattern is GenericParameterTypeAnalysisContext parameter)
            bind(parameter, actual);
        else if (pattern is GenericInstanceTypeAnalysisContext expected
                 && FindTypeShape(actual, expected.GenericType) is GenericInstanceTypeAnalysisContext instance)
        {
            for (var i = 0; i < expected.GenericArguments.Count && i < instance.GenericArguments.Count; i++)
                UnifyType(expected.GenericArguments[i], instance.GenericArguments[i], bind);
        }
        else if (pattern is SzArrayTypeAnalysisContext vector && actual is SzArrayTypeAnalysisContext actualVector)
            UnifyType(vector.ElementType, actualVector.ElementType, bind);
        else if (pattern is ArrayTypeAnalysisContext array && actual is ArrayTypeAnalysisContext actualArray && array.Rank == actualArray.Rank)
            UnifyType(array.ElementType, actualArray.ElementType, bind);
    }

    private static TypeAnalysisContext? FindTypeShape(TypeAnalysisContext actual, TypeAnalysisContext definition)
    {
        var visited = new HashSet<TypeAnalysisContext>();
        TypeAnalysisContext? interfaceMatch = null;
        for (TypeAnalysisContext? type = actual; type != null; type = DispatchBaseType(type))
        {
            var instance = type as GenericInstanceTypeAnalysisContext;
            var owner = instance?.GenericType ?? type;
            if (!visited.Add(owner))
                break;
            if (ReferenceEquals(owner, definition))
                return type;
            if (!definition.IsInterface)
                continue;

            foreach (var declared in owner.InterfaceContexts)
            {
                var implemented = instance == null ? declared : GenericInstantiation.Instantiate(declared, instance.GenericArguments, []);
                if (!ReferenceEquals((implemented as GenericInstanceTypeAnalysisContext)?.GenericType ?? implemented, definition))
                    continue;
                if (interfaceMatch != null && !IsSameType(interfaceMatch, implemented))
                    return null;
                interfaceMatch = implemented;
            }
        }

        if (interfaceMatch == null && actual is SzArrayTypeAnalysisContext array && definition.GenericParameters.Count == 1
            && definition.DefaultFullName is "System.Collections.Generic.IEnumerable`1" or "System.Collections.Generic.ICollection`1"
                or "System.Collections.Generic.IList`1" or "System.Collections.Generic.IReadOnlyCollection`1" or "System.Collections.Generic.IReadOnlyList`1")
            return definition.MakeGenericInstanceType([array.ElementType]);

        return interfaceMatch;
    }

    private static List<IOperand> ManagedCallArguments(Instruction call, MethodAnalysisContext candidate)
    {
        var convention = candidate.AppContext.InstructionSet.CallingConventionResolver;
        if (convention?.HasRawArgumentLayout(call, candidate.AppContext) != true)
            return call.Operands.Skip(FirstArgument(call)).ToList();

        var preview = new Instruction(call.Index, call.OpCode, call.Operands.ToList());
        convention.TrackRawArgumentLayout(preview);
        convention.RemapRawArguments(preview, candidate);
        return preview.Operands.Skip(FirstArgument(preview)).ToList();
    }

    private static int FirstArgument(Instruction call) => call.OpCode == OpCode.CallVoid ? 1 : 2;

    private static MethodAnalysisContext? MatchSharedGenericCall(MethodAnalysisContext caller, Instruction call,
        List<MethodAnalysisContext> candidates, Dictionary<LocalVariable, Instruction> definitions)
    {
        if (!candidates.Any(c => c is ConcreteGenericMethodAnalysisContext))
            return null;

        var compatible = candidates
            .Where(c => CompatibleCall(call, c, ManagedCallArguments(call, c), definitions))
            .ToList();
        if (compatible.Count == 0)
            return null;

        var definition = BaseMethodOf(compatible[0]);
        if ((definition.GenericParameters.Count == 0 && definition.DeclaringType?.GenericParameters.Count is not > 0)
            || compatible.Any(c => !ReferenceEquals(BaseMethodOf(c), definition)))
            return null;

        var returnConstraint = GetReturnConstraint(caller, call, definitions);
        MethodAnalysisContext? match = null;
        foreach (var candidate in compatible.OfType<ConcreteGenericMethodAnalysisContext>())
        {
            if (candidate.IsPartialInstantiation || candidate.TypeGenericParameters.Any(t => t.HasAnyGenericParameters())
                || candidate.MethodGenericParameters.Any(t => t.HasAnyGenericParameters()))
                continue;

            var arguments = ManagedCallArguments(call, candidate);
            var bindings = InferGenericArguments(definition, arguments, definitions);
            if (!Matches(candidate.TypeGenericParameters, definition.DeclaringType!.GenericParameters)
                || !Matches(candidate.MethodGenericParameters, definition.GenericParameters))
                continue;

            var exact = RefineCanonicalCall(call, candidate, definitions);
            if (returnConstraint != null && !IsSameType(returnConstraint, exact.ReturnType))
                continue;
            if (match != null && !IsSameMethod(match, exact))
                return null;
            match = exact;

            bool Matches(IReadOnlyList<TypeAnalysisContext> actual, IReadOnlyList<TypeAnalysisContext> parameters) =>
                actual.Count == parameters.Count && actual.Select((arg, index) =>
                    bindings.TryGetValue((GenericParameterTypeAnalysisContext)parameters[index], out var known)
                        ? known != null && (IsSameType(known, arg) || CanRefine(arg, known))
                        : !IsCanonical(arg) || returnConstraint != null).All(matches => matches);
        }

        return match;
    }

    private static TypeAnalysisContext? GetReturnConstraint(MethodAnalysisContext caller, Instruction call,
        Dictionary<LocalVariable, Instruction> definitions)
    {
        if (call.Destination is not LocalVariable result)
            return null;
        if (result.Type is { } known && !IsCanonical(known))
            return known;

        TypeAnalysisContext? constraint = null;
        foreach (var instruction in caller.ControlFlowGraph!.Instructions)
        {
            var (value, type) = instruction switch
            {
                { OpCode: OpCode.IsInst or OpCode.Box, Operands: [_, TypeAnalysisContext operandType, var input] } => (input, operandType),
                { OpCode: OpCode.Move, Operands: [FieldReference field, var stored] } => (stored, field.Field.FieldType),
                { OpCode: OpCode.Return, Operands: [var returned] } => (returned, caller.ReturnType),
                _ => ((IOperand?)null, (TypeAnalysisContext?)null),
            };

            if (value == null || type == null || IsCanonical(type))
                continue;

            var origin = ChaseCallCopies(definitions, value);
            if (instruction.OpCode == OpCode.Box && origin is AddressOf { Target: LocalVariable addressed })
                origin = addressed;
            if (!ReferenceEquals(origin, result))
                continue;
            if (constraint != null && !IsSameType(constraint, type))
                return null;
            constraint = type;
        }

        return constraint;
    }

    private static bool CompatibleCall(Instruction call, MethodAnalysisContext candidate, List<IOperand> arguments,
        Dictionary<LocalVariable, Instruction>? definitions)
    {
        var first = candidate.IsStatic ? 0 : 1;
        if (arguments.Count < first + candidate.Parameters.Count || !call.TrySelectFloatingCallResult(candidate, validateOnly: true))
            return false;

        if (!candidate.IsStatic && OperandType(arguments[0], definitions, unwrapAddress: true) is { } receiver
            && candidate.DeclaringType is { } declarer)
        {
            var owner = (declarer as GenericInstanceTypeAnalysisContext)?.GenericType ?? declarer;
            if (FindTypeShape(receiver, owner) is not { } shape || !CompatibleType(declarer, shape))
                return false;
        }

        for (var i = 0; i < candidate.Parameters.Count; i++)
        {
            var expected = candidate.Parameters[i].ParameterType;
            var byRef = expected as ByRefTypeAnalysisContext;
            if (OperandType(arguments[first + i], definitions, unwrapAddress: byRef != null) is not { } actual)
                continue;
            if (byRef != null && actual is ByRefTypeAnalysisContext addressed)
                actual = addressed.ElementType;
            if (!CompatibleType(byRef?.ElementType ?? expected, actual))
                return false;
        }

        return true;
    }

    private static bool CompatibleType(TypeAnalysisContext expected, TypeAnalysisContext actual)
    {
        if (IsSameType(expected, actual) || expected is GenericParameterTypeAnalysisContext || IsCanonical(actual))
            return true;

        if (IsCanonical(expected))
            return CanRefine(expected, actual);

        if (expected is GenericInstanceTypeAnalysisContext generic)
            return FindTypeShape(actual, generic.GenericType) is GenericInstanceTypeAnalysisContext shape
                && generic.GenericArguments.Count == shape.GenericArguments.Count
                && generic.GenericArguments.Zip(shape.GenericArguments, CompatibleType).All(matches => matches);

        return FindTypeShape(actual, expected) != null;
    }

    private static TypeAnalysisContext? OperandType(IOperand operand, Dictionary<LocalVariable, Instruction>? definitions, bool unwrapAddress = false)
    {
        if (definitions != null && operand is LocalVariable
            && ChaseCallCopies(definitions, operand) is { } source)
        {
            // Parameter propagation may have typed the copy using the canonical callee before
            // field recovery resolved its defining load. The definition is stronger evidence.
            if (source is FieldReference field)
                return field.Field.FieldType;

            if (source is LocalVariable { Type: { } exact } && !IsCanonical(exact))
                return exact;

            if (unwrapAddress && source is AddressOf)
                operand = source;
        }

        if (unwrapAddress && operand is AddressOf { Target: LocalVariable addressed })
            operand = addressed;

        return operand switch
        {
            LocalVariable { Type: { } known } => known,
            FieldReference field => field.Field.FieldType,
            _ => null,
        };
    }

    // Follow assignments to an argument's SSA name, including stores into outgoing stack slots.
    private static IOperand? ChaseCallCopies(Dictionary<LocalVariable, Instruction> definitions, IOperand operand)
    {
        HashSet<LocalVariable>? visited = null;
        while (operand is LocalVariable local && definitions.TryGetValue(local, out var definition)
               && definition is { OpCode: OpCode.Move, Operands: [_, var source] })
        {
            if (!(visited ??= []).Add(local))
                return null;
            operand = source;
        }

        return operand;
    }
}
