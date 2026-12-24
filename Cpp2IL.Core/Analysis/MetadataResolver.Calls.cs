using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.Il2CppApiFunctions;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using NativeCode = Iced.Intel.Code;
using NativeRegister = Iced.Intel.Register;

namespace Cpp2IL.Core.Analysis;

public static partial class MetadataResolver
{
    private static void ResolveCalls(MethodAnalysisContext method)
    {
        foreach (var block in method.ControlFlowGraph!.Blocks)
        {
            if (block.BlockType != BlockType.Call && block.BlockType != BlockType.TailCall)
                continue;

            var callInstruction = block.Instructions[^1];
            if (callInstruction.Operands[0] is not Immediate dest)
                continue;

            var target = dest.UnsignedValue;

            var keyFunctionAddresses = method.AppContext.GetOrCreateKeyFunctionAddresses();

            if (keyFunctionAddresses.IsKeyFunctionAddress(target))
            {
                HandleKeyFunction(method.AppContext, callInstruction, target, keyFunctionAddresses);

                if (target == keyFunctionAddresses.il2cpp_codegen_initialize_runtime_metadata_inline
                    && callInstruction is { OpCode: OpCode.Call, Operands: [_, var initResult, var handle, ..] })
                {
                    callInstruction.OpCode = OpCode.Move;
                    callInstruction.SetOperands(initResult, handle);
                }

                continue;
            }

            //Non-key function call. Try to find a single match
            if (!method.AppContext.MethodsByAddress.TryGetValue(target, out var targetMethods))
            {
                if (IsConditionalClassInit(method.AppContext, target, keyFunctionAddresses)
                    && callInstruction is { OpCode: OpCode.Call, Operands: [_, _, var klassArg, ..] })
                {
                    callInstruction.OpCode = OpCode.CallVoid;
                    callInstruction.SetOperands(new StringLiteral(nameof(keyFunctionAddresses.il2cpp_codegen_runtime_class_init)), klassArg);
                    continue;
                }

                if (NativeHelperRecovery.IsClassInitWrapper(method.AppContext, target))
                {
                    var name = new StringLiteral(nameof(keyFunctionAddresses.il2cpp_codegen_runtime_class_init));
                    if (callInstruction is { OpCode: OpCode.Call, Operands: [_, var result, var klass, ..] })
                    {
                        // Keep the native return alias live even when the guard pass drops
                        // the class initialization call.
                        block.Instructions.Insert(block.Instructions.Count - 1, new Instruction(-1, OpCode.Move, result, klass));
                        callInstruction.OpCode = OpCode.CallVoid;
                        callInstruction.SetOperands(name, klass);
                    }
                    else
                        callInstruction.SetOperand(0, name);
                    continue;
                }

                if (NativeHintMethodResolver.ResolveHintedNativeCall(method.AppContext, target) is { } hintedMethod)
                {
                    if (callInstruction.TrySelectFloatingCallResult(hintedMethod))
                        callInstruction.SetOperand(0, hintedMethod);
                    continue;
                }

                if (NativeHelperRecovery.ResolveVectorHelper(method.AppContext, target) is { } vectorMethod)
                {
                    // Angle's native by-value structs are represented as pointers. Resolve once
                    // copy propagation exposes the actual Vector3 values.
                    if (!vectorMethod.IsStatic && callInstruction.TrySelectFloatingCallResult(vectorMethod))
                    {
                        callInstruction.SetOperand(0, vectorMethod);
                        vectorMethod.AppContext.InstructionSet.CallingConventionResolver?.RemapRawArguments(callInstruction, vectorMethod);
                    }
                    continue;
                }

                if (DelegateConstructorRecovery.IsOutlinedHelper(method.AppContext, target))
                    continue;

                if (MatchOutlinedStaticSetter(method, target) is { } setter && callInstruction.TrySelectFloatingCallResult(setter))
                {
                    callInstruction.SetOperand(0, setter);
                    setter.AppContext.InstructionSet.CallingConventionResolver?.RemapRawArguments(callInstruction, setter);
                    continue;
                }

                if (MatchClonedBaseMethod(method, target) is { } baseMethod && callInstruction.TrySelectFloatingCallResult(baseMethod))
                {
                    callInstruction.SetOperand(0, baseMethod);
                    baseMethod.AppContext.InstructionSet.CallingConventionResolver?.RemapRawArguments(callInstruction, baseMethod);
                    continue;
                }

                if (NativeHintMethodResolver.GetNormalizedSymbol(method.AppContext, target) is ("il2cpp_get_exception_argument_null" or "il2cpp_class_get_static_field_data") and var hintedKeyFn)
                {
                    callInstruction.SetOperand(0, new StringLiteral(hintedKeyFn));
                    continue;
                }

                // Not a managed method at all. It may be one of the runtime helpers built around an exception
                // type, which either throw it themselves or build it and hand it back for the caller to raise.
                // Tail-calls to noreturn raise helpers are followed by a synthetic `Return rax` from the lifter;
                // only treat the helper as an exception factory if it is NOT a raiser AND its result is consumed
                // by something other than a non-Exception method's `Return`.
                if (ThrowHelperRecovery.GetThrownException(method.AppContext, target) is { } thrown)
                {
                    var isRaiser = ThrowHelperRecovery.IsExceptionRaiser(method.AppContext, target);
                    if (!isRaiser
                        && callInstruction.Destination is LocalVariable produced
                        && IsUsedAsExceptionValue(method, produced))
                    {
                        callInstruction.OpCode = OpCode.Newobj;
                        callInstruction.SetOperands(produced, thrown);
                    }
                    else
                    {
                        callInstruction.OpCode = OpCode.Throw;
                        callInstruction.SetOperands(thrown);
                        NopTrailingReturnAfterThrow(method.ControlFlowGraph!, callInstruction);
                    }

                    continue;
                }

                // Otherwise it may be one of the raisers, which throw the exception they are given
                var raisedIndex = callInstruction.OpCode == OpCode.CallVoid ? 1 : 2;

                if (callInstruction.Operands.Count > raisedIndex && ThrowHelperRecovery.IsExceptionRaiser(method.AppContext, target))
                {
                    var raised = callInstruction.Operands[raisedIndex];

                    callInstruction.OpCode = OpCode.Throw;
                    callInstruction.SetOperands(raised);
                    NopTrailingReturnAfterThrow(method.ControlFlowGraph!, callInstruction);
                }

                continue;
            }

            // Duplicated/Shared method bodies are resolved later in ResolveCallsViaMethodInfo/ResolveAmbiguousCalls.
            if (targetMethods is not [{ } singleTargetMethod])
                continue;

            callInstruction.SetOperand(0, singleTargetMethod);
            singleTargetMethod.AppContext.InstructionSet.CallingConventionResolver?.RemapRawArguments(callInstruction, singleTargetMethod);
        }

        method.ControlFlowGraph.MergeCallBlocks();
    }

    private static void NopTrailingReturnAfterThrow(ISILControlFlowGraph cfg, Instruction throwInstruction)
    {
        foreach (var block in cfg.Blocks)
        {
            var idx = block.Instructions.IndexOf(throwInstruction);
            if (idx < 0)
                continue;
            for (var i = idx + 1; i < block.Instructions.Count; i++)
            {
                if (block.Instructions[i].OpCode is OpCode.Return or OpCode.Move)
                {
                    block.Instructions[i].OpCode = OpCode.Nop;
                    block.Instructions[i].SetOperands();
                }
            }
            return;
        }
    }

    private static bool IsUsedAsExceptionValue(MethodAnalysisContext method, LocalVariable produced)
    {
        var returnsException = !method.IsVoid && IsExceptionType(method.ReturnType);
        var frontier = new Queue<LocalVariable>();
        var visited = new HashSet<LocalVariable> { produced };
        frontier.Enqueue(produced);

        while (frontier.Count > 0)
        {
            var current = frontier.Dequeue();
            foreach (var inst in method.ControlFlowGraph!.Instructions)
            {
                if (!inst.Sources.Any(s => ReferenceEquals(s, current)))
                    continue;

                if (inst.OpCode == OpCode.Return)
                {
                    if (returnsException)
                        return true;
                    continue;
                }

                if (inst is { OpCode: OpCode.Move, Operands: [LocalVariable copy, LocalVariable src] }
                    && ReferenceEquals(src, current))
                {
                    if (visited.Add(copy))
                        frontier.Enqueue(copy);
                    continue;
                }

                // Consumed by a call (e.g. il2cpp_codegen_raise_exception), throw, store, etc.
                return true;
            }
        }

        return false;
    }

    private static bool IsExceptionType(TypeAnalysisContext? type)
    {
        for (var cur = type; cur != null; cur = cur.BaseType)
        {
            if (cur.FullName == "System.Exception")
                return true;
            if (cur.FullName == "System.Object")
                break;
        }
        return false;
    }

    private static bool IsConditionalClassInit(ApplicationAnalysisContext app, ulong address, BaseKeyFunctionAddresses keys) =>
        NativeHelperRecovery.IsWin64(app)
        && NativeHelperRecovery.ReadInstructions(app, address, 0x10).ToArray() is
        [
            { Code: NativeCode.Cmp_rm32_imm8, MemoryBase: NativeRegister.RCX, MemoryIndex: NativeRegister.None, MemoryDisplacement64: var cctorOff, Immediate8: 0 },
            { Code: NativeCode.Je_rel32_64, NearBranchTarget: var destination },
            { Code: NativeCode.Retnq },
            ..
        ] && cctorOff == (ulong)Il2CppRuntimeOffsets.ClassCctorFinished(app)
          && destination != 0 && (destination == keys.il2cpp_runtime_class_init_export
            || destination == keys.il2cpp_runtime_class_init_actual || destination == keys.il2cpp_codegen_runtime_class_init);

    private static bool RecordClonedReturnBuffer(MethodAnalysisContext caller, Instruction call, MethodAnalysisContext target,
        Dictionary<LocalVariable, Instruction> definitions)
    {
        if (ChaseCallCopies(definitions, call.Operands[FirstArgument(call)]) is not
            AddressOf { Target: LocalVariable slot } || StackStructRecovery.StackOffsetOf(slot) is not { } bufferOffset
            || call.Destination is not LocalVariable result)
            return false;

        var cfg = caller.ControlFlowGraph!;
        var uses = cfg.Instructions.Where(i => DeadCodeEliminator.UsedLocals(i).Contains(result)).ToArray();
        return TryLowerClonedEnumeratorCopy(cfg, target, result, bufferOffset, uses);
    }

    // The native return value echoes the buffer pointer. MSVC can use it to
    // copy a 40-byte enumerator directly into the local used by MoveNext.
    private static bool TryLowerClonedEnumeratorCopy(ISILControlFlowGraph graph, MethodAnalysisContext target,
        LocalVariable result, long bufferOffset, Instruction[] uses)
    {
        if (target.Name != "GetEnumerator" || GenericInstanceFieldLayout.ValueTypeSize(target.ReturnType, 8) != 40
            || uses.Any(use => use is not
                { OpCode: OpCode.Move, Operands: [LocalVariable, MemoryOperand { Base: LocalVariable address, Index: null, Scale: 0, Addend: 0 or 16 or 32 }] }
                || !ReferenceEquals(address, result))
            || uses.Where(use => use.Operands[1] is MemoryOperand { Addend: 0 }).ToArray() is not [var load]
            || graph.FindBlockByInstruction(load) is not { } block)
            return false;

        var storeIndex = block.Instructions.IndexOf(load) + 1;
        if (storeIndex >= block.Instructions.Count
            || block.Instructions[storeIndex] is not { OpCode: OpCode.Move, Operands: [LocalVariable destination, LocalVariable temp] } store
            || !ReferenceEquals(temp, load.Destination)
            || StackStructRecovery.StackOffsetOf(destination) is not { } offset || System.Math.Abs(bufferOffset - offset) < 40
            || !IsSameType(destination.Type, target.ReturnType)
            || graph.Instructions.Any(i => i != store && DeadCodeEliminator.UsedLocals(i).Contains(temp)))
            return false;

        result.Type = target.ReturnType;
        temp.Type = target.ReturnType;
        load.SetOperand(1, result);
        return true;
    }

    /// <summary>
    /// Resolves calls whose address maps to more than one method by matching the receiver's known
    /// type against the candidates' declaring types. Runs inside the type/field fixpoint and so
    /// re-fires as receivers become typed - a resolved call types its return value, which can type
    /// the receiver of a further call. Returns whether any call was resolved this pass.
    ///
    /// A known icall thunk can identify the exact method. Otherwise use the receiver's type and
    /// resolve only when the remaining candidates are interchangeable.
    /// </summary>
    public static bool ResolveAmbiguousCalls(MethodAnalysisContext method)
    {
        var changed = false;
        Dictionary<LocalVariable, Instruction>? definitions = null;

        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (!instruction.IsCall)
                continue;

            // A resolved call's target is a method/key-function name; only unresolved ones are still numeric.
            if (instruction.Operands[0] is not Immediate target)
                continue;

            if (!method.AppContext.MethodsByAddress.TryGetValue(target.UnsignedValue, out var candidates) || candidates.Count < 2)
                continue;

            definitions ??= GetSsaDefinitions(method.ControlFlowGraph);
            var match = MatchIcallCandidate(method.AppContext, target.UnsignedValue, candidates)
                ?? MatchAllocatedConstructor(instruction, candidates, definitions)
                ?? MatchSharedGenericCall(method, instruction, candidates, definitions)
                ?? (AreInterchangeable(candidates) ? PreferredOf(candidates) : MatchReceiver(method, instruction, candidates, definitions))
                ?? MatchReturnType(method, instruction, candidates, definitions)
                ?? MatchIcfIdenticalStatic(method, instruction, candidates, definitions);
            if (match == null || !instruction.TrySelectFloatingCallResult(match))
                continue;

            instruction.SetOperand(0, match);
            match.AppContext.InstructionSet.CallingConventionResolver?.RemapRawArguments(instruction, match);
            changed = true;
        }

        return changed;
    }

    private static MethodAnalysisContext? MatchReceiver(MethodAnalysisContext caller, Instruction call, List<MethodAnalysisContext> candidates,
        Dictionary<LocalVariable, Instruction> definitions)
    {
        var cc = caller.AppContext.InstructionSet.CallingConventionResolver;
        MethodAnalysisContext? match = null;

        // In the raw Win64 layout, hidden-buffer callers put this in rdx instead of rcx.
        // Check each ABI group independently so neither register can win by accident.
        var rawArguments = cc?.HasRawArgumentLayout(call, caller.AppContext) == true;
        var abis = candidates.Where(c => !c.IsStatic).GroupBy(c =>
            rawArguments && cc?.HiddenReturnBufferRegister(c) is { Name: "rcx" or "rdi" });
        foreach (var abi in abis)
        {
            if (GetReceiver(call, abi.Key) is not { } receiver || OperandType(receiver, definitions, unwrapAddress: true) is not { } receiverType)
                continue;

            for (var type = receiverType; type != null; type = DispatchBaseType(type))
            {
                var matches = abi.Where(c => IsSameType(c.DeclaringType, type)
                    && CompatibleCall(call, c, ManagedCallArguments(call, c), definitions)).ToList();
                if (matches.Count > 1 && caller.Name == ".ctor" && receiver.IsThis)
                    matches = matches.Where(c => c.Name == ".ctor").ToList();

                if (matches.Count == 0)
                    continue;

                if (match != null)
                    return null;

                match = AreInterchangeable(matches) ? PreferredOf(matches) : MatchReturnType(caller, call, matches, definitions);
                if (match == null)
                    return null;
                break;
            }
        }

        return match;
    }

    private static MethodAnalysisContext? MatchReturnType(MethodAnalysisContext caller, Instruction call, List<MethodAnalysisContext> candidates,
        Dictionary<LocalVariable, Instruction> definitions)
    {
        var argumentShape = candidates[0];
        if (!candidates.All(c => c.IsStatic == argumentShape.IsStatic && IsSameType(c.DeclaringType, argumentShape.DeclaringType)
                && c.Parameters.Count == argumentShape.Parameters.Count && SameParameterTypes(c, argumentShape))
            || GetReturnConstraint(caller, call, definitions) is not { } result)
            return null;

        var compatible = candidates.Where(c => IsSameType(c.ReturnType, result)
            && CompatibleCall(call, c, ManagedCallArguments(call, c), definitions)).ToList();
        return compatible.Count > 0 && AreInterchangeable(compatible) ? PreferredOf(compatible) : null;
    }

    // MSVC /OPT:ICF merges identical static helper bodies from different types (e.g.
    // `CoreUtils.SetKeyword`, `InternalMaterialUtils.SetKeyword`, `MaterialExtensions.SetKeyword`)
    // into a single VA. When every candidate at that VA is static with the exact same signature
    // and compatible with the call site, all of them execute identical machine code; prefer the
    // unique candidate from the caller's own declaring type, namespace, or assembly.
    private static MethodAnalysisContext? MatchIcfIdenticalStatic(
        MethodAnalysisContext caller,
        Instruction call,
        List<MethodAnalysisContext> candidates,
        Dictionary<LocalVariable, Instruction> definitions)
    {
        static bool IsNonGenericStatic(MethodAnalysisContext m) =>
            m.IsStatic
            && m.GenericParameters.Count == 0
            && m is not ConcreteGenericMethodAnalysisContext
            && m.DeclaringType is not null
            && m.DeclaringType.GenericParameters.Count == 0
            && m.DeclaringType is not GenericInstanceTypeAnalysisContext;

        var first = candidates[0];
        if (!IsNonGenericStatic(first)
            || !candidates.All(c => IsNonGenericStatic(c)
                && IsSameType(c.ReturnType, first.ReturnType)
                && c.Parameters.Count == first.Parameters.Count
                && SameParameterTypes(c, first)))
            return null;

        var compatible = candidates
            .Where(c => CompatibleCall(call, c, ManagedCallArguments(call, c), definitions))
            .ToList();
        if (compatible.Count == 0)
            return null;

        var sameType = compatible.Where(c => IsSameType(c.DeclaringType, caller.DeclaringType)).ToList();
        if (sameType.Count == 1)
            return sameType[0];

        var callerNs = caller.DeclaringType?.Namespace;
        if (!string.IsNullOrEmpty(callerNs))
        {
            var sameNs = compatible.Where(c => c.DeclaringType?.Namespace == callerNs).ToList();
            if (sameNs.Count == 1)
                return sameNs[0];
        }

        var callerAsm = caller.DeclaringType?.DeclaringAssembly;
        if (callerAsm != null)
        {
            var sameAsm = compatible.Where(c => ReferenceEquals(c.DeclaringType?.DeclaringAssembly, callerAsm)).ToList();
            if (sameAsm.Count == 1)
                return sameAsm[0];
        }

        return null;
    }

    private static bool AreInterchangeable(List<MethodAnalysisContext> candidates)
    {
        var first = candidates[0];

        return candidates.All(c => c.IsStatic == first.IsStatic
            && IsSameType(c.DeclaringType, first.DeclaringType)
            && IsSameType(c.ReturnType, first.ReturnType)
            && c.Parameters.Count == first.Parameters.Count
            && SameParameterTypes(c, first));
    }

    private static bool SameParameterTypes(MethodAnalysisContext a, MethodAnalysisContext b)
    {
        for (var i = 0; i < a.Parameters.Count; i++)
        {
            if (!IsSameType(a.Parameters[i].ParameterType, b.Parameters[i].ParameterType))
                return false;
        }

        return true;
    }

    // Prefer operators if possible
    private static MethodAnalysisContext PreferredOf(List<MethodAnalysisContext> candidates) =>
        candidates.FirstOrDefault(c => c.Name.StartsWith("op_")) ?? candidates[0];

    // The receiver ('this') of a call is the first integer-slot argument: operand 1 for CallVoid
    // (after the target), operand 2 for Call (after the target and the return value),
    // following the hidden buffer when it occupies an argument register.
    // A value type receiver is passed byref, so it arrives as an AddressOf over the local.
    private static LocalVariable? GetReceiver(Instruction call, bool withHiddenBuffer = false)
    {
        var index = (call.OpCode == OpCode.CallVoid ? 1 : 2) + (withHiddenBuffer ? 1 : 0);

        return index < call.Operands.Count
            ? call.Operands[index] switch
            {
                LocalVariable local => local,
                AddressOf { Target: LocalVariable addressed } => addressed,
                _ => null
            }
            : null;
    }

    /// <summary>
    /// Resolves any Call (theoretically should always be a CallVoid) target directly after a Newobj to a constructor call.
    /// </summary>
    public static bool ResolveConstructorCalls(MethodAnalysisContext method)
    {
        var definitions = new Dictionary<LocalVariable, Instruction>();
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
            if (instruction.Destination is LocalVariable definition)
                definitions[definition] = instruction;

        var changed = false;

        foreach (var instruction in method.ControlFlowGraph.Instructions)
        {
            if (!instruction.IsCall || instruction.Operands[0] is not Immediate callTarget)
                continue;

            if (!method.AppContext.MethodsByAddress.TryGetValue(callTarget.UnsignedValue, out var candidates))
                continue;

            var constructor = MatchAllocatedConstructor(instruction, candidates, definitions);
            if (constructor == null)
                continue;

            instruction.SetOperand(0, constructor);
            constructor.AppContext.InstructionSet.CallingConventionResolver?.RemapRawArguments(instruction, constructor);
            changed = true;
        }

        return changed;
    }

    private static MethodAnalysisContext? MatchAllocatedConstructor(Instruction call, List<MethodAnalysisContext> candidates,
        Dictionary<LocalVariable, Instruction> definitions)
    {
        if (!candidates.Any(c => c is { IsStatic: false, Name: ".ctor" })
            || GetReceiver(call) is not { } receiver || AllocatedType(receiver, definitions) is not { } allocatedType)
            return null;

        var constructors = candidates.Where(c => !c.IsStatic && c.Name == ".ctor" && IsSameType(c.DeclaringType, allocatedType)).ToList();
        if (constructors.Count > 1)
            constructors.RemoveAll(c => !CompatibleCall(call, c, ManagedCallArguments(call, c), definitions));
        return constructors.Count > 0 && AreInterchangeable(constructors)
            ? constructors[0] : FindConstructorForSharedBody(call, allocatedType, candidates, definitions);
    }

    private static MethodAnalysisContext? FindConstructorForSharedBody(Instruction call, TypeAnalysisContext allocatedType,
        List<MethodAnalysisContext> candidates, Dictionary<LocalVariable, Instruction> definitions)
    {
        var signatures = candidates.Where(c => c is { IsStatic: false, Name: ".ctor" }).ToList();

        if (signatures.Count == 0)
            return null;

        var definition = allocatedType is GenericInstanceTypeAnalysisContext genericInstance ? genericInstance.GenericType : allocatedType;
        var matches = definition.Methods
            .Where(m => m is { IsStatic: false, Name: ".ctor" }
                && signatures.Any(signature => signature.Parameters.Count == m.Parameters.Count && SameParameterTypes(signature, m)))
            .ToList();

        if (matches.Count > 1)
            matches.RemoveAll(m => !CompatibleCall(call, m, ManagedCallArguments(call, m), definitions));

        if (matches is not [{ } match])
            return null;

        return allocatedType is GenericInstanceTypeAnalysisContext instance
            ? new ConcreteGenericMethodAnalysisContext(match, instance.GenericArguments, [])
            : match;
    }

    // Every arm of a merged allocation must have the same allocated type.
    private static TypeAnalysisContext? AllocatedType(LocalVariable local, Dictionary<LocalVariable, Instruction> definitions)
    {
        return Follow(local, []);

        TypeAnalysisContext? Follow(IOperand operand, HashSet<LocalVariable> active)
        {
            if (ChaseCopies(definitions, operand) is not LocalVariable reached
                || !definitions.TryGetValue(reached, out var definition) || !active.Add(reached))
                return null;

            var allocated = definition.OpCode switch
            {
                OpCode.Newobj => ChaseCallCopies(definitions, definition.Operands[1]) switch
                {
                    RuntimeClassTypeAnalysisContext klass => klass.RepresentedType,
                    LocalVariable { Type: RuntimeClassTypeAnalysisContext klass } => klass.RepresentedType,
                    MethodAnalysisContext ctor => ctor.DeclaringType,
                    TypeAnalysisContext type => type,
                    _ => reached.Type,
                },
                OpCode.Phi when definition.Operands.Count > 1 => Follow(definition.Operands[1], active),
                _ => null,
            };
            if (allocated != null && definition.OpCode == OpCode.Phi
                && definition.Operands.Skip(2).Any(arm => !IsSameType(Follow(arm, active), allocated)))
                allocated = null;
            active.Remove(reached);
            return allocated;
        }
    }

    private static void HandleKeyFunction(ApplicationAnalysisContext appContext, Instruction instruction, ulong target, BaseKeyFunctionAddresses kFA)
    {
        var method = "";
        if (target == kFA.il2cpp_codegen_initialize_method || target == kFA.il2cpp_codegen_initialize_runtime_metadata)
        {
            if (appContext.MetadataVersion < 27)
            {
                method = nameof(kFA.il2cpp_codegen_initialize_method);
            }
            else
            {
                method = nameof(kFA.il2cpp_codegen_initialize_runtime_metadata);
            }
        }
        else
        {
            var pairs = kFA.Pairs.ToList();
            var key = pairs.FirstOrDefault(pair => pair.Value == target).Key;
            if (key == null)
                return;
            method = key;
        }

        if (method != "")
        {
            instruction.SetOperand(0, new StringLiteral(method));
        }
    }
}
