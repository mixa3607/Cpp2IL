using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Instruction = Cpp2IL.Core.ISIL.Instruction;

namespace Cpp2IL.Core.Analysis;

public static partial class InvokerRecovery
{
    private static bool TryRecoverHintedOutlinedHelper(
        MethodAnalysisContext method,
        ISILControlFlowGraph cfg,
        Instruction call,
        OutlinedHelperHint hint,
        Dictionary<LocalVariable, Instruction> defs,
        BaseCallingConventionResolver cc,
        bool late)
    {
        return hint.Kind switch
        {
            "gcBarrierIdentity" => TryRecoverHintedGcBarrierIdentity(call),
            "gcBarrierStores" => TryRecoverHintedGcBarrierStores(cfg, call, hint, defs),
            "interfaceInvoker" => TryRecoverHintedInterfaceInvoker(method, cfg, call, hint, defs, cc, late),
            _ => false,
        };
    }

    // Outlined Boehm GC barrier over a stack temporary that simply returns RCX.
    private static bool TryRecoverHintedGcBarrierIdentity(Instruction call)
    {
        if (call.OpCode == OpCode.CallVoid)
        {
            call.OpCode = OpCode.Nop;
            call.SetOperands();
            call.ImplicitDefinition = null;
            return true;
        }

        if (call.OpCode != OpCode.Call || call.Operands.Count < 3 || call.Operands[1] is not LocalVariable dest)
            return false;

        call.OpCode = OpCode.Move;
        call.SetOperands(dest, call.Operands[2]);
        call.ImplicitDefinition = null;
        return true;
    }

    // Outlined 1- or 2-field store into `RCX + offset` followed by an inlined Boehm GC write barrier.
    private static bool TryRecoverHintedGcBarrierStores(
        ISILControlFlowGraph cfg,
        Instruction call,
        OutlinedHelperHint hint,
        Dictionary<LocalVariable, Instruction> defs)
    {
        if (hint.Stores.Count is < 1 or > 2)
            return false;

        var argBase = call.OpCode == OpCode.CallVoid ? 1 : 2;
        if (call.Operands.Count <= argBase)
            return false;

        // The helper returns void; do not drop a live return value.
        if (call.OpCode == OpCode.Call && call.Operands[1] is LocalVariable dest && IsLocalUsed(cfg, dest))
            return false;

        foreach (var store in hint.Stores)
        {
            // Outlined GC barrier helpers pass store values in Win64 integer arg registers
            // (`1` = RDX, `2` = R8, `3` = R9), which occupy `argBase + 1..3` in raw layout.
            if (store.ArgIndex is < 1 or > 3 || argBase + store.ArgIndex >= call.Operands.Count)
                return false;
        }

        var receiver = call.Operands[argBase];
        var targets = ResolveStoreTargets(receiver, hint.Stores, defs);
        if (targets == null)
            return false;

        var block = cfg.FindBlockByInstruction(call);
        if (block == null)
            return false;
        var callIdx = block.Instructions.IndexOf(call);
        if (callIdx < 0)
            return false;

        var values = new IOperand[hint.Stores.Count];
        for (var i = 0; i < hint.Stores.Count; i++)
            values[i] = call.Operands[argBase + hint.Stores[i].ArgIndex];

        call.OpCode = OpCode.Move;
        call.SetOperands(targets[0], values[0]);
        call.ImplicitDefinition = null;

        for (var i = 1; i < targets.Length; i++)
            block.Instructions.Insert(callIdx + i, new Instruction(call.Index, OpCode.Move, targets[i], values[i]));

        return true;
    }

    private static IOperand[]? ResolveStoreTargets(
        IOperand receiver,
        IReadOnlyList<OutlinedStoreHint> stores,
        Dictionary<LocalVariable, Instruction> defs)
    {
        // Case 1: receiver is `AddressOf(local)` (directly or via a single Move copy).
        var addressed = UnwrapAddressOf(receiver, defs);
        if (addressed != null)
        {
            var addrType = addressed.Type;
            if (addrType == null)
                return null;

            if (addrType.IsValueType)
            {
                var targets = new IOperand[stores.Count];
                for (var i = 0; i < stores.Count; i++)
                {
                    var off = stores[i].Offset;
                    var chain = ResolveLeafFieldChain(addrType, off, stores[i].IsRef);
                    if (chain == null)
                        return null;
                    targets[i] = new FieldReference(chain, addressed, (int)off);
                }
                return targets;
            }

            // Address of a reference-type local (`ref T` / `out T`) with a single offset-0 ref store.
            if (stores.Count == 1 && stores[0].Offset == 0 && stores[0].IsRef)
                return [addressed];

            return null;
        }

        // Case 2: receiver is a LocalVariable holding a reference object or ByRef/Pointer to a struct.
        if (receiver is not LocalVariable recLocal)
            return null;

        var recType = ReceiverType(defs, recLocal);
        if (recType == null)
            return null;

        if (recType is ByRefTypeAnalysisContext { ElementType: var byRefElem })
        {
            if (byRefElem.IsValueType)
            {
                foreach (var store in stores)
                    if (ResolveLeafFieldChain(byRefElem, store.Offset, store.IsRef) == null)
                        return null;
                var targets = new IOperand[stores.Count];
                for (var i = 0; i < stores.Count; i++)
                    targets[i] = new ISIL.MemoryOperand(recLocal, addend: stores[i].Offset);
                return targets;
            }

            if (stores.Count == 1 && stores[0].Offset == 0 && stores[0].IsRef)
                return [new ISIL.MemoryOperand(recLocal, addend: 0)];

            return null;
        }

        if (!recType.IsValueType)
        {
            foreach (var store in stores)
            {
                if (store.Offset < 0x10
                    || ResolveLeafFieldChain(recType, store.Offset, store.IsRef) == null)
                    return null;
            }
            var targets = new IOperand[stores.Count];
            for (var i = 0; i < stores.Count; i++)
                targets[i] = new ISIL.MemoryOperand(recLocal, addend: stores[i].Offset);
            return targets;
        }

        return null;
    }

    // Drill down to the innermost leaf field at `offset` and verify its ref-vs-value kind
    // matches the barrier store so a reference store is never typed as a nested struct.
    private static IReadOnlyList<FieldAnalysisContext>? ResolveLeafFieldChain(
        TypeAnalysisContext owner,
        long offset,
        bool isRef)
    {
        if (MetadataResolver.FindFieldChain(owner, isStatic: false, offset) is not { Count: > 0 } chain)
            return null;

        var leaf = chain[^1].FieldType;
        if (isRef)
        {
            if (!leaf.IsValueType)
                return chain;

            // If the outermost field at `offset` is a nested struct whose leading field is a reference,
            // descend into offset 0 to reach the actual reference field.
            var full = new List<FieldAnalysisContext>(chain);
            var cur = leaf;
            for (var depth = 0; depth < 4 && cur.IsValueType && !cur.IsEnumType; depth++)
            {
                if (MetadataResolver.FindFieldChain(cur, isStatic: false, 0) is not { Count: > 0 } inner)
                    return null;
                full.AddRange(inner);
                cur = inner[^1].FieldType;
                if (!cur.IsValueType)
                    return full;
            }
            return null;
        }

        return leaf.IsValueType ? chain : null;
    }

    private static LocalVariable? UnwrapAddressOf(IOperand operand, Dictionary<LocalVariable, Instruction> defs)
    {
        if (operand is AddressOf { Target: LocalVariable direct })
            return direct;
        if (operand is LocalVariable local
            && defs.TryGetValue(local, out var def)
            && def is { OpCode: OpCode.Move, Operands: [_, AddressOf { Target: LocalVariable indirect }] })
            return indirect;
        return null;
    }

    // Structurally identified MSVC-specialized interface dispatch invoker
    // (embedded interface TypeInfo* and/or fixed slot, with optional hidden return buffer).
    private static bool TryRecoverHintedInterfaceInvoker(
        MethodAnalysisContext method,
        ISILControlFlowGraph cfg,
        Instruction call,
        OutlinedHelperHint hint,
        Dictionary<LocalVariable, Instruction> defs,
        BaseCallingConventionResolver cc,
        bool late)
    {
        var app = method.AppContext;
        var argBase = call.OpCode == OpCode.CallVoid ? 1 : 2;
        if (call.Operands.Count <= argBase + hint.ThisArgIndex)
            return false;

        // 1. Resolve interface type (embedded TypeInfo* or register argument immediately before `this`).
        TypeAnalysisContext? iface = null;
        if (hint.InterfaceTypeVa is { } typeVa)
        {
            if (app.LibCpp2IlContext.GetTypeGlobalByAddress(typeVa) is { } typeGlobal)
                iface = app.ResolveIl2CppType(typeGlobal);
        }
        else if (hint.ThisArgIndex >= 1)
        {
            var ifaceArgIdx = argBase + hint.ThisArgIndex - 1;
            if (ifaceArgIdx < call.Operands.Count)
            {
                iface = ResolveArgument(defs, call.Operands[ifaceArgIdx]) switch
                {
                    RuntimeClassTypeAnalysisContext { RepresentedType: var t } => t,
                    LocalVariable { Type: RuntimeClassTypeAnalysisContext { RepresentedType: var t } } => t,
                    TypeAnalysisContext t => t,
                    _ => null,
                };
            }
        }

        if (iface == null || !(iface.IsInterface || iface is GenericInstanceTypeAnalysisContext { GenericType.IsInterface: true }))
            return false;

        // 2. Resolve slot (embedded constant or register argument).
        int slot;
        if (hint.Slot is { } fixedSlot)
        {
            slot = fixedSlot;
        }
        else
        {
            var slotArgIdx = hint.HiddenRet ? argBase + 1 : argBase;
            if (slotArgIdx >= call.Operands.Count
                || ResolveArgument(defs, call.Operands[slotArgIdx]) is not Immediate { Value: >= 0 and <= ushort.MaxValue } slotImm)
                return false;
            slot = (int)slotImm.Value;
        }

        var resolved = InterfaceDispatchRecovery.ResolveInterfaceSlot(iface, slot);
        if (resolved == null || resolved.IsStatic)
            return false;

        // 3. Non-hidden-return path.
        if (!hint.HiddenRet)
        {
            if (cc.ReturnsViaHiddenBuffer(resolved))
                return false;
            return RewriteWrapper(call, resolved, cc, prefixSlots: hint.ThisArgIndex, isVirtual: true);
        }

        // 4. Hidden-return-buffer path (`RCX = retBuf`, `ThisArgIndex` = receiver slot).
        // Only rewrite while in SSA (`!late`) so `echoed` uniquely names this call's return value.
        if (late
            || call.OpCode != OpCode.Call
            || !cc.ReturnsViaHiddenBuffer(resolved)
            || call.Destination is not LocalVariable echoed
            || call.Operands[argBase + hint.ThisArgIndex] is not LocalVariable
            || !IsReturnBufferAddress(defs, call.Operands[argBase]))
            return false;

        var returnSize = GenericInstanceFieldLayout.ValueTypeSize(resolved.ReturnType, app.Binary.PointerSizeBytes);
        var reads = new List<(Instruction Instruction, int Index, int Addend, bool Whole)>();
        foreach (var instruction in cfg.Instructions)
        {
            for (var index = 0; index < instruction.Operands.Count; index++)
            {
                if (instruction == call && index <= argBase + hint.ThisArgIndex)
                    continue;

                var operand = instruction.Operands[index];
                if (operand is ISIL.MemoryOperand { Base: LocalVariable baseLocal, Index: null } memory && ReferenceEquals(baseLocal, echoed))
                {
                    var whole = memory.Addend == 0 && returnSize > 0
                        && MetadataResolver.NativeAccessWidth(method, instruction) == returnSize;
                    if (!whole && MetadataResolver.FindFieldChain(resolved.ReturnType, false, memory.Addend) is not { })
                        return false;
                    reads.Add((instruction, index, (int)memory.Addend, whole));
                }
                else if (Instruction.EnumerateLocals(operand, includeStaticFieldReceivers: true)
                    .Any(used => ReferenceEquals(used, echoed)))
                {
                    return false;
                }
            }
        }

        if (reads.Count == 0)
            return false;

        var prefixSlots = hint.ThisArgIndex - 1;
        if (prefixSlots < 0)
            return false;

        // Validate wrapper remapping before mutating buffer reads so a failed remap leaves the CFG untouched.
        var name = $"hiddenBuffer{method.Locals.Count}";
        var buffer = new LocalVariable(name, new ISIL.Register(null, name), resolved.ReturnType);
        var savedDest = call.Destination;
        call.Destination = buffer;
        if (!RewriteWrapper(call, resolved, cc, prefixSlots: prefixSlots, isVirtual: true))
        {
            call.Destination = savedDest;
            return false;
        }

        method.Locals.Add(buffer);
        foreach (var (instruction, index, addend, whole) in reads)
            instruction.SetOperand(index, whole
                ? buffer
                : new FieldReference(MetadataResolver.FindFieldChain(resolved.ReturnType, false, addend)!, buffer, addend));

        return true;
    }
}
