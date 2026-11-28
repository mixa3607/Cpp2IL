using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// Recovers interface calls from GetInterfaceInvokeData which is usually inlined. that method scans klass->interfaceOffsets
// for the declaring interface, indexes the vtable with (entryOffset + slot), or falls back to a slow path
// helper when the scan fails.
public static class InterfaceDispatchRecovery
{
    public static void Run(MethodAnalysisContext method)
    {
        // offsets below are the 64-bit Il2CppClass layout
        if (method.AppContext.Binary.PointerSizeBytes != 8)
            return;

        var cfg = method.ControlFlowGraph!;
        // The slow path's interface may come from a method RGCTX entry. Resolve
        // that metadata while the native invoke-data phi is still intact.
        if (cfg.Instructions.Any(i => i.IsCall && i.Operands[0] is Immediate { Value: InterfaceSlowPathAddress }))
        {
            TrimKnownHelperArguments(cfg);
            LocalVariables.ResolveTypesAndFields(method);
            InternalCallGuardRemover.Run(method);
        }

        var definitions = new Dictionary<LocalVariable, Instruction>();
        var homeBlock = new Dictionary<Instruction, Block>();

        foreach (var block in cfg.Blocks)
        {
            foreach (var instruction in block.Instructions)
            {
                homeBlock[instruction] = block;
                if (instruction.Destination is LocalVariable destination)
                    definitions[destination] = instruction;
            }
        }

        var changed = false;

        foreach (var block in cfg.Blocks.ToList())
        {
            if (!cfg.Blocks.Contains(block))
                continue;

            foreach (var instruction in block.Instructions.ToList())
            {
                if (instruction.OpCode is not (OpCode.IndirectCall or OpCode.IndirectJump))
                    continue;

                if (MatchDispatch(instruction, definitions, homeBlock) is not { } match)
                    continue;

                if (!MetadataResolver.RewriteIndirectDispatch(method, block, instruction, match.Resolved))
                    continue;

                ResolveInvokeDataArguments(method, instruction, match, definitions);
                changed = true;
                TryExciseLookup(cfg, match, definitions, homeBlock);
            }
        }

        if (changed)
            DeadCodeEliminator.Run(method);
    }

    private const long VTableOffset = 0x138;
    private const long InterfaceSlowPathAddress = 0x180320910;
    private const int InvokeDataShift = 4; // sizeof(VirtualInvokeData) == 16

    private record struct Match(
        MethodAnalysisContext Resolved,
        Instruction InvokeDataPhi,
        Block Merge,
        Instruction SlowCall,
        LocalVariable KlassLocal);

    // The lifter preserves every argument register on unknown calls. These helpers
    // have fixed native signatures; a fourth register carried from a prior lookup
    // (for example, its MethodInfo pointer) is not a use by a three-argument helper.
    private static void TrimKnownHelperArguments(ISILControlFlowGraph cfg)
    {
        foreach (var call in cfg.Instructions.Where(i => i.IsCall))
        {
            var args = call.Operands[0] switch
            {
                Immediate { Value: InterfaceSlowPathAddress } => 3,
                Immediate { Value: 0x180002BF0 or 0x18001C7A0 } => 2, // Slot-only virtual invoke and ES3Reader.Read<PhysicMaterial> thunk.
                StringLiteral { Value: "il2cpp_codegen_initialize_runtime_metadata" or "il2cpp_codegen_initialize_method" } => 1,
                StringLiteral { Value: "il2cpp_vm_array_new_specific" or "il2cpp_vm_object_is_inst" } => 2,
                StringLiteral { Value: "InternalCalls_Resolve" } => 1,
                _ => -1,
            };
            if (args < 0)
                continue;
            var end = args + (call.OpCode == OpCode.Call ? 2 : 1);
            for (var index = call.Operands.Count - 1; index >= end; index--)
                call.RemoveOperandAt(index);
        }
    }

    private static Match? MatchDispatch(Instruction dispatch, Dictionary<LocalVariable, Instruction> definitions, Dictionary<Instruction, Block> homeBlock)
    {
        // the call target loads VirtualInvokeData::methodPtr, separately or folded in
        var targetLoad = dispatch.Operands[0] switch
        {
            MemoryOperand folded => folded,
            LocalVariable target when ChaseCopies(definitions, target) is { OpCode: OpCode.Move, Operands: [_, MemoryOperand loaded] } => loaded,
            _ => default(MemoryOperand?)
        };

        if (targetLoad is not { Index: null, Scale: 0, Addend: 0, Base: LocalVariable invokeData })
            return null;

        if (ChaseCopies(definitions, invokeData) is not { OpCode: OpCode.Phi, Operands: [_, LocalVariable first, LocalVariable second] } phi)
            return null;

        var firstDefinition = ChaseCopies(definitions, first);
        var secondDefinition = ChaseCopies(definitions, second);

        var slowCall = firstDefinition is { OpCode: OpCode.Call }
            ? firstDefinition
            : secondDefinition is { OpCode: OpCode.Call } ? secondDefinition : null;
        var vtableEntry = ReferenceEquals(slowCall, firstDefinition) ? secondDefinition : firstDefinition;

        // slow path is GetInterfaceInvokeDataFromVTableSlowPath(obj, interface, slot), never resolved
        if (slowCall is not { Operands: [Immediate, _, LocalVariable slowReceiver, LocalVariable interfaceArg, LocalVariable slotArg, ..] })
            return null;

        var declaringInterface = ResolveInterfaceArgument(interfaceArg, definitions);
        if (declaringInterface is not (GenericInstanceTypeAnalysisContext { GenericType.IsInterface: true } or { IsInterface: true }))
            return null;

        if (ChaseCopies(definitions, slotArg) is not { OpCode: OpCode.Move, Operands: [_, Immediate slotImmediate] }
            || slotImmediate.Value is < 0 or > ushort.MaxValue)
            return null;

        var slot = (int)slotImmediate.Value;

        // fast path computes klass + vtableOffset + ((entryOffset + slot) << 4) (the +slot folds away for slot 0)
        if (MatchVTableEntryChain(definitions, vtableEntry, slot) is not { } entry
            || MetadataResolver.ChaseCopies(definitions, slowReceiver) is not { } receiver
            || !ReferenceEquals(receiver, MetadataResolver.ChaseCopies(definitions, entry.Receiver)))
            return null;

        if (ResolveInterfaceSlot(declaringInterface, slot) is not { } resolved)
            return null;

        if (!homeBlock.TryGetValue(phi, out var merge))
            return null;

        return new Match(resolved, phi, merge, slowCall, entry.Klass);
    }

    private static TypeAnalysisContext? ResolveInterfaceArgument(LocalVariable argument, Dictionary<LocalVariable, Instruction> definitions)
    {
        // Class init guard removal can leave a one-input phi on the interface argument.
        var visited = new HashSet<LocalVariable>();
        while (MetadataResolver.ChaseCopies(definitions, argument) is LocalVariable source && visited.Add(source))
        {
            if (Definition(definitions, source) is not { OpCode: OpCode.Phi, Operands: [_, LocalVariable input] })
                return ExactTypeCastRecovery.ChaseMoves(source, definitions) is TypeAnalysisContext metadata
                    ? KeyFunctionRecovery.ResolveClassMetadata(metadata, definitions)
                    : null;
            argument = input;
        }
        return null;
    }

    private static (LocalVariable Klass, LocalVariable Receiver)? MatchVTableEntryChain(Dictionary<LocalVariable, Instruction> definitions, Instruction? vtableEntry, int slot)
    {
        if (vtableEntry is not { OpCode: OpCode.Add, Operands: [_, LocalVariable addLeft, LocalVariable addRight] })
            return null;

        var (klassCandidate, sum) = ChaseCopies(definitions, addRight) is { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Index: null, Scale: 0, Addend: 0 }] }
            ? (addRight, addLeft)
            : (addLeft, addRight);

        if (ChaseCopies(definitions, klassCandidate) is not { OpCode: OpCode.Move, Operands: [LocalVariable klassLocal,
                MemoryOperand { Index: null, Scale: 0, Addend: 0, Base: LocalVariable receiver }] })
            return null;

        if (ChaseCopies(definitions, sum) is not { OpCode: OpCode.Add, Operands: [_, LocalVariable shifted, Immediate { Value: VTableOffset }] })
            return null;

        if (ChaseCopies(definitions, shifted) is not { OpCode: OpCode.ShiftLeft, Operands: [_, LocalVariable index, Immediate { Value: InvokeDataShift }] })
            return null;

        var entryOffset = ChaseCopies(definitions, index);

        if (entryOffset is { OpCode: OpCode.Add, Operands: [_, LocalVariable beforeSlot, Immediate slotAddend] })
        {
            if (slotAddend.Value != slot)
                return null;

            entryOffset = ChaseCopies(definitions, beforeSlot);
        }
        else if (slot != 0)
            return null;

        if (entryOffset is not { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Base: not null }] })
            return null;

        return (klassLocal, receiver);
    }

    private static Instruction? Definition(Dictionary<LocalVariable, Instruction> definitions, LocalVariable local)
        => definitions.TryGetValue(local, out var definition) ? definition : null;

    private static Instruction? ChaseCopies(Dictionary<LocalVariable, Instruction> definitions, LocalVariable local)
        => MetadataResolver.ChaseCopies(definitions, local) is LocalVariable source ? Definition(definitions, source) : null;

    internal static MethodAnalysisContext? ResolveInterfaceSlot(TypeAnalysisContext declaringInterface, int slot)
    {
        if (declaringInterface is GenericInstanceTypeAnalysisContext genericInstance)
        {
            var baseMethod = genericInstance.GenericType.Methods.FirstOrDefault(m => m.Definition?.slot == slot);
            return baseMethod == null ? null : new ConcreteGenericMethodAnalysisContext(baseMethod, genericInstance.GenericArguments, []);
        }

        return declaringInterface.Methods.FirstOrDefault(m => m.Definition?.slot == slot);
    }

    private static void ResolveInvokeDataArguments(MethodAnalysisContext method, Instruction dispatch, Match match, Dictionary<LocalVariable, Instruction> definitions)
    {
        var resolved = match.Resolved;
        // name [phi+8] as the hidden MethodInfo param, like ResolveVirtualCalls. A tail call's target
        // register doubles as an argument slot, so a stale [phi] load can turn up as an argument too,
        // and gets a placeholder so the VirtualInvokeData pointer still dies.
        var assembly = resolved.DeclaringType?.DeclaringAssembly ?? method.DeclaringType?.DeclaringAssembly;
        var firstExtra = (resolved.IsVoid ? 1 : 2) + (resolved.IsStatic ? 0 : 1) + resolved.Parameters.Count;
        for (var i = firstExtra; i < dispatch.Operands.Count; i++)
        {
            if (dispatch.Operands[i] is not LocalVariable argument
                || ChaseCopies(definitions, argument) is not { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Index: null, Scale: 0, Base: LocalVariable loadBase } load] }
                || !ReferenceEquals(ChaseCopies(definitions, loadBase), match.InvokeDataPhi))
                continue;

            if (load.Addend == 8 && assembly != null)
                dispatch.SetOperand(i, new RuntimeMethodInfoAnalysisContext(resolved, assembly));
            else if (load.Addend == 0)
                dispatch.SetOperand(i, new Immediate(0));
        }
    }

    // Bailing here is fine, it just leaves the (already resolved) call with dead lookup around it
    private static void TryExciseLookup(ISILControlFlowGraph cfg, Match match, Dictionary<LocalVariable, Instruction> definitions, Dictionary<Instruction, Block> homeBlock)
    {
        var merge = match.Merge;
        if (match.SlowCall.Operands[0] is not Immediate { Value: InterfaceSlowPathAddress }
            || !homeBlock.TryGetValue(match.SlowCall, out var slowBlock))
            return;

        if (Definition(definitions, match.KlassLocal) is not { } klassDefinition
            || !homeBlock.TryGetValue(klassDefinition, out var head) || head == merge)
            return;

        if (!TryCollectRegion(cfg, head, merge, out var region) || !region.Contains(slowBlock))
            return;

        if (!RegionIsSideEffectFree(region, match.SlowCall) || AnyValueEscapes(cfg, region, merge))
            return;

        if (!MergePhisAreDead(cfg, merge, out var removable, out var unusedArguments))
            return;

        foreach (var (call, end) in unusedArguments)
            for (var i = call.Operands.Count - 1; i >= end; i--)
                call.RemoveOperandAt(i);

        foreach (var instruction in removable)
        {
            instruction.OpCode = OpCode.Nop;
            instruction.SetOperands();
        }

        foreach (var successor in head.Successors)
            successor.Predecessors.Remove(head);
        head.Successors.Clear();
        head.Successors.Add(merge);

        var terminator = head.Instructions[^1];
        if (terminator.OpCode is OpCode.Jump or OpCode.ConditionalJump)
        {
            terminator.OpCode = OpCode.Jump;
            terminator.SetOperands(merge);
        }
        else
            head.AddInstruction(new Instruction(-1, OpCode.Jump, merge));

        head.CalculateBlockType();

        merge.Predecessors.RemoveAll(region.Contains);
        merge.Predecessors.Add(head);

        foreach (var block in region)
        {
            foreach (var successor in block.Successors)
                successor.Predecessors.Remove(block);
            foreach (var predecessor in block.Predecessors)
                predecessor.Successors.Remove(block);

            block.Successors.Clear();
            block.Predecessors.Clear();
            cfg.Blocks.Remove(block);
        }
    }

    // The region has to be closed, so nothing else may enter or leave it
    private static bool TryCollectRegion(ISILControlFlowGraph cfg, Block head, Block merge, out HashSet<Block> region)
    {
        region = [];

        var queue = new Queue<Block>(merge.Predecessors);

        while (queue.Count > 0)
        {
            var block = queue.Dequeue();

            if (block == head)
                continue;

            if (block == merge || block == cfg.EntryBlock || block == cfg.ExitBlock || region.Count > 64)
                return false;

            if (!region.Add(block))
                continue;

            foreach (var predecessor in block.Predecessors)
                queue.Enqueue(predecessor);
        }

        if (region.Count == 0)
            return false;

        var collected = region;
        foreach (var block in collected)
        {
            if (block.Predecessors.Any(p => p != head && !collected.Contains(p)))
                return false;
            if (block.Successors.Any(s => s != merge && !collected.Contains(s)))
                return false;
        }

        // we rewrite the head's terminator, so it can't branch anywhere else
        return head.Successors.All(s => s == merge || collected.Contains(s));
    }

    private static bool RegionIsSideEffectFree(HashSet<Block> region, Instruction slowCall)
    {
        foreach (var block in region)
        {
            foreach (var instruction in block.Instructions)
            {
                if (ReferenceEquals(instruction, slowCall))
                    continue;

                var harmless = instruction.OpCode switch
                {
                    OpCode.Nop or OpCode.Jump or OpCode.ConditionalJump or OpCode.Phi => true,
                    OpCode.Move or OpCode.Add or OpCode.Subtract or OpCode.Multiply or OpCode.Divide or OpCode.Modulo
                        or OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.And or OpCode.Or or OpCode.Xor
                        or OpCode.Not or OpCode.Negate
                        or (>= OpCode.CheckEqual and <= OpCode.CheckLessOrEqual)
                        => instruction.Destination is LocalVariable,
                    _ => false,
                };

                if (!harmless)
                    return false;
            }
        }

        return true;
    }

    // Merge phis are exempt, their deadness gets checked separately
    private static bool AnyValueEscapes(ISILControlFlowGraph cfg, HashSet<Block> region, Block merge)
    {
        var regionDefs = new HashSet<LocalVariable>();
        foreach (var block in region)
            foreach (var instruction in block.Instructions)
                if (instruction.Destination is LocalVariable destination)
                    regionDefs.Add(destination);

        foreach (var block in cfg.Blocks)
        {
            if (region.Contains(block))
                continue;

            foreach (var instruction in block.Instructions)
            {
                if (instruction.OpCode == OpCode.Phi && block == merge)
                    continue;

                if (Uses(instruction, regionDefs))
                    return true;
            }
        }

        return false;
    }

    // They may only feed dead loads off the VirtualInvokeData pointer, possibly through SSA copies.
    private static bool MergePhisAreDead(ISILControlFlowGraph cfg, Block merge, out List<Instruction> removable,
        out Dictionary<Instruction, int> unusedArguments)
    {
        removable = [];
        unusedArguments = [];
        var toTrim = unusedArguments;

        var useSites = new Dictionary<LocalVariable, List<Instruction>>();
        foreach (var block in cfg.Blocks)
        {
            foreach (var instruction in block.Instructions)
            {
                foreach (var used in UsedLocals(instruction))
                {
                    if (!useSites.TryGetValue(used, out var sites))
                        useSites[used] = sites = [];
                    sites.Add(instruction);
                }
            }
        }

        var toRemove = new HashSet<Instruction>();
        foreach (var phi in merge.Instructions)
        {
            if (phi.OpCode != OpCode.Phi)
                continue;

            if (phi.Operands[0] is not LocalVariable phiDest)
                return false;

            if (!OnlyDeadLoadsAndCopies(phiDest, isPointer: true))
                return false;

            toRemove.Add(phi);
        }

        removable.AddRange(toRemove);
        return true;

        bool OnlyDeadLoadsAndCopies(LocalVariable local, bool isPointer)
        {
            if (!useSites.TryGetValue(local, out var uses))
                return true;

            foreach (var use in uses)
            {
                // Volatile registers may be carried across a loop as phantom raw
                // operands. A call with a resolved signature has no such arguments
                // after its managed receiver and parameters.
                if (use.IsCall && use.Operands[0] is MethodAnalysisContext callee)
                {
                    var firstUnused = (use.OpCode == OpCode.Call ? 2 : 1)
                                      + (callee.IsStatic ? 0 : 1) + callee.Parameters.Count;
                    if (firstUnused < use.Operands.Count && !UsedLocals(use, firstUnused).Contains(local))
                    {
                        toTrim[use] = firstUnused;
                        continue;
                    }
                }

                if (use is { OpCode: OpCode.Phi, Destination: LocalVariable merged })
                {
                    if (toRemove.Add(use) && !OnlyDeadLoadsAndCopies(merged, isPointer: false))
                        return false;
                    continue;
                }

                if (use is not { OpCode: OpCode.Move, Operands: [LocalVariable dest, var source] })
                    return false;

                var isCopy = ReferenceEquals(local, source);
                if (!isCopy && (!isPointer || source is not MemoryOperand { Index: null, Scale: 0, Addend: 0 or 8 } load
                                           || !ReferenceEquals(load.Base, local)))
                    return false;

                if (toRemove.Add(use) && !OnlyDeadLoadsAndCopies(dest, isPointer && isCopy))
                    return false;
            }
            return true;
        }
    }

    private static bool Uses(Instruction instruction, HashSet<LocalVariable> candidates)
        => UsedLocals(instruction).Any(candidates.Contains);

    private static IEnumerable<LocalVariable> UsedLocals(Instruction instruction, int end = int.MaxValue)
    {
        for (var i = 0; i < instruction.Operands.Count && i < end; i++)
        {
            if (ReferenceEquals(instruction.Operands[i], instruction.Destination))
                continue;

            switch (instruction.Operands[i])
            {
                case LocalVariable local:
                    yield return local;
                    break;
                case AddressOf { Target: LocalVariable addressed }:
                    yield return addressed;
                    break;
                case MemoryOperand memory:
                    if (memory.Base is LocalVariable baseLocal)
                        yield return baseLocal;
                    if (memory.Index is LocalVariable indexLocal)
                        yield return indexLocal;
                    break;
                case FieldReference { Field.IsStatic: false, Local: { } fieldReceiver }:
                    yield return fieldReceiver;
                    break;
                case ArrayLength length:
                    yield return length.Array;
                    break;
                case ArrayAccess array:
                    yield return array.Array;
                    if (array.Index is LocalVariable index)
                        yield return index;
                    break;
                case AddressOf { Target: FieldReference { Field.IsStatic: false, Local: { } addressedField } }:
                    yield return addressedField;
                    break;
                case AddressOf { Target: ArrayAccess addressedArray }:
                    yield return addressedArray.Array;
                    if (addressedArray.Index is LocalVariable addressedIndex)
                        yield return addressedIndex;
                    break;
            }
        }
    }
}
