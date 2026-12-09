using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using LibCpp2IL.BinaryStructures;

namespace Cpp2IL.Core.Analysis;

public static partial class StackStructRecovery
{
    private const string LaneWritesKey = "StackStructRecovery.LaneWrites";

    /// <summary>
    /// A caller builds a value-type argument on the frame before handing the callee its address:
    /// it stores the lanes through locals the lifter named for each offset, while SSA only sees
    /// the one local whose address the call uses. Those lane stores look dead, but they are the
    /// value the callee reads, so name them as fields of the struct the call receives. An `out`
    /// callee is the opposite direction - it fills the storage - so its pre-call lanes are just
    /// initialisation and stay untouched.
    /// </summary>
    internal static bool RecoverSubSlotWrites(MethodAnalysisContext method, List<SlotProducer> producers)
    {
        var cfg = method.ControlFlowGraph!;
        var pointerSize = method.AppContext.Binary.PointerSizeBytes;
        var dominators = new DominatorInfo(cfg);
        var carriers = CollectAddressCarriers(cfg);
        var changed = false;

        foreach (var producer in producers)
        {
            var (slot, offset, size, producerBlock, call, _) = producer;
            if (!call.IsCall
                || slot.Type is not { IsValueType: true } type
                || type.IsEnumType || type.Type.IsIl2CppPrimitive())
                continue;

            var argument = FindAddressedArgument(call, slot, carriers);
            if (argument < 0 || IsOutArgument(call, argument, type))
                continue;

            var callIndex = producerBlock.Instructions.IndexOf(call);
            var earlier = producers
                .Where(other => !other.Equals(producer) && other.Instruction.IsCall
                    && other.Offset < offset + size && offset < other.Offset + other.Size
                    && (other.Block == producerBlock
                        ? other.Instruction.Index < call.Index && producerBlock.Instructions.IndexOf(other.Instruction) is var i && i >= 0 && i < callIndex
                        : dominators.Dominates(other.Block, producerBlock)))
                .ToList();

            var writes = new List<(Block Block, int Index, Instruction Instruction, LocalVariable Destination, long WriteOffset, int Width, IOperand Value)>();
            foreach (var block in cfg.Blocks)
            {
                if (block != producerBlock && !dominators.Dominates(block, producerBlock))
                    continue;

                var start = 0;
                var end = block == producerBlock ? callIndex : block.Instructions.Count;
                foreach (var prior in earlier)
                {
                    if (prior.Block == block)
                    {
                        var index = block.Instructions.IndexOf(prior.Instruction);
                        if (index >= start && index < end)
                            start = index + 1;
                    }
                    else if (dominators.Dominates(block, prior.Block))
                    {
                        // Everything in this block runs before the previous occupant ended.
                        start = end;
                    }
                }

                for (var i = start; i < end; i++)
                {
                    if (block.Instructions[i] is not { OpCode: OpCode.Move, Operands: [LocalVariable destination, var value] } move
                        || StackOffsetOf(destination) is not { } writeOffset
                        || writeOffset < offset || writeOffset >= offset + size)
                        continue;

                    writes.Add((block, i, move, destination, writeOffset, MetadataResolver.NativeAccessWidth(method, move), value));
                }
            }

            if (writes.Count == 0)
                continue;

            var promotedWholeCopies = CollapsePiecewiseCopy(method, type, offset, size, slot, writes);
            changed |= promotedWholeCopies.Count > 0;

            var laneWrites = writes
                .Where(write => !promotedWholeCopies.Contains(write.Instruction)
                    && write.Instruction.OpCode == OpCode.Move && write.Instruction.Operands.Count == 2
                    && (write.Width > 0 && write.Width < size || write.WriteOffset > offset))
                .ToList();
            if (laneWrites.Count == 0)
                continue;

            var rewritten = new List<(Block Block, int Index, Instruction Instruction, LocalVariable Destination, long WriteOffset, IReadOnlyList<FieldAnalysisContext> Chain)>();
            foreach (var write in laneWrites)
            {
                var relativeOffset = write.WriteOffset - offset;
                var expected = OperandType(write.Value);
                if (expected?.FullName == type.FullName)
                    expected = null;

                if (MetadataResolver.FindFieldChainForAccess(type, relativeOffset, expected) is not { } chain)
                    continue;

                var field = chain[^1];
                var fieldSize = field.FieldType.IsValueType
                    ? GenericInstanceFieldLayout.ValueTypeSize(field.FieldType, pointerSize)
                    : pointerSize;

                // A leading reference field packed with the next field in one SIMD move is still
                // that field on its own: the extra lane is not part of the value the field holds.
                var packedLeadingReference = relativeOffset == 0 && fieldSize == pointerSize
                    && !field.FieldType.IsValueType && expected?.FullName == field.FieldType.FullName
                    && write.Width > fieldSize;

                // A write into the interior of the slot can only be the field at that offset; the
                // native width may be unavailable (a synthesised instruction), so the field's own
                // size is authoritative there.
                var unknownInterior = write.Width == 0 && relativeOffset > 0;

                if (fieldSize != write.Width && !packedLeadingReference && !unknownInterior)
                    continue;

                rewritten.Add((write.Block, write.Index, write.Instruction, write.Destination, write.WriteOffset, chain));
            }

            if (rewritten.Count == 0)
                continue;

            // When the slot's only definition is itself one of the lane writes (e.g. a store to
            // offset 0 in producerBlock), any lane write in a strictly earlier block belongs to a
            // previous occupant of the reused stack address (such as a staged enumerator). Do not
            // pull the slot's zero-init back into that earlier block.
            if (CountDefinitions(cfg, slot, out var existingDef) == 1 && existingDef is { } defSite
                && rewritten.Any(write => write.Block == defSite.Block && write.Index == defSite.Index))
            {
                rewritten.RemoveAll(write => write.Block != defSite.Block && !dominators.Dominates(defSite.Block, write.Block));
            }

            if (!EnsureSlotDefined(method, dominators, slot, rewritten.Select(write => (write.Block, write.Index)).ToList()))
                continue;

            var applied = new HashSet<Instruction>();
            foreach (var write in rewritten)
            {
                if (!applied.Add(write.Instruction))
                    continue;

                if (write.Instruction.OpCode != OpCode.Move || write.Instruction.Operands.Count != 2)
                    continue;

                var relativeOffset = (int)(write.WriteOffset - offset);
                var value = write.Instruction.Operands[1];
                write.Instruction.SetOperands(new FieldReference(write.Chain, slot, relativeOffset), value);
                if (value is LocalVariable stored && stored.Type?.FullName == type.FullName)
                    stored.Type = write.Chain[^1].FieldType;
                RecordLaneWrite(method, write.Instruction, call, argument);
                changed = true;
            }
        }

        return changed;
    }

    private static Dictionary<LocalVariable, LocalVariable> CollectAddressCarriers(ISILControlFlowGraph cfg)
    {
        var addresses = new Dictionary<LocalVariable, LocalVariable>();
        var ambiguous = new HashSet<LocalVariable>();
        foreach (var instruction in cfg.Instructions)
        {
            if (instruction is not { OpCode: OpCode.Move, Operands: [LocalVariable carrier, AddressOf { Target: LocalVariable slot }] })
                continue;

            if (addresses.TryGetValue(carrier, out var existing) && existing != slot)
                ambiguous.Add(carrier);
            else
                addresses[carrier] = slot;
        }

        foreach (var carrier in ambiguous)
            addresses.Remove(carrier);

        return addresses;
    }

    private static int FindAddressedArgument(Instruction call, LocalVariable slot, Dictionary<LocalVariable, LocalVariable> carriers)
    {
        for (var i = 0; i < call.Operands.Count; i++)
            if (call.Operands[i] is AddressOf { Target: LocalVariable addressed } && addressed == slot
                || call.Operands[i] is LocalVariable carrier && carriers.TryGetValue(carrier, out var carried) && carried == slot)
                return i;

        return -1;
    }

    // `movlps [slot], xmmN` plus `movss [slot+8], z` writes a Vector3 the way a whole-struct copy
    // from memory would, with the eight-byte half as one SIMD move. Put the value back as the
    // single copy it represents, so the copied struct keeps its lanes — but only nop the +8 write
    // when it is provably `source`'s own offset-8 field, never when the caller wrote a distinct `.z`.
    private static HashSet<Instruction> CollapsePiecewiseCopy(MethodAnalysisContext method, TypeAnalysisContext type, long offset, long size,
        LocalVariable slot, List<(Block Block, int Index, Instruction Instruction, LocalVariable Destination, long WriteOffset, int Width, IOperand Value)> writes)
    {
        var promoted = new HashSet<Instruction>();
        var pointerSize = method.AppContext.Binary.PointerSizeBytes;
        if (size != 12 || GenericInstanceFieldLayout.ValueTypeSize(type, pointerSize) != 12)
            return promoted;

        var singleDefs = SingleDefinitions(method.ControlFlowGraph!);
        var syntheticZeroDefs = new List<Instruction>();
        Instruction? existingRealDef = null;
        var realDefCount = 0;
        foreach (var block in method.ControlFlowGraph!.Blocks)
        {
            foreach (var insn in block.Instructions)
            {
                if (!ReferenceEquals(insn.Destination, slot))
                    continue;
                if (insn is { Index: -1, OpCode: OpCode.Move, Operands: [_, Immediate { Value: 0 }] })
                    syntheticZeroDefs.Add(insn);
                else
                {
                    realDefCount++;
                    existingRealDef ??= insn;
                }
            }
        }
        if (realDefCount > 1)
            return promoted;

        // Iterate from the latest write backwards so duplicate staging stores pick the final copy,
        // and never promote a different instruction into `slot` when `slot` already has a real
        // definition (synthetic zero-inits inserted on an earlier pass before the source's type
        // was resolved can be replaced cleanly).
        for (var h = writes.Count - 1; h >= 0; h--)
        {
            var head = writes[h];
            if (head.WriteOffset != offset || head.Width != 8
                || head.Value is not LocalVariable source || source.Type?.FullName != type.FullName)
                continue;

            if (existingRealDef != null && !ReferenceEquals(head.Instruction, existingRealDef))
                continue;

            var tail = writes.LastOrDefault(write => ReferenceEquals(write.Block, head.Block)
                && write.WriteOffset == offset + 8 && write.Width == 4);
            Instruction? tailInstruction = tail.Instruction;
            IOperand? tailValue = tail.Value;
            var tailIndex = tail.Index;

            // An earlier pass (before an icall typed `source`) may already have turned the +8 lane
            // store into `slot.z = tailValue` and inserted a synthetic `slot = 0` before it.
            if (tailInstruction == null)
            {
                for (var k = head.Block.Instructions.Count - 1; k > head.Index; k--)
                {
                    if (head.Block.Instructions[k] is
                        {
                            OpCode: OpCode.Move,
                            Operands: [FieldReference { Offset: 8 } tailField, var fieldVal]
                        } candidateTail
                        && ReferenceEquals(tailField.Local, slot))
                    {
                        tailInstruction = candidateTail;
                        tailValue = fieldVal;
                        tailIndex = k;
                        break;
                    }
                }
            }

            if (tailInstruction == null || tailValue == null)
                continue;

            var tailIsSourceOffset8 = IsSourceOffset8Field(tailValue, source, singleDefs);
            if (tailIsSourceOffset8)
            {
                foreach (var syntheticZero in syntheticZeroDefs)
                {
                    syntheticZero.OpCode = OpCode.Nop;
                    syntheticZero.SetOperands();
                }
                head.Instruction.SetOperands(slot, source);
                tailInstruction.OpCode = OpCode.Nop;
                tailInstruction.SetOperands();
                promoted.Add(head.Instruction);
                return promoted;
            }

            // A distinct `.z` write after the 8-byte copy (`v = source; v.z = customZ`): keep the
            // whole-struct copy for `.x`/`.y` and preserve `tail` so it becomes `slot.z = customZ`.
            if (tailIndex > head.Index)
            {
                foreach (var syntheticZero in syntheticZeroDefs)
                {
                    syntheticZero.OpCode = OpCode.Nop;
                    syntheticZero.SetOperands();
                }
                head.Instruction.SetOperands(slot, source);
                promoted.Add(head.Instruction);
                return promoted;
            }
        }

        return promoted;
    }

    private static Dictionary<LocalVariable, Instruction?> SingleDefinitions(ISILControlFlowGraph cfg)
    {
        var defs = new Dictionary<LocalVariable, Instruction?>();
        foreach (var instruction in cfg.Instructions)
        {
            if (instruction.Destination is LocalVariable local)
                defs[local] = defs.ContainsKey(local) ? null : instruction;
        }
        return defs;
    }

    private static bool IsSourceOffset8Field(IOperand operand, LocalVariable source,
        Dictionary<LocalVariable, Instruction?> singleDefs)
    {
        var current = operand;
        var visited = new HashSet<LocalVariable>();
        for (var depth = 0; depth < 8; depth++)
        {
            if (current is FieldReference { Local: var fieldSource, Offset: 8 } && ReferenceEquals(fieldSource, source))
                return true;

            if (current is LocalVariable local && visited.Add(local)
                && singleDefs.TryGetValue(local, out var def)
                && def is { OpCode: OpCode.Move, Operands: [_, var inner] })
            {
                current = inner;
                continue;
            }

            return false;
        }

        return false;
    }

    // Neither SSA nor C# may read a struct that only had lanes assigned. A whole-value zero
    // definition before the first lane write gives the slot one dominating definition.
    private static bool EnsureSlotDefined(MethodAnalysisContext method, DominatorInfo dominators, LocalVariable slot,
        List<(Block Block, int Index)> writes)
    {
        var definitionCount = CountDefinitions(method.ControlFlowGraph!, slot, out var site);

        if (definitionCount == 1)
        {
            if (site is not { } existing)
                return false;

            // A lane store that is itself the slot's definition first needs a whole value, then
            // the lane becomes a field of it. Place the zero-init before the earliest lane write
            // in the same block so earlier sub-slot writes in that block still see a defined struct
            // without pulling the zero-init into an earlier block.
            if (writes.Any(write => write.Block == existing.Block && write.Index == existing.Index))
            {
                if (!writes.All(write => write.Block == existing.Block || dominators.Dominates(existing.Block, write.Block)))
                    return false;

                var initIndex = writes.Where(write => write.Block == existing.Block).Min(write => write.Index);
                existing.Block.Instructions.Insert(initIndex, new Instruction(-1, OpCode.Move, slot, new Immediate(0)));
                return true;
            }

            if (!writes.All(write => write.Block == existing.Block
                    ? existing.Index < write.Index
                    : dominators.Dominates(existing.Block, write.Block)))
                return false;

            ReplaceUndefinedCopySource(method, existing.Block.Instructions[existing.Index], slot);
            return true;
        }

        // More than one definition means this local is not single-assignment any more; leave the
        // method alone rather than add a third write.
        if (definitionCount > 1)
            return false;

        // The definition has to dominate every lane write; only then can a single zero-initialising
        // store replace it. Anything else keeps the original writes and the original broken shape.
        var anchor = writes
            .Select(write => write.Block)
            .FirstOrDefault(block => writes.All(write => write.Block == block || dominators.Dominates(block, write.Block)));
        if (anchor == null)
            return false;

        var index = writes.Where(write => write.Block == anchor).Min(write => write.Index);
        anchor.Instructions.Insert(index, new Instruction(-1, OpCode.Move, slot, new Immediate(0)));
        return true;
    }

    private static void RecordLaneWrite(MethodAnalysisContext method, Instruction write, Instruction call, int argumentIndex)
    {
        var writes = method.GetExtraData<List<(Instruction Write, Instruction Call, int ArgumentIndex)>>(LaneWritesKey);
        if (writes == null)
        {
            writes = [];
            method.PutExtraData(LaneWritesKey, writes);
        }

        writes.Add((write, call, argumentIndex));
    }

    /// <summary>
    /// Copy propagation forwards a struct temporary into the receiver of its field stores, while
    /// the callee still takes the address of the original local - the two then name different
    /// storage. Put the lane stores back on the storage the call addresses.
    /// </summary>
    internal static void RestoreLaneWriteTargets(MethodAnalysisContext method)
    {
        if (method.GetExtraData<List<(Instruction Write, Instruction Call, int ArgumentIndex)>>(LaneWritesKey) is not { Count: > 0 } writes)
            return;

        var carriers = CollectAddressCarriers(method.ControlFlowGraph!);
        foreach (var (write, call, argumentIndex) in writes)
        {
            if (write.OpCode != OpCode.Move || write.Operands.Count != 2 || write.Operands[0] is not FieldReference field)
                continue;

            var slot = AddressedSlotAt(call, argumentIndex, carriers);
            if (slot != null && !ReferenceEquals(field.Local, slot))
                field.Local = slot;
        }

        writes.Clear();
    }

    private static LocalVariable? AddressedSlotAt(Instruction call, int argumentIndex, Dictionary<LocalVariable, LocalVariable> carriers)
    {
        if (argumentIndex >= 0 && argumentIndex < call.Operands.Count)
        {
            var operand = call.Operands[argumentIndex];
            if (operand is AddressOf { Target: LocalVariable addressed })
                return addressed;
            if (operand is LocalVariable carrier && carriers.TryGetValue(carrier, out var carried))
                return carried;
        }

        return null;
    }

    private static int CountDefinitions(ISILControlFlowGraph cfg, LocalVariable slot, out (Block Block, int Index)? definition)
    {
        definition = null;
        var count = 0;
        foreach (var block in cfg.Blocks)
        {
            for (var i = 0; i < block.Instructions.Count; i++)
            {
                if (!ReferenceEquals(block.Instructions[i].Destination, slot))
                    continue;

                count++;
                definition ??= (block, i);
            }
        }

        return count;
    }

    // A whole-struct definition that only copies a value the lifter never materialised (the
    // composite XMM_TEMP of a shuffle, for one) carries no bytes of its own. Zero it instead, so
    // the copy pipeline has nothing to forward into the recovered lane writes.
    private static void ReplaceUndefinedCopySource(MethodAnalysisContext method, Instruction definition, LocalVariable slot)
    {
        if (definition is not { OpCode: OpCode.Move, Operands: [_, LocalVariable source] })
            return;

        var definitions = new Dictionary<LocalVariable, Instruction>();
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
            if (instruction.Destination is LocalVariable destination && !definitions.ContainsKey(destination))
                definitions[destination] = instruction;

        var visited = new HashSet<LocalVariable> { slot };
        while (definitions.TryGetValue(source, out var producer)
               && producer is { OpCode: OpCode.Move, Operands: [_, LocalVariable next] }
               && visited.Add(source))
            source = next;

        if (!definitions.ContainsKey(source) && !method.ParameterLocals.Contains(source)
            && !HasAddressTaken(method.ControlFlowGraph!, source))
            definition.SetOperands(slot, new Immediate(0));
    }

    private static bool HasAddressTaken(ISILControlFlowGraph cfg, LocalVariable local)
    {
        foreach (var instruction in cfg.Instructions)
            foreach (var operand in instruction.Operands)
                if (operand is AddressOf { Target: LocalVariable target } && ReferenceEquals(target, local))
                    return true;
        return false;
    }
}
