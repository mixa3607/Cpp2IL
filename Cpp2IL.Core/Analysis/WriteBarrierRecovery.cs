using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Extensions;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// Removes inlined incremental-GC write barriers.
public static class WriteBarrierRecovery
{
    private static readonly ConcurrentDictionary<ApplicationAnalysisContext, ulong> FlagAddressCache = new();

    // Region blocks may also rejoin the guard's untaken arm one or more blocks later instead of
    // jumping straight back to it, so the blocks they hand control to are recorded separately.
    private record Candidate(Block Guard, Block Entry, Block Merge, HashSet<Block> Region, HashSet<Block> Continuations);

    public static void Run(MethodAnalysisContext method)
    {
        var flagAddress = FlagAddressCache.GetOrAdd(method.AppContext, FindBarrierFlagAddress);
        if (flagAddress == 0)
            return;

        var cfg = method.ControlFlowGraph!;

        var definitions = new Dictionary<LocalVariable, ISIL.Instruction>();
        foreach (var instruction in cfg.Instructions)
            if (instruction.Destination is LocalVariable defined)
                definitions[defined] = instruction;

        // collect every guarded barrier region first, as barriers can share their card-marking tail blocks
        var candidates = new List<Candidate>();

        foreach (var guard in cfg.Blocks.ToList())
        {
            if (!IsBarrierGuard(guard, flagAddress, definitions))
                continue;

            var first = guard.Successors[0];
            var second = guard.Successors[1];

            var candidate = TryCollectRegion(cfg, guard, first, second, definitions)
                            ?? TryCollectRegion(cfg, guard, second, first, definitions);

            if (candidate != null)
                candidates.Add(candidate);
        }

        if (candidates.Count == 0)
            return;

        bool droppedAny;
        do
        {
            droppedAny = false;
            var union = new HashSet<Block>(candidates.SelectMany(c => c.Region));
            var guards = new HashSet<Block>(candidates.Select(c => c.Guard));
            var merges = new HashSet<Block>(candidates.Select(c => c.Merge));

            for (var i = candidates.Count - 1; i >= 0; i--)
            {
                var candidate = candidates[i];

                var valid = !union.Contains(candidate.Merge)
                    && candidate.Continuations.All(block => !union.Contains(block) && !guards.Contains(block))
                    && candidate.Region.All(block =>
                        block.Predecessors.All(predecessor => guards.Contains(predecessor) || union.Contains(predecessor))
                        && block.Successors.All(successor => union.Contains(successor) || merges.Contains(successor)
                            || candidate.Continuations.Contains(successor)
                            || (successor == cfg.ExitBlock && EndsInReturn(block))));

                if (valid)
                    continue;

                candidates.RemoveAt(i);
                droppedAny = true;
            }
        } while (droppedAny && candidates.Count > 0);

        if (candidates.Count == 0)
            return;

        Excise(cfg, candidates);
        DeadCodeEliminator.EliminateDeadRegisters(cfg);
    }

    private static void Excise(ISILControlFlowGraph cfg, List<Candidate> candidates)
    {
        var union = new HashSet<Block>(candidates.SelectMany(c => c.Region));

        // 1. Repair every join the regions feed. A barrier can hand control back to the guard's
        // untaken arm and continue from there, so the phi to fix is not always the guard's merge.
        var repaired = new HashSet<Block>();
        foreach (var block in union)
        {
            foreach (var successor in block.Successors)
            {
                if (union.Contains(successor) || !repaired.Add(successor))
                    continue;

                for (var i = successor.Predecessors.Count - 1; i >= 0; i--)
                {
                    if (!union.Contains(successor.Predecessors[i]))
                        continue;

                    foreach (var phi in successor.Instructions)
                        if (phi.OpCode == OpCode.Phi && 1 + i < phi.Operands.Count)
                            CollapsePhi(phi, i);

                    successor.Predecessors.RemoveAt(i);
                }
            }
        }

        // 2. Fold each guard so it goes straight to its merge.
        foreach (var (guard, entry, merge, _, _) in candidates)
        {
            guard.Successors.Remove(entry);
            entry.Predecessors.Remove(guard);

            var terminator = guard.Instructions[^1];
            terminator.OpCode = OpCode.Jump;
            terminator.SetOperands(merge);
            guard.CalculateBlockType();
        }

        // 3. Delete the regions.
        foreach (var block in union)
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

    // A phi left with a single incoming arm is just a copy, and SSA assumes a join has at least two.
    private static void CollapsePhi(ISIL.Instruction phi, int predecessorIndex)
    {
        phi.RemoveOperandAt(1 + predecessorIndex);

        if (phi.Operands is not [var destination, var onlyInput])
            return;

        phi.OpCode = OpCode.Move;
        phi.SetOperands(destination, onlyInput);
    }

    private static ulong FindBarrierFlagAddress(ApplicationAnalysisContext appContext)
    {
        var barrier = appContext.GetOrCreateKeyFunctionAddresses().il2cpp_codegen_write_barrier;

        if (barrier == 0 || appContext.InstructionSet is not X86InstructionSet)
            return 0;

        try
        {
            foreach (var instruction in X86Utils.GetMethodBodyAtVirtAddressNew(barrier, false, appContext))
            {
                if (instruction is { Mnemonic: Iced.Intel.Mnemonic.Cmp, Op0Kind: Iced.Intel.OpKind.Memory }
                    && instruction.MemoryIndex == Iced.Intel.Register.None
                    && instruction.MemoryBase is Iced.Intel.Register.None or Iced.Intel.Register.RIP
                    && instruction.GetOpKind(1).IsImmediate()
                    && instruction.GetImmediate(1) == 0)
                    return instruction.IsIPRelativeMemoryOperand ? instruction.IPRelativeMemoryAddress : instruction.MemoryDisplacement64;
            }
        }
        catch
        {
            // unreadable body, just don't strip anything
        }

        return 0;
    }

    private static bool IsBarrierGuard(Block block, ulong flagAddress, Dictionary<LocalVariable, ISIL.Instruction> definitions)
    {
        if (block.BlockType != BlockType.TwoWay || block.Successors.Count != 2
            || block.Instructions.Count == 0 || block.Instructions[^1].OpCode != OpCode.ConditionalJump)
            return false;

        if (block.Instructions[^1].Operands is not [_, LocalVariable condition])
            return false;

        return IsFlagCondition(condition, flagAddress, definitions);
    }

    private static bool IsFlagCondition(LocalVariable condition, ulong flagAddress, Dictionary<LocalVariable, ISIL.Instruction> definitions) =>
        AllPathsReach(condition, definitions, (_, definition)
            => definition is { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual } compare
               && compare.Operands.Skip(1).Any(o => IsFlagValue(o, flagAddress, definitions)));

    private static bool IsFlagValue(IOperand operand, ulong flagAddress, Dictionary<LocalVariable, ISIL.Instruction> definitions) =>
        AllPathsReach(operand, definitions, (op, _) => op is MemoryOperand { IsConstant: true } memory && (ulong)memory.Addend == flagAddress);

    // Every value flowing into the guard's condition must bottom out in an accepted definition. A
    // reference store inside a loop has its flag load hoisted out of the loop, so the value the guard
    // tests is a loop-header phi whose back edge comes from a phi at the end of the barrier region,
    // which itself takes the hoisted value back. Such a cycle is not a failure: it only means the
    // value's provenance is one of the non-cyclic leaves, so a back edge to a local still being
    // resolved counts as accepted (its arms are checked once, at the first visit).
    private static bool AllPathsReach(IOperand operand, Dictionary<LocalVariable, ISIL.Instruction> definitions, System.Func<IOperand, ISIL.Instruction?, bool> accept)
    {
        var visited = new HashSet<LocalVariable>();
        var memo = new Dictionary<LocalVariable, bool>();
        var memoIsSafe = new HashSet<LocalVariable>();
        var sawLeaf = false;
        var backEdges = 0;

        return Walk(operand) && sawLeaf;

        bool Walk(IOperand current)
        {
            if (current is not LocalVariable local)
            {
                sawLeaf = true;
                return accept(current, null);
            }

            if (memoIsSafe.Contains(local))
                return memo[local];

            if (!visited.Add(local))
            {
                backEdges++;
                return true; // a back edge into the phi cycle being walked
            }

            var edgesBefore = backEdges;
            bool result;

            if (memo.Count > 64 || !definitions.TryGetValue(local, out var definition))
                result = false;
            else
            {
                switch (definition)
                {
                    case { OpCode: OpCode.Move or OpCode.Not, Operands: [_, { } source] }:
                        result = Walk(source);
                        break;
                    case { OpCode: OpCode.Phi }:
                        result = true;
                        foreach (var input in definition.Operands.Skip(1))
                        {
                            if (!Walk(input))
                            {
                                result = false;
                                break;
                            }
                        }

                        break;
                    default:
                        result = accept(local, definition);
                        if (result)
                            sawLeaf = true; // an accepted definition is itself a leaf
                        break;
                }
            }

            visited.Remove(local);
            memo[local] = result;

            // A result reached through a back edge rests on an optimistic assumption about the value
            // flowing around the loop, so it cannot be reused from a sibling path.
            if (backEdges == edgesBefore)
                memoIsSafe.Add(local);

            return result;
        }
    }

    private static Candidate? TryCollectRegion(ISILControlFlowGraph cfg, Block guard, Block barrierEntry, Block merge, Dictionary<LocalVariable, ISIL.Instruction> definitions)
    {
        if (merge == cfg.EntryBlock || merge == cfg.ExitBlock || barrierEntry == merge || barrierEntry == guard)
            return null;

        var region = new HashSet<Block>();
        var continuations = new HashSet<Block>();
        var sawReturnTail = false;
        var sawBitmapStore = false;
        var sawPageShift = false;
        var reconverges = false;

        // Blocks the barrier can reach. A block in here that some other path can also enter is shared
        // with the untaken arm: the barrier hands control to it, but it is post-barrier code and must
        // not be deleted. A property getter's `if (field != null) goto reload` merges into exactly
        // such a block, so the region has to end before it and continue there instead.
        var reachable = new HashSet<Block>();
        var pending = new Queue<Block>();
        pending.Enqueue(barrierEntry);

        while (pending.Count > 0 && reachable.Count < 256)
        {
            var block = pending.Dequeue();
            if (block == merge || block == guard || block == cfg.EntryBlock || block == cfg.ExitBlock
                || !reachable.Add(block))
                continue;

            foreach (var successor in block.Successors)
                pending.Enqueue(successor);
        }

        var shared = new HashSet<Block>(reachable.Where(block =>
            block.Predecessors.Any(predecessor => predecessor != guard && predecessor != merge && !reachable.Contains(predecessor))));

        // Where the untaken arm leads. A barrier arm is allowed to rejoin it one or more blocks
        // further on instead of jumping straight back to the guard, so anything reachable from the
        // merge without passing back through the guard or the barrier entry is post-barrier code.
        var afterMerge = new HashSet<Block>();
        var reach = new Queue<Block>();
        reach.Enqueue(merge);

        while (reach.Count > 0 && afterMerge.Count < 256)
        {
            var block = reach.Dequeue();
            if (block == guard || block == barrierEntry || block == cfg.EntryBlock || block == cfg.ExitBlock
                || !afterMerge.Add(block))
                continue;

            foreach (var successor in block.Successors)
                reach.Enqueue(successor);
        }

        var queue = new Queue<Block>();
        queue.Enqueue(barrierEntry);

        while (queue.Count > 0)
        {
            var block = queue.Dequeue();

            if (block == merge)
            {
                reconverges = true;
                continue;
            }

            if (block == cfg.EntryBlock || block == cfg.ExitBlock || block == guard)
                return null;

            if (shared.Contains(block))
            {
                continuations.Add(block);
                reconverges = true;
                continue;
            }

            if (!region.Add(block))
                continue;

            if (EndsInReturn(block))
            {
                if (!EndsInReturn(merge) || !TailBlockMatchesMerge(block, merge, guard, cfg, definitions))
                    return null;

                sawReturnTail = true;
                continue;
            }

            foreach (var instruction in block.Instructions)
            {
                if (!IsBarrierInstruction(instruction, ref sawBitmapStore, ref sawPageShift))
                    return null;
            }

            foreach (var successor in block.Successors)
            {
                if (successor == merge)
                {
                    reconverges = true;
                    continue;
                }

                if (region.Contains(successor))
                    continue;

                if (afterMerge.Contains(successor))
                {
                    // The region rejoins the untaken arm's continuation instead of the merge itself.
                    continuations.Add(successor);
                    reconverges = true;
                    continue;
                }

                queue.Enqueue(successor);
            }
        }

        // If the region doesn't contain the card-marking math (page shift + bitmap store), it's not a barrier.
        if ((!reconverges && !sawReturnTail) || !sawBitmapStore || !sawPageShift)
            return null;

        return new Candidate(guard, barrierEntry, merge, region, continuations);
    }

    private static bool EndsInReturn(Block block) 
        => block.Instructions.Count > 0 && block.Instructions[^1].OpCode == OpCode.Return;

    private static bool TailBlockMatchesMerge(Block tail, Block merge, Block guard, ISILControlFlowGraph cfg, Dictionary<LocalVariable, ISIL.Instruction> definitions)
    {
        var tailInstructions = tail.Instructions.Where(i => i.OpCode != OpCode.Nop).ToList();
        var mergeInstructions = merge.Instructions.Where(i => i.OpCode is not (OpCode.Nop or OpCode.Phi)).ToList();
        var reloads = CollectStoredReloads(guard, cfg);

        // The return tail can repeat barrier bookkeeping that the untaken arm does not need. The most
        // common case is a reload of the very slot the store before the branch just wrote - a field
        // setter that returns the value it stored reads the field back after the card marking - so a
        // reload of that slot stands for the stored value. A barrier tail may also repeat arithmetic
        // the merge arm folded away, so allow the prefix to be any run of barrier instructions.
        for (var start = 0; start < tailInstructions.Count; start++)
        {
            if (start > 0)
            {
                var bitmapStore = false;
                var pageShift = false;

                if (!IsBarrierInstruction(tailInstructions[start - 1], ref bitmapStore, ref pageShift))
                    return false;
            }

            if (TailInstructionsMatch(tailInstructions, start, mergeInstructions, reloads, merge, guard, definitions))
                return true;
        }

        return false;
    }

    private static bool TailInstructionsMatch(List<ISIL.Instruction> tailInstructions, int start, List<ISIL.Instruction> mergeInstructions,
        Dictionary<(IOperand?, long, IOperand?, int), IOperand> reloads, Block merge, Block guard,
        Dictionary<LocalVariable, ISIL.Instruction> definitions)
    {
        if (tailInstructions.Count - start != mergeInstructions.Count)
            return false;

        for (var i = 0; i < mergeInstructions.Count; i++)
        {
            var a = tailInstructions[start + i];
            var b = mergeInstructions[i];

            if (a.OpCode != b.OpCode || a.Operands.Count != b.Operands.Count)
                return false;

            for (var j = 0; j < a.Operands.Count; j++)
            {
                if (!EquivalentOperands(a.Operands[j], b.Operands[j], reloads, merge, guard, definitions))
                    return false;
            }
        }

        return true;
    }

    // A slot written exactly once in the whole method is still holding that value when it is read
    // back later, whatever ran in between.
    private static Dictionary<(IOperand?, long, IOperand?, int), IOperand> CollectStoredReloads(Block guard, ISILControlFlowGraph cfg)
    {
        var reloads = new Dictionary<(IOperand?, long, IOperand?, int), IOperand>();
        var writes = new Dictionary<(IOperand?, long, IOperand?, int), int>();

        foreach (var instruction in cfg.Instructions)
        {
            if (instruction.OpCode != OpCode.Move || instruction.Destination is not MemoryOperand slot)
                continue;

            var key = MemorySlot(slot);
            writes[key] = writes.TryGetValue(key, out var count) ? count + 1 : 1;
        }

        if (writes.Count == 0)
            return reloads;

        foreach (var instruction in guard.Instructions)
        {
            if (instruction.OpCode != OpCode.Move
                || instruction.Destination is not MemoryOperand slot
                || instruction.Operands is not [_, { } source])
                continue;

            var key = MemorySlot(slot);
            if (writes[key] == 1)
                reloads[key] = source;
        }

        return reloads;
    }

    private static (IOperand?, long, IOperand?, int) MemorySlot(MemoryOperand operand) => (operand.Base, operand.Addend, operand.Index, operand.Scale);

    private static bool EquivalentOperands(IOperand tailOperand, IOperand mergeOperand, Dictionary<(IOperand?, long, IOperand?, int), IOperand> reloads,
        Block merge, Block guard, Dictionary<LocalVariable, ISIL.Instruction> definitions)
    {
        var a = ResolveValue(tailOperand, definitions, reloads);
        var b = ResolveMergePhi(ResolveValue(mergeOperand, definitions, null), merge, guard, definitions);

        return (a, b) switch
        {
            (LocalVariable la, LocalVariable lb) => ReferenceEquals(la, lb),
            (Immediate ia, Immediate ib) => ia.Value == ib.Value,
            (StringLiteral sa, StringLiteral sb) => sa.Value == sb.Value,
            (MemoryOperand ma, MemoryOperand mb) => ma.Addend == mb.Addend && ma.Scale == mb.Scale
                && EquivalentNullable(ma.Base, mb.Base, reloads, merge, guard, definitions)
                && EquivalentNullable(ma.Index, mb.Index, reloads, merge, guard, definitions),
            _ => ReferenceEquals(a, b),
        };
    }

    private static bool EquivalentNullable(IOperand? a, IOperand? b, Dictionary<(IOperand?, long, IOperand?, int), IOperand> reloads,
        Block merge, Block guard, Dictionary<LocalVariable, ISIL.Instruction> definitions)
        => a == null ? b == null : b != null && EquivalentOperands(a, b, reloads, merge, guard, definitions);

    private static IOperand ResolveMergePhi(IOperand operand, Block merge, Block guard, Dictionary<LocalVariable, ISIL.Instruction> definitions)
    {
        if (operand is not LocalVariable local
            || !definitions.TryGetValue(local, out var definition)
            || definition.OpCode != OpCode.Phi
            || !merge.Instructions.Contains(definition))
            return operand;

        var guardEdge = merge.Predecessors.IndexOf(guard);
        if (guardEdge < 0 || 1 + guardEdge >= definition.Operands.Count)
            return operand;

        return ChaseCopies(definition.Operands[1 + guardEdge], definitions);
    }

    private static IOperand ChaseCopies(IOperand operand, Dictionary<LocalVariable, ISIL.Instruction> definitions)
    {
        var hops = 0;

        while (hops++ < 8 && operand is LocalVariable local
            && definitions.TryGetValue(local, out var definition)
            && definition is { OpCode: OpCode.Move, Operands: [_, LocalVariable inner] })
            operand = inner;

        return operand;
    }

    // Reads a copy chain as the value it was copied from, seeing through a read of a slot that can
    // only ever hold what the guard stored into it.
    private static IOperand ResolveValue(IOperand operand, Dictionary<LocalVariable, ISIL.Instruction> definitions,
        Dictionary<(IOperand?, long, IOperand?, int), IOperand>? reloads)
    {
        var hops = 0;

        while (hops++ < 8)
        {
            if (reloads != null && operand is MemoryOperand slot && slot.Base != null && reloads.TryGetValue(MemorySlot(slot), out var stored))
                operand = stored;
            else if (operand is LocalVariable local
                     && definitions.TryGetValue(local, out var definition)
                     && definition is { OpCode: OpCode.Move, Operands: [_, { } source] })
                operand = source;
            else
                break;
        }

        return ChaseCopies(operand, definitions);
    }

    private static bool IsBarrierInstruction(ISIL.Instruction instruction, ref bool sawBitmapStore, ref bool sawPageShift)
    {
        switch (instruction.OpCode)
        {
            case OpCode.Nop:
            case OpCode.Jump:
            case OpCode.ConditionalJump: // the interlocked retry loop
                return true;

            // the dirty-bit store into the bitmap, at a computed (register-based) address
            case OpCode.Move when instruction.Operands is [MemoryOperand { Base: LocalVariable }, ..]:
                sawBitmapStore = true;
                return true;

            case OpCode.ShiftRight or OpCode.ShiftRightUnsigned when instruction.Operands is [LocalVariable, _, Immediate { Value: 12 }]:
                sawPageShift = true;
                return true;

            case OpCode.Move:
            case OpCode.Phi:
            case OpCode.Add or OpCode.Subtract or OpCode.Multiply
                or OpCode.Divide or OpCode.DivideUnsigned or OpCode.Modulo or OpCode.ModuloUnsigned:
            case OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.ShiftRightUnsigned:
            case OpCode.And or OpCode.Or or OpCode.Xor or OpCode.Not or OpCode.BitwiseNot or OpCode.Negate:
            case var op when op.IsComparison():
                return instruction.Operands is [LocalVariable, ..]; // computes into a local, no side effects
        }

        return false;
    }
}
