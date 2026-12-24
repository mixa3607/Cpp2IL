using System.Collections.Generic;
using System.Linq;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core;

public static partial class IlGenerator
{
    private sealed record FinallyPlan(
        List<Block> OrderedBlocks,
        HashSet<Block> TryBlocks,
        HashSet<Block> FinallyBlocks,
        Block TryEntry,
        Block FinallyEntry,
        Block AfterFinally);

    /// <summary>
    /// Attempts to recover a single-funclet, single-entry/single-exit MSVC FH4/FH3
    /// <c>try { ... } finally { ... }</c> region from <see cref="NativeEhHint"/> so that
    /// <see cref="EmitBlocks"/> can emit an ECMA-335 <see cref="CilExceptionHandlerType.Finally"/>
    /// handler with <c>leave</c> and <c>endfinally</c>.
    /// </summary>
    private static bool TryPlanFinallyRegion(
        MethodAnalysisContext context,
        ref List<Block> blocks,
        out FinallyPlan? plan)
    {
        plan = null;
        if (!context.HasNativeEhHandler || blocks.Count == 0)
            return false;

        if (context.AppContext.NativeHints?.Eh.TryGetValue(context.UnderlyingPointer, out var ehHint) != true
            || ehHint == null)
            return false;

        if (!ehHint.IsFinallyOnly || ehHint.CatchCount != 0 || ehHint.Funclets.Count != 1 || ehHint.TryRanges.Count == 0)
            return false;

        var cfg = context.ControlFlowGraph!;

        // Straight-line `using (var x = Create()) { x.Use(); }` falls directly into tryStart and
        // from tryEnd into the inlined finally without a jump. Split blocks at tryStart/tryEnd
        // boundaries (preserving exact fallthrough semantics) so the try and finally regions occupy
        // distinct basic blocks.
        var splitBoundaries = new HashSet<ulong>();
        foreach (var (lo, hi) in ehHint.TryRanges)
        {
            splitBoundaries.Add(lo);
            splitBoundaries.Add(hi);
        }
        foreach (var cont in ehHint.Continuations)
            splitBoundaries.Add(cont);
        if (SplitBlocksAtNativeBoundaries(cfg, blocks, splitBoundaries))
            blocks = OrderedBlocks(cfg);

        if (blocks.Count < 3)
            return false;
        var blockSet = new HashSet<Block>(blocks);
        var blockIps = new Dictionary<Block, ulong>(blocks.Count);
        foreach (var b in blocks)
            blockIps[b] = FirstNativeIp(b);

        // Identify all reachable blocks inside any try range of this single-funclet EH table.
        var tryBlocks = new HashSet<Block>();
        ulong primaryTryEnd = 0;
        var primaryTrySpan = 0ul;
        foreach (var (lo, hi) in ehHint.TryRanges)
        {
            var matchedAny = false;
            foreach (var b in blocks)
            {
                var ip = blockIps[b];
                if (ip != 0 && ip >= lo && ip < hi)
                {
                    tryBlocks.Add(b);
                    matchedAny = true;
                }
            }
            if (matchedAny && hi - lo > primaryTrySpan)
            {
                primaryTrySpan = hi - lo;
                primaryTryEnd = hi;
            }
        }

        if (tryBlocks.Count == 0 || primaryTryEnd == 0)
            return false;

        // Require a single entry block into tryBlocks.
        Block? tryEntry = null;
        foreach (var b in blocks)
        {
            if (!tryBlocks.Contains(b))
                continue;
            var hasOutsidePred = b == blocks[0] || b.Predecessors.Any(p => blockSet.Contains(p) && !tryBlocks.Contains(p));
            if (hasOutsidePred)
            {
                if (tryEntry != null)
                    return false;
                tryEntry = b;
            }
        }
        if (tryEntry == null)
            return false;

        // Every non-throw exit from tryBlocks must land on the same finallyEntry block,
        // and no block inside tryBlocks may directly Return, IndirectJump, or emit a terminal call
        // (which lowers to a synthetic `br` to exit outside the protected region).
        Block? finallyEntry = null;
        foreach (var b in tryBlocks)
        {
            if (b.Instructions.Any(insn => insn.OpCode is OpCode.Return or OpCode.IndirectJump || insn.IsTerminalCall))
                return false;

            if (!AllNativeIpsInRanges(b, ehHint.TryRanges))
                return false;

            var last = b.Instructions.LastOrDefault();
            if (last?.OpCode == OpCode.Throw)
                continue;

            if (b.Successors.Count == 0)
                return false;

            foreach (var succ in b.Successors)
            {
                if (tryBlocks.Contains(succ))
                    continue;
                if (succ == cfg.ExitBlock || !blockSet.Contains(succ))
                    return false;
                if (finallyEntry == null)
                    finallyEntry = succ;
                else if (finallyEntry != succ)
                    return false;
            }
        }

        if (finallyEntry == null)
            return false;

        // Nothing outside tryBlocks may enter finallyEntry directly.
        if (finallyEntry == blocks[0]
            || finallyEntry.Predecessors.Any(p => blockSet.Contains(p) && !tryBlocks.Contains(p)))
            return false;

        // Collect finallyBlocks inside [primaryTryEnd, minContinuationAfterTryEnd) starting at finallyEntry.
        ulong upperBound = ulong.MaxValue;
        foreach (var cont in ehHint.Continuations)
        {
            if (cont > primaryTryEnd && cont < upperBound)
                upperBound = cont;
        }
        if (upperBound == ulong.MaxValue)
            return false;

        var finallyBlocks = new HashSet<Block>();
        var queue = new Queue<Block>();
        var finIp = blockIps[finallyEntry];
        if (finIp == 0 || finIp < primaryTryEnd || finIp >= upperBound)
            return false;

        finallyBlocks.Add(finallyEntry);
        queue.Enqueue(finallyEntry);

        Block? afterFinally = null;
        while (queue.Count > 0)
        {
            var cur = queue.Dequeue();
            if (cur.Instructions.Any(insn => insn.OpCode is OpCode.Return or OpCode.IndirectJump || insn.IsTerminalCall))
                return false;
            if (!AllNativeIpsInRange(cur, primaryTryEnd, upperBound))
                return false;

            if (cur.Successors.Count == 0)
                return false;

            foreach (var succ in cur.Successors)
            {
                if (tryBlocks.Contains(succ))
                    return false;
                if (finallyBlocks.Contains(succ))
                    continue;

                if (succ == cfg.ExitBlock || !blockSet.Contains(succ))
                    return false;

                var sip = blockIps[succ];
                if (sip != 0 && sip >= primaryTryEnd && sip < upperBound
                    && !succ.Instructions.Any(insn => insn.OpCode is OpCode.Return or OpCode.IndirectJump || insn.IsTerminalCall)
                    && AllNativeIpsInRange(succ, primaryTryEnd, upperBound))
                {
                    finallyBlocks.Add(succ);
                    queue.Enqueue(succ);
                }
                else
                {
                    if (afterFinally == null)
                        afterFinally = succ;
                    else if (afterFinally != succ)
                        return false;
                }
            }
        }

        if (finallyBlocks.Count == 0 || afterFinally == null || afterFinally == blocks[0])
            return false;

        // No block outside tryBlocks U finallyBlocks may jump into the middle of finallyBlocks.
        foreach (var fb in finallyBlocks)
        {
            if (fb == finallyEntry)
                continue;
            if (fb == blocks[0] || fb.Predecessors.Any(p => blockSet.Contains(p) && !finallyBlocks.Contains(p)))
                return false;
        }

        // Build contiguous block ordering: [before..., try..., finally..., afterFinally, restAfter...]
        var before = new List<Block>();
        var tryList = new List<Block> { tryEntry };
        var finallyList = new List<Block> { finallyEntry };
        var after = new List<Block> { afterFinally };

        var seenTry = new HashSet<Block> { tryEntry };
        var seenFinally = new HashSet<Block> { finallyEntry };
        var seenAfter = new HashSet<Block> { afterFinally };

        // Blocks reachable from Entry without entering tryEntry belong in `before`;
        // remaining blocks belong in `after`.
        var beforeSet = new HashSet<Block>();
        var bq = new Queue<Block>();
        if (blocks[0] != tryEntry)
        {
            beforeSet.Add(blocks[0]);
            bq.Enqueue(blocks[0]);
            while (bq.Count > 0)
            {
                var cur = bq.Dequeue();
                foreach (var succ in cur.Successors)
                {
                    if (blockSet.Contains(succ)
                        && !tryBlocks.Contains(succ)
                        && !finallyBlocks.Contains(succ)
                        && succ != afterFinally
                        && beforeSet.Add(succ))
                    {
                        bq.Enqueue(succ);
                    }
                }
            }
        }

        foreach (var b in blocks)
        {
            if (tryBlocks.Contains(b))
            {
                if (seenTry.Add(b))
                    tryList.Add(b);
            }
            else if (finallyBlocks.Contains(b))
            {
                if (seenFinally.Add(b))
                    finallyList.Add(b);
            }
            else if (b == afterFinally)
            {
                continue;
            }
            else if (beforeSet.Contains(b))
            {
                before.Add(b);
            }
            else if (seenAfter.Add(b))
            {
                after.Add(b);
            }
        }

        var ordered = new List<Block>(blocks.Count);
        ordered.AddRange(before);
        ordered.AddRange(tryList);
        ordered.AddRange(finallyList);
        ordered.AddRange(after);

        if (ordered.Count != blocks.Count || ordered[0] != blocks[0])
            return false;

        plan = new FinallyPlan(ordered, tryBlocks, finallyBlocks, tryEntry, finallyEntry, afterFinally);
        return true;
    }

    private static bool AllNativeIpsInRange(Block block, ulong lo, ulong hi)
    {
        foreach (var insn in block.Instructions)
            if (insn.NativeAddress != 0 && (insn.NativeAddress < lo || insn.NativeAddress >= hi))
                return false;
        return true;
    }

    private static bool AllNativeIpsInRanges(Block block, IReadOnlyList<(ulong Start, ulong End)> ranges)
    {
        foreach (var insn in block.Instructions)
        {
            var ip = insn.NativeAddress;
            if (ip == 0)
                continue;
            var inside = false;
            foreach (var (lo, hi) in ranges)
            {
                if (ip >= lo && ip < hi)
                {
                    inside = true;
                    break;
                }
            }
            if (!inside)
                return false;
        }
        return true;
    }

    private static ulong FirstNativeIp(Block block)
    {
        foreach (var insn in block.Instructions)
            if (insn.NativeAddress != 0)
                return insn.NativeAddress;
        return 0;
    }

    private static bool SplitBlocksAtNativeBoundaries(ISILControlFlowGraph cfg, List<Block> blocks, HashSet<ulong> boundaries)
    {
        var changed = false;
        var sortedBoundaries = boundaries.OrderBy(b => b).ToList();
        if (sortedBoundaries.Count == 0)
            return false;

        foreach (var boundary in sortedBoundaries)
        {
            foreach (var block in cfg.Blocks.ToList())
            {
                if (block == cfg.EntryBlock || block == cfg.ExitBlock || block.Instructions.Count < 2)
                    continue;

                var sawBefore = false;
                var splitIndex = -1;
                for (var i = 0; i < block.Instructions.Count; i++)
                {
                    var ip = block.Instructions[i].NativeAddress;
                    if (ip == 0)
                        continue;
                    if (ip < boundary)
                    {
                        sawBefore = true;
                    }
                    else
                    {
                        if (sawBefore)
                            splitIndex = i;
                        break;
                    }
                }

                if (splitIndex <= 0)
                    continue;

                var tail = new Block { ID = cfg.Blocks.Count };
                for (var i = splitIndex; i < block.Instructions.Count; i++)
                    tail.Instructions.Add(block.Instructions[i]);
                block.Instructions.RemoveRange(splitIndex, block.Instructions.Count - splitIndex);

                foreach (var succ in block.Successors)
                {
                    tail.Successors.Add(succ);
                    for (var p = 0; p < succ.Predecessors.Count; p++)
                    {
                        if (succ.Predecessors[p] == block)
                            succ.Predecessors[p] = tail;
                    }
                }
                block.Successors.Clear();
                block.Successors.Add(tail);
                tail.Predecessors.Add(block);
                block.CalculateBlockType();
                tail.CalculateBlockType();
                cfg.Blocks.Add(tail);
                changed = true;
            }
        }

        return changed;
    }
}
