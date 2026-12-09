using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.Il2CppApiFunctions;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

//Rewrites (i.e. removes) the "lazy-init with fallback to MissingMethodException" surrounding a InternalCalls_Resolve call
public static class InternalCallGuardRemover
{
    private const string Resolve = nameof(BaseKeyFunctionAddresses.InternalCalls_Resolve);

    public static void Run(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        var removedAny = false;

        foreach (var block in cfg.Blocks.ToList())
        {
            var resolve = block.Instructions.FirstOrDefault(IsResolveCall);

            if (resolve != null)
                removedAny |= TryRemove(method, cfg, block, resolve);
        }

        if (BindCallsToResolvedPointers(method, cfg))
            removedAny = true;

        if (removedAny)
            DeadCodeEliminator.EliminateDeadRegisters(cfg);
    }

    private static bool IsResolveCall(Instruction instruction) =>
        instruction is { OpCode: OpCode.Call, Operands: [StringLiteral { Value: Resolve }, _, _, ..] };

    private static ulong? NameAddress(ISILControlFlowGraph cfg, IOperand operand)
    {
        var defs = new Dictionary<LocalVariable, IOperand>();
        foreach (var i in cfg.Instructions)
        {
            if (i is { OpCode: OpCode.Move, Operands: [LocalVariable dest, var src] } && !defs.ContainsKey(dest))
                defs[dest] = src;
        }

        var visited = new HashSet<LocalVariable>();
        var cur = operand;
        while (true)
        {
            if (cur is Immediate imm)
                return imm.UnsignedValue;
            if (cur is LocalVariable local && visited.Add(local) && defs.TryGetValue(local, out var next))
            {
                cur = next;
                continue;
            }
            return null;
        }
    }

    private static bool TryRemove(MethodAnalysisContext method, ISILControlFlowGraph cfg, Block resolveBlock, Instruction resolve)
    {
        if (NameAddress(cfg, resolve.Operands[2]) is not { } nameAddress)
            return false;

        var name = ThrowHelperRecovery.ReadCStringAtVirtualAddress(method.AppContext, nameAddress, 256);

        if (name == null || KeyFunctionRecovery.ResolveInternalCallName(method.AppContext, name) is not { DeclaringType.DeclaringAssembly: { } assembly } resolved)
            return false;

        var pointer = new RuntimeMethodInfoAnalysisContext(resolved, assembly);

        if (TryExciseGuards(cfg, resolveBlock, pointer))
            return true;

        return RewriteInPlace(cfg, resolveBlock, resolve, pointer);
    }

    /// <summary>
    /// Removes the lazy-init arm that a resolve block serves. When the same internal call is
    /// inlined at several call sites they share one resolve block, so it has one predecessor per
    /// call site and each guard has its own merge block. Every guard then falls straight through
    /// to its own merge and the whole resolve region is dropped.
    /// </summary>
    private static bool TryExciseGuards(ISILControlFlowGraph cfg, Block resolveBlock, RuntimeMethodInfoAnalysisContext pointer)
    {
        if (resolveBlock.Predecessors.Count == 0)
            return false;

        var arms = new List<(Block Guard, Block Merge)>();
        foreach (var guard in resolveBlock.Predecessors)
        {
            if (guard is not { BlockType: BlockType.TwoWay, Successors.Count: 2 }
                || guard.Instructions.Count == 0 || guard.Instructions[^1].OpCode != OpCode.ConditionalJump)
                return false;

            var merge = guard.Successors[0] == resolveBlock ? guard.Successors[1] : guard.Successors[0];

            if (merge == resolveBlock || merge == cfg.EntryBlock || merge == cfg.ExitBlock)
                return false;

            arms.Add((guard, merge));
        }

        if (!TryCollectRegion(cfg, arms, resolveBlock, out var region, out var cacheAddress))
            return false;

        Excise(cfg, arms, region);

        // The cache the region writes back to holds the resolved pointer for call sites outside
        // the region. A resolve arm without one has nothing to rewrite.
        if (cacheAddress != 0)
            RewriteCacheReads(cfg, cacheAddress, pointer);

        return true;
    }

    private static bool TryCollectRegion(ISILControlFlowGraph cfg, List<(Block Guard, Block Merge)> arms, Block resolveBlock,
        out HashSet<Block> region, out long cacheAddress)
    {
        region = [];
        cacheAddress = 0;

        var merges = arms.Select(arm => arm.Merge).ToHashSet();
        var guards = arms.Select(arm => arm.Guard).ToHashSet();
        var queue = new Queue<Block>();
        queue.Enqueue(resolveBlock);

        while (queue.Count > 0)
        {
            var block = queue.Dequeue();

            // Reaching a call site's merge or falling off the end of the method are both fine,
            // they just aren't ours
            if (merges.Contains(block) || block == cfg.ExitBlock)
                continue;

            if (block == cfg.EntryBlock || guards.Contains(block))
                return false;

            if (!region.Add(block))
                continue;

            foreach (var instruction in block.Instructions)
                if (instruction is { OpCode: OpCode.Move, Operands: [MemoryOperand { IsConstant: true } cache, _] })
                    cacheAddress = cache.Addend;

            foreach (var successor in block.Successors)
                queue.Enqueue(successor);
        }

        return region.Count > 0;
    }

    // Points every guard at its own merge and deletes the shared resolve region.
    private static void Excise(ISILControlFlowGraph cfg, List<(Block Guard, Block Merge)> arms, HashSet<Block> region)
    {
        // 1. Repair each merge's phis: drop the inputs from the region's back-edges.
        foreach (var merge in arms.Select(arm => arm.Merge).Distinct())
        {
            for (var i = merge.Predecessors.Count - 1; i >= 0; i--)
            {
                if (!region.Contains(merge.Predecessors[i]))
                    continue;

                foreach (var phi in merge.Instructions)
                    if (phi.OpCode == OpCode.Phi && 1 + i < phi.Operands.Count)
                        phi.RemoveOperandAt(1 + i);

                merge.Predecessors.RemoveAt(i);
            }
        }

        // 2. Fold each guard so it goes straight to its own merge.
        foreach (var (guard, merge) in arms)
        {
            guard.Successors.RemoveAll(region.Contains);
            guard.Instructions[^1].OpCode = OpCode.Jump;
            guard.Instructions[^1].SetOperands(merge);
            if (!guard.Successors.Contains(merge))
            {
                guard.Successors.Add(merge);
                merge.Predecessors.Add(guard);
            }
            guard.CalculateBlockType();
        }

        // 3. Drop the blocks the rewiring left unreachable. A missing-method throw block can be
        // shared with another resolve block that has not been excised yet (or with a resolve arm
        // that had to be rewritten in place), so only what no longer has a path from entry goes.
        cfg.RemoveUnreachableBlocks();
    }

    private static void RewriteCacheReads(ISILControlFlowGraph cfg, long cacheAddress, RuntimeMethodInfoAnalysisContext pointer)
    {
        foreach (var instruction in cfg.Instructions)
            if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable destination, MemoryOperand { IsConstant: true } cache] }
                && cache.Addend == cacheAddress)
                instruction.SetOperands(destination, pointer);
    }

    private static bool RewriteInPlace(ISILControlFlowGraph cfg, Block resolveBlock, Instruction resolve, RuntimeMethodInfoAnalysisContext pointer)
    {
        resolve.OpCode = OpCode.Move;
        resolve.SetOperands(resolve.Operands[1], pointer);

        // The resolve block can be shared even when its guards can't be excised, for example when
        // an arm tail-calls out of the method. Rewriting the cached pointer still lets the call
        // sites bind to the method that was resolved.
        if (FindCacheAddress(cfg, resolveBlock) is { } cacheAddress)
            RewriteCacheReads(cfg, cacheAddress, pointer);

        return true;
    }

    // The constant-address store a resolve block performs. Only blocks that are reached solely
    // through the resolve block are followed, so an unrelated cache can never be picked up.
    private static long? FindCacheAddress(ISILControlFlowGraph cfg, Block resolveBlock)
    {
        long? found = null;
        var visited = new HashSet<Block>();
        var queue = new Queue<Block>();
        queue.Enqueue(resolveBlock);

        while (queue.Count > 0)
        {
            var block = queue.Dequeue();

            if (block == cfg.ExitBlock || block == cfg.EntryBlock || !visited.Add(block))
                continue;

            foreach (var instruction in block.Instructions)
                if (instruction is { OpCode: OpCode.Move, Operands: [MemoryOperand { IsConstant: true } cache, _] })
                    found = cache.Addend;

            if (found != null || (block != resolveBlock && block.Predecessors.Count != 1))
                continue;

            foreach (var successor in block.Successors)
                queue.Enqueue(successor);
        }

        return found;
    }

    private static bool BindCallsToResolvedPointers(MethodAnalysisContext method, ISILControlFlowGraph cfg)
    {
        var pointers = new Dictionary<LocalVariable, MethodAnalysisContext>();
        var poisoned = new HashSet<LocalVariable>();

        bool Learn()
        {
            var learned = false;

            foreach (var instruction in cfg.Instructions)
            {
                if (instruction.Destination is not LocalVariable destination || poisoned.Contains(destination))
                    continue;

                if (instruction is { OpCode: OpCode.Move, Operands: [_, RuntimeMethodInfoAnalysisContext { RepresentedMethod: { } represented }] })
                {
                    if (!pointers.TryGetValue(destination, out var existing))
                    {
                        pointers[destination] = represented;
                        learned = true;
                    }
                    else if (!ReferenceEquals(existing, represented))
                    {
                        pointers.Remove(destination);
                        poisoned.Add(destination);
                    }
                    continue;
                }

                if (instruction is { OpCode: OpCode.Move, Operands: [_, LocalVariable copied] } && pointers.TryGetValue(copied, out var known))
                {
                    if (!pointers.TryGetValue(destination, out var existing))
                    {
                        pointers[destination] = known;
                        learned = true;
                    }
                    else if (!ReferenceEquals(existing, known))
                    {
                        pointers.Remove(destination);
                        poisoned.Add(destination);
                    }
                    continue;
                }

                // MethodInfo::methodPointer is at offset 0 on all IL2CPP versions (`mov rax, [r9]`).
                if (instruction is { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Index: null, Scale: 0, Addend: 0, Base: var ptrBase }] }
                    && ResolveMethodPointerBase(ptrBase, pointers) is { } dereferenced)
                {
                    if (!pointers.TryGetValue(destination, out var existing))
                    {
                        pointers[destination] = dereferenced;
                        learned = true;
                    }
                    else if (!ReferenceEquals(existing, dereferenced))
                    {
                        pointers.Remove(destination);
                        poisoned.Add(destination);
                    }
                    continue;
                }

                if (instruction.OpCode == OpCode.Phi && instruction.Operands.Count >= 2)
                {
                    MethodAnalysisContext? merged = null;
                    var allMatch = true;
                    for (var i = 1; i < instruction.Operands.Count; i++)
                    {
                        if (instruction.Operands[i] is not LocalVariable phiInput || !pointers.TryGetValue(phiInput, out var inputMethod))
                        {
                            allMatch = false;
                            break;
                        }
                        merged ??= inputMethod;
                        if (!ReferenceEquals(merged, inputMethod))
                        {
                            allMatch = false;
                            break;
                        }
                    }

                    if (allMatch && merged != null && !pointers.ContainsKey(destination))
                    {
                        pointers[destination] = merged;
                        learned = true;
                    }
                }
            }

            return learned;
        }

        while (Learn()) { }

        var changed = false;

        foreach (var block in cfg.Blocks.ToList())
        {
            foreach (var instruction in block.Instructions.ToList())
            {
                if (instruction.OpCode is not (OpCode.IndirectCall or OpCode.IndirectJump))
                    continue;

                var resolved = instruction.Operands[0] switch
                {
                    LocalVariable target when pointers.TryGetValue(target, out var known) => known,
                    RuntimeMethodInfoAnalysisContext { RepresentedMethod: { } direct } => direct,
                    MemoryOperand { Index: null, Scale: 0, Addend: 0, Base: var ptrBase }
                        when ResolveMethodPointerBase(ptrBase, pointers) is { } dereferenced => dereferenced,
                    _ => null,
                };

                if (resolved == null)
                    continue;

                var cc = resolved.AppContext.InstructionSet.CallingConventionResolver;

                if (instruction.OpCode == OpCode.IndirectJump)
                {
                    // Guard against stack-arg or hidden-return-buffer mismatches on tail jumps.
                    var regSlotsNeeded = resolved.Parameters.Count + (resolved.IsStatic ? 0 : 1);
                    if (cc?.ReturnsViaHiddenBuffer(resolved) == true || regSlotsNeeded > 4)
                        continue;

                    var operands = new List<IOperand> { resolved };
                    if (!resolved.IsVoid)
                    {
                        var retLocal = new LocalVariable($"icallTail_{method.Locals.Count}", cc?.ReturnRegister(resolved) ?? new Register(null, "rax"))
                        {
                            Type = resolved.ReturnType,
                        };
                        method.Locals.Add(retLocal);
                        operands.Add(retLocal);
                    }
                    operands.AddRange(instruction.Operands.Skip(2));

                    instruction.OpCode = resolved.IsVoid ? OpCode.CallVoid : OpCode.Call;
                    instruction.SetOperands(operands);
                    cc?.RemapRawArguments(instruction, resolved);

                    var returnOperands = !method.IsVoid && !resolved.IsVoid
                        ? new List<IOperand> { instruction.Operands[1] }
                        : [];
                    block.AddInstruction(new Instruction(-1, OpCode.Return, returnOperands));
                    block.CalculateBlockType();
                    changed = true;
                    continue;
                }

                if (!instruction.TrySelectFloatingCallResult(resolved))
                    continue;

                if (resolved.IsVoid)
                    instruction.RemoveOperandAt(1);
                instruction.OpCode = resolved.IsVoid ? OpCode.CallVoid : OpCode.Call;
                instruction.SetOperand(0, resolved);
                cc?.RemapRawArguments(instruction, resolved);
                changed = true;
            }
        }

        return changed;
    }

    private static MethodAnalysisContext? ResolveMethodPointerBase(IOperand? ptrBase, Dictionary<LocalVariable, MethodAnalysisContext> pointers) =>
        ptrBase switch
        {
            LocalVariable target when pointers.TryGetValue(target, out var known) => known,
            RuntimeMethodInfoAnalysisContext { RepresentedMethod: { } direct } => direct,
            _ => null,
        };
}
