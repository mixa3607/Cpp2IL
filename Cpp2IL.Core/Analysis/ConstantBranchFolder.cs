using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// Points branches at the block they actually reach: a condition folded to a constant, and a
// conditional whose arms are both empty pass-throughs - the shape a generic value-type method's
// marshalling prologue leaves behind once the dead stores inside it are gone.
public static class ConstantBranchFolder
{
    public static void Run(MethodAnalysisContext method)
    {
        var graph = method.ControlFlowGraph!;

        // An empty arm is only visible after the definitions it held are dead, and folding one
        // diamond can make the next one's condition dead in turn. Sweep and fold to a fixpoint.
        do
            DeadCodeEliminator.Run(method);
        while (FoldOnce(graph));

        // Folding the edge away from an arm leaves that arm unreachable, and everything after this
        // pass assumes the graph only contains blocks an execution can enter.
        graph.RemoveUnreachableBlocks();
    }

    private static bool FoldOnce(ISILControlFlowGraph graph)
    {
        var folded = false;
        foreach (var block in graph.Blocks.ToArray())
            folded |= Fold(graph, block);

        return folded;
    }

    private static bool Fold(ISILControlFlowGraph graph, Block block)
    {
        if (block.Instructions.Count == 0)
            return false;

        var branch = block.Instructions[^1];

        if (branch.OpCode != OpCode.ConditionalJump || branch.Operands.Count < 2 || ResolveTarget(branch, graph) is not { } taken)
            return false;

        if (branch.Operands[1] is Immediate condition)
        {
            var destination = condition.Value != 0
                ? taken
                : block.Successors.FirstOrDefault(s => s != taken && s != graph.ExitBlock);

            return destination != null && Jump(block, branch, destination);
        }

        // The two arms are the taken target and the fall-through edge the CFG added for it.
        var successors = block.Successors.Distinct().ToArray();
        if (successors.Length > 2)
            return false;
        if (successors.Length < 2)
            return Jump(block, branch, taken); // both edges already lead to the same block

        var other = successors.First(successor => !ReferenceEquals(successor, taken));
        return EmptyDiamond(graph, block, taken, other) is { } merge && Jump(block, branch, merge);
    }

    // The block both arms reconverge on, when jumping there unconditionally is equivalent: either
    // one arm is an empty pass-through of the other, or both arms are empty and reach one block.
    private static Block? EmptyDiamond(ISILControlFlowGraph graph, Block block, Block first, Block second)
    {
        if (TryEmptyArm(graph, block, first, out var firstTarget) && ReferenceEquals(firstTarget, second))
            return Detach(graph, first) ? second : null;

        if (TryEmptyArm(graph, block, second, out var secondTarget) && ReferenceEquals(secondTarget, first))
            return Detach(graph, second) ? first : null;

        if (TryEmptyArm(graph, block, first, out var merge) && TryEmptyArm(graph, block, second, out var otherMerge)
            && ReferenceEquals(merge, otherMerge))
        {
            Detach(graph, first);
            Detach(graph, second);
            return merge;
        }

        return null;
    }

    private static bool TryEmptyArm(ISILControlFlowGraph graph, Block branch, Block candidate, out Block target)
    {
        target = null!;

        if (ReferenceEquals(candidate, branch) || candidate == graph.EntryBlock || candidate == graph.ExitBlock
            || candidate.Predecessors is not [var onlyPredecessor] || !ReferenceEquals(onlyPredecessor, branch)
            || candidate.Successors.Count != 1 || !IsEmptyPassThrough(graph, candidate))
            return false;

        target = candidate.Successors[0];
        return !ReferenceEquals(target, branch); // folding a branch back to itself would make a loop
    }

    // A block with nothing but no-ops and, at most, the unconditional jump that ends it.
    private static bool IsEmptyPassThrough(ISILControlFlowGraph graph, Block block)
    {
        for (var i = 0; i < block.Instructions.Count; i++)
        {
            var instruction = block.Instructions[i];
            if (instruction.OpCode == OpCode.Nop)
                continue;

            if (i != block.Instructions.Count - 1 || instruction.OpCode != OpCode.Jump
                || ResolveTarget(instruction, graph) is not { } target
                || !ReferenceEquals(target, block.Successors[0]))
                return false;
        }

        return true;
    }

    private static bool Detach(ISILControlFlowGraph graph, Block block)
    {
        foreach (var successor in block.Successors)
            successor.Predecessors.Remove(block);
        foreach (var predecessor in block.Predecessors)
            predecessor.Successors.Remove(block);

        block.Successors.Clear();
        block.Predecessors.Clear();
        return graph.Blocks.Remove(block);
    }

    private static bool Jump(Block block, Instruction branch, Block destination)
    {
        branch.OpCode = OpCode.Jump;
        branch.SetOperands(destination);

        // Only the surviving target stays reachable from here.
        foreach (var abandoned in block.Successors.Where(successor => !ReferenceEquals(successor, destination)).ToArray())
            abandoned.Predecessors.Remove(block);
        block.Successors.RemoveAll(successor => !ReferenceEquals(successor, destination));

        if (!block.Successors.Contains(destination))
            block.Successors.Add(destination);
        if (!destination.Predecessors.Contains(block))
            destination.Predecessors.Add(block);

        block.CalculateBlockType();
        return true;
    }

    private static Block? ResolveTarget(Instruction branch, ISILControlFlowGraph graph) => branch.Operands[0] switch
    {
        Block block => block,
        Instruction instruction => graph.FindBlockByInstruction(instruction),
        _ => null,
    };
}
