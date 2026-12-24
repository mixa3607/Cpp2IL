using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// Converts the control flow graph into and out of minimal SSA form, following the standard
/// Cytron et al. algorithm: phi functions are inserted at the iterated dominance frontiers of
/// each variable's definition sites, and the registers are then renamed (versioned) via a
/// pre-order walk of the dominator tree.
///
/// Variables are <see cref="Register"/>s, identified by <see cref="Register.Number"/>. Version
/// -1 represents the value on entry to the method (parameters / live-in values); real
/// definitions are numbered from 1 upwards.
/// </summary>
public class SsaForm
{
    // Per-register version stack (top = current version in the current dominator-tree path).
    private readonly Dictionary<int, Stack<Register>> _stacks = new();
    // Per-register last-assigned version number.
    private readonly Dictionary<int, int> _counter = new();
    // An unversioned representative register per number, used to build phi nodes and the entry value.
    private readonly Dictionary<int, Register> _repr = new();

    public static void Build(MethodAnalysisContext method)
        => Build(method.ControlFlowGraph!, method.DominatorInfo!);

    public static void Build(ISILControlFlowGraph graph, DominatorInfo dominatorInfo)
    {
        var ssa = new SsaForm();
        ssa.FindClobberingAddressTakes(graph);

        graph.BuildUseDefLists(ssa._clobbering);

        ssa.CollectRegisters(graph);
        var liveIn = ssa.ComputeLiveIn(graph);
        ssa.InsertPhiFunctions(graph, dominatorInfo, liveIn);
        ssa.Rename(graph.EntryBlock, dominatorInfo);
    }

    // The address-takes whose slot is read again afterwards, and so have to be treated as definitions.
    private readonly HashSet<Instruction> _clobbering = [];

    private void FindClobberingAddressTakes(ISILControlFlowGraph graph)
    {
        HashSet<int>? readOrEscapedRegs = null;

        foreach (var block in graph.Blocks)
        {
            for (var i = 0; i < block.Instructions.Count; i++)
            {
                var instruction = block.Instructions[i];

                foreach (var operand in instruction.Operands)
                {
                    if (operand is AddressOf { Target: Register addressed } && IsReadAfter(block, i, addressed))
                    {
                        if (instruction is { OpCode: OpCode.Move, Operands: [Register ptrReg, AddressOf] }
                            && ptrReg.Number != addressed.Number)
                        {
                            readOrEscapedRegs ??= CollectReadOrEscapedRegisters(graph);
                            if (IsReadOnlyAddressCapture(block, i, ptrReg, addressed, readOrEscapedRegs))
                                continue;
                        }

                        _clobbering.Add(instruction);
                    }
                }
            }
        }
    }

    private static int DestinationOperandIndex(Instruction instruction)
    {
        if (instruction.Destination == null)
            return -1;
        return instruction.OpCode is OpCode.Call or OpCode.IndirectCall ? 1 : 0;
    }

    private static HashSet<int> CollectReadOrEscapedRegisters(ISILControlFlowGraph graph)
    {
        var used = new HashSet<int>();
        foreach (var block in graph.Blocks)
        {
            foreach (var instruction in block.Instructions)
            {
                var destIndex = DestinationOperandIndex(instruction);
                for (var k = 0; k < instruction.Operands.Count; k++)
                {
                    var op = instruction.Operands[k];
                    if (k == destIndex)
                    {
                        if (op is MemoryOperand destMem)
                        {
                            if (destMem.Base is Register mb) used.Add(mb.Number);
                            if (destMem.Index is Register mi) used.Add(mi.Number);
                        }
                        continue;
                    }

                    switch (op)
                    {
                        case Register r:
                            used.Add(r.Number);
                            break;
                        case AddressOf { Target: Register ar }:
                            used.Add(ar.Number);
                            break;
                        case MemoryOperand mem:
                            if (mem.Base is Register mb) used.Add(mb.Number);
                            if (mem.Index is Register mi) used.Add(mi.Number);
                            break;
                    }
                }
            }
        }
        return used;
    }

    private static bool IsImplicitCallArgRegister(string name) => name is
        "rcx" or "rdx" or "r8" or "r9" or "rdi" or "rsi" or
        "ecx" or "edx" or "r8d" or "r9d" or "edi" or "esi" or
        "x0" or "x1" or "x2" or "x3" or "x4" or "x5" or "x6" or "x7" or "x8" or
        "r0" or "r1" or "r2" or "r3";

    // Checks whether `Move(ptrReg, AddressOf(addressed))` is a read-only pointer capture
    // (e.g. an IL2CPP MSVC FH4 FinallyGuard storing `&enumerator` into an unread guard slot
    // and/or reading `[ptrReg]` in the inlined finally path without ever writing through `ptrReg`
    // or passing `ptrReg` to a call).
    private static bool IsReadOnlyAddressCapture(
        Block startBlock,
        int startIndex,
        Register ptrReg,
        Register addressed,
        HashSet<int> readOrEscapedRegs)
    {
        var sawDeref = false;
        var sawSafeUse = false;
        var isCallArgReg = IsImplicitCallArgRegister(ptrReg.Name);
        var visited = new HashSet<Block>();
        var queue = new Queue<(Block Block, int FromIndex)>();
        queue.Enqueue((startBlock, startIndex + 1));

        while (queue.Count > 0)
        {
            var (block, from) = queue.Dequeue();
            var redefined = false;

            for (var i = from; i < block.Instructions.Count; i++)
            {
                var insn = block.Instructions[i];
                var dest = insn.Destination;
                var destIndex = DestinationOperandIndex(insn);

                // A call reached while an ABI argument / hidden-return-buffer register is still
                // live can implicitly consume it (e.g. Win64 `rcx` hidden struct return buffer,
                // which Call omits from its explicit operand list) and write through `[ptrReg]`.
                if (insn.IsCall && isCallArgReg)
                    return false;

                // Check all non-destination uses of ptrReg first (by index, because boxed Register
                // operands can be reference-shared between destination and source in e.g. `Add r, r, 8`).
                var usesPtr = false;
                var safeUse = true;
                for (var k = 0; k < insn.Operands.Count; k++)
                {
                    var op = insn.Operands[k];
                    if (k == destIndex)
                    {
                        if (op is MemoryOperand destMem
                            && ((destMem.Base is Register db && db.Number == ptrReg.Number)
                                || (destMem.Index is Register di && di.Number == ptrReg.Number)))
                        {
                            // Store through `[ptrReg + ...]` mutates the addressed slot.
                            return false;
                        }
                        continue;
                    }

                    if (op is Register r && r.Number == ptrReg.Number)
                    {
                        usesPtr = true;
                        // Storing `ptrReg` into a dead slot (never read or address-taken anywhere,
                        // such as a FinallyGuard field whose only reader was the unreachable EH funclet)
                        // cannot mutate `addressed`.
                        if (insn is { OpCode: OpCode.Move, Operands: [Register dstReg, Register srcReg] }
                            && srcReg.Number == ptrReg.Number
                            && dstReg.Number != ptrReg.Number
                            && !readOrEscapedRegs.Contains(dstReg.Number))
                        {
                            sawSafeUse = true;
                            continue;
                        }
                        safeUse = false;
                        break;
                    }

                    if (op is AddressOf { Target: Register ar } && ar.Number == ptrReg.Number)
                        return false;

                    if (op is MemoryOperand mem
                        && ((mem.Base is Register mb && mb.Number == ptrReg.Number)
                            || (mem.Index is Register mi && mi.Number == ptrReg.Number)))
                    {
                        usesPtr = true;
                        if (insn.OpCode == OpCode.Move || insn.OpCode.IsComparison())
                        {
                            sawDeref = true;
                            sawSafeUse = true;
                            continue;
                        }
                        safeUse = false;
                        break;
                    }
                }

                if (usesPtr && !safeUse)
                    return false;

                if (dest is Register defReg && defReg.Number == ptrReg.Number)
                {
                    redefined = true;
                    break;
                }
            }

            if (!redefined)
            {
                foreach (var succ in block.Successors)
                {
                    if (visited.Add(succ))
                        queue.Enqueue((succ, 0));
                }
            }
        }

        // Never treat an address capture with zero observed safe uses as read-only: if nothing in
        // explicit ISIL read `ptrReg`, an implicit ABI consumer (e.g. hidden return buffer) likely did.
        if (!sawSafeUse)
            return false;

        // If `ptrReg` is dereferenced for reading, ensure `addressed` is never overwritten
        // on any path after the capture (otherwise the dereference would observe a newer value).
        if (sawDeref && IsWrittenAfter(startBlock, startIndex, addressed))
            return false;

        return true;
    }

    private static bool IsWrittenAfter(Block startBlock, int startIndex, Register register)
    {
        var visited = new HashSet<Block>();
        var queue = new Queue<(Block Block, int FromIndex)>();
        queue.Enqueue((startBlock, startIndex + 1));

        while (queue.Count > 0)
        {
            var (block, from) = queue.Dequeue();
            for (var i = from; i < block.Instructions.Count; i++)
            {
                var insn = block.Instructions[i];
                if (insn.Destination is Register def && def.Number == register.Number)
                    return true;
                if (insn.ImplicitDefinition is { } imp && imp.Number == register.Number)
                    return true;
                foreach (var op in insn.Operands)
                {
                    if (op is AddressOf { Target: Register ar } && ar.Number == register.Number)
                        return true;
                }
            }
            foreach (var succ in block.Successors)
            {
                if (visited.Add(succ))
                    queue.Enqueue((succ, 0));
            }
        }

        return false;
    }

    private static bool IsReadAfter(Block block, int index, Register register)
    {
        if (ScanForRead(block, index + 1, register, out var continuePastBlock))
            return true;

        if (!continuePastBlock)
            return false;

        var visited = new HashSet<Block>();
        var queue = new Queue<Block>(block.Successors);

        while (queue.Count > 0)
        {
            var reachable = queue.Dequeue();

            if (!visited.Add(reachable))
                continue;

            if (ScanForRead(reachable, 0, register, out var keepGoing))
                return true;

            if (!keepGoing)
                continue;

            foreach (var successor in reachable.Successors)
                queue.Enqueue(successor);
        }

        return false;
    }

    // Scans a block from an index. Reports whether the register is read, and whether the paths beyond
    // this block are still worth following (they aren't once something has reassigned it).
    private static bool ScanForRead(Block block, int from, Register register, out bool continuePastBlock)
    {
        continuePastBlock = true;

        for (var i = from; i < block.Instructions.Count; i++)
        {
            var instruction = block.Instructions[i];

            if (Reads(instruction, register))
                return true;

            if (instruction.Destination is Register defined && defined.Number == register.Number)
            {
                continuePastBlock = false;
                return false;
            }
        }

        return false;
    }

    // A plain read of the register's value. The address-takes themselves don't count.
    private static bool Reads(Instruction instruction, Register register)
    {
        for (var i = 0; i < instruction.Operands.Count; i++)
        {
            if (i == 0 && instruction.Destination is Register)
                continue;

            var reads = instruction.Operands[i] switch
            {
                Register other => other.Number == register.Number,
                MemoryOperand memory => (memory.Base as Register?)?.Number == register.Number
                    || (memory.Index as Register?)?.Number == register.Number,
                _ => false
            };

            if (reads)
                return true;
        }

        return false;
    }

    private void CollectRegisters(ISILControlFlowGraph graph)
    {
        foreach (var instruction in graph.Instructions)
            foreach (var register in EnumerateRegisters(instruction))
                if (!_repr.ContainsKey(register.Number))
                    _repr[register.Number] = register.Copy();
    }

    private static IEnumerable<Register> EnumerateRegisters(Instruction instruction)
    {
        if (instruction.ImplicitDefinition is { } clobbered)
            yield return clobbered;

        foreach (var operand in instruction.Operands)
        {
            if (operand is Register register)
                yield return register;
            else if (operand is AddressOf { Target: Register addressed })
                yield return addressed;
            else if (operand is MemoryOperand memory)
            {
                if (memory.Base is Register baseRegister)
                    yield return baseRegister;
                if (memory.Index is Register indexRegister)
                    yield return indexRegister;
            }
        }
    }

    private Dictionary<Block, HashSet<int>> ComputeLiveIn(ISILControlFlowGraph graph)
    {
        var upwardUse = new Dictionary<Block, HashSet<int>>(graph.Blocks.Count);
        var killed = new Dictionary<Block, HashSet<int>>(graph.Blocks.Count);
        var liveIn = new Dictionary<Block, HashSet<int>>(graph.Blocks.Count);

        foreach (var block in graph.Blocks)
        {
            var use = new HashSet<int>();
            var kill = new HashSet<int>();

            for (var i = block.Instructions.Count - 1; i >= 0; i--)
            {
                var instruction = block.Instructions[i];

                if (instruction.ImplicitDefinition is { } clobbered)
                {
                    kill.Add(clobbered.Number);
                    use.Remove(clobbered.Number);
                }

                if (instruction.Destination is Register def)
                {
                    kill.Add(def.Number);
                    use.Remove(def.Number);
                }

                for (var j = 0; j < instruction.Operands.Count; j++)
                {
                    if (instruction.Operands[j] is AddressOf { Target: Register addressed })
                    {
                        if (_clobbering.Contains(instruction))
                        {
                            kill.Add(addressed.Number);
                            use.Remove(addressed.Number);
                        }
                        else
                        {
                            use.Add(addressed.Number);
                        }
                        continue;
                    }

                    if (j == 0 && instruction.Destination is Register)
                        continue;

                    switch (instruction.Operands[j])
                    {
                        case Register register:
                            use.Add(register.Number);
                            break;
                        case MemoryOperand memory:
                            if (memory.Base is Register baseReg)
                                use.Add(baseReg.Number);
                            if (memory.Index is Register indexReg)
                                use.Add(indexReg.Number);
                            break;
                    }
                }
            }

            upwardUse[block] = use;
            killed[block] = kill;
            liveIn[block] = new HashSet<int>(use);
        }

        var changed = true;
        while (changed)
        {
            changed = false;
            for (var i = graph.Blocks.Count - 1; i >= 0; i--)
            {
                var block = graph.Blocks[i];
                var target = liveIn[block];
                var kill = killed[block];

                foreach (var successor in block.Successors)
                {
                    foreach (var reg in liveIn[successor])
                    {
                        if (!kill.Contains(reg) && target.Add(reg))
                            changed = true;
                    }
                }
            }
        }

        return liveIn;
    }

    private void InsertPhiFunctions(ISILControlFlowGraph graph, DominatorInfo dominance, Dictionary<Block, HashSet<int>> liveIn)
    {
        var defSites = GetDefinitionSites(graph);

        foreach (var entry in defSites)
        {
            var regNumber = entry.Key;
            var sites = entry.Value;

            var workList = new Queue<Block>(sites);
            var onWorkList = new HashSet<Block>(sites);
            var hasPhi = new HashSet<Block>();

            while (workList.Count > 0)
            {
                var block = workList.Dequeue();

                if (!dominance.DominanceFrontier.TryGetValue(block, out var frontier))
                    continue;

                foreach (var frontierBlock in frontier)
                {
                    // Pruned SSA: only insert a phi when the register is live-in at the join.
                    if (!liveIn[frontierBlock].Contains(regNumber))
                        continue;

                    // Only one phi per (block, register).
                    if (!hasPhi.Add(frontierBlock))
                        continue;

                    InsertPhiSkeleton(frontierBlock, regNumber);

                    // Inserting a phi is itself a definition, so propagate to its frontier too.
                    if (onWorkList.Add(frontierBlock))
                        workList.Enqueue(frontierBlock);
                }
            }
        }
    }

    private static Dictionary<int, HashSet<Block>> GetDefinitionSites(ISILControlFlowGraph graph)
    {
        var defSites = new Dictionary<int, HashSet<Block>>();

        foreach (var block in graph.Blocks)
        {
            foreach (var operand in block.Def)
            {
                if (operand is not Register register)
                    continue;

                if (!defSites.TryGetValue(register.Number, out var sites))
                    defSites[register.Number] = sites = [];

                sites.Add(block);
            }
        }

        return defSites;
    }

    /// <summary>
    /// Inserts an unresolved phi node at the top of <paramref name="block"/> with one source slot
    /// per predecessor (positionally aligned to <see cref="Block.Predecessors"/>). The destination
    /// and source placeholders are versioned later during renaming.
    /// </summary>
    private void InsertPhiSkeleton(Block block, int regNumber)
    {
        var register = _repr[regNumber];

        var operands = new List<IOperand>(1 + block.Predecessors.Count) { register }; // destination first
        for (var i = 0; i < block.Predecessors.Count; i++)
            operands.Add(register); // one source per predecessor, filled in during renaming

        block.Instructions.Insert(0, new Instruction(-1, OpCode.Phi, operands));
    }

    private void Rename(Block initialBlock, DominatorInfo dominance)
    {
        var remaining = new Stack<(Stack<Block>, List<int>)>();
        remaining.Push((new Stack<Block>([initialBlock]), []));

        while (remaining.Count > 0)
        {
            var (blocks, parentDefinedRegisters) = remaining.Pop();
            if (blocks.Count == 0)
            {
                // Leaving the block: pop the versions it defined.
                foreach (var regNumber in parentDefinedRegisters)
                    _stacks[regNumber].Pop();

                continue;
            }

            var block = blocks.Pop();
            remaining.Push((blocks, parentDefinedRegisters));

            // Register numbers newly defined in this block, so we can pop their versions on the way out.
            var definedHere = new List<int>();

            foreach (var instruction in block.Instructions)
            {
                // A phi's operands belong to the incoming edges, so they are filled by predecessors;
                // only its destination is renamed here.
                if (instruction.OpCode != OpCode.Phi)
                    RewriteUses(instruction);

                if (instruction.Destination is Register definition)
                    instruction.Destination = NewName(definition, definedHere);

                // Nothing to write the new version back into, but taking it off the stack is the point: reads
                // after this one can't reach back past the call
                if (instruction.ImplicitDefinition is { } clobbered)
                    instruction.ImplicitDefinition = NewName(clobbered, definedHere);

                for (var i = 0; i < instruction.Operands.Count; i++)
                {
                    // Taking a slot's address lets the callee assign it, so the slot stops holding anything that reached this point, UNLESS
                    // nothing reads it afterwards, in which case any write is unobservable and the callee is only reading the value it has now
                    if (instruction.Operands[i] is AddressOf { Target: Register addressed })
                        instruction.SetOperand(i, new AddressOf(_clobbering.Contains(instruction)
                            ? NewName(addressed, definedHere)
                            : CurrentVersion(addressed.Number)));
                }
            }

            // Resolve the phi operands of successors that correspond to this block's outgoing edge.
            foreach (var successor in block.Successors)
            {
                var predIndex = successor.Predecessors.IndexOf(block);
                if (predIndex < 0)
                    continue;

                foreach (var phi in successor.Instructions)
                {
                    if (phi.OpCode != OpCode.Phi)
                        continue;

                    var regNumber = ((Register)phi.Operands[0]).Number;
                    phi.SetOperand(1 + predIndex, CurrentVersion(regNumber));
                }
            }

            // Recurse over the dominator tree.
            dominance.DominanceTree.TryGetValue(block, out var children);
            remaining.Push((new Stack<Block>(children ?? []), definedHere));
        }
    }

    private void RewriteUses(Instruction instruction)
    {
        for (var i = 0; i < instruction.Operands.Count; i++)
        {
            var operand = instruction.Operands[i];

            if (operand is Register register)
            {
                instruction.SetOperand(i, CurrentVersion(register.Number));
            }
            else if (operand is MemoryOperand memory)
            {
                if (memory.Base is Register baseRegister)
                    memory.Base = CurrentVersion(baseRegister.Number);
                if (memory.Index is Register indexRegister)
                    memory.Index = CurrentVersion(indexRegister.Number);

                instruction.SetOperand(i, memory); // MemoryOperand is a struct, write the copy back
            }
        }
    }

    /// <summary>
    /// The version of <paramref name="regNumber"/> currently in scope, or the entry value
    /// (version -1) if it has not been defined on the current path.
    /// </summary>
    private Register CurrentVersion(int regNumber)
    {
        if (_stacks.TryGetValue(regNumber, out var stack) && stack.Count > 0)
            return stack.Peek();

        return _repr.TryGetValue(regNumber, out var register) ? register : new Register(regNumber, null);
    }

    private Register NewName(Register register, List<int> definedHere)
    {
        var regNumber = register.Number;

        var version = _counter.TryGetValue(regNumber, out var current) ? current + 1 : 1;
        _counter[regNumber] = version;

        var versioned = register.Copy(version);

        if (!_stacks.TryGetValue(regNumber, out var stack))
            _stacks[regNumber] = stack = new Stack<Register>();

        stack.Push(versioned);
        definedHere.Add(regNumber);

        return versioned;
    }

    /// <summary>
    /// Destroys SSA form by lowering each edge's parallel phi copies into sequential moves.
    /// </summary>
    public static void Remove(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        var nextBlockId = cfg.Blocks.Max(block => block.ID) + 1;

        foreach (var block in cfg.Blocks.ToArray())
        {
            var phiInstructions = block.Instructions
                .Where(i => i.OpCode == OpCode.Phi)
                .ToList();

            if (phiInstructions.Count == 0)
                continue;

            var predecessors = block.Predecessors.ToArray();
            var lowered = new HashSet<Block>();
            for (var predIndex = 0; predIndex < predecessors.Length; predIndex++)
            {
                var predecessor = predecessors[predIndex];
                if (!lowered.Add(predecessor))
                    continue;

                var copies = new List<(LocalVariable Destination, IOperand Source)>();
                foreach (var phi in phiInstructions)
                {
                    if (1 + predIndex >= phi.Operands.Count || phi.Operands[0] is not LocalVariable destination)
                        continue;

                    var source = phi.Operands[1 + predIndex];
                    if (!ReferenceEquals(destination, source))
                        copies.Add((destination, source));
                }

                if (copies.Count == 0)
                    continue;

                var insertionBlock = predecessor.Successors.Any(successor => successor != block)
                    ? SplitEdge(cfg, predecessor, block, nextBlockId++)
                    : predecessor;
                var moves = ScheduleCopies(method, copies);
                var insertAt = insertionBlock.Instructions.Count;
                if (insertAt > 0 && !insertionBlock.Instructions[insertAt - 1].IsFallThrough)
                    insertAt--;
                insertionBlock.Instructions.InsertRange(insertAt, moves);
            }

            foreach (var phi in phiInstructions)
            {
                phi.OpCode = OpCode.Nop;
                phi.SetOperands();
            }
        }

        cfg.RemoveNops();
        cfg.RemoveEmptyBlocks();
    }

    private static Block SplitEdge(ISILControlFlowGraph cfg, Block predecessor, Block successor, int id)
    {
        var edge = new Block
        {
            ID = id,
            BlockType = BlockType.OneWay,
            Predecessors = [predecessor],
            Successors = [successor],
            Instructions = [new Instruction(-1, OpCode.Jump, successor)]
        };

        for (var i = 0; i < predecessor.Successors.Count; i++)
            if (predecessor.Successors[i] == successor)
                predecessor.Successors[i] = edge;

        for (var i = 0; i < successor.Predecessors.Count; i++)
            if (successor.Predecessors[i] == predecessor)
                successor.Predecessors[i] = edge;

        if (predecessor.Instructions.LastOrDefault() is { OpCode: OpCode.Jump or OpCode.ConditionalJump } branch
            && (ReferenceEquals(branch.Operands[0], successor)
                || branch.Operands[0] is Instruction target && successor.Instructions.Contains(target)))
            branch.SetOperand(0, edge);

        cfg.Blocks.Add(edge);
        return edge;
    }

    private static List<Instruction> ScheduleCopies(MethodAnalysisContext method,
        List<(LocalVariable Destination, IOperand Source)> copies)
    {
        var moves = new List<Instruction>();

        while (copies.Count > 0)
        {
            var sources = copies.Select(copy => copy.Source).OfType<LocalVariable>().ToHashSet();
            var ready = copies.FindIndex(copy => !sources.Contains(copy.Destination));
            if (ready >= 0)
            {
                var (destination, source) = copies[ready];
                moves.Add(new Instruction(-1, OpCode.Move, destination, source));
                copies.RemoveAt(ready);
                continue;
            }

            // Every remaining destination is still needed as a source. Save one old value to
            // break a cycle; the scratch must not share a register slot with any real local.
            var saved = copies[0].Destination;
            var name = $"phiTemp{method.Locals.Count}";
            var registerNumber = int.MinValue;
            while (method.Locals.Any(local => local.Register.Number == registerNumber))
                registerNumber++;
            var temporary = new LocalVariable(name, new Register(registerNumber, name), saved.Type);
            method.Locals.Add(temporary);
            moves.Add(new Instruction(-1, OpCode.Move, temporary, saved));

            for (var i = 0; i < copies.Count; i++)
                if (ReferenceEquals(copies[i].Source, saved))
                    copies[i] = (copies[i].Destination, temporary);
        }

        return moves;
    }
}
