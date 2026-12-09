using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// Post-SSA copy and constant cleanup. After phi lowering, a local can have several definitions,
/// so a copy is forwarded only along paths where both the destination and its source remain valid.
/// </summary>
public static class Simplifier
{
    public static void Simplify(MethodAnalysisContext method)
    {
        var context = new SimplifierContext(method);
        context.Process();
    }

    private readonly ref struct SimplifierContext(MethodAnalysisContext method)
    {
        private readonly ISILControlFlowGraph _graph = method.ControlFlowGraph!;
        private readonly MethodAnalysisContext _method = method;

        public void Process()
        {
            InlineMoves(localsOnly: true);
            while (InlineMoves(localsOnly: false)) ;
            InlineMoves(localsOnly: true);

            _graph.RemoveNops();
            _graph.RemoveEmptyBlocks();
        }

        private bool InlineMoves(bool localsOnly)
        {
            var changed = false;
            var definitionCounts = CountDefinitions();
            var visited = new HashSet<Block> { _graph.EntryBlock };
            var queue = new Queue<Block>();
            queue.Enqueue(_graph.EntryBlock);

            while (queue.Count > 0)
            {
                var block = queue.Dequeue();
                for (var i = 0; i < block.Instructions.Count; i++)
                {
                    var instruction = block.Instructions[i];
                    if (instruction is not { OpCode: OpCode.Move, Operands: [LocalVariable local, var replacement] })
                        continue;

                    if (localsOnly)
                    {
                        if (replacement is not LocalVariable)
                            continue;
                    }
                    else if (!IsLocalUsedAfterInstruction(block, i + 1, local, out var usedByAddress) || usedByAddress)
                    {
                        continue;
                    }

                    ReplaceLocalsUntilReassignment(block, i + 1, local, replacement, definitionCounts);
                    if (IsLocalUsedAfterInstruction(block, i + 1, local, out _))
                        continue;

                    // A frame slot can still be read through another name for the same storage,
                    // which only StackStructRecovery can see.
                    if (StackStructRecovery.StackOffsetOf(local) != null)
                        continue;

                    if (localsOnly && definitionCounts[local.Register] == 1 && !_method.ParameterLocals.Contains(local))
                        _method.Locals.Remove(local);

                    instruction.OpCode = OpCode.Nop;
                    instruction.SetOperands();
                    changed = true;
                }

                foreach (var successor in block.Successors)
                    if (visited.Add(successor))
                        queue.Enqueue(successor);
            }

            return changed;
        }

        private Dictionary<Register, int> CountDefinitions()
        {
            var counts = new Dictionary<Register, int>();
            foreach (var instruction in _graph.Blocks.SelectMany(block => block.Instructions))
            {
                if (instruction.Destination is LocalVariable local)
                    Count(local.Register);
                if (instruction.ImplicitDefinition is { } implicitDefinition)
                    Count(implicitDefinition);
            }

            return counts;

            void Count(Register register) =>
                counts[register] = counts.TryGetValue(register, out var count) ? count + 1 : 1;
        }

        private static void ReplaceLocalsUntilReassignment(Block startBlock, int startIndex, LocalVariable local,
            IOperand replacement, Dictionary<Register, int> definitionCounts)
        {
            var dependencies = ReferencedLocals(replacement).ToHashSet();
            dependencies.Add(local);
            var registers = dependencies.Select(dependency => dependency.Register).ToHashSet();
            var stopAtJoins = registers.Any(register => definitionCounts.TryGetValue(register, out var count) && count > 1);
            var readsMemory = ReadsMutableMemory(replacement);

            var visited = new HashSet<Block> { startBlock };
            var availableAfter = new HashSet<Block>();
            var remaining = new Stack<(Block, int)>();
            remaining.Push((startBlock, startIndex));

            while (remaining.Count > 0)
            {
                var (currentBlock, index) = remaining.Pop();
                var reassigned = false;
                for (var i = index; i < currentBlock.Instructions.Count; i++)
                {
                    var instruction = currentBlock.Instructions[i];
                    var destination = instruction.Destination as LocalVariable;
                    var destinationIndex = LocalDestinationIndex(instruction, destination);
                    for (var j = 0; j < instruction.Operands.Count; j++)
                    {
                        if (j != destinationIndex && ReplaceOperand(instruction.Operands[j], local, replacement) is { } rewritten)
                            instruction.SetOperand(j, rewritten);
                    }

                    // Stores evaluate their sources, including their addresses, before the write.
                    // A memory-reading replacement cannot be forwarded past any subsequent store or call.
                    if ((destination != null && dependencies.Contains(destination))
                        || (instruction.ImplicitDefinition is { } implicitDefinition && registers.Contains(implicitDefinition))
                        || (readsMemory && MayWriteMemory(instruction)))
                    {
                        reassigned = true;
                        break;
                    }
                }

                if (reassigned)
                    continue;

                availableAfter.Add(currentBlock);
                foreach (var successor in currentBlock.Successors)
                {
                    // Even a single definition may be on another arm. The copy must reach every
                    // predecessor before we rewrite a join.
                    if (successor.Predecessors.Count > 1
                        && (stopAtJoins || !successor.Predecessors.All(availableAfter.Contains)))
                        continue;
                    if (visited.Add(successor))
                        remaining.Push((successor, 0));
                }
            }
        }

        private static bool IsLocalUsedAfterInstruction(Block startBlock, int startIndex, LocalVariable local, out bool usedByAddress)
        {
            usedByAddress = false;
            var visited = new HashSet<Block>();
            var remaining = new Stack<(Block, int)>();
            // Re-entering the start block via a backedge can reach uses before the copy.
            remaining.Push((startBlock, startIndex));

            while (remaining.Count > 0)
            {
                var (block, index) = remaining.Pop();
                var reassigned = false;
                for (var i = index; i < block.Instructions.Count; i++)
                {
                    var instruction = block.Instructions[i];
                    var destination = instruction.Destination as LocalVariable;
                    var destinationIndex = LocalDestinationIndex(instruction, destination);
                    for (var j = 0; j < instruction.Operands.Count; j++)
                    {
                        var operand = instruction.Operands[j];
                        if (j != destinationIndex && ReferencedLocals(operand).Contains(local))
                        {
                            usedByAddress = operand is not LocalVariable;
                            return true;
                        }
                    }

                    if (destination == local || instruction.ImplicitDefinition == local.Register)
                    {
                        reassigned = true;
                        break;
                    }
                }

                if (reassigned)
                    continue;

                foreach (var successor in block.Successors)
                    if (visited.Add(successor))
                        remaining.Push((successor, 0));
            }

            return false;
        }

        private static int LocalDestinationIndex(Instruction instruction, LocalVariable? destination)
        {
            if (destination == null)
                return -1;
            return instruction.OpCode is OpCode.Call or OpCode.IndirectCall ? 1 : 0;
        }

        private static IEnumerable<LocalVariable> ReferencedLocals(IOperand? operand) =>
            Instruction.EnumerateLocals(operand, includeStaticFieldReceivers: false);

        private static bool ReadsMutableMemory(IOperand operand) => operand switch
        {
            FieldReference or ArrayAccess => true,
            // Il2CppClass metadata pointers (e.g. static_fields at +0xB8, element_class at +0x40) are immutable.
            MemoryOperand { Base: RuntimeClassTypeAnalysisContext } => false,
            MemoryOperand { Base: LocalVariable { Type: RuntimeClassTypeAnalysisContext } } => false,
            MemoryOperand => true,
            _ => false,
        };

        private static bool MayWriteMemory(Instruction instruction) =>
            instruction.IsCall
            || instruction.OpCode is OpCode.IndirectCall or OpCode.IndirectJump
            || instruction.Destination is FieldReference or MemoryOperand or ArrayAccess;

        // Compound operands may be shared, so build a new operand instead of mutating it.
        private static IOperand? ReplaceOperand(IOperand operand, LocalVariable local, IOperand replacement)
        {
            if (ReferenceEquals(operand, local))
                return replacement;
            if (replacement is not LocalVariable source)
                return null;

            return operand switch
            {
                MemoryOperand memory when ReferenceEquals(memory.Base, local) || ReferenceEquals(memory.Index, local)
                    => new MemoryOperand(ReferenceEquals(memory.Base, local) ? source : memory.Base,
                        ReferenceEquals(memory.Index, local) ? source : memory.Index, memory.Addend, memory.Scale),
                FieldReference field when !field.RootField.IsStatic && field.Local == local
                    && SsaSimplifier.IsCompatibleFieldReceiver(field, source)
                    => new FieldReference(field.Chain, source, field.Offset),
                ArrayAccess array when array.GetType() == typeof(ArrayAccess)
                    && (array.Array == local || ReplaceOperand(array.Index, local, source) != null)
                    => new ArrayAccess(array.Array == local ? source : array.Array,
                        ReplaceOperand(array.Index, local, source) ?? array.Index),
                ArrayLength length when length.Array == local => new ArrayLength(source),
                // &local refers to the storage itself; only a computed address can be rewritten.
                AddressOf { Target: not LocalVariable } address when ReplaceOperand(address.Target, local, source) is { } target
                    => new AddressOf(target),
                _ => null
            };
        }
    }
}
