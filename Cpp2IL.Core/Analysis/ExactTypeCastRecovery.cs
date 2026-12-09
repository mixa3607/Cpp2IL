using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// An exact class comparison is an isinst for sealed reference types. For other classes,
// the comparison must stay exact, but the equality edge still proves a narrower receiver.
public static class ExactTypeCastRecovery
{
    public static void Run(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        var defs = MetadataResolver.GetSsaDefinitions(cfg);
        var changed = false;

        foreach (var guard in cfg.Blocks)
        {
            if (guard.Instructions.Count == 0 || guard.Successors is not [var first, var second]
                || guard.Instructions[^1] is not { OpCode: OpCode.ConditionalJump, Operands: [Block taken, LocalVariable condition] }
                || !defs.TryGetValue(condition, out var test)
                || test.OpCode is not (OpCode.CheckEqual or OpCode.CheckNotEqual)
                || test.Operands is not [_, var left, var right])
                continue;

            if (!TryMatch(left, right, defs, out var obj, out var target)
                && !TryMatch(right, left, defs, out obj, out target))
                continue;

            var other = taken == first ? second : first;
            var success = test.OpCode == OpCode.CheckEqual ? taken : other;
            var narrowed = new LocalVariable($"exactcast_{method.Locals.Count}", obj.Register) { Type = target };
            var branch = guard.Instructions[^1];
            var cast = new Instruction(branch.Index, OpCode.IsInst, narrowed, target, obj);

            if (target.IsSealed)
                branch.SetOperands(success, narrowed);

            guard.Instructions.Insert(guard.Instructions.Count - 1, cast);
            method.Locals.Add(narrowed);
            NarrowUses(cfg, guard, success, obj, narrowed, defs);
            changed = true;
        }

        if (changed)
            DeadCodeEliminator.EliminateDeadRegisters(cfg);
    }

    private static bool TryMatch(IOperand klass, IOperand metadata, Dictionary<LocalVariable, Instruction> defs,
        out LocalVariable obj, out TypeAnalysisContext target)
    {
        obj = null!;
        target = null!;
        if (ChaseMoves(klass, defs) is not MemoryOperand { Index: null, Scale: 0, Addend: 0, Base: LocalVariable candidate }
            || candidate.Type is { IsValueType: true } or RuntimeClassTypeAnalysisContext or RuntimeTypeAnalysisContext
                or StaticFieldStorageTypeAnalysisContext or RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext
                or MethodRgctxTableTypeAnalysisContext or RgctxTableTypeAnalysisContext or WrappedTypeAnalysisContext
            || KeyFunctionRecovery.ResolveClassMetadata(metadata, defs) is not { IsValueType: false, IsInterface: false, IsAbstract: false } type
            || type is WrappedTypeAnalysisContext or GenericParameterTypeAnalysisContext
            || ReferenceEquals(candidate.Type, type))
            return false;

        obj = candidate;
        target = type;
        return true;
    }

    internal static IOperand? ChaseMoves(IOperand operand, Dictionary<LocalVariable, Instruction> defs)
    {
        HashSet<LocalVariable>? visited = null;
        while (operand is LocalVariable local && defs.TryGetValue(local, out var definition)
               && definition is { OpCode: OpCode.Move, Operands: [_, var source] })
        {
            if (!(visited ??= []).Add(local))
                return null;
            operand = source;
        }

        return operand;
    }

    // Removing the proof edge divides blocks into those still reachable from entry and those
    // reachable only through the successful check. This includes loop headers with backedges.
    internal static HashSet<Block> EdgeDominatedBlocks(ISILControlFlowGraph cfg, Block guard, Block success)
    {
        var reachableWithoutGuardEdge = new HashSet<Block>();
        var work = new Stack<Block>();
        work.Push(cfg.EntryBlock);
        while (work.Count != 0)
        {
            var block = work.Pop();
            if (!reachableWithoutGuardEdge.Add(block))
                continue;
            foreach (var next in block.Successors)
                if (block != guard || next != success)
                    work.Push(next);
        }

        var dominated = new HashSet<Block>();
        work.Push(success);
        while (work.Count != 0)
        {
            var block = work.Pop();
            if (reachableWithoutGuardEdge.Contains(block) || !dominated.Add(block))
                continue;
            foreach (var next in block.Successors)
                work.Push(next);
        }

        return dominated;
    }

    internal static void NarrowUses(ISILControlFlowGraph cfg, Block guard, Block success, LocalVariable obj,
        LocalVariable narrowed, Dictionary<LocalVariable, Instruction> defs)
    {
        var dominated = EdgeDominatedBlocks(cfg, guard, success);
        var root = MetadataResolver.ChaseCopies(defs, obj);
        if (root == null)
            return;
        var aliases = defs.Keys.Where(local => ReferenceEquals(MetadataResolver.ChaseCopies(defs, local), root)).ToHashSet();
        aliases.Add(obj);
        aliases.Add((LocalVariable)root);

        foreach (var block in cfg.Blocks)
        {
            foreach (var instruction in block.Instructions)
            {
                if (instruction.OpCode == OpCode.Phi)
                {
                    for (var i = 1; i < instruction.Operands.Count; i++)
                    {
                        var predecessor = block.Predecessors[i - 1];
                        if ((dominated.Contains(predecessor) || predecessor == guard && block == success)
                            && instruction.Operands[i] is LocalVariable input && aliases.Contains(input))
                            instruction.SetOperand(i, narrowed);
                    }
                    continue;
                }

                if (!dominated.Contains(block))
                    continue;

                var destination = instruction.Destination;
                for (var i = 0; i < instruction.Operands.Count; i++)
                {
                    var operand = instruction.Operands[i];
                    if (operand is LocalVariable local && ReferenceEquals(local, destination))
                        continue;
                    var replacement = Replace(operand, aliases, narrowed);
                    if (!Equals(replacement, operand))
                        instruction.SetOperand(i, replacement);
                }

                if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable { Type: RuntimeClassTypeAnalysisContext } klass,
                             MemoryOperand { Base: LocalVariable receiver, Index: null, Scale: 0, Addend: 0 }] }
                         && ReferenceEquals(receiver, narrowed))
                    klass.Type = new RuntimeClassTypeAnalysisContext(narrowed.Type!, narrowed.Type!.DeclaringAssembly);
            }
        }

        PropagateNarrowedType(cfg, narrowed);
    }

    // A conditional move can first merge the narrowed value with null, then merge it with null
    // again on an outer null check. Earlier type inference may have typed those results as Object.
    private static void PropagateNarrowedType(ISILControlFlowGraph cfg, LocalVariable narrowed)
    {
        var proven = new HashSet<LocalVariable> { narrowed };
        var changed = true;
        while (changed)
        {
            changed = false;
            foreach (var block in cfg.Blocks)
            foreach (var instruction in block.Instructions)
            {
                if (instruction.OpCode is not (OpCode.Move or OpCode.Phi)
                    || instruction.Destination is not LocalVariable result || proven.Contains(result))
                    continue;

                var inputs = instruction.Operands.Skip(1);
                if (inputs.Any(input => input is LocalVariable local && proven.Contains(local))
                    && inputs.All(input => input is Immediate { Value: 0 }
                        || input is LocalVariable local && ReferenceEquals(local.Type, narrowed.Type)))
                {
                    result.Type = narrowed.Type;
                    proven.Add(result);
                    changed = true;
                }
            }
        }
    }

    private static IOperand Replace(IOperand operand, HashSet<LocalVariable> aliases, LocalVariable narrowed) => operand switch
    {
        LocalVariable local when aliases.Contains(local) => narrowed,
        MemoryOperand { Base: LocalVariable local } memory when aliases.Contains(local)
            => new MemoryOperand(narrowed, memory.Index, memory.Addend, memory.Scale),
        FieldReference field when !field.RootField.IsStatic && aliases.Contains(field.Local) => new FieldReference(field.Chain, narrowed, field.Offset),
        ArrayAccess access when aliases.Contains(access.Array) => new ArrayAccess(narrowed, access.Index),
        ArrayLength length when aliases.Contains(length.Array) => new ArrayLength(narrowed),
        AddressOf { Target: not LocalVariable } address => new AddressOf(Replace(address.Target, aliases, narrowed)),
        _ => operand,
    };
}
