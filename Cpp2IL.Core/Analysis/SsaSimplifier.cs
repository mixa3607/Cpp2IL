using System.Collections.Generic;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// Copy and constant propagation, performed while the graph is still in SSA form.
/// </summary>
public static class SsaSimplifier
{
    public static void Run(MethodAnalysisContext method) => Run(method.ControlFlowGraph!, method.ParameterLocals);

    public static void Run(ISILControlFlowGraph cfg, List<LocalVariable> parameterLocals)
    {
        // A stack sub-slot whose address overlaps an earlier addressed stack slot (e.g., the `.z`
        // lane at [rsp+28h] of a Vector3 whose address &stack_20 was handed to an unresolved
        // indirect icall like Transform.get_position_Injected) can be overwritten behind SSA's
        // back. Forwarding its pre-call zero-init across the call would clobber `.z` to 0f before
        // InternalCallGuardRemover and StackStructRecovery get to recover it.
        var addressedStackOffsets = new HashSet<long>();
        foreach (var block in cfg.Blocks)
            foreach (var instruction in block.Instructions)
                foreach (var operand in instruction.Operands)
                    if (operand is AddressOf { Target: LocalVariable addressed }
                        && StackStructRecovery.StackOffsetOf(addressed) is { } addressedOffset)
                        addressedStackOffsets.Add(addressedOffset);

        // dest -> value for every forwardable copy/constant. SSA's single-assignment property means a
        // local is defined at most once, so there is never a conflicting entry for the same key.
        var forwarded = new Dictionary<LocalVariable, IOperand>();

        foreach (var block in cfg.Blocks)
            foreach (var instruction in block.Instructions)
                if (instruction.OpCode == OpCode.Move
                    && instruction.Operands[0] is LocalVariable dest
                    && !parameterLocals.Contains(dest)
                    && !(StackStructRecovery.StackOffsetOf(dest) is { } destOffset
                         && HasLowerOffset(addressedStackOffsets, destOffset))
                    && IsForwardable(instruction.Operands[1]))
                    forwarded[dest] = instruction.Operands[1];

        if (forwarded.Count == 0)
            return;

        // Collapse copy chains (t1 := a; t2 := t1; ...) so each local maps straight to its final value.
        var resolved = new Dictionary<LocalVariable, IOperand>();
        foreach (var dest in forwarded.Keys)
            resolved[dest] = Resolve(dest, forwarded);

        // One global substitution of every use.
        foreach (var block in cfg.Blocks)
            foreach (var instruction in block.Instructions)
                ReplaceUses(instruction, resolved);

        // A forwarded local is dead now unless a use still needs its storage or requires a local
        // operand and could not take its value. Drop the defining Move only
        // once the local truly has no reads left; the leftover nops are cleared by SsaForm.Remove.
        // A frame slot can be written lane by lane through the offset-named local the lifter gave
        // it while another name for the same storage reads it back. Only StackStructRecovery can
        // prove such a write dead, so it keeps its definition here even though nothing reads the
        // local yet.
        var reads = CollectReadLocals(cfg);
        foreach (var block in cfg.Blocks)
            foreach (var instruction in block.Instructions)
                if (instruction.OpCode == OpCode.Move
                    && instruction.Operands[0] is LocalVariable dest
                    && forwarded.ContainsKey(dest)
                    && !reads.Contains(dest)
                    && StackStructRecovery.StackOffsetOf(dest) == null)
                {
                    instruction.OpCode = OpCode.Nop;
                    instruction.SetOperands();
                }
    }

    // Follows local-to-local copies to the end of the chain. The visited set guards against a cycle a
    // malformed graph could present; a well-formed SSA graph (definitions dominate uses) has none.
    private static IOperand Resolve(LocalVariable dest, Dictionary<LocalVariable, IOperand> forwarded)
    {
        var value = forwarded[dest];
        var visited = new HashSet<LocalVariable> { dest };

        while (value is LocalVariable next && forwarded.TryGetValue(next, out var nextValue) && visited.Add(next))
            value = nextValue;

        return value;
    }

    private static void ReplaceUses(Instruction instruction, Dictionary<LocalVariable, IOperand> resolved)
    {
        // The single definition position (a Move/Call destination local) must not be rewritten - only
        // reads are forwarded. In SSA the local being eliminated never appears as a use of itself, so
        // skipping just its own definition operand is sufficient.
        var destination = instruction.Destination;

        for (var i = 0; i < instruction.Operands.Count; i++)
        {
            switch (instruction.Operands[i])
            {
                case LocalVariable local when !ReferenceEquals(local, destination) && resolved.TryGetValue(local, out var value):
                    instruction.SetOperand(i, value);
                    break;

                // A memory base/index must stay an address-holding local, so only a local replacement
                // is substituted there; a constant is left in place (which keeps the source Move alive).
                case MemoryOperand memory:
                    if (memory.Base is LocalVariable baseLocal && resolved.TryGetValue(baseLocal, out var baseValue) && baseValue is LocalVariable baseReplacement)
                        memory.Base = baseReplacement;
                    if (memory.Index is LocalVariable indexLocal && resolved.TryGetValue(indexLocal, out var indexValue) && indexValue is LocalVariable indexReplacement)
                        memory.Index = indexReplacement;
                    instruction.SetOperand(i, memory); // MemoryOperand is a struct, write the copy back
                    break;

                // Same as a memory base: the object a field is read from must stay a local.
                case FieldReference { Local: { } fieldLocal } field when resolved.TryGetValue(fieldLocal, out var fieldValue) && fieldValue is LocalVariable fieldReplacement:
                    field.Local = fieldReplacement;
                    break;

                case ArrayAccess access:
                    ForwardArrayAccess(access, resolved);
                    break;

                case AddressOf { Target: ArrayAccess addressedElement }:
                    ForwardArrayAccess(addressedElement, resolved);
                    break;

                case ArrayLength length when resolved.TryGetValue(length.Array, out var lengthValue) && lengthValue is LocalVariable lengthReplacement:
                    length.Array = lengthReplacement;
                    break;

                case AddressOf { Target: FieldReference { Local: { } addressedFieldLocal } addressedField }
                    when resolved.TryGetValue(addressedFieldLocal, out var addressedFieldValue)
                         && addressedFieldValue is LocalVariable addressedFieldReplacement:
                    addressedField.Local = addressedFieldReplacement;
                    break;

                // An addressed local is a storage location. Forwarding its value would redirect
                // writes through a ref/out argument to a different location.
                case AddressOf { Target: LocalVariable }:
                    break;
            }
        }
    }

    private static void ForwardArrayAccess(ArrayAccess access, Dictionary<LocalVariable, IOperand> resolved)
    {
        if (resolved.TryGetValue(access.Array, out var arrayValue) && arrayValue is LocalVariable arrayReplacement)
            access.Array = arrayReplacement;
        if (access.Index is LocalVariable index && resolved.TryGetValue(index, out var indexReplacement))
            access.Index = indexReplacement;
        else if (access.Index is FieldReference { Local: { } indexFieldLocal } indexField
                 && resolved.TryGetValue(indexFieldLocal, out var indexFieldValue)
                 && indexFieldValue is LocalVariable indexFieldReplacement)
            indexField.Local = indexFieldReplacement;
    }

    // Every local read by some instruction. The single write position (a plain local destination) is
    // excluded; composite operands still contribute the locals needed to access their storage.
    private static HashSet<LocalVariable> CollectReadLocals(ISILControlFlowGraph cfg)
    {
        var reads = new HashSet<LocalVariable>();

        foreach (var block in cfg.Blocks)
            foreach (var instruction in block.Instructions)
            {
                var destination = instruction.Destination as LocalVariable;

                foreach (var operand in instruction.Operands)
                {
                    if (ReferenceEquals(operand, destination))
                        continue;

                    foreach (var local in Instruction.EnumerateLocals(operand, includeStaticFieldReceivers: true))
                        reads.Add(local);
                }
            }

        return reads;
    }

    private static bool HasLowerOffset(HashSet<long> offsets, long target)
    {
        foreach (var offset in offsets)
            if (offset < target)
                return true;
        return false;
    }

    // Storage reads are excluded so a load is never re-executed or moved past a write.
    private static bool IsForwardable(IOperand value) =>
        value switch
        {
            LocalVariable => true,
            MemoryOperand or FieldReference or ArrayAccess or ArrayLength => false,
            _ => true
        };
}
