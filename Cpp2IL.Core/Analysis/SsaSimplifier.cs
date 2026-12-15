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
        var addressedLocals = new HashSet<LocalVariable>();
        var addressedStackOffsets = new HashSet<long>();
        foreach (var block in cfg.Blocks)
            foreach (var instruction in block.Instructions)
                foreach (var operand in instruction.Operands)
                    if (operand is AddressOf { Target: LocalVariable addressed })
                    {
                        addressedLocals.Add(addressed);
                        if (StackStructRecovery.StackOffsetOf(addressed) is { } addressedOffset)
                            addressedStackOffsets.Add(addressedOffset);
                    }

        // dest -> value for every forwardable copy/constant. SSA's single-assignment property means a
        // local is defined at most once, so there is never a conflicting entry for the same key.
        var forwarded = new Dictionary<LocalVariable, IOperand>();

        foreach (var block in cfg.Blocks)
            foreach (var instruction in block.Instructions)
                if (instruction.OpCode == OpCode.Move
                    && instruction.Operands[0] is LocalVariable dest
                    && !parameterLocals.Contains(dest)
                    && !addressedLocals.Contains(dest)
                    && !(StackStructRecovery.StackOffsetOf(dest) is { } destOffset
                         && HasLowerOffset(addressedStackOffsets, destOffset))
                    && IsForwardable(instruction.Operands[1]))
                    forwarded[dest] = instruction.Operands[1];

        if (forwarded.Count > 0)
        {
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

        // Fold address-materialized field/array pointers (e.g. `lea r8, [this+0x18]; mov [r8], val`)
        // into the MemoryOperand directly so field and array recovery can resolve them cleanly.
        if (FoldMemoryAddresses(cfg))
            DeadCodeEliminator.EliminateDeadRegisters(cfg);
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

                // Same as a memory base: the object a field is read from must stay a local,
                // and must not cross the value-type / reference-type boundary of the field's owner.
                case FieldReference { Local: { } fieldLocal } field
                    when resolved.TryGetValue(fieldLocal, out var fieldValue)
                         && fieldValue is LocalVariable fieldReplacement
                         && IsCompatibleFieldReceiver(field, fieldReplacement):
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
                         && addressedFieldValue is LocalVariable addressedFieldReplacement
                         && IsCompatibleFieldReceiver(addressedField, addressedFieldReplacement):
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

    // Folds SSA address-computation chains (`addr = base + imm`, or `elem = (arr + 0x20) + idx * scale`)
    // directly into MemoryOperand addressing modes so field and array recovery see `[base + off]`
    // rather than an untyped materialized slot pointer (e.g., left behind after write-barrier removal).
    internal static bool FoldMemoryAddresses(ISILControlFlowGraph cfg)
    {
        var defs = MetadataResolver.GetSsaDefinitions(cfg);
        var changed = false;

        foreach (var block in cfg.Blocks)
        {
            foreach (var instruction in block.Instructions)
            {
                for (var i = 0; i < instruction.Operands.Count; i++)
                {
                    if (instruction.Operands[i] is not MemoryOperand memory)
                        continue;

                    if (TryFoldMemoryOperand(memory, defs, out var folded))
                    {
                        instruction.SetOperand(i, folded);
                        changed = true;
                    }
                }
            }
        }

        return changed;
    }

    private static bool TryFoldMemoryOperand(MemoryOperand memory, Dictionary<LocalVariable, Instruction> defs, out MemoryOperand folded)
    {
        folded = memory;
        var current = memory;
        var foldedAdd = false;

        for (var hops = 0; hops < 8 && current.Base is LocalVariable baseLocal; hops++)
        {
            if (StackStructRecovery.StackOffsetOf(baseLocal) != null
                || !defs.TryGetValue(baseLocal, out var def))
                break;

            if (def is { OpCode: OpCode.Move, Operands: [_, LocalVariable copySrc] }
                && StackStructRecovery.StackOffsetOf(copySrc) == null)
            {
                // Walk through SSA copies only to reach an underlying Add; never replace a
                // copy with its source unless an Add is actually folded, so narrowed/typed
                // locals are never degraded prematurely.
                current.Base = copySrc;
                continue;
            }

            if (def is { OpCode: OpCode.Add, Operands: [_, var left, var right] })
            {
                LocalVariable? innerBase = null;
                long immOffset = 0;

                if (left is LocalVariable lb && right is Immediate ri)
                {
                    innerBase = lb;
                    immOffset = ri.Value;
                }
                else if (right is LocalVariable rb && left is Immediate li)
                {
                    innerBase = rb;
                    immOffset = li.Value;
                }

                if (innerBase != null)
                {
                    // Only fold reasonable non-negative field/element offsets into non-scalar-numeric bases,
                    // and never fold a loop induction cursor (`p = phi(..., p_next); p_next = p + stride`).
                    if (immOffset is >= 0 and <= 0x100000
                        && current.Addend + immOffset >= 0
                        && !IsScalarNumeric(innerBase.Type)
                        && !IsPhiBackEdge(innerBase, baseLocal, defs))
                    {
                        current.Base = innerBase;
                        current.Addend += immOffset;
                        folded = current;
                        foldedAdd = true;
                        continue;
                    }

                    break;
                }

                // Fold `lea r8, [arr+0x20]; lea r8, [r8 + i*scale]; mov [r8], val` -> `[arr + i*scale + 0x20]`.
                if (current.Index == null && current.Scale == 0
                    && left is LocalVariable leftLocal && right is LocalVariable rightLocal
                    && TryMatchArrayElementSum(leftLocal, rightLocal, defs, out var arrBase, out var arrAddend, out var idxLocal, out var scale)
                    && current.Addend + arrAddend >= 0)
                {
                    current.Base = arrBase;
                    current.Index = idxLocal;
                    current.Scale = scale;
                    current.Addend += arrAddend;
                    folded = current;
                    foldedAdd = true;
                    continue;
                }
            }

            break;
        }

        return foldedAdd;
    }

    private static bool TryMatchArrayElementSum(LocalVariable left, LocalVariable right, Dictionary<LocalVariable, Instruction> defs,
        out LocalVariable arrayLocal, out long addend, out LocalVariable indexLocal, out int scale)
    {
        if (TryResolveArrayBase(left, defs, out arrayLocal, out addend) && TryResolveScaledIndex(right, defs, out indexLocal, out scale))
            return true;

        if (TryResolveArrayBase(right, defs, out arrayLocal, out addend) && TryResolveScaledIndex(left, defs, out indexLocal, out scale))
            return true;

        arrayLocal = null!;
        addend = 0;
        indexLocal = null!;
        scale = 0;
        return false;
    }

    private static bool TryResolveArrayBase(LocalVariable local, Dictionary<LocalVariable, Instruction> defs,
        out LocalVariable arrayLocal, out long addend)
    {
        var current = local;
        long total = 0;

        for (var hops = 0; hops < 6; hops++)
        {
            if (current.Type is SzArrayTypeAnalysisContext)
            {
                arrayLocal = current;
                addend = total;
                return true;
            }

            if (!defs.TryGetValue(current, out var def))
                break;

            if (def is { OpCode: OpCode.Move, Operands: [_, LocalVariable copy] })
            {
                current = copy;
                continue;
            }

            if (def is { OpCode: OpCode.Add, Operands: [_, LocalVariable inner, Immediate imm] } && imm.Value is >= 0 and <= 0x100000)
            {
                total += imm.Value;
                current = inner;
                continue;
            }

            if (def is { OpCode: OpCode.Add, Operands: [_, Immediate imm2, LocalVariable inner2] } && imm2.Value is >= 0 and <= 0x100000)
            {
                total += imm2.Value;
                current = inner2;
                continue;
            }

            break;
        }

        arrayLocal = null!;
        addend = 0;
        return false;
    }

    private static bool TryResolveScaledIndex(LocalVariable local, Dictionary<LocalVariable, Instruction> defs,
        out LocalVariable indexLocal, out int scale)
    {
        if (defs.TryGetValue(local, out var def))
        {
            if (def is { OpCode: OpCode.Multiply, Operands: [_, LocalVariable mulIdx, Immediate { Value: 1 or 2 or 4 or 8 } mulScale] })
            {
                indexLocal = mulIdx;
                scale = (int)mulScale.Value;
                return true;
            }

            if (def is { OpCode: OpCode.Multiply, Operands: [_, Immediate { Value: 1 or 2 or 4 or 8 } mulScale2, LocalVariable mulIdx2] })
            {
                indexLocal = mulIdx2;
                scale = (int)mulScale2.Value;
                return true;
            }

            if (def is { OpCode: OpCode.ShiftLeft, Operands: [_, LocalVariable shIdx, Immediate { Value: >= 0 and <= 3 } shAmount] })
            {
                indexLocal = shIdx;
                scale = 1 << (int)shAmount.Value;
                return true;
            }
        }

        indexLocal = local;
        scale = 1;
        return true;
    }

    private static bool IsScalarNumeric(TypeAnalysisContext? type) =>
        type != null && (type.IsEnumType || type.FullName is
            "System.Boolean" or "System.Byte" or "System.SByte"
            or "System.Int16" or "System.UInt16" or "System.Char"
            or "System.Int32" or "System.UInt32"
            or "System.Int64" or "System.UInt64"
            or "System.Single" or "System.Double");

    private static bool IsPhiBackEdge(LocalVariable phiLocal, LocalVariable stepLocal, Dictionary<LocalVariable, Instruction> defs)
    {
        if (!defs.TryGetValue(phiLocal, out var def) || def.OpCode != OpCode.Phi)
            return false;

        for (var i = 1; i < def.Operands.Count; i++)
            if (ReferenceEquals(def.Operands[i], stepLocal))
                return true;

        return false;
    }

    internal static bool IsCompatibleFieldReceiver(FieldReference field, LocalVariable replacement)
    {
        if (field.RootField.DeclaringType is not { } owner || replacement.Type is not { } actual)
            return true;
        return owner.IsValueType == actual.IsValueType;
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
