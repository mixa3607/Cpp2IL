using System.Collections.Generic;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using LibCpp2IL.BinaryStructures;

namespace Cpp2IL.Core.Analysis;

public static partial class MetadataResolver
{
    // Il2CppClass::static_fields, the block a class's static field offsets are relative to.
    private const long StaticFieldsOffset64 = Il2CppRuntimeOffsets.ClassStaticFields64;
    private const long StaticFieldsOffset32 = 0x5C;

    /// <summary>
    /// Replaces every <c>[base + addend]</c> memory operand whose base is a typed local with a
    /// <see cref="FieldReference"/> to the field at that offset. Returns whether any operand was
    /// resolved this pass, so the type/field fixpoint can detect convergence: as more bases become
    /// typed (a field load types its result, which is the base of the next load), more offsets
    /// resolve, so this is re-run until it stops finding new fields.
    /// </summary>
    public static bool ResolveFieldOffsets(MethodAnalysisContext method, bool includeNested = false)
    {
        var changed = false;
        List<(Block Block, Instruction Use, Instruction Read)>? leadReads = null;
        List<(Block Block, Instruction After, List<Instruction> Extra)>? coalescedExtras = null;

        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            for (var i = 0; i < instruction.Operands.Count; i++)
            {
                var operand = instruction.Operands[i];

                if (operand is not MemoryOperand memory)
                    continue;

                // Has to be [base (local) + addend (field offset)]
                if (memory.Index != null || memory.Scale != 0)
                    continue;

                if (memory.Base is not LocalVariable { Type: { } localType } local
                    || memory.Addend is < 0 or > int.MaxValue)
                {
                    // `typeof(T)` in a register followed by klass->static_fields: name the handle
                    // (and the storage it yields) so the reads through it resolve to T's statics.
                    if (memory is { Index: null, Scale: 0, Base: LocalVariable { Type: null } untyped }
                        && memory.Addend == (method.AppContext.Binary.is32Bit ? StaticFieldsOffset32 : StaticFieldsOffset64)
                        && TypeHandleOf(method, untyped) is { } handle)
                    {
                        untyped.Type = new RuntimeClassTypeAnalysisContext(handle, handle.DeclaringAssembly);
                        if (instruction is { OpCode: OpCode.Move, Destination: LocalVariable storage }
                            && storage.Type is not StaticFieldStorageTypeAnalysisContext)
                            storage.Type = new StaticFieldStorageTypeAnalysisContext(handle, handle.DeclaringAssembly);
                        changed = true;
                    }
                    continue;
                }

                var isStatic = localType is StaticFieldStorageTypeAnalysisContext;
                var owner = localType switch
                {
                    StaticFieldStorageTypeAnalysisContext storage => storage.OwnerType,
                    ByRefTypeAnalysisContext { ElementType: { IsValueType: true } element } => element,
                    _ => localType
                };

                if (memory.Addend == 0 && (owner.Type.IsIl2CppPrimitive() || owner.IsEnumType))
                    continue;

                // Operand zero of a Move is written; every other memory operand, including the
                // value a method returns, is read.
                var isStore = i == 0 && instruction.OpCode == OpCode.Move;

                // The value a method returns is the whole value of the storage it is read from, not
                // that storage's offset-zero field, so name the local that holds it.
                if (memory.Addend == 0 && instruction.OpCode == OpCode.Return && owner.IsValueType
                    && owner.FullName == method.ReturnType.FullName)
                {
                    instruction.SetOperand(i, local);
                    changed = true;
                    continue;
                }

                // A load wants the whole value: a byref whose referent is the destination's type.
                if (memory.Addend == 0 && !isStore && IsWholeValueAccess(instruction, i, owner))
                    continue;

                // A store through a byref leaves the operand alone: the generator turns it into
                // stobj. A store through a value-typed local is handled below, as the local itself.
                if (memory.Addend == 0 && isStore && localType is ByRefTypeAnalysisContext
                    && IsWholeValueAccess(instruction, i, owner))
                    continue;

                // A load wider than the struct's leading field reads more of the value than that
                // field: `movsd xmm0, qword ptr [rdx]` on a Vector3 is .x and .y, and a 16-byte
                // SIMD load of a whole struct is all of it. Naming the field would drop the rest.
                if (memory.Addend == 0 && !isStore && localType.IsValueType
                    && ReadsMoreThanLeadingField(method, instruction, owner))
                    continue;

                // Storing a whole struct into the storage of a local writes the whole value, not its
                // first field: resolving it to that field would keep only 4 of the 16 bytes the
                // native store wrote.
                if (memory.Addend == 0 && isStore && WritesWholeValue(method, instruction, owner))
                {
                    if (localType is not ByRefTypeAnalysisContext)
                    {
                        instruction.SetOperand(i, local);
                        changed = true;
                    }
                    continue;
                }

                if (FindFieldChain(owner, isStatic, memory.Addend, includeNested) is not { } chain)
                {
                    // klass->static_fields is not a managed field. Name the block the following
                    // static field reads are offset into, as the type seeding does for earlier ones.
                    if (!isStatic && memory.Addend == (method.AppContext.Binary.is32Bit ? StaticFieldsOffset32 : StaticFieldsOffset64)
                        && localType is RuntimeClassTypeAnalysisContext { RepresentedType: var represented }
                        && instruction is { OpCode: OpCode.Move, Destination: LocalVariable storage })
                    {
                        if (storage.Type is not StaticFieldStorageTypeAnalysisContext)
                        {
                            storage.Type = new StaticFieldStorageTypeAnalysisContext(represented, represented.DeclaringAssembly);
                            changed = true;
                        }
                        continue;
                    }

                    // A struct value whose offset-zero field is a reference stands in for that
                    // reference once the code extracts it: il2cpp loads a whole TargetModel into
                    // an xmm register, moves the pointer at offset 0 out of it, and copy
                    // propagation then reads [struct + 0x1C] for [DropData + 0x1C].
                    if (!isStatic && TryResolveLeadReference(method, instruction, local, localType, (int)memory.Addend, includeNested)
                        is { } lead)
                    {
                        instruction.SetOperand(i, lead.Reference);
                        (leadReads ??= []).Add((lead.Block, instruction, lead.Read));
                        changed = true;
                    }
                    continue;
                }

                if (isStore)
                {
                    var coalesced = TryHandleCoalescedMultiFieldStore(
                        method, instruction, local, owner, isStatic, memory.Addend, chain, includeNested,
                        ref coalescedExtras);
                    if (coalesced == CoalescedStoreOutcome.Split)
                    {
                        changed = true;
                        continue;
                    }
                    if (coalesced == CoalescedStoreOutcome.Deferred)
                        continue;
                }

                instruction.SetOperand(i, new FieldReference(NarrowScalarStore(method, instruction, isStore, chain), local, (int)memory.Addend));
                changed = true;
            }
        }

        if (coalescedExtras != null)
        {
            foreach (var (block, after, extras) in coalescedExtras)
            {
                var index = block.Instructions.IndexOf(after);
                var insertAt = index < 0 ? block.Instructions.Count : index + 1;
                block.Instructions.InsertRange(insertAt, extras);
            }
        }

        if (leadReads != null)
        {
            foreach (var (block, use, read) in leadReads)
            {
                var index = block.Instructions.IndexOf(use);
                block.Instructions.Insert(index < 0 ? block.Instructions.Count : index, read);
            }
        }

        return (includeNested && ResolveConditionalFieldLoads(method, inSsa: false)) | changed;
    }

    // A store narrower than the struct field it targets only writes that field's leading lane when
    // the native store width matches the leading field's own size (e.g., 4-byte `movss` into a
    // Vector3 writes `.x`). Wider partial stores (such as 8-byte `movsd` copying `.x` and `.y` of
    // a Vector3) must not narrow to `.x` and drop `.y`.
    private static IReadOnlyList<FieldAnalysisContext> NarrowScalarStore(MethodAnalysisContext method,
        Instruction instruction, bool isStore, IReadOnlyList<FieldAnalysisContext> chain)
    {
        TypeAnalysisContext? storedType = instruction.Operands.Count > 1 ? instruction.Operands[1] switch
        {
            LocalVariable local => local.Type,
            FieldReference reference => reference.Field.FieldType,
            FloatLiteral => method.AppContext.SystemTypes.SystemSingleType,
            DoubleLiteral => method.AppContext.SystemTypes.SystemDoubleType,
            _ => null,
        } : null;
        var fieldType = chain[^1].FieldType;
        if (!isStore || instruction.OpCode != OpCode.Move || storedType?.FullName is not ("System.Single" or "System.Double")
            || !fieldType.IsValueType || fieldType.IsEnumType || fieldType.Type.IsIl2CppPrimitive())
            return chain;

        var pointerSize = method.AppContext.Binary.PointerSizeBytes;
        var size = GenericInstanceFieldLayout.ValueTypeSize(fieldType, pointerSize);
        var width = NativeAccessWidth(method, instruction);
        if (size <= 0 || width <= 0 || width >= size
            || FindFieldChainForAccess(fieldType, 0, storedType) is not { Count: > 0 } inner)
            return chain;

        var leafSize = GenericInstanceFieldLayout.ValueTypeSize(inner[^1].FieldType, pointerSize);
        return leafSize == width ? [.. chain, .. inner] : chain;
    }

    private static (FieldReference Reference, Block Block, Instruction Read)? TryResolveLeadReference(
        MethodAnalysisContext method, Instruction instruction, LocalVariable local, TypeAnalysisContext localType,
        int addend, bool includeNested)
    {
        if (localType is ByRefTypeAnalysisContext || !localType.IsValueType || localType.IsEnumType
            || localType.Type.IsIl2CppPrimitive()
            || FindExactField(localType, false, 0) is not { } lead
            || lead.FieldType.IsValueType || lead.FieldType is GenericParameterTypeAnalysisContext
            || FindFieldChain(lead.FieldType, false, addend, includeNested) is not { } inner
            || method.ControlFlowGraph!.FindBlockByInstruction(instruction) is not { } block)
            return null;

        var name = $"leadField{method.Locals.Count}";
        var receiver = new LocalVariable(name, new Register(null, name), lead.FieldType);
        method.Locals.Add(receiver);

        // Read the reference immediately before the use so the register still holds the same
        // struct value the native access saw, whatever else redefines it in the block.
        var read = new Instruction(-1, OpCode.Move, receiver, new FieldReference([lead], local, 0));
        return (new FieldReference(inner, receiver, addend), block, read);
    }

    // The type a runtime handle local was loaded from, for handles introduced after type seeding.
    // Branches that pick different types for the same handle make the static field they read
    // ambiguous, and choosing one of them would name the wrong field.
    private static TypeAnalysisContext? TypeHandleOf(MethodAnalysisContext method, LocalVariable local)
    {
        TypeAnalysisContext? handle = null;
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (instruction.Destination is not LocalVariable written || written != local)
                continue;
            if (instruction is not { OpCode: OpCode.Move, Operands: [_, TypeAnalysisContext candidate] }
                || handle != null && handle.FullName != candidate.FullName)
                return null;

            handle = candidate;
        }

        return handle;
    }

    // A store whose native access covers the whole struct writes the local that holds the value,
    // which is the same storage - never just the struct's first field.
    private static bool WritesWholeValue(MethodAnalysisContext method, Instruction instruction,
        TypeAnalysisContext owner)
    {
        if (instruction.OpCode != OpCode.Move || instruction.Operands.Count != 2 || !owner.IsValueType)
            return false;

        var width = NativeAccessWidth(method, instruction);
        return width > 0 && width == GenericInstanceFieldLayout.ValueTypeSize(owner, method.AppContext.Binary.PointerSizeBytes);
    }

    // A struct's storage is read as a whole when the native access covers all of it, or at least
    // more than its leading field - which is what a plain Move from that address cannot say.
    private static bool ReadsMoreThanLeadingField(MethodAnalysisContext method, Instruction instruction,
        TypeAnalysisContext owner)
    {
        var width = NativeAccessWidth(method, instruction);
        if (width <= 0)
            return false;

        var pointerSize = method.AppContext.Binary.PointerSizeBytes;
        if (width == GenericInstanceFieldLayout.ValueTypeSize(owner, pointerSize))
            return true;

        return FindExactField(owner, false, 0) is { } leading
            && width > GenericInstanceFieldLayout.ValueTypeSize(leading.FieldType, pointerSize);
    }

    private static bool IsWholeValueAccess(Instruction instruction, int operandIndex,
        TypeAnalysisContext element) =>
        instruction.OpCode switch
        {
            OpCode.Move => instruction.Operands[1 - operandIndex] switch
            {
                LocalVariable { Type: { } type } => type.FullName == element.FullName,
                FieldReference field => field.Field.FieldType.FullName == element.FullName,
                _ => false
            },
            _ => false
        };

    // Because of il2cpp fields (like cctor_finished_or_no_cctor) [local @ reg+offset] sometimes can't be resolved, but this works for now
    private static void ResolveGetter(MethodAnalysisContext method)
    {
        if (!method.Name.StartsWith("get_"))
            return;

        // Default get: Return [this @ reg+offset]
        var instructions = method.ControlFlowGraph!.Instructions;
        if (instructions.Count == 1)
        {
            var instr = instructions[0];

            if (instr.OpCode != OpCode.Return
                || instr.Operands.Count < 1
                || instr.Operands[0] is not MemoryOperand memory
                || memory.Index != null || memory.Scale != 0
                || memory.Base is not LocalVariable local)
                return;

            var fieldName = $"<{method.Name[4..]}>k__BackingField";

            var field = method.DeclaringType!.Fields.Find(f => f.Name == fieldName);
            if (field == null)
                return;

            instr.SetOperand(0, new FieldReference(field, local, (int)memory.Addend));
        }
    }
}
