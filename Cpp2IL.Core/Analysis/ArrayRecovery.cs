using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// Turns the raw Il2CppArray layout (header, then length, then inline elements) back into array ops
public static partial class ArrayRecovery
{
    private const string StructCopyTailsKey = "ArrayRecovery.StructCopyTails";

    private static readonly HashSet<string> ArrayNewFunctions =
    [
        "SzArrayNew",
        "il2cpp_vm_array_new_specific",
        "il2cpp_array_new_specific",
    ];

    // Il2CppArray is {Il2CppObject obj; void* bounds; il2cpp_array_size_t max_length;} then the elements, on all versions(?)

    private static long LengthOffset(int pointerSize) => 3L * pointerSize;

    private static long ElementsOffset(int pointerSize) => 4L * pointerSize;

    public static void Run(MethodAnalysisContext method)
    {
        RecoverPointerLoops(method);
        while (RecoverAccesses(method))
            while (LocalVariables.PropagateTypesSweep(method) | MetadataResolver.ResolveFieldOffsets(method, includeNested: true))
            {
            }
        RemoveCopiedTails(method);
        RecoverStructElementAddresses(method);
        GroupInitialisers(method.ControlFlowGraph!);
    }

    // A 24-byte native copy can be lifted as a typed aggregate move followed by
    // an unrelated-looking scalar store. Preserve the original shared source.

    internal static void CaptureStructCopies(MethodAnalysisContext method)
    {
        Dictionary<Instruction, Instruction>? copies = null;
        foreach (var block in method.ControlFlowGraph!.Blocks)
        {
            for (var i = 0; i + 3 < block.Instructions.Count; i++)
            {
                if (block.Instructions[i] is not { OpCode: OpCode.Move, Operands: [LocalVariable head, LocalVariable source] }
                    || !head.Register.Name.StartsWith("xmm", StringComparison.Ordinal)
                    || StackStructRecovery.StackOffsetOf(source) is not { } sourceOffset
                    || block.Instructions[i + 1] is not { OpCode: OpCode.Move, Operands: [LocalVariable tail, LocalVariable sourceTail] }
                    || !tail.Register.Name.StartsWith("xmm", StringComparison.Ordinal)
                    || StackStructRecovery.StackOffsetOf(sourceTail) != sourceOffset + 16
                    || block.Instructions[i + 2] is not { OpCode: OpCode.Move, Operands: [MemoryOperand output, var headValue] }
                    || headValue != head
                    || block.Instructions[i + 3] is not { OpCode: OpCode.Move, Operands: [MemoryOperand outputTail, var tailValue] }
                    || tailValue != tail || outputTail.Base != output.Base || outputTail.Index != output.Index
                    || outputTail.Scale != output.Scale || outputTail.Addend != output.Addend + 16)
                    continue;

                (copies ??= []).Add(block.Instructions[i + 2], block.Instructions[i + 3]);
            }
        }
        if (copies != null)
            method.PutExtraData(StructCopyTailsKey, copies);
    }

    private static void RemoveCopiedTails(MethodAnalysisContext method)
    {
        if (method.GetExtraData<Dictionary<Instruction, Instruction>>(StructCopyTailsKey) is not { Count: > 0 } copies)
            return;
        foreach (var (head, tail) in copies)
        {
            if (head is not { OpCode: OpCode.Move, Operands: [ArrayAccess { Array.Type: SzArrayTypeAnalysisContext type }, _] }
                || !type.ElementType.IsValueType || MetadataElementSize(type.ElementType, method.AppContext.Binary.PointerSizeBytes) != 24
                || tail.OpCode != OpCode.Move)
                continue;

            tail.OpCode = OpCode.Nop;
            tail.SetOperands();
        }
        copies.Clear();
    }

    // Replace the native cursor itself with an element index when all its uses are
    // element accesses and fixed-stride increments. Snapshot the array at the point
    // where the native address was formed, since its original source may be mutable.

    private static bool RecoverAccesses(MethodAnalysisContext method)
    {
        var pointerSize = method.AppContext.Binary.PointerSizeBytes;
        var cfg = method.ControlFlowGraph!;
        foreach (var instruction in cfg.Instructions)
            RecoverAllocation(instruction);

        var definitions = SingleDefinitions(cfg);
        Dictionary<LocalVariable, Instruction[]>? writes = null;
        var changed = false;
        foreach (var block in cfg.Blocks)
        {
            foreach (var instruction in block.Instructions.ToArray())
            {
                for (var i = 0; i < instruction.Operands.Count; i++)
                {
                    if (instruction.Operands[i] is not MemoryOperand memory)
                        continue;

                    if ((i != 0 || instruction.Destination is not MemoryOperand)
                        && memory is { Base: LocalVariable { Type: SzArrayTypeAnalysisContext } directArray, Index: null }
                        && memory.Addend == LengthOffset(pointerSize))
                    {
                        instruction.SetOperand(i, new ArrayLength(directArray));
                        changed = true;
                        continue;
                    }

                    if (DirectAccess(memory, pointerSize) is { } direct)
                    {
                        SetAccess(method, instruction, i, direct, IsOnlyDefinition(instruction, definitions));
                        changed = true;
                        continue;
                    }

                    if (EvaluateLea(memory, definitions, block, instruction, 0) is not { Array.Type: SzArrayTypeAnalysisContext arrayType } address)
                        continue;

                    var elementType = arrayType.ElementType;
                    var primitiveSize = ElementSize(elementType, pointerSize);
                    var elementSize = primitiveSize > 0 ? primitiveSize : MetadataElementSize(elementType, pointerSize);
                    if (elementSize <= 0)
                        continue;

                    var offset = address.Offset - ElementsOffset(pointerSize);
                    // A byte-offset induction variable, as in `[array + cursor]` with
                    // cursor initially 0x20 and advanced by the element size. The cursor is
                    // element aligned, so any remainder is a field inside the element.
                    if (address.Root is LocalVariable cursor && address.Multiplier == 1 && elementSize > 1)
                    {
                        var cursorField = ((offset % elementSize) + elementSize) % elementSize;
                        var bias = offset - cursorField;
                        writes ??= cfg.Instructions.Where(insn => insn.Destination is LocalVariable)
                            .GroupBy(insn => (LocalVariable)insn.Destination!)
                            .ToDictionary(group => group.Key, group => group.ToArray());
                        if (ByteCursorLocals(cursor, elementSize, bias, writes, out var selector) is { } cursors)
                        {
                            // A selector (every arm of a switch stores its own aligned byte
                            // offset) is an element index in disguise, so the arm constants
                            // themselves become the indices and no division is needed.
                            var selected = selector && IsOnlySelectorUse(cfg, cursor, bias, pointerSize)
                                ? SelectIndices(address.Array, cursor, elementSize, bias, writes)
                                : null;
                            var cursorAccess = selected ?? (ArrayAccess)new ByteOffsetAccess(address.Array, cursor, bias, elementSize);
                            if (primitiveSize > 0 || IsWholeStructAccess(instruction, i, elementType, cursorField))
                                SetAccess(method, instruction, i, cursorAccess, IsOnlyDefinition(instruction, definitions));
                            else if (!SetStructField(method, block, instruction, i, cursorAccess, elementType, cursorField))
                                continue;

                            foreach (var local in cursors)
                            {
                                local.Type ??= selected != null
                                    ? method.AppContext.SystemTypes.SystemInt32Type
                                    : method.AppContext.SystemTypes.SystemInt64Type;
                                foreach (var write in writes[local].Where(write => write.OpCode == OpCode.Add))
                                    write.ResultTypeHint = local.Type;
                            }
                            changed = true;
                        }
                        continue;
                    }

                    // A scaled induction index may also be biased below the data offset (a one-based
                    // counter), which then stays element aligned.
                    if (address.Root == null ? offset < 0 : address.Multiplier != elementSize)
                        continue;

                    // Floor division, so a lane below the data offset still names the element it
                    // belongs to: `array[i - 1].y` is offset -8 with a 12-byte stride.
                    var fieldOffset = ((offset % elementSize) + elementSize) % elementSize;
                    var elementOffset = (offset - fieldOffset) / elementSize;

                    // A fixed element offset on top of an induction index still names an element:
                    // `[array + 0x28 + i * 8]` is `array[i + 1]`.
                    var access = new ArrayAccess(address.Array, address.Root is { } index
                        ? IndexOperand(method, block, instruction, index, elementOffset)
                        : new Immediate(elementOffset));
                    if (primitiveSize > 0 || IsWholeStructAccess(instruction, i, elementType, fieldOffset)
                        || IsWholeElementLoad(method, instruction, i, elementType, fieldOffset, definitions))
                    {
                        if (fieldOffset == 0)
                        {
                            SetAccess(method, instruction, i, access, IsOnlyDefinition(instruction, definitions));
                            changed = true;
                        }
                        continue;
                    }

                    changed |= SetStructField(method, block, instruction, i, access, elementType, fieldOffset);
                }
            }
        }

        return changed;
    }

    // A selector's offsets are read through one pattern only: `[array + cursor]`, with every
    // definition an aligned constant. Rewriting those constants into element indices turns the
    // whole switch into an indexed element read.
    private static bool IsOnlySelectorUse(ISILControlFlowGraph cfg, LocalVariable cursor, long bias, int pointerSize)
    {
        foreach (var instruction in cfg.Instructions)
            for (var i = 0; i < instruction.Operands.Count; i++)
                if (instruction.Operands[i] is MemoryOperand { Base: LocalVariable use } useMemory
                    && ReferenceEquals(use, cursor)
                    && (useMemory.Index != null || useMemory.Scale != 0 || useMemory.Addend - ElementsOffset(pointerSize) != bias))
                    return false;
        return true;
    }

    private static ArrayAccess? SelectIndices(LocalVariable array, LocalVariable cursor, long elementSize, long bias,
        Dictionary<LocalVariable, Instruction[]> writes)
    {
        if (!writes.TryGetValue(cursor, out var definitions)
            || definitions.Any(definition => definition is not { OpCode: OpCode.Move, Operands: [_, Immediate start] }
                || (start.Value + bias) % elementSize != 0))
            return null;

        foreach (var definition in definitions)
            definition.SetOperand(1, new Immediate((((Immediate)definition.Operands[1]).Value + bias) / elementSize));
        return new ArrayAccess(array, cursor);
    }

    private static bool SetStructField(MethodAnalysisContext method, Block block, Instruction instruction, int operandIndex,
        ArrayAccess access, TypeAnalysisContext elementType, long offset)
    {
        if (StructElementField(method, instruction, operandIndex, elementType, offset) is not { } chain)
            return false;

        var pointer = NewLocal(method, "elementAddress", new ByRefTypeAnalysisContext(elementType));
        block.Instructions.Insert(block.Instructions.IndexOf(instruction),
            new Instruction(-1, OpCode.Move, pointer, new AddressOf(access)));
        var field = new FieldReference(chain, pointer, (int)offset);
        if (instruction.OpCode == OpCode.Move || instruction.OpCode.IsComparison())
        {
            instruction.SetOperand(operandIndex, field);

            // The destination of a narrow load is the field itself, so type it here instead of
            // leaving a raw lane value untyped for everything downstream.
            if (instruction.OpCode == OpCode.Move && instruction.Operands[0] is LocalVariable { Type: null } read)
                read.Type = chain[^1].FieldType;
            return true;
        }

        // The field feeds an arithmetic op or an argument, so it has to be a value of the
        // field's own type; the operand cannot hold a field reference in its place.
        var value = NewLocal(method, "elementField", chain[^1].FieldType);
        block.Instructions.Insert(block.Instructions.IndexOf(instruction), new Instruction(-1, OpCode.Move, value, field));
        instruction.SetOperand(operandIndex, value);
        return true;
    }

    private static bool IsWholeStructAccess(Instruction instruction, int operandIndex, TypeAnalysisContext elementType, long offset)
        => offset == 0 && instruction.OpCode == OpCode.Move
            && OperandType(instruction.Operands[1 - operandIndex])?.FullName == elementType.FullName;

    // A struct element is also read whole into a temporary that nothing else types: the load
    // starts at the element and is its only definition, so the value is the element itself. A load
    // narrower than the element only reads one of its fields, however untyped it is.
    private static bool IsWholeElementLoad(MethodAnalysisContext method, Instruction instruction, int operandIndex,
        TypeAnalysisContext elementType, long offset, Dictionary<LocalVariable, Instruction?> definitions)
    {
        if (offset != 0 || instruction.OpCode != OpCode.Move
            || instruction.Operands[1 - operandIndex] is not LocalVariable { Type: null } loaded
            || !definitions.TryGetValue(loaded, out var definition) || definition != instruction)
            return false;

        var width = MetadataResolver.NativeAccessWidth(method, instruction);
        return width <= 0 || width >= MetadataElementSize(elementType, method.AppContext.Binary.PointerSizeBytes);
    }

    // Whether the access behind an instruction covers less than a whole element, which makes even
    // offset zero name a field of the element rather than the element itself.
    private static bool IsNarrowElementAccess(MethodAnalysisContext method, Instruction instruction,
        TypeAnalysisContext elementType)
    {
        var width = MetadataResolver.NativeAccessWidth(method, instruction);
        return width > 0 && width < MetadataElementSize(elementType, method.AppContext.Binary.PointerSizeBytes);
    }

    private static IReadOnlyList<FieldAnalysisContext>? StructElementField(MethodAnalysisContext method,
        Instruction instruction, int operandIndex, TypeAnalysisContext elementType, long offset)
    {
        if (operandIndex is 1 or 2 && instruction.OpCode.IsComparison())
        {
            var other = instruction.Operands[3 - operandIndex];
            var comparisonType = OperandType(other);
            if (MetadataResolver.FindFieldChainForAccess(elementType, offset, comparisonType) is { } comparisonChain
                && (comparisonType != null || other is Immediate
                    && comparisonChain[^1].FieldType.FullName is "System.Int32" or "System.UInt32"))
                return comparisonChain;
            return null;
        }

        if (instruction.OpCode != OpCode.Move)
        {
            // An arithmetic op or an argument only reads the field itself when nothing about the
            // instruction asks for more, or a differently typed, value than the field holds.
            return MetadataResolver.FindFieldChainForAccess(elementType, offset, null) is { } chain
                && IsFieldReadCompatible(instruction, chain[^1].FieldType, elementType.AppContext.Binary.PointerSizeBytes)
                ? chain
                : null;
        }
        var otherType = OperandType(instruction.Operands[1 - operandIndex]);
        if (instruction.Operands[1 - operandIndex] is Immediate && offset == 0)
        {
            // A constant can only initialise the first field, never a whole struct element.
            return MetadataResolver.FindFieldChainForAccess(elementType, 0, null) is { } firstField
                && IsIntegralOrReference(firstField[^1].FieldType)
                ? firstField
                : null;
        }

        // An access narrower than the element only touches the field at its offset, so even offset
        // zero names a field when the value carries no type of its own.
        return otherType?.FullName != elementType.FullName
            && (offset != 0 || otherType != null || IsNarrowElementAccess(method, instruction, elementType))
            ? MetadataResolver.FindFieldChainForAccess(elementType, offset, otherType)
            : null;
    }

    private static bool IsFieldReadCompatible(Instruction instruction, TypeAnalysisContext fieldType, int pointerSize)
    {
        var width = ScalarSize(fieldType, pointerSize);
        if (width <= 0)
            return false;

        if (instruction.OpCode is OpCode.ShiftLeft or OpCode.ShiftRight && instruction.Operands.Count == 3
            && instruction.Operands[2] is Immediate { Value: var shift } && shift >= width * 8)
            return false;

        if (instruction.Destination is not LocalVariable { Type: { } destination })
            return true;

        // A scalar floating-point destination reads the field it is: a `subss` on a Vector3 lane.
        return ScalarSize(destination, pointerSize) == width
            && (IsIntegralOrReference(destination) || destination.FullName == fieldType.FullName);
    }

    private static bool IsIntegralOrReference(TypeAnalysisContext type) => !type.IsValueType || type.FullName is
        "System.Boolean" or "System.Byte" or "System.SByte" or "System.Int16" or "System.UInt16" or "System.Char"
        or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64" or "System.IntPtr" or "System.UIntPtr";

    private static int ScalarSize(TypeAnalysisContext type, int pointerSize)
    {
        if (!type.IsValueType)
            return pointerSize;
        return type.FullName switch
        {
            "System.Boolean" or "System.Byte" or "System.SByte" => 1,
            "System.Int16" or "System.UInt16" or "System.Char" => 2,
            "System.Int32" or "System.UInt32" or "System.Single" => 4,
            "System.Int64" or "System.UInt64" or "System.Double" => 8,
            "System.IntPtr" or "System.UIntPtr" => pointerSize,
            _ => 0
        };
    }

    private static TypeAnalysisContext? OperandType(IOperand operand) => operand switch
    {
        LocalVariable local => local.Type,
        FieldReference field => field.Field.FieldType,
        _ => null
    };

    private static LocalVariable NewLocal(MethodAnalysisContext method, string prefix, TypeAnalysisContext type)
    {
        var name = $"{prefix}{method.Locals.Count}";
        var local = new LocalVariable(name, new Register(null, name), type);
        method.Locals.Add(local);
        return local;
    }

    private static bool IsOnlyDefinition(Instruction instruction, Dictionary<LocalVariable, Instruction?> definitions)
        => instruction.Destination is LocalVariable local && definitions.TryGetValue(local, out var definition)
            && definition == instruction;

    private static void SetAccess(MethodAnalysisContext method, Instruction instruction, int operandIndex, ArrayAccess access, bool onlyDefinition)
    {
        instruction.SetOperand(operandIndex, access);
        if (operandIndex == 1 && instruction is { OpCode: OpCode.Move, Operands: [LocalVariable result, _] }
            && access.Array.Type is SzArrayTypeAnalysisContext array)
        {
            if (result.Type == null || (onlyDefinition && result.Type.FullName == "System.Object" && !array.ElementType.IsValueType
                                        && !method.ParameterLocals.Contains(result)))
                result.Type = array.ElementType;
            else if (onlyDefinition && MetadataResolver.IsStrictSubtype(array.ElementType, result.Type))
                result.Type = array.ElementType;
        }
    }

    private static ArrayAccess? DirectAccess(MemoryOperand memory, int pointerSize)
    {
        memory = ArrayBaseFirst(memory);
        if (memory.Base is not LocalVariable { Type: SzArrayTypeAnalysisContext type } array)
            return null;

        var size = ElementSize(type.ElementType, pointerSize);
        var offset = memory.Addend - ElementsOffset(pointerSize);
        if (size == 0 || offset < 0 || offset % size != 0)
            return null;
        if (memory.Index == null && memory.Scale == 0)
            return new ArrayAccess(array, new Immediate(offset / size));

        return memory.Index != null && memory.Scale == size && offset == 0
            ? new ArrayAccess(array, memory.Index)
            : null;
    }

    private static void GroupInitialisers(ISILControlFlowGraph cfg)
    {
        var movedAny = false;

        foreach (var block in cfg.Blocks.ToList())
        {
            foreach (var allocation in block.Instructions.ToList())
            {
                if (allocation.OpCode != OpCode.NewArr || allocation.Operands[0] is not LocalVariable array)
                    continue;

                var stores = new List<(Block Block, Instruction Instruction)>();
                var current = block;
                var index = current.Instructions.IndexOf(allocation) + 1;

                while (true)
                {
                    if (index >= current.Instructions.Count)
                    {
                        // only a straight-line run can be regrouped without changing what runs when
                        if (current.Successors.Count != 1 || current.Successors[0].Predecessors.Count != 1)
                            break;

                        current = current.Successors[0];
                        index = 0;
                        continue;
                    }

                    var instruction = current.Instructions[index];

                    if (IsElementStore(instruction, array))
                    {
                        stores.Add((current, instruction));
                        index++;
                        continue;
                    }

                    if (!ReadsArray(instruction, array))
                    {
                        index++;
                        continue;
                    }

                    // Found the first read. Move the allocation and its stores immediately in front, so the whole array is built in one chain with the elements already computed.
                    if (stores.Count > 1)
                    {
                        foreach (var (storeBlock, store) in stores)
                            storeBlock.Instructions.Remove(store);

                        block.Instructions.Remove(allocation);

                        var moved = new List<Instruction> { allocation };
                        moved.AddRange(stores.Select(s => s.Instruction));

                        current.Instructions.InsertRange(current.Instructions.IndexOf(instruction), moved);
                        movedAny = true;
                    }

                    break;
                }
            }
        }

        // Emptying a block out entirely leaves branches pointing at nothing to jump to
        if (movedAny)
            cfg.RemoveEmptyBlocks();
    }

    private static bool IsElementStore(Instruction instruction, LocalVariable array) =>
        instruction.OpCode == OpCode.Move && instruction.Operands[0] is ArrayAccess { Index: Immediate } stored
                                          && ReferenceEquals(stored.Array, array)
                                          && !ReadsArray(instruction, array);

    private static bool ReadsArray(Instruction instruction, LocalVariable array)
    {
        for (var i = 0; i < instruction.Operands.Count; i++)
        {
            if (i == 0 && instruction.OpCode == OpCode.Move)
                continue;

            var reads = instruction.Operands[i] switch
            {
                LocalVariable local => ReferenceEquals(local, array),
                ArrayAccess access => ReferenceEquals(access.Array, array),
                ArrayLength length => ReferenceEquals(length.Array, array),
                MemoryOperand memory => ReferenceEquals(memory.Base, array) || ReferenceEquals(memory.Index, array),
                AddressOf { Target: LocalVariable addressed } => ReferenceEquals(addressed, array),
                _ => false
            };

            if (reads)
                return true;
        }

        return false;
    }

    private static void RecoverAllocation(Instruction instruction)
    {
        // Call "SzArrayNew", result, typeof(T[]), length, ...
        if (!instruction.IsCall || instruction.Operands is not [StringLiteral { Value: var name }, LocalVariable result, TypeAnalysisContext type, { } length, ..]
            || !ArrayNewFunctions.Contains(name))
            return;

        instruction.OpCode = OpCode.NewArr;
        instruction.SetOperands(result, type, length);

        if (result.Type is not SzArrayTypeAnalysisContext)
            result.Type = type;
    }

    internal static bool HasScalarElements(TypeAnalysisContext elementType, int pointerSize)
        => ElementSize(elementType, pointerSize) > 0;

    private static long ElementSize(TypeAnalysisContext elementType, int pointerSize)
    {
        if (!elementType.IsValueType)
            return pointerSize;
        if (elementType.IsEnumType)
            return GenericInstanceFieldLayout.ValueTypeSize(elementType, pointerSize);

        return elementType.FullName switch
        {
            "System.Boolean" or "System.Byte" or "System.SByte" => 1,
            "System.Int16" or "System.UInt16" or "System.Char" => 2,
            "System.Int32" or "System.UInt32" or "System.Single" => 4,
            "System.Int64" or "System.UInt64" or "System.Double" => 8,
            "System.IntPtr" or "System.UIntPtr" => pointerSize,
            _ => 0 // struct arrays are handled by the element-address path, which sizes them from metadata
        };
    }

    // Recovers &array[i] over struct arrays. Struct elements are never loaded outright, the compiler
    // computes their address via lea chains and calls through it. We solve the index as a linear function
    // of a local and demand an exact hit on the metadata stride, so a real load can't match by accident.

    private static void RecoverStructElementAddresses(MethodAnalysisContext method)
    {
        var pointerSize = method.AppContext.Binary.PointerSizeBytes;
        var cfg = method.ControlFlowGraph!;

        var definitions = SingleDefinitions(cfg);
        var uses = CollectUses(cfg);

        foreach (var block in cfg.Blocks)
        {
            foreach (var instruction in block.Instructions)
            {
                if (instruction.IsCall)
                {
                    for (var i = 1; i < instruction.Operands.Count; i++)
                    {
                        if (MatchElementAddress(instruction.Operands[i], pointerSize, definitions, block, instruction) is { } inlined)
                            instruction.SetOperand(i, inlined);
                    }

                    continue;
                }

                // a Move from memory could be a load or a lifted lea, and only the uses tell them apart
                if (instruction is not { OpCode: OpCode.Move, Operands: [LocalVariable destination, MemoryOperand] })
                    continue;

                if (definitions.TryGetValue(destination, out var single) && single == null)
                    continue;

                if (!uses.TryGetValue(destination, out var destinationUses) || destinationUses.Count == 0
                    || !destinationUses.All(u => u.Instruction.IsCall || IsMemoryBase(u.Instruction.Operands[u.OperandIndex], destination)))
                    continue;

                if (MatchElementAddress(instruction.Operands[1], pointerSize, definitions, block, instruction) is { } address)
                {
                    instruction.SetOperand(1, address);
                    if (address.Target is ArrayAccess { Array.Type: SzArrayTypeAnalysisContext type })
                        destination.Type = new ByRefTypeAnalysisContext(type.ElementType);
                }
            }
        }
    }

    private static AddressOf? MatchElementAddress(IOperand operand, int pointerSize,
        Dictionary<LocalVariable, Instruction?> definitions, Block block, Instruction use)
    {
        if (operand is not MemoryOperand memory)
            return null;
        memory = ArrayBaseFirst(memory);
        if (memory.Base is not LocalVariable { Type: SzArrayTypeAnalysisContext arrayType } array)
            return null;

        var elementType = arrayType.ElementType;
        if (!elementType.IsValueType || ElementSize(elementType, pointerSize) != 0)
            return null;

        var elementSize = MetadataElementSize(elementType, pointerSize);
        if (elementSize <= 0)
            return null;

        return StructElementIndex(memory, array, elementSize, pointerSize, definitions, block, use) is { } index
            ? new AddressOf(new ArrayAccess(array, index))
            : null;
    }

    private static bool IsMemoryBase(IOperand operand, LocalVariable local)
        => operand is MemoryOperand { Base: LocalVariable baseLocal } && ReferenceEquals(baseLocal, local);

    private static long MetadataElementSize(TypeAnalysisContext elementType, int pointerSize)
        => GenericInstanceFieldLayout.ValueTypeSize(elementType, pointerSize);
}
