using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// Pointer-loop and byte-cursor array accesses: the compiler steps a pointer through an
// array's inline elements, so the element index has to be solved back out of the affine
// address expression before the access can become an array index.
public static partial class ArrayRecovery
{
    private static void RecoverPointerLoops(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        var pointerSize = method.AppContext.Binary.PointerSizeBytes;
        var dataOffset = ElementsOffset(pointerSize);
        var initializers = cfg.Instructions.Where(instruction => instruction is
            { OpCode: OpCode.Add, Operands: [LocalVariable, var array, Immediate start] }
            && start.Value >= dataOffset && OperandType(array) is SzArrayTypeAnalysisContext).ToArray();
        if (initializers.Length == 0)
            return;

        var writes = cfg.Instructions.Where(instruction => instruction.Destination is LocalVariable)
            .GroupBy(instruction => (LocalVariable)instruction.Destination!)
            .ToDictionary(group => group.Key, group => group.ToArray());
        var blocks = cfg.Blocks.SelectMany(block => block.Instructions.Select(instruction => (block, instruction)))
            .ToDictionary(site => site.instruction, site => site.block);
        var uses = CollectUses(cfg);
        DominatorInfo? dominators = null;

        foreach (var initialize in initializers)
        {
            if (initialize is not { OpCode: OpCode.Add, Operands: [LocalVariable cursor, var source, Immediate start] }
                || OperandType(source) is not SzArrayTypeAnalysisContext arrayType
                || writes[cursor] is not { Length: >= 2 } definitions || !uses.TryGetValue(cursor, out var sites))
                continue;

            var elementType = arrayType.ElementType;
            var primitiveSize = ElementSize(elementType, pointerSize);
            var stride = primitiveSize > 0 ? primitiveSize : MetadataElementSize(elementType, pointerSize);
            var steps = definitions.Where(instruction => instruction != initialize).ToHashSet();
            if (stride <= 0 || !steps.All(instruction => instruction is
                { OpCode: OpCode.Add, Operands: [_, LocalVariable previous, Immediate step] }
                && previous == cursor && step.Value == stride))
                continue;

            // The cursor can be biased into the array (e.g. `path + 0x30` for `&path[2]`), and an
            // access can then sit at a negative displacement from it without leaving the array.
            if ((start.Value - dataOffset) % stride != 0)
                continue;
            var baseIndex = (start.Value - dataOffset) / stride;

            var accesses = new List<(Instruction Instruction, int Index, long ElementIndex, long FieldOffset)>();
            var valid = true;
            foreach (var (instruction, index) in sites)
            {
                if (steps.Contains(instruction))
                    continue;
                if (instruction.Operands[index] is not MemoryOperand { Index: null, Scale: 0 } memory
                    || memory.Base != cursor || start.Value + memory.Addend < dataOffset)
                {
                    valid = false;
                    break;
                }

                var relative = start.Value + memory.Addend - dataOffset;
                var elementIndex = relative / stride;
                var fieldOffset = relative % stride;
                if (primitiveSize > 0
                    ? fieldOffset != 0
                    : !IsWholeStructAccess(instruction, index, elementType, fieldOffset)
                      && StructElementField(method, instruction, index, elementType, fieldOffset) == null)
                {
                    valid = false;
                    break;
                }
                accesses.Add((instruction, index, elementIndex, fieldOffset));
            }

            if (!valid || accesses.Count == 0)
                continue;

            dominators ??= new DominatorInfo(cfg);
            var initializerBlock = blocks[initialize];
            var initializerIndex = initializerBlock.Instructions.IndexOf(initialize);
            if (!steps.Concat(accesses.Select(access => access.Instruction)).All(instruction => blocks[instruction] == initializerBlock
                    ? initializerBlock.Instructions.IndexOf(instruction) > initializerIndex
                    : dominators.Dominates(initializerBlock, blocks[instruction])))
                continue;

            var array = NewLocal(method, "steppedArray", arrayType);
            initializerBlock.Instructions.Insert(initializerIndex, new Instruction(-1, OpCode.Move, array, source));
            var counter = steps.Count == 1
                ? FindLockstepCounter(writes, blocks, uses, initialize, steps.Single(), accesses.Select(access => access.Instruction))
                : null;
            if (counter == null)
            {
                counter = cursor;
                counter.Type = method.AppContext.SystemTypes.SystemInt64Type;
                initialize.OpCode = OpCode.Move;
                initialize.ResultTypeHint = null;
                initialize.SetOperands(counter, new Immediate(baseIndex));
                foreach (var step in steps)
                {
                    step.ResultTypeHint = counter.Type;
                    step.SetOperand(2, new Immediate(1));
                }
            }
            else
            {
                counter.Type ??= method.AppContext.SystemTypes.SystemInt32Type;
                foreach (var obsolete in definitions)
                {
                    obsolete.OpCode = OpCode.Nop;
                    obsolete.SetOperands();
                }
            }
            foreach (var (instruction, index, elementIndex, fieldOffset) in accesses)
            {
                var offset = counter == cursor ? elementIndex - baseIndex : elementIndex;
                var access = new ArrayAccess(array, IndexOperand(method, blocks[instruction], instruction, counter, offset));
                if (primitiveSize > 0 || IsWholeStructAccess(instruction, index, elementType, fieldOffset))
                    SetAccess(method, instruction, index, access,
                        instruction.Destination is LocalVariable loaded && writes[loaded].Length == 1);
                else
                    SetStructField(method, blocks[instruction], instruction, index, access, elementType, fieldOffset);
            }
        }
    }

    // A counter reads the element the cursor is on, so a biased cursor or a field inside an
    // element needs its own step from the counter the loop already maintains.
    private static IOperand IndexOperand(MethodAnalysisContext method, Block block, Instruction access,
        IOperand counter, long offset)
    {
        if (offset == 0)
            return counter;

        var index = NewLocal(method, "steppedIndex", method.AppContext.SystemTypes.SystemInt32Type);
        block.Instructions.Insert(block.Instructions.IndexOf(access),
            new Instruction(-1, OpCode.Add, index, counter, new Immediate(offset)));
        return index;
    }

    private static LocalVariable? FindLockstepCounter(Dictionary<LocalVariable, Instruction[]> writes,
        Dictionary<Instruction, Block> blocks, Dictionary<LocalVariable, List<(Instruction Instruction, int OperandIndex)>> uses,
        Instruction initialize, Instruction step, IEnumerable<Instruction> reads)
    {
        var initializerBlock = blocks[initialize];
        var stepBlock = blocks[step];
        if (initializerBlock == stepBlock)
            return null;

        foreach (var (counter, definitions) in writes)
        {
            if (definitions is not [var start, var increment]
                || counter.Type is { FullName: not ("System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64") }
                || start is not { OpCode: OpCode.Move, Operands: [_, Immediate { Value: 0 }] }
                || increment is not { OpCode: OpCode.Add, Operands: [_, LocalVariable previous, Immediate { Value: 1 }] }
                || previous != counter || blocks[start] != initializerBlock || blocks[increment] != stepBlock
                || uses[counter].Any(use => use.Instruction.Operands[use.OperandIndex] is AddressOf))
                continue;

            if (!ReadsBetween(initializerBlock, initialize, start) && !ReadsBetween(stepBlock, step, increment))
                return counter;
        }

        return null;

        bool ReadsBetween(Block block, Instruction first, Instruction second)
        {
            var left = block.Instructions.IndexOf(first);
            var right = block.Instructions.IndexOf(second);
            return block.Instructions.Skip(Math.Min(left, right) + 1).Take(Math.Max(0, Math.Abs(left - right) - 1)).Any(reads.Contains);
        }
    }

    internal sealed class ByteOffsetAccess(LocalVariable array, LocalVariable cursor, long bias, long stride)
        : ArrayAccess(array, cursor)
    {
        public long Bias { get; } = bias;
        public long Stride { get; } = stride;
    }

    private static HashSet<LocalVariable>? ByteCursorLocals(LocalVariable cursor, long stride, long bias,
        Dictionary<LocalVariable, Instruction[]> writes, out bool selector)
    {
        var initialized = false;
        var stepped = false;
        selector = true;
        var visited = new HashSet<LocalVariable>();
        var pending = new Queue<LocalVariable>([cursor]);
        while (pending.TryDequeue(out var local))
        {
            if (!visited.Add(local))
                continue;
            if (local.Type is { FullName: not ("System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64"
                or "System.IntPtr" or "System.UIntPtr") } || !writes.TryGetValue(local, out var definitions))
                return null;

            foreach (var definition in definitions)
            {
                switch (definition)
                {
                    case { OpCode: OpCode.Move, Operands: [_, Immediate start] } when start.Value + bias >= 0
                        && (start.Value + bias) % stride == 0:
                        initialized = true;
                        break;
                    case { OpCode: OpCode.Move, Operands: [_, LocalVariable source] }:
                        selector = false;
                        pending.Enqueue(source);
                        break;
                    case { OpCode: OpCode.Add, Operands: [_, LocalVariable previous, Immediate step] }
                        when step.Value > 0 && step.Value % stride == 0:
                        stepped = true;
                        selector = false;
                        pending.Enqueue(previous);
                        break;
                    default:
                        return null;
                }
            }
        }

        return initialized && (stepped || selector && writes[cursor].Length > 1) ? visited : null;
    }

    // Group initializers after an array allocation together so ILSpy decompiles them better

    private static IOperand? StructElementIndex(MemoryOperand memory, LocalVariable array, long elementSize, int pointerSize,
        Dictionary<LocalVariable, Instruction?> definitions, Block? block, Instruction? use)
    {
        var indexAffine = memory.Index is LocalVariable indexLocal
            ? ScaleBy(Evaluate(indexLocal, definitions, block, use, 0), Math.Max(memory.Scale, 1))
            : new Affine(null, 0, 0);

        if (Sum(indexAffine, new Affine(null, 0, memory.Addend)) is not { } address)
            return null;

        if (address.Array != null || ReferenceEquals(address.Root, array))
            return null;

        var offset = address.Offset - ElementsOffset(pointerSize);

        if (address.Root != null)
            return address.Multiplier == elementSize && offset == 0 ? address.Root : null;

        return offset >= 0 && offset % elementSize == 0 ? new Immediate(offset / elementSize) : null;
    }

    // address = Array + Multiplier * Root + Offset, with at most one of each source.

    private readonly record struct Affine(IOperand? Root, long Multiplier, long Offset, LocalVariable? Array = null);

    private static Affine? Evaluate(IOperand operand, Dictionary<LocalVariable, Instruction?> definitions,
        Block? block, Instruction? use, int depth)
    {
        if (depth > 8)
            return null;

        switch (operand)
        {
            case Immediate { Value: var value }:
                return new Affine(null, 0, value);

            // A field read only fed straight into the address arithmetic stays a field: it is
            // re-read where the access happens, which is the same point the native code used.
            case FieldReference field:
                return new Affine(field, 1, 0);

            case LocalVariable { Type: SzArrayTypeAnalysisContext } array:
                return new Affine(null, 0, 0, array);

            case LocalVariable local:
            {
                if (!definitions.TryGetValue(local, out var definition) || definition == null)
                    return new Affine(local, 1, 0);

                return (definition switch
                {
                    { OpCode: OpCode.Move, Operands: [_, MemoryOperand] } => new Affine(local, 1, 0),
                    { OpCode: OpCode.Move, Operands: [_, FieldReference field] }
                        when !CanFoldFieldRead(block, definition, use, field) => new Affine(local, 1, 0),
                    { OpCode: OpCode.Move, Operands: [_, var source] } => Evaluate(source, definitions, block, use, depth + 1),
                    { OpCode: OpCode.Add, Operands: [_, var left, var right] } => Sum(Evaluate(left, definitions, block, use, depth + 1), Evaluate(right, definitions, block, use, depth + 1)),
                    { OpCode: OpCode.Subtract, Operands: [_, var left, var right] } => Sum(Evaluate(left, definitions, block, use, depth + 1),
                        ScaleBy(Evaluate(right, definitions, block, use, depth + 1), -1)),
                    { OpCode: OpCode.ShiftLeft, Operands: [_, var left, Immediate { Value: >= 0 and < 32 } shift] } => ScaleBy(Evaluate(left, definitions, block, use, depth + 1), 1L << (int)shift.Value),
                    { OpCode: OpCode.Multiply, Operands: [_, var left, Immediate factor] } => ScaleBy(Evaluate(left, definitions, block, use, depth + 1), factor.Value),
                    { OpCode: OpCode.Multiply, Operands: [_, Immediate factor, var right] } => ScaleBy(Evaluate(right, definitions, block, use, depth + 1), factor.Value),
                    _ => new Affine(local, 1, 0)
                }) ?? new Affine(local, 1, 0);
            }

            default:
                return null;
        }
    }

    // Re-reading a field at the array access is only sound when nothing between the field load and
    // the array access can mutate that field or reassign its receiver. Otherwise the snapshot local
    // must be kept (e.g. `List<T>.Add` increments `this._size` before writing `items[oldSize]`).
    private static bool CanFoldFieldRead(Block? block, Instruction definition, Instruction? use, FieldReference field)
    {
        if (block == null || use == null)
            return false;

        var defIndex = block.Instructions.IndexOf(definition);
        var useIndex = block.Instructions.IndexOf(use);
        if (defIndex < 0 || useIndex <= defIndex)
            return false;

        for (var i = defIndex + 1; i < useIndex; i++)
        {
            var between = block.Instructions[i];
            if (between.IsCall || between.OpCode is OpCode.IndirectCall or OpCode.Throw)
                return false;

            if (between.Destination is LocalVariable dest && ReferenceEquals(dest, field.Local))
                return false;

            if (between.OpCode == OpCode.Move && between.Operands.Count > 0)
            {
                if (between.Operands[0] is MemoryOperand)
                    return false;
                if (between.Operands[0] is FieldReference written && FieldsMayAlias(written, field))
                    return false;
            }
        }

        return true;
    }

    private static bool FieldsMayAlias(FieldReference written, FieldReference read)
    {
        foreach (var w in written.Chain)
        {
            foreach (var r in read.Chain)
            {
                if (ReferenceEquals(w, r) || (w.Name == r.Name && w.Offset == r.Offset))
                    return true;
            }
        }

        return false;
    }

    private static Affine? EvaluateLea(MemoryOperand lea, Dictionary<LocalVariable, Instruction?> definitions,
        Block? block, Instruction? use, int depth)
    {
        lea = ArrayBaseFirst(lea);
        var result = (Affine?)new Affine(null, 0, lea.Addend);

        if (lea.Base != null)
            result = Sum(result, Evaluate(lea.Base, definitions, block, use, depth));

        if (lea.Index != null)
            result = Sum(result, ScaleBy(Evaluate(lea.Index, definitions, block, use, depth), Math.Max(lea.Scale, 1)));

        return result;
    }

    private static MemoryOperand ArrayBaseFirst(MemoryOperand memory)
    {
        if (memory is { Scale: 1, Index: LocalVariable { Type: SzArrayTypeAnalysisContext },
            Base: LocalVariable { Type: not SzArrayTypeAnalysisContext } })
            (memory.Base, memory.Index) = (memory.Index, memory.Base);
        return memory;
    }

    private static Affine? Sum(Affine? left, Affine? right)
    {
        if (left is not { } l || right is not { } r)
            return null;

        if ((l.Root != null && r.Root != null && !ReferenceEquals(l.Root, r.Root))
            || l.Array != null && r.Array != null)
            return null;

        return new Affine(l.Root ?? r.Root, l.Multiplier + r.Multiplier, l.Offset + r.Offset, l.Array ?? r.Array);
    }

    private static Affine? ScaleBy(Affine? value, long factor)
        => value is { } affine && (affine.Array == null || factor == 1)
            ? new Affine(affine.Root, affine.Multiplier * factor, affine.Offset * factor, affine.Array)
            : null;

    // null means the local has more than one definition

    private static Dictionary<LocalVariable, Instruction?> SingleDefinitions(ISILControlFlowGraph cfg)
    {
        var definitions = new Dictionary<LocalVariable, Instruction?>();

        foreach (var instruction in cfg.Instructions)
            if (instruction.Destination is LocalVariable destination)
                definitions[destination] = definitions.ContainsKey(destination) ? null : instruction;

        return definitions;
    }

    private static Dictionary<LocalVariable, List<(Instruction Instruction, int OperandIndex)>> CollectUses(ISILControlFlowGraph cfg)
    {
        var uses = new Dictionary<LocalVariable, List<(Instruction, int)>>();

        foreach (var instruction in cfg.Instructions)
        {
            for (var i = 0; i < instruction.Operands.Count; i++)
            {
                var operand = instruction.Operands[i];

                if (operand is LocalVariable && ReferenceEquals(operand, instruction.Destination)
                    && i == (instruction.OpCode is OpCode.Call or OpCode.IndirectCall ? 1 : 0))
                    continue;

                foreach (var local in OperandLocals(operand))
                {
                    if (!uses.TryGetValue(local, out var sites))
                        uses[local] = sites = [];
                    sites.Add((instruction, i));
                }
            }
        }

        return uses;
    }

    private static IEnumerable<LocalVariable> OperandLocals(IOperand operand)
    {
        switch (operand)
        {
            case LocalVariable direct:
                yield return direct;
                break;
            case MemoryOperand memory:
                if (memory.Base is LocalVariable baseLocal)
                    yield return baseLocal;
                if (memory.Index is LocalVariable indexLocal)
                    yield return indexLocal;
                break;
            case AddressOf { Target: LocalVariable addressed }:
                yield return addressed;
                break;
            case AddressOf address:
                foreach (var local in OperandLocals(address.Target))
                    yield return local;
                break;
            case ArrayAccess access:
                yield return access.Array;
                foreach (var local in OperandLocals(access.Index))
                    yield return local;
                break;
            case ArrayLength length:
                yield return length.Array;
                break;
            case FieldReference field:
                yield return field.Local;
                break;
        }
    }
}
