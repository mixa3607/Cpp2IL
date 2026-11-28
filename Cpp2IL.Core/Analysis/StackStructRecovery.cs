using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

public static class StackStructRecovery
{
    public static void Run(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        var definitions = new Dictionary<LocalVariable, (Block Block, int Index, Instruction Instruction)?>();
        foreach (var block in cfg.Blocks)
        {
            for (var i = 0; i < block.Instructions.Count; i++)
            {
                var instruction = block.Instructions[i];
                if (instruction.Destination is LocalVariable destination)
                    definitions[destination] = definitions.ContainsKey(destination) ? null : (block, i, instruction);
            }
        }

        DominatorInfo? dominators = null;
        foreach (var block in cfg.Blocks)
        {
            for (var i = 0; i < block.Instructions.Count; i++)
            {
                var instruction = block.Instructions[i];
                for (var operandIndex = 0; operandIndex < instruction.Operands.Count; operandIndex++)
                {
                    if (instruction.Operands[operandIndex] is not MemoryOperand
                        { Base: { } address, Index: null, Scale: 0, Addend: > 0 and <= int.MaxValue } memory)
                        continue;

                    if (address is LocalVariable pointer)
                    {
                        if (!definitions.TryGetValue(pointer, out var site)
                            || site is not { } definition
                            || definition.Instruction is not { OpCode: OpCode.Move, Operands: [_, AddressOf addressed] }
                            || (definition.Block == block ? definition.Index >= i
                                : !(dominators ??= new DominatorInfo(cfg)).Dominates(definition.Block, block)))
                            continue;

                        address = addressed;
                    }

                    if (address is AddressOf { Target: LocalVariable { Type: { IsValueType: true } type } slot }
                        && MetadataResolver.FindFieldChain(type, false, memory.Addend) is { } chain)
                        instruction.SetOperand(operandIndex, new FieldReference(chain, slot, (int)memory.Addend));
                }
            }
        }

        RecoverAdjacentReads(method, definitions);
    }

    // A stack load can also have been lifted to a separate register-shaped slot, losing
    // the link with the out buffer. Recover it only when a sole explicit out argument
    // accounts for the storage and the load has the field's known type.
    private static void RecoverAdjacentReads(MethodAnalysisContext method,
        Dictionary<LocalVariable, (Block Block, int Index, Instruction Instruction)?> definitions)
    {
        var cfg = method.ControlFlowGraph!;
        var buffers = new List<(long Offset, long Size, LocalVariable Slot, Block Block, int Index)>();
        var addressedSlots = new List<(long Offset, long Size)>();
        var pointerSize = method.AppContext.Binary.PointerSizeBytes;
        foreach (var block in cfg.Blocks)
        {
            for (var i = 0; i < block.Instructions.Count; i++)
            {
                var instruction = block.Instructions[i];
                for (var j = 0; j < instruction.Operands.Count; j++)
                {
                    if (instruction.Operands[j] is not AddressOf { Target: LocalVariable slot }
                        || StackOffsetOf(slot) is not { } start)
                        continue;

                    var size = slot.Type is { IsValueType: true } type
                        ? GenericInstanceFieldLayout.ValueTypeSize(type, pointerSize) : pointerSize;
                    addressedSlots.Add((start, size > 0 ? size : pointerSize));
                    if (size <= 0 || !instruction.IsCall || instruction.Operands[0] is not MethodAnalysisContext target)
                        continue;

                    var parameterIndex = j - (target.IsStatic ? 0 : 1) - (instruction.OpCode == OpCode.Call ? 2 : 1);
                    if (parameterIndex >= 0 && parameterIndex < target.Parameters.Count
                        && (target.Parameters[parameterIndex].Attributes & ParameterAttributes.Out) != 0
                        && target.Parameters[parameterIndex].ParameterType is ByRefTypeAnalysisContext { ElementType.IsValueType: true })
                        buffers.Add((start, size, slot, block, i));
                }
            }
        }

        if (buffers.Count == 0)
            return;

        var writtenOffsets = definitions.Keys.Select(StackOffsetOf).OfType<long>().ToHashSet();
        DominatorInfo? dominators = null;
        foreach (var (offset, size, slot, producer, producerIndex) in buffers)
        {
            if (addressedSlots.Count(site => site.Offset < offset + size && offset < site.Offset + site.Size) != 1)
                continue;

            foreach (var block in cfg.Blocks)
            {
                if (producer != block && !(dominators ??= new DominatorInfo(cfg)).Dominates(producer, block))
                    continue;
                for (var i = block == producer ? producerIndex + 1 : 0; i < block.Instructions.Count; i++)
                {
                    var instruction = block.Instructions[i];
                    if (instruction is not { OpCode: OpCode.Move, Operands: [LocalVariable { Type: { } readType }, LocalVariable raw] }
                        || StackOffsetOf(raw) is not { } readOffset || readOffset <= offset || readOffset >= offset + size
                        || writtenOffsets.Contains(readOffset)
                        || MetadataResolver.FindFieldChain(slot.Type!, false, readOffset - offset) is not { } chain
                        || readType.FullName != chain[^1].FieldType.FullName)
                        continue;

                    instruction.SetOperand(1, new FieldReference(chain, slot, (int)(readOffset - offset)));
                }
            }
        }
    }

    private static long? StackOffsetOf(LocalVariable slot)
    {
        const string prefix = "stack_";
        var name = slot.Register.Name;
        if (!name.StartsWith(prefix, System.StringComparison.Ordinal))
            return null;
        var offset = name[prefix.Length..];
        var negative = offset.StartsWith("-", System.StringComparison.Ordinal);
        if (!long.TryParse(negative ? offset[1..] : offset, NumberStyles.AllowHexSpecifier,
                CultureInfo.InvariantCulture, out var parsed))
            return null;
        return negative ? -parsed : parsed;
    }
}
