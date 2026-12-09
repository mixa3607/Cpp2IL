using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using LibCpp2IL.BinaryStructures;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.Analysis;

public static partial class StackStructRecovery
{
    private const string StackCopiesKey = "StackStructRecovery.StackCopies";
    private const string ReturnBuffersKey = "StackStructRecovery.ReturnBuffers";

    // Win64 omits RCX from the managed argument list for a hidden-buffer call.
    // Keep a nearby proven stack address before the unused RCX definition dies.
    internal static void CaptureHiddenReturnBuffers(MethodAnalysisContext method)
    {
        if (method.AppContext.Binary is not PE
            || method.AppContext.InstructionSet.CallingConventionResolver is not X64CallingConventionResolver convention)
            return;

        Dictionary<Instruction, LocalVariable>? buffers = null;
        foreach (var block in method.ControlFlowGraph!.Blocks)
        {
            LocalVariable? buffer = null;
            foreach (var instruction in block.Instructions)
            {
                if (instruction.Destination is LocalVariable { Register.Name: "rcx" })
                    buffer = instruction is { OpCode: OpCode.Move, Operands: [_, AddressOf { Target: LocalVariable slot }] }
                        && StackOffsetOf(slot) != null ? slot : null;

                if (instruction is { OpCode: OpCode.Call, Operands: [Immediate address, LocalVariable { Register.Name: "rax" }, ..] }
                    && buffer != null
                    && method.AppContext.MethodsByAddress.TryGetValue(address.UnsignedValue, out var candidates)
                    && candidates.Count > 0 && candidates.All(convention.ReturnsViaHiddenBuffer))
                    (buffers ??= []).Add(instruction, buffer);

                if (instruction.IsCall || instruction.OpCode == OpCode.IndirectCall
                    || buffer != null && instruction.Destination is LocalVariable affected && affected.Register.Number == buffer.Register.Number)
                    buffer = null;
            }
        }
        if (buffers != null)
            method.PutExtraData(ReturnBuffersKey, buffers);
    }

    public static void Run(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        // The slot-based trampolines were first seen before the type fixpoint knew their receiver,
        // interface or array type. Revisit them now that those types have settled.
        InvokerRecovery.RunAfterTypesSettled(method);
        // The indirect-call guard remover runs after the last virtual-call pass, so a merged
        // generic tail call only becomes explicit here.
        MetadataResolver.LowerIndirectTailCalls(method);
        RecoverHiddenReturnBuffers(method);
        RecoverInlinedEnumeratorCopies(method);
        TypeEnumeratorLanes(method);
        // Later resolution may re-name a shared-generic MoveNext; the receiver slot keeps the
        // caller's concrete instantiation, so make the call agree with it one last time.
        SpecializeMoveNextTargets(method);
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

        RecoverAdjacentReads(method, definitions.Keys);
        RecoverSubSlotWrites(method, CollectSlotProducers(method));
    }

    private static void RecoverHiddenReturnBuffers(MethodAnalysisContext method)
    {
        if (method.GetExtraData<Dictionary<Instruction, LocalVariable>>(ReturnBuffersKey) is not { Count: > 0 } buffers)
            return;

        var cfg = method.ControlFlowGraph!;
        var dominators = new DominatorInfo(cfg);
        foreach (var (call, slot) in buffers)
        {
            if (call is not { OpCode: OpCode.Call, Operands: [MethodAnalysisContext target, LocalVariable result, ..] }
                || !target.ReturnType.IsValueType || slot.Type != null && slot.Type.FullName != target.ReturnType.FullName
                || cfg.FindBlockByInstruction(call) is not { } producer)
                continue;

            // The native result is an echoed address. Lower only sites whose
            // consumers use the buffer itself and no longer use the echoed address.
            var slotUsed = false;
            var valid = true;
            foreach (var block in cfg.Blocks)
            {
                foreach (var instruction in block.Instructions)
                {
                    if (instruction == call)
                        continue;

                    foreach (var local in instruction.Operands.SelectMany(OperandLocals))
                    {
                        if (local == result || local.Register.Number == slot.Register.Number
                            && (local != slot || local == instruction.Destination
                                || (block == producer
                                    ? block.Instructions.IndexOf(instruction) <= block.Instructions.IndexOf(call)
                                    : !dominators.Dominates(producer, block))))
                            valid = false;
                        if (local == slot)
                            slotUsed = true;
                    }
                }
            }

            if (valid && slotUsed)
            {
                slot.Type = target.ReturnType;
                call.Destination = slot;
            }
        }
        buffers.Clear();
    }

    private static IEnumerable<LocalVariable> OperandLocals(IOperand operand) =>
        Instruction.EnumerateLocals(operand, includeStaticFieldReceivers: true);

    private static TypeAnalysisContext? OperandType(IOperand operand) => operand switch
    {
        LocalVariable { Type: { } type } => type,
        FieldReference field => field.Field.FieldType,
        _ => null
    };

    // A callee that is handed the address of a struct writes every byte of it: an `out` or
    // `ref` parameter, or a collection enumerator's MoveNext receiver. SSA only knows the
    // register and stack writers it can name, so the pre-call initialisation of the slot is
    // treated as the value every later read sees, and the address call is invisible. Recover
    // the struct's interior lanes here, while the slot still carries the struct's type, so the
    // readers resolve to fields of the value the callee produced.
    internal static bool RecoverSubSlotsInSsa(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        var changed = RecoverInlinedEnumeratorCopies(method);
        TypeEnumeratorLanes(method);
        var buffers = CollectSlotProducers(method);
        if (buffers.Count > 0)
        {
            changed |= RecoverSlotReads(method, buffers, CollectStackWrites(cfg), liveRangeWritesOnly: true);
            changed |= RecoverSubSlotWrites(method, buffers);
        }

        return changed;
    }

    internal readonly record struct SlotProducer(
        LocalVariable Slot, long Offset, long Size, Block Block, Instruction Instruction, bool Fresh);

    private static List<SlotProducer> CollectSlotProducers(MethodAnalysisContext method)
    {
        var pointerSize = method.AppContext.Binary.PointerSizeBytes;
        var cfg = method.ControlFlowGraph!;
        var producers = new List<SlotProducer>();
        var seen = new HashSet<(Instruction, LocalVariable)>();

        // Win64 forms the address in its own instruction and passes the register on, so the
        // callee that types it is a use of that register, not of the AddressOf.
        var addresses = new Dictionary<LocalVariable, LocalVariable>();
        var ambiguous = new HashSet<LocalVariable>();
        foreach (var instruction in cfg.Instructions)
            if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable carrier, AddressOf { Target: LocalVariable slot }] })
            {
                if (addresses.TryGetValue(carrier, out var existing) && existing != slot)
                    ambiguous.Add(carrier);
                else
                    addresses[carrier] = slot;
            }
        foreach (var carrier in ambiguous)
            addresses.Remove(carrier);

        var users = new Dictionary<LocalVariable, List<Instruction>>();
        foreach (var instruction in cfg.Instructions)
        {
            if (!instruction.IsCall && instruction.OpCode != OpCode.IndirectCall)
                continue;
            foreach (var operand in instruction.Operands)
                if (operand is LocalVariable used && addresses.ContainsKey(used))
                    (users.TryGetValue(used, out var sites) ? sites : users[used] = []).Add(instruction);
        }

        foreach (var block in cfg.Blocks)
        {
            foreach (var instruction in block.Instructions)
            {
                for (var j = 0; j < instruction.Operands.Count; j++)
                {
                    if (instruction.Operands[j] is not AddressOf { Target: LocalVariable slot })
                        continue;

                    if (instruction.IsCall || instruction.OpCode == OpCode.IndirectCall)
                    {
                        Add(method, instruction, slot);
                        continue;
                    }

                    // The call the address is forwarded to is the producer, not the move.
                    if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable carrier, _] }
                        && users.TryGetValue(carrier, out var sites))
                        foreach (var site in sites)
                            Add(method, site, slot);
                }
            }

            // A hidden return buffer is written by the callee into a slot of its own.
            foreach (var instruction in block.Instructions)
                if (instruction is { OpCode: OpCode.Call, Operands: [MethodAnalysisContext target,
                        LocalVariable { Type.IsValueType: true } returned, ..] }
                    && target.ReturnType.FullName == returned.Type!.FullName
                    && StackOffsetOf(returned) is { } startOffset
                    && GenericInstanceFieldLayout.ValueTypeSize(returned.Type, pointerSize) is { } returnSize
                    && returnSize > 0)
                    producers.Add(new SlotProducer(returned, startOffset, returnSize, block, instruction, false));

            // The compiler stages a value type into another frame slot and reads its lanes through
            // the copy: Win64 spills an 8-byte Vector2 argument into the shadow space, and a larger
            // struct is copied with a 16-byte SIMD move that still leaves its tail lanes here.
            foreach (var instruction in block.Instructions)
            {
                if (instruction is not { OpCode: OpCode.Move, Destination: LocalVariable copy } move
                    || StackOffsetOf(copy) is not { } copyOffset)
                    continue;

                // A move whose source is a reference type is writing a single leading reference
                // field into offset 0, not staging a whole value-type struct.
                var sourceType = OperandType(move.Operands[1]);
                if (sourceType is { IsValueType: false })
                    continue;

                var staged = copy.Type ?? sourceType;
                if (staged == null || !staged.IsValueType || staged.IsEnumType || staged.Type.IsIl2CppPrimitive())
                    continue;

                var structSize = GenericInstanceFieldLayout.ValueTypeSize(staged, pointerSize);
                if (structSize < 8)
                    continue;

                copy.Type ??= staged;
                var width = MetadataResolver.NativeAccessWidth(method, instruction);
                var covered = width > 0 && width < structSize ? (long)width : structSize;
                producers.Add(new SlotProducer(copy, copyOffset, covered, block, instruction, false));
            }
        }

        return producers;

        void Add(MethodAnalysisContext method, Instruction call, LocalVariable slot)
        {
            if (!seen.Add((call, slot)))
                return;

            var argument = -1;
            for (var k = 0; k < call.Operands.Count; k++)
                if (call.Operands[k] is AddressOf { Target: LocalVariable addressed } && addressed == slot
                    || call.Operands[k] is LocalVariable carrier && addresses.TryGetValue(carrier, out var carried) && carried == slot)
                {
                    argument = k;
                    break;
                }
            if (argument < 0)
                return;

            var addressedType = LocalVariables.ManagedAddressedType(call, argument);
            if (addressedType is not { IsValueType: true } type || type.IsEnumType)
                return;
            var size = GenericInstanceFieldLayout.ValueTypeSize(type, pointerSize);
            if (size <= 0)
                return;

            var block = cfg.FindBlockByInstruction(call);
            if (block == null || StackOffsetOf(slot) is not { } offset)
                return;

            if (slot.Type?.FullName == type.FullName)
            {
                producers.Add(new SlotProducer(slot, offset, size, block, call, false));
                return;
            }

            var @out = IsOutArgument(call, argument, type);
            if (!@out)
            {
                // The caller builds the value the callee reads. A slot typed with just its leading
                // field (or not at all) is still the whole struct the parameter declares.
                if (slot.Type == null
                    || MetadataResolver.FindFieldChain(type, false, 0) is [{ } leading]
                    && leading.FieldType.FullName == slot.Type.FullName)
                {
                    slot.Type = type;
                    producers.Add(new SlotProducer(slot, offset, size, block, call, false));
                }
                return;
            }

            // A slot reused for another `out` struct: the callee defines a value of its own type
            // here, so give it fresh storage instead of reading the fields of the old occupant.

            var name = $"outStruct{method.Locals.Count}";
            var fresh = new LocalVariable(name, new Register(null, name), type);
            method.Locals.Add(fresh);
            for (var k = 0; k < call.Operands.Count; k++)
                if (call.Operands[k] is AddressOf { Target: LocalVariable addressed } && addressed == slot)
                    call.SetOperand(k, new AddressOf(fresh));
                else if (call.Operands[k] is LocalVariable carrier && addresses.TryGetValue(carrier, out var carried) && carried == slot)
                    call.SetOperand(k, new AddressOf(fresh));

            producers.Add(new SlotProducer(fresh, offset, size, block, call, true));
        }
    }

    private static bool IsOutArgument(Instruction call, int operandIndex, TypeAnalysisContext type)
    {
        if (call.Operands[0] is not MethodAnalysisContext called)
            return false;

        var firstArg = call.OpCode == OpCode.CallVoid ? 1 : 2;
        var index = operandIndex - firstArg - (called.IsStatic ? 0 : 1);
        return index >= 0 && index < called.Parameters.Count
            && called.Parameters[index].ParameterType is ByRefTypeAnalysisContext byRef
            && byRef.ElementType.FullName == type.FullName
            && (called.Parameters[index].Attributes & ParameterAttributes.Out) != 0;
    }

    private static Dictionary<long, List<(Block Block, int Index)>> CollectStackWrites(ISILControlFlowGraph cfg)
    {
        var writes = new Dictionary<long, List<(Block Block, int Index)>>();
        foreach (var block in cfg.Blocks)
        {
            for (var i = 0; i < block.Instructions.Count; i++)
            {
                if (block.Instructions[i].Destination is not LocalVariable destination
                    || StackOffsetOf(destination) is not { } offset)
                    continue;
                (writes.TryGetValue(offset, out var sites) ? sites : writes[offset] = []).Add((block, i));
            }
        }
        return writes;
    }

    // The stack lifter names each accessed offset independently. An addressed
    // struct can supply the reaching value for a sub-slot with no writes of its own.
    private static void RecoverAdjacentReads(MethodAnalysisContext method,
        IEnumerable<LocalVariable> writtenLocals)
    {
        var cfg = method.ControlFlowGraph!;
        var buffers = CollectSlotProducers(method);
        if (buffers.Count == 0)
            return;

        var writtenOffsets = writtenLocals.Select(StackOffsetOf).OfType<long>().ToHashSet();
        RecoverSlotReads(method, buffers, CollectStackWrites(cfg), liveRangeWritesOnly: false, writtenOffsets);
    }

    private static bool RecoverSlotReads(MethodAnalysisContext method, List<SlotProducer> buffers,
        Dictionary<long, List<(Block Block, int Index)>> writes, bool liveRangeWritesOnly,
        HashSet<long>? writtenOffsets = null)
    {
        var cfg = method.ControlFlowGraph!;
        var dominators = new DominatorInfo(cfg);
        var changed = false;
        foreach (var (slot, offset, size, producer, producerInstruction, fresh) in buffers)
        {
            // A later producer may take the address of an overlapping slot, for example a second
            // `out` call that reuses the same stack space for another struct. Only reads between
            // this producer and that one are described by this struct, so such reuse scopes the
            // recovery instead of vetoing it.
            var successors = buffers
                .Where(other => other.Slot != slot
                    && other.Offset < offset + size && offset < other.Offset + other.Size
                    && (other.Block == producer
                        ? IsBetween(cfg, dominators, producerInstruction, other.Instruction)
                        : Precedes(dominators, producer, other.Block)))
                .Select(other => (other.Block, other.Instruction))
                .ToList();

            var producerIndex = producer.Instructions.IndexOf(producerInstruction);
            foreach (var block in cfg.Blocks)
            {
                if (producer != block && !dominators.Dominates(producer, block))
                    continue;

                var start = block == producer ? producerIndex + 1 : 0;
                var limit = block.Instructions.Count;
                var replaced = false;
                foreach (var (successorBlock, successorInstruction) in successors)
                {
                    if (successorBlock == block)
                    {
                        var index = block.Instructions.IndexOf(successorInstruction);
                        if (index >= start && index < limit)
                            limit = index;
                    }
                    else if (dominators.Dominates(successorBlock, block))
                        replaced = true;
                }

                if (replaced)
                    continue;

                for (var i = start; i < limit; i++)
                {
                    var instruction = block.Instructions[i];
                    for (var j = 0; j < instruction.Operands.Count; j++)
                    {
                        var operand = instruction.Operands[j];
                        var raw = operand is MemoryOperand { Base: LocalVariable baseLocal } ? baseLocal : operand as LocalVariable;
                        if (raw == null || raw == instruction.Destination || StackOffsetOf(raw) is not { } readOffset
                            || readOffset < offset || readOffset >= offset + size
                            || readOffset == offset && raw == slot)
                            continue;

                        // The struct's own head lane is only a field of it when another local
                        // names the same address; the slot local itself is the whole value.
                        if (liveRangeWritesOnly || fresh
                            ? IsOverwrittenBetween(dominators, writes, readOffset, producer, producerIndex, block, i)
                            : writtenOffsets!.Contains(readOffset))
                            continue;

                        var relativeOffset = readOffset - offset;

                        // A read that covers the whole slot names the struct itself, not its leading
                        // field: a 16-byte SIMD load of a Quaternion or Color slot is the whole
                        // value, and resolving it to .x would drop the other three lanes.
                        var accessWidth = MetadataResolver.NativeAccessWidth(method, instruction);
                        if (relativeOffset == 0 && raw != slot && accessWidth > 0 && accessWidth >= size)
                        {
                            instruction.SetOperand(j, slot);
                            changed = true;
                            continue;
                        }

                        // The head lane of a slot reused for a struct of another type is no
                        // longer described by the type the old occupant gave the reader.
                        var headOfFreshStruct = fresh && readOffset == offset;
                        var expectedType = headOfFreshStruct ? null : raw.Type;

                        // A version of the whole slot can be mistaken for the one lane at this
                        // address (the backward type pass types a partial store's value with the
                        // slot's struct type). The layout, not that type, says what lane is here.
                        if (expectedType?.FullName == slot.Type!.FullName)
                            expectedType = null;

                        if (!headOfFreshStruct && expectedType == null && operand is LocalVariable
                            && instruction is { OpCode: OpCode.Move }
                            && instruction.Destination is LocalVariable destination
                            && destination.Type?.FullName != slot.Type!.FullName)
                            expectedType = destination.Type;

                        if (MetadataResolver.FindFieldChainForAccess(slot.Type!, relativeOffset, expectedType) is not { } chain)
                            continue;

                        // Never narrow a multi-lane SIMD load (e.g. a 16-byte enumerator staging
                        // copy) into a smaller leading field such as the 8-byte `list` pointer.
                        if (accessWidth > 0)
                        {
                            var pointerSize = method.AppContext.Binary.PointerSizeBytes;
                            var leafType = chain[^1].FieldType;
                            var fieldSize = leafType.IsValueType
                                ? GenericInstanceFieldLayout.ValueTypeSize(leafType, pointerSize)
                                : pointerSize;
                            if (fieldSize > 0 && accessWidth > fieldSize)
                                continue;
                        }

                        var field = new FieldReference(chain, slot, (int)relativeOffset);
                        if (operand is LocalVariable laneLocal && laneLocal.Type?.FullName == slot.Type!.FullName)
                            laneLocal.Type = field.Field.FieldType;
                        if (operand is MemoryOperand memory)
                        {
                            // A reference field supplies the receiver for the *second* load;
                            // a value type would require proof of an address, not a value read.
                            var type = field.Field.FieldType;
                            if (type.IsValueType || memory.Index != null || memory.Scale != 0
                                || MetadataResolver.FindFieldChain(type, false, memory.Addend) == null)
                                continue;

                            var name = $"stackField{method.Locals.Count}";
                            var receiver = new LocalVariable(name, new Register(null, name), type);
                            method.Locals.Add(receiver);
                            block.Instructions.Insert(i++, new Instruction(-1, OpCode.Move, receiver, field));
                            memory.Base = receiver;
                            instruction.SetOperand(j, memory);
                        }
                        else
                            instruction.SetOperand(j, field);
                        changed = true;
                    }
                }
            }
        }

        return changed;
    }

    // Whether this lane was stored again between the producer and the read. A write made
    // before the call is the compiler initialising storage the callee fills in, not a value
    // the read can observe.
    private static bool IsOverwrittenBetween(DominatorInfo dominators,
        Dictionary<long, List<(Block Block, int Index)>> writes, long offset, Block producer, int producerIndex,
        Block readBlock, int readIndex)
    {
        if (!writes.TryGetValue(offset, out var sites))
            return false;

        foreach (var (block, index) in sites)
        {
            if (block == readBlock)
            {
                if (index <= readIndex && (block != producer || index > producerIndex))
                    return true;
                continue;
            }

            if (block == producer)
                continue;
            if (dominators.Dominates(producer, block) && dominators.Dominates(block, readBlock))
                return true;
        }

        return false;
    }

    // Whether `later` runs after `earlier` on some path.
    private static bool Precedes(DominatorInfo dominators, Block earlier, Block later) =>
        later != earlier && dominators.Dominates(earlier, later);

    private static bool IsBetween(ISILControlFlowGraph cfg, DominatorInfo dominators, Instruction earlier, Instruction later)
    {
        if (ReferenceEquals(earlier, later)
            || cfg.FindBlockByInstruction(earlier) is not { } first || cfg.FindBlockByInstruction(later) is not { } block)
            return false;

        return first == block
            ? block.Instructions.IndexOf(later) > block.Instructions.IndexOf(earlier)
            : dominators.Dominates(first, block);
    }

    internal static long? StackOffsetOf(LocalVariable slot)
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
