using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.Analysis;

public static class StackStructRecovery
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

    // Keep the evidence of the bulk stack copy before SSA cleanup drops the
    // independently named chunks that have no visible reads.
    internal static void CaptureStackCopies(MethodAnalysisContext method)
    {
        Dictionary<Instruction, (bool ModeAt32, bool ModeAt40)>? copies = null;
        foreach (var block in method.ControlFlowGraph!.Blocks)
        {
            for (var i = 0; i + 4 < block.Instructions.Count; i++)
            {
                if (block.Instructions[i] is not { OpCode: OpCode.Move, Operands: [LocalVariable first, LocalVariable source] }
                    || !first.Register.Name.StartsWith("xmm", System.StringComparison.Ordinal)
                    || StackOffsetOf(source) is not { } sourceOffset
                    || block.Instructions[i + 1] is not { OpCode: OpCode.Move, Operands: [LocalVariable destination, var firstValue] }
                    || firstValue != first || StackOffsetOf(destination) is not { } destinationOffset
                    || block.Instructions[i + 2] is not { OpCode: OpCode.Move, Operands: [LocalVariable middle, LocalVariable second] }
                    || StackOffsetOf(middle) != destinationOffset + 16
                    || !second.Register.Name.StartsWith("xmm", System.StringComparison.Ordinal)
                    || block.Instructions[i + 3] is not { OpCode: OpCode.Move, Operands: [LocalVariable last, LocalVariable tail] }
                    || StackOffsetOf(tail) != sourceOffset + 32
                    || !last.Register.Name.StartsWith("xmm", System.StringComparison.Ordinal)
                    || block.Instructions[i + 4] is not { OpCode: OpCode.Move, Operands: [LocalVariable end, var lastValue] }
                    || lastValue != last || StackOffsetOf(end) != destinationOffset + 32)
                    continue;

                (copies ??= []).Add(block.Instructions[i + 1],
                    (HasEnumeratorMode(block, i, sourceOffset + 32), HasEnumeratorMode(block, i, sourceOffset + 40)));
            }
        }

        if (copies != null)
            method.PutExtraData(StackCopiesKey, copies);

        PreserveCollectionEnumeratorLanes(method);
        PreserveInlinedEnumeratorBindings(method);
    }

    // An inlined List<T>.Enumerator is staged by a SIMD stack copy that only names its first
    // lane, and the loop reads the staged copy through the slot's addressed SSA version, which
    // starts out with no definition at all. Rebind that version to the value the block last
    // stored so the collection's type reaches the head lane, and copy the interior _index /
    // _version lanes so the loop's counter has a reaching definition.
    private static void PreserveInlinedEnumeratorBindings(MethodAnalysisContext method)
    {
        if (method.AppContext.Binary is not PE || method.AppContext.Binary.PointerSizeBytes != 8)
            return;

        var cfg = method.ControlFlowGraph!;
        var definitions = new HashSet<LocalVariable>();
        var singleDefinitions = new Dictionary<LocalVariable, Instruction>();
        var rawSlots = new Dictionary<long, LocalVariable>();
        foreach (var local in method.Locals)
        {
            if (local.Register.Version != -1 || StackOffsetOf(local) is not { } offset)
                continue;
            rawSlots.TryAdd(offset, local);
        }

        var readLocals = new HashSet<LocalVariable>();
        foreach (var instruction in cfg.Instructions)
        {
            foreach (var local in DeadCodeEliminator.UsedLocals(instruction))
                readLocals.Add(local);
            if (instruction.Destination is not LocalVariable defined)
                continue;
            if (definitions.Add(defined))
                singleDefinitions[defined] = instruction;
            else
                singleDefinitions.Remove(defined);
        }

        foreach (var block in cfg.Blocks)
        {
            var stores = new Dictionary<long, IOperand>();
            var storeSources = new Dictionary<long, IOperand>();
            List<(int Index, Instruction Instruction)>? additions = null;
            var inserted = new HashSet<LocalVariable>();

            for (var i = 0; i < block.Instructions.Count; i++)
            {
                var instruction = block.Instructions[i];

                // A 16-byte SIMD stack copy carries the interior lanes with it.
                if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable packed, LocalVariable laneSource] }
                    && packed.Register.Name.StartsWith("xmm", System.StringComparison.Ordinal)
                    && StackOffsetOf(laneSource) is { } laneStart
                    && i + 1 < block.Instructions.Count
                    && block.Instructions[i + 1] is { OpCode: OpCode.Move, Operands: [LocalVariable laneTarget, var laneValue] }
                    && laneValue == packed && StackOffsetOf(laneTarget) is { } laneDestination
                    && laneDestination != laneStart)
                {
                    foreach (var interior in InteriorLanes)
                    {
                        if (!stores.TryGetValue(laneStart + interior, out var lane)
                            || lane is not LocalVariable
                            || !rawSlots.TryGetValue(laneDestination + interior, out var target)
                            || !readLocals.Contains(target)
                            || definitions.Contains(target) || !inserted.Add(target))
                            continue;
                        (additions ??= []).Add((i + 2, new Instruction(-1, OpCode.Move, target, lane)
                        {
                            ResultTypeHint = interior == 8 && IsIntegerCounter(lane, singleDefinitions)
                                ? method.AppContext.SystemTypes.SystemInt32Type : null,
                        }));
                    }
                }

                for (var operand = 0; operand < instruction.Operands.Count; operand++)
                {
                    if (instruction.Operands[operand] is not AddressOf { Target: LocalVariable addressed }
                        || addressed.Register.Version < 0 || definitions.Contains(addressed) || !inserted.Add(addressed)
                        || StackOffsetOf(addressed) is not { } addressedOffset
                        || !stores.TryGetValue(addressedOffset, out var stored) || stored == addressed
                        || !storeSources.TryGetValue(addressedOffset, out var storedSource)
                        || !IsStagedValue(storedSource, singleDefinitions)
                        || !AddressNeverEscapes(cfg, instruction))
                        continue;

                    (additions ??= []).Add((i, new Instruction(-1, OpCode.Move, addressed, stored)));
                }

                // The store's own destination carries the reaching SSA value for that slot.
                if (instruction.Destination is LocalVariable destination && StackOffsetOf(destination) is { } offset
                    && instruction.Operands.Count > 1)
                {
                    stores[offset] = destination;
                    storeSources[offset] = instruction.Operands[1];
                }
            }

            if (additions == null)
                continue;
            foreach (var (index, addition) in additions.OrderByDescending(addition => addition.Index))
                block.Instructions.Insert(index, addition);
        }
    }

    // A staged object arrives by a copy or a merge; an arithmetic expression or a callee's
    // result in the same slot describes something else that happens to share the address.
    private static bool IsStagedValue(IOperand value, Dictionary<LocalVariable, Instruction> definitions) =>
        value is not LocalVariable local || !definitions.TryGetValue(local, out var definition)
        || definition is { OpCode: OpCode.Phi } or { OpCode: OpCode.Move, Operands: [_, not Immediate] };

    // A loop counter lane always starts from an integer literal; a struct's interior lane
    // may hold anything, so only the literal case can be typed without further evidence.
    private static bool IsIntegerCounter(IOperand value, Dictionary<LocalVariable, Instruction> definitions)
    {
        for (var depth = 0; depth < 4; depth++)
        {
            switch (value)
            {
                case Immediate { Value: >= 0 and <= int.MaxValue }:
                    return true;
                case LocalVariable local when definitions.TryGetValue(local, out var definition)
                    && definition is { OpCode: OpCode.Move, Operands: [_, var source] }:
                    value = source;
                    continue;
                default:
                    return false;
            }
        }

        return false;
    }

    // Offsets inside the 16-byte staging copy that hold a separate scalar lane.
    private static readonly long[] InteriorLanes = [8, 12];

    // Only rebind across an address that stays local; anything reaching a callee may write
    // through it, so the block's last store no longer describes the value read afterwards.
    private static bool AddressNeverEscapes(ISILControlFlowGraph cfg, Instruction address)
    {
        if (address.IsCall || address.Destination is not LocalVariable carrier)
            return false;

        var visited = new HashSet<LocalVariable>();
        var pending = new Queue<LocalVariable>([carrier]);
        while (pending.TryDequeue(out var local))
        {
            if (!visited.Add(local))
                continue;
            foreach (var use in cfg.Instructions)
            {
                if (!DeadCodeEliminator.UsedLocals(use).Contains(local))
                    continue;
                if (use.IsCall || use.Operands.Any(operand => operand is AddressOf))
                    return false;
                if (use is { OpCode: OpCode.Move, Operands: [_, var value] } && use.Destination is LocalVariable next
                    && value == local)
                    pending.Enqueue(next);
            }
        }

        return true;
    }

    // Win64's inlined KeyCollection/ValueCollection enumerator copies the
    // dictionary, index and version together, then copies Current separately.
    // The stack lifter only names the first lane of each SIMD move. Restore
    // the interior slots and the head's new SSA name before dead-code cleanup.
    private static void PreserveCollectionEnumeratorLanes(MethodAnalysisContext method)
    {
        if (method.AppContext.Binary is not PE || method.AppContext.Binary.PointerSizeBytes != 8)
            return;

        var cfg = method.ControlFlowGraph!;
        var currentSlots = new HashSet<long>();
        foreach (var block in cfg.Blocks)
        {
            for (var i = 6; i + 6 < block.Instructions.Count; i++)
            {
                if (block.Instructions[i] is not { OpCode: OpCode.Move, Operands: [LocalVariable xmm, LocalVariable source] }
                    || !xmm.Register.Name.StartsWith("xmm", System.StringComparison.Ordinal)
                    || StackOffsetOf(source) is not (<= -24 and var start)
                    || block.Instructions[i + 1] is not { OpCode: OpCode.Move, Operands: [LocalVariable target, var packed] }
                    || packed != xmm || StackOffsetOf(target) is not (<= -24 and var destination)
                    || (start + 24 > destination && destination + 24 > start)
                    || block.Instructions[i - 6] is not { OpCode: OpCode.Move, Operands: [LocalVariable version,
                        MemoryOperand { Index: null, Scale: 0, Base: LocalVariable, Addend: 0x2C }] }
                    || !IsStackMove(block.Instructions[i - 5], start + 12, version)
                    || block.Instructions[i - 4] is not { OpCode: OpCode.Move, Operands: [LocalVariable zeroIndex, Immediate { Value: 0 }] }
                    || !IsStackMove(block.Instructions[i - 3], start + 8, zeroIndex)
                    || block.Instructions[i - 2] is not { OpCode: OpCode.Move, Operands: [LocalVariable zeroCurrent, Immediate { Value: 0 }] }
                    || !IsStackMove(block.Instructions[i - 1], start + 16, zeroCurrent)
                    || block.Instructions[i + 2] is not { OpCode: OpCode.Move, Operands: [LocalVariable xmmTail, LocalVariable tail] }
                    || !xmmTail.Register.Name.StartsWith("xmm", System.StringComparison.Ordinal)
                    || StackOffsetOf(tail) != start + 16 || !IsStackMove(block.Instructions[i + 3], destination + 16, xmmTail)
                    || !IsStackMove(block.Instructions[i + 4], start, zeroIndex)
                    || block.Instructions[i + 5] is not { OpCode: OpCode.Move, Operands: [LocalVariable address,
                        AddressOf { Target: LocalVariable addressed }] }
                    || addressed == target || StackOffsetOf(addressed) != destination
                    || !IsStackMove(block.Instructions[i + 6], start + 8, address)
                    || block.Instructions[i + 6].Destination is not LocalVariable unwindRecord)
                    continue;

                // Taking this address builds an unwind record. Do not forward
                // across an address actually passed to a callee or used to write.
                if (!IsUnwindAddress(cfg, address, unwindRecord, block.Instructions[i + 6]))
                    continue;

                var moves = new List<Instruction> { new(-1, OpCode.Move, addressed, target) };
                AddLane(destination + 8, zeroIndex);
                AddLane(destination + 12, version);
                block.Instructions.InsertRange(i + 5, moves);
                i += moves.Count + 6;
                currentSlots.Add(destination + 16);

                void AddLane(long offset, LocalVariable value)
                {
                    var lane = method.Locals.FirstOrDefault(local => local.Register.Version == -1 && StackOffsetOf(local) == offset);
                    if (lane == null
                        || cfg.Blocks.Any(other => other.Instructions.Any(insn => DeadCodeEliminator.UsedLocals(insn).Contains(lane)
                            && (other == block ? block.Instructions.IndexOf(insn) <= i
                                : method.DominatorInfo?.Dominates(block, other) != true))))
                        return;

                    lane.Type ??= method.AppContext.SystemTypes.SystemInt32Type;
                    moves.Add(new Instruction(-1, OpCode.Move, lane, value));
                }
            }
        }

        if (currentSlots.Count == 0)
            return;

        var writeBarrier = method.AppContext.GetOrCreateKeyFunctionAddresses().il2cpp_codegen_write_barrier;
        if (writeBarrier == 0)
            return;
        foreach (var block in cfg.Blocks)
        {
            for (var i = 2; i < block.Instructions.Count; i++)
            {
                var call = block.Instructions[i];
                var argument = call.OpCode == OpCode.CallVoid ? 1 : 2;
                if (!call.IsCall || call.Operands.Count <= argument || call.Operands[0] is not Immediate helper
                    || helper.UnsignedValue != writeBarrier
                    || block.Instructions[i - 1] is not { OpCode: OpCode.Move, Operands: [LocalVariable pointer,
                        AddressOf { Target: LocalVariable slot }] } || call.Operands[argument] != pointer
                    || StackOffsetOf(slot) is not { } offset || !currentSlots.Contains(offset))
                    continue;

                var previous = i - 2;
                while (previous >= 0 && block.Instructions[previous] is { OpCode: OpCode.Move,
                    Operands: [_, AddressOf { Target: LocalVariable other }] } && StackOffsetOf(other) == offset)
                    previous--;

                if (previous >= 0 && block.Instructions[previous] is { OpCode: OpCode.Move, Operands: [LocalVariable stored, _] }
                    && StackOffsetOf(stored) == offset)
                    block.Instructions.Insert(i++, new Instruction(-1, OpCode.Move, slot, stored));
            }
        }
    }

    private static bool IsStackMove(Instruction instruction, long offset, IOperand source) =>
        instruction is { OpCode: OpCode.Move, Operands: [LocalVariable target, var value] }
        && StackOffsetOf(target) == offset && value == source;

    private static bool IsUnwindAddress(ISILControlFlowGraph cfg, LocalVariable address, LocalVariable record, Instruction save)
    {
        var instructions = cfg.Instructions;
        var visited = new HashSet<LocalVariable>();
        var pending = new Queue<LocalVariable>([address, record]);
        while (pending.TryDequeue(out var local))
        {
            if (!visited.Add(local))
                continue;
            foreach (var use in instructions.Where(instruction => instruction != save
                         && DeadCodeEliminator.UsedLocals(instruction).Contains(local)))
            {
                if (use is not { OpCode: OpCode.Phi, Destination: LocalVariable merged })
                    return false;
                pending.Enqueue(merged);
            }
        }
        return true;
    }

    private static bool HasEnumeratorMode(Block block, int copyIndex, long offset)
    {
        for (var i = copyIndex - 1; i >= 0; i--)
        {
            if (block.Instructions[i].Destination is LocalVariable written && StackOffsetOf(written) == offset)
                return block.Instructions[i] is { OpCode: OpCode.Move, Operands: [_, Immediate { Value: 2 }] };
        }
        return false;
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

    private static IEnumerable<LocalVariable> OperandLocals(IOperand operand) => operand switch
    {
        LocalVariable local => [local],
        AddressOf address => OperandLocals(address.Target),
        MemoryOperand memory => new[] { memory.Base, memory.Index }.OfType<LocalVariable>(),
        FieldReference field => [field.Local],
        ArrayAccess access => OperandLocals(access.Index).Prepend(access.Array),
        ArrayLength length => [length.Array],
        _ => []
    };

    private static void RecoverInlinedEnumeratorCopies(MethodAnalysisContext method)
    {
        if (method.GetExtraData<Dictionary<Instruction, (bool ModeAt32, bool ModeAt40)>>(StackCopiesKey) is not { Count: > 0 } copies)
            return;

        var cfg = method.ControlFlowGraph!;
        var receivers = cfg.Instructions.Where(instruction => instruction is
            { OpCode: OpCode.Call, Operands: [MethodAnalysisContext { Name: "MoveNext" }, _,
                AddressOf { Target: LocalVariable }, ..] })
            .Select(instruction => (LocalVariable)((AddressOf)instruction.Operands[2]).Target).ToHashSet();
        foreach (var copy in cfg.Instructions.Where(copies.ContainsKey))
        {
            if (copy is not { OpCode: OpCode.Move, Operands: [LocalVariable { Type: GenericInstanceTypeAnalysisContext enumerator } slot, var source] }
                || !receivers.Contains(slot)
                || enumerator.GenericType.Name != "Enumerator")
                continue;

            var sourceType = source switch
            {
                LocalVariable local => local.Type,
                FieldReference field => field.Field.FieldType,
                _ => null
            };
            if (sourceType is not GenericInstanceTypeAnalysisContext
                {
                    GenericType.FullName: "System.Collections.Generic.List`1" or "System.Collections.Generic.Dictionary`2"
                } collection || collection.FullName != enumerator.DeclaringType?.FullName
                || collection.GenericType.FullName == "System.Collections.Generic.Dictionary`2"
                    && !IsKeyValuePairEnumerator(enumerator, copies[copy])
                || collection.GenericType.Methods.FirstOrDefault(candidate =>
                    candidate is { Name: "GetEnumerator", IsStatic: false, Parameters.Count: 0 }) is not { } definition)
                continue;

            var getEnumerator = new ConcreteGenericMethodAnalysisContext(definition, collection.GenericArguments, []);
            if (getEnumerator.ReturnType.FullName != enumerator.FullName)
                continue;

            copy.OpCode = OpCode.Call;
            copy.SetOperands(getEnumerator, slot, source);
        }
        copies.Clear();
    }

    // A staged List<T> or Dictionary<K,V> copy keeps an Int32 _index and _version next to the
    // collection or enumerator lane, whatever the element type is.
    private static void TypeEnumeratorLanes(MethodAnalysisContext method)
    {
        var heads = new HashSet<long>();
        foreach (var local in method.Locals)
            if (local.Type is GenericInstanceTypeAnalysisContext type && IsCollectionOrEnumerator(type)
                && StackOffsetOf(local) is { } offset)
                heads.Add(offset);
        if (heads.Count == 0)
            return;

        var int32 = method.AppContext.SystemTypes.SystemInt32Type;
        foreach (var local in method.Locals)
            if (local.Type == null && StackOffsetOf(local) is { } offset
                && (heads.Contains(offset - 8) || heads.Contains(offset - 12)))
                local.Type = int32;
    }

    private static bool IsCollectionOrEnumerator(GenericInstanceTypeAnalysisContext type) =>
        type.GenericType.FullName is "System.Collections.Generic.List`1" or "System.Collections.Generic.Dictionary`2"
        || type.GenericType is { Name: "Enumerator", DeclaringType.FullName: "System.Collections.Generic.List`1" or "System.Collections.Generic.Dictionary`2" };

    private static bool IsKeyValuePairEnumerator(GenericInstanceTypeAnalysisContext enumerator, (bool ModeAt32, bool ModeAt40) copy)
    {
        // Dictionary's IDictionaryEnumerator variant sets this field to 1 and
        // cannot be replaced with the public GetEnumerator (KeyValuePair mode).
        var mode = GenericInstanceFieldLayout.FieldsWithOffsets(enumerator)
            .FirstOrDefault(field => field.Field.Name.TrimStart('_') == "getEnumeratorRetType");
        return mode.Offset switch { 32 => copy.ModeAt32, 40 => copy.ModeAt40, _ => false };
    }

    // The stack lifter names each accessed offset independently. An addressed
    // struct can supply the reaching value for a sub-slot with no writes of its own.
    private static void RecoverAdjacentReads(MethodAnalysisContext method,
        IEnumerable<LocalVariable> writtenLocals)
    {
        var cfg = method.ControlFlowGraph!;
        var buffers = new List<(LocalVariable Slot, Block Block, Instruction Instruction)>();
        var addressedSlots = new Dictionary<LocalVariable, (long Offset, long Size)>();
        var pointerSize = method.AppContext.Binary.PointerSizeBytes;
        foreach (var block in cfg.Blocks)
        {
            foreach (var instruction in block.Instructions)
            {
                for (var j = 0; j < instruction.Operands.Count; j++)
                {
                    if (instruction.Operands[j] is not AddressOf { Target: LocalVariable slot }
                        || StackOffsetOf(slot) is not { } start)
                        continue;

                    var size = slot.Type is { IsValueType: true } type
                        ? GenericInstanceFieldLayout.ValueTypeSize(type, pointerSize) : 0;
                    addressedSlots.TryAdd(slot, (start, size > 0 ? size : pointerSize));
                    if (size > 0 && LocalVariables.ManagedAddressedType(instruction, j)?.FullName == slot.Type!.FullName)
                        buffers.Add((slot, block, instruction));
                }

                if (instruction is { OpCode: OpCode.Call, Operands: [MethodAnalysisContext target,
                        LocalVariable { Type.IsValueType: true } returned, ..] }
                    && target.ReturnType.FullName == returned.Type!.FullName && StackOffsetOf(returned) is { } startOffset
                    && GenericInstanceFieldLayout.ValueTypeSize(returned.Type, pointerSize) is > 0 and var returnSize)
                {
                    addressedSlots.TryAdd(returned, (startOffset, returnSize));
                    buffers.Add((returned, block, instruction));
                }
            }
        }

        if (buffers.Count == 0)
            return;

        var writtenOffsets = writtenLocals.Select(StackOffsetOf).OfType<long>().ToHashSet();
        DominatorInfo? dominators = null;
        foreach (var (slot, producer, producerInstruction) in buffers)
        {
            var (offset, size) = addressedSlots[slot];
            dominators ??= new DominatorInfo(cfg);

            // A later producer may take the address of an overlapping slot, for example a second
            // `out` call that reuses the same stack space for another struct. Only reads between
            // this producer and that one are described by this struct, so such reuse scopes the
            // recovery instead of vetoing it.
            var successors = buffers
                .Where(other => other.Slot != slot
                    && addressedSlots.TryGetValue(other.Slot, out var range)
                    && range.Offset < offset + size && offset < range.Offset + range.Size
                    && (other.Block == producer
                        ? IsBetween(cfg, dominators, producerInstruction, other.Instruction)
                        : Precedes(dominators, producer, other.Block)))
                .Select(other => (other.Block, other.Instruction))
                .ToList();

            foreach (var block in cfg.Blocks)
            {
                if (producer != block && !dominators.Dominates(producer, block))
                    continue;

                var start = block == producer ? block.Instructions.IndexOf(producerInstruction) + 1 : 0;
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
                            || readOffset <= offset || readOffset >= offset + size || writtenOffsets.Contains(readOffset))
                            continue;

                        var relativeOffset = readOffset - offset;
                        var expectedType = raw.Type;
                        if (expectedType == null && operand is LocalVariable && instruction is { OpCode: OpCode.Move }
                            && instruction.Destination is LocalVariable destination)
                            expectedType = destination.Type;

                        if (MetadataResolver.FindFieldChainForAccess(slot.Type!, relativeOffset, expectedType) is not { } chain)
                            continue;

                        var field = new FieldReference(chain, slot, (int)relativeOffset);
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
                    }
                }
            }
        }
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
