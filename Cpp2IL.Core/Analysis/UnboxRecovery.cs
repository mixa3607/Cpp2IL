using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

public static class UnboxRecovery
{
    private const long ElementClassOffset = 0x40;
    private const long PayloadOffset = 0x10;

    public static void Run(MethodAnalysisContext method)
    {
        if (method.AppContext.Binary.PointerSizeBytes != 8)
            return;

        var cfg = method.ControlFlowGraph!;
        var definitions = new Dictionary<LocalVariable, Instruction?>();
        foreach (var instruction in cfg.Instructions)
            if (instruction.Destination is LocalVariable destination)
                definitions[destination] = definitions.ContainsKey(destination) ? null : instruction;

        DominatorInfo? dominators = null;
        var changed = false;
        foreach (var block in cfg.Blocks)
        {
            if (block.Successors.Count != 2
                || block.Instructions.LastOrDefault() is not
                    { OpCode: OpCode.ConditionalJump, Operands: [Block taken, LocalVariable condition] } branch
                || !definitions.TryGetValue(condition, out var comparison)
                || comparison is not { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, var left, var right] }
                || block.Instructions.LastOrDefault(insn => insn != branch && insn.OpCode != OpCode.Nop) != comparison)
                continue;

            var fallthrough = block.Successors.FirstOrDefault(successor => successor != taken);
            if (fallthrough == null)
                continue;
            var equal = comparison.OpCode == OpCode.CheckEqual ? taken : fallthrough;
            var different = comparison.OpCode == OpCode.CheckEqual ? fallthrough : taken;

            // Exact comparison failure must do nothing except throw the cast exception.
            if (different.Instructions.Where(insn => insn.OpCode != OpCode.Nop).ToArray() is not
                [{ OpCode: OpCode.Throw, Operands: [TypeAnalysisContext { FullName: "System.InvalidCastException" }] }]
                || equal.Predecessors.Count != 1 || equal.Predecessors[0] != block)
                continue;

            var match = Match(left, right, definitions) ?? Match(right, left, definitions);
            if (match is not { } cast || !IsSupportedTarget(cast.Type)
                || definitions.TryGetValue(cast.Object, out var objectDefinition) && objectDefinition == null)
                continue;

            dominators ??= new DominatorInfo(cfg);
            if (objectDefinition != null && cfg.FindBlockByInstruction(objectDefinition) is { } objectBlock
                && (objectBlock == block
                    ? block.Instructions.IndexOf(objectDefinition) >= block.Instructions.IndexOf(cast.ClassLoad ?? comparison)
                    : !dominators.Dominates(objectBlock, block)))
                continue;

            if (cast.ClassLoad != null)
            {
                var classLoadIndex = block.Instructions.IndexOf(cast.ClassLoad);
                // Do not delay an implicit null dereference past observable instructions.
                if (classLoadIndex < 0 || classLoadIndex >= block.Instructions.IndexOf(comparison)
                    || block.Instructions.Skip(classLoadIndex + 1).TakeWhile(insn => insn != comparison)
                        .Any(insn => insn.OpCode != OpCode.Nop &&
                            insn is not { OpCode: OpCode.Move, Operands: [LocalVariable, _] }))
                    continue;
            }

            var name = $"unboxed{method.Locals.Count}";
            var unboxed = new LocalVariable(name, new Register(null, name), cast.Type);
            var recoveredPayload = false;
            foreach (var candidate in cfg.Blocks.Where(candidate => dominators.Dominates(equal, candidate)))
            {
                for (var i = 0; i < candidate.Instructions.Count; i++)
                {
                    var instruction = candidate.Instructions[i];
                    for (var operandIndex = 0; operandIndex < instruction.Operands.Count; operandIndex++)
                    {
                        if (instruction.Operands[operandIndex] is not MemoryOperand
                            {
                                Index: null, Scale: 0, Base: LocalVariable source, Addend: >= PayloadOffset and <= int.MaxValue
                            } memory || source != cast.Object)
                            continue;

                        var box = instruction is { OpCode: OpCode.Move, Destination: LocalVariable slot } && operandIndex == 1
                            ? FindImmediateBox(cfg, candidate, i, slot)
                            : null;
                        var inferredBoxType = box == null && instruction is { OpCode: OpCode.Move, Destination: LocalVariable loaded } && operandIndex == 1
                            ? FindDeferredBoxType(cfg, loaded)
                            : null;
                        var readType = box?.Operands[1] as TypeAnalysisContext
                            ?? OperandReadType(method, instruction, operandIndex)
                            ?? inferredBoxType;
                        if (readType == null)
                            continue;

                        var offset = memory.Addend - PayloadOffset;
                        IOperand? payload = null;
                        if (offset == 0 && SameType(readType, cast.Type))
                            payload = unboxed;
                        else if (cast.Type.IsValueType && MetadataResolver.FindFieldChainForAccess(cast.Type, offset, readType) is { } chain)
                            payload = new FieldReference(chain, unboxed, (int)offset);

                        if (payload == null)
                            continue;

                        recoveredPayload = true;
                        if (box == null)
                        {
                            instruction.SetOperand(operandIndex, payload);
                            if (inferredBoxType != null && instruction.Destination is LocalVariable dest && dest.Type == null)
                                dest.Type = inferredBoxType;
                        }
                        else
                        {
                            box.SetOperand(2, payload);
                            instruction.OpCode = OpCode.Nop;
                            instruction.SetOperands();
                        }
                    }
                }
            }

            if (!recoveredPayload)
                continue;

            method.Locals.Add(unboxed);
            block.Instructions.Insert(block.Instructions.IndexOf(branch), new Instruction(-1, OpCode.Unbox, unboxed, cast.Type, cast.Object));
            branch.OpCode = OpCode.Jump;
            branch.SetOperands(equal);
            block.Successors.Remove(different);
            different.Predecessors.Remove(block);
            block.CalculateBlockType();
            changed = true;
        }

        if (changed)
        {
            cfg.RemoveUnreachableBlocks();
            DeadCodeEliminator.Run(cfg);
        }
    }

    private static TypeAnalysisContext? OperandReadType(MethodAnalysisContext method, Instruction instruction, int operandIndex)
    {
        if (instruction.OpCode == OpCode.Return)
            return method.ReturnType;
        if (instruction.OpCode == OpCode.Move && operandIndex == 1)
            return instruction.Destination switch
            {
                LocalVariable destination => destination.Type,
                FieldReference field => field.Field.FieldType,
                _ => null
            };
        if (!instruction.IsCall || instruction.Operands[0] is not MethodAnalysisContext target)
            return null;

        var parameterIndex = operandIndex - (instruction.OpCode == OpCode.Call ? 2 : 1) - (target.IsStatic ? 0 : 1);
        return parameterIndex >= 0 && parameterIndex < target.Parameters.Count
            ? target.Parameters[parameterIndex].ParameterType
            : null;
    }

    private static Instruction? FindImmediateBox(ISILControlFlowGraph cfg, Block block, int index, LocalVariable slot)
    {
        if (index + 1 >= block.Instructions.Count
            || block.Instructions[index + 1] is not
                { OpCode: OpCode.Box, Operands: [_, TypeAnalysisContext, AddressOf { Target: LocalVariable addressed }] } box
            || addressed != slot)
            return null;

        // A Box immediately following a write gives the size/type of the consumed value.
        // Only bypass the temporary if each use is backed by its own adjacent write.
        foreach (var candidate in cfg.Blocks)
        {
            for (var i = 0; i < candidate.Instructions.Count; i++)
            {
                var instruction = candidate.Instructions[i];
                if (instruction == box)
                    continue;
                foreach (var operand in instruction.Operands)
                {
                    if (operand is AddressOf { Target: LocalVariable target } && target == slot)
                    {
                        if (instruction.OpCode != OpCode.Box || i == 0
                            || candidate.Instructions[i - 1].Destination != slot)
                            return null;
                    }
                    else if (!ReferenceEquals(operand, instruction.Destination)
                        && Instruction.EnumerateLocals(operand, includeStaticFieldReceivers: true).Contains(slot))
                        return null;
                }
            }
        }
        return box;
    }

    // When a boxed payload lane is loaded into a register before an intervening call and later
    // copied into a temporary that is immediately boxed (`tmp = lane; Box(T, &tmp)`), the Box
    // still proves the lane's type even though the load cannot sink across the call.
    private static TypeAnalysisContext? FindDeferredBoxType(ISILControlFlowGraph cfg, LocalVariable loaded)
    {
        TypeAnalysisContext? boxedType = null;
        var sawUse = false;
        foreach (var block in cfg.Blocks)
        {
            for (var i = 0; i < block.Instructions.Count; i++)
            {
                var instruction = block.Instructions[i];
                if (ReferenceEquals(instruction.Destination, loaded))
                    continue;

                var readsLoaded = false;
                foreach (var operand in instruction.Operands)
                {
                    if (ReferenceEquals(operand, instruction.Destination))
                        continue;
                    if (Instruction.EnumerateLocals(operand, includeStaticFieldReceivers: true).Contains(loaded))
                    {
                        readsLoaded = true;
                        break;
                    }
                }
                if (!readsLoaded)
                    continue;

                sawUse = true;
                if (instruction is not { OpCode: OpCode.Move, Operands: [LocalVariable copy, LocalVariable src] }
                    || !ReferenceEquals(src, loaded)
                    || i + 1 >= block.Instructions.Count
                    || block.Instructions[i + 1] is not
                        { OpCode: OpCode.Box, Operands: [_, TypeAnalysisContext targetType, AddressOf { Target: LocalVariable addressed }] }
                    || !ReferenceEquals(addressed, copy))
                    return null;

                if (boxedType != null && !SameType(boxedType, targetType))
                    return null;
                boxedType = targetType;
            }
        }

        return sawUse ? boxedType : null;
    }

    private static bool SameType(TypeAnalysisContext? left, TypeAnalysisContext right)
        => ReferenceEquals(left, right)
            || left is not (null or GenericParameterTypeAnalysisContext)
            && right is not GenericParameterTypeAnalysisContext && left.FullName == right.FullName;

    private static bool IsSupportedTarget(TypeAnalysisContext type)
        => type is GenericParameterTypeAnalysisContext
            || type.IsValueType && type is not GenericInstanceTypeAnalysisContext
                { GenericType.FullName: "System.Nullable`1" };

    private static (LocalVariable Object, TypeAnalysisContext Type, Instruction? ClassLoad)? Match(
        IOperand actual, IOperand expected, Dictionary<LocalVariable, Instruction?> definitions)
    {
        actual = ResolveMove(actual, definitions, out var classLoad);
        expected = ResolveMove(expected, definitions, out _);
        if (actual is MemoryOperand { Index: null, Scale: 0, Addend: ElementClassOffset, Base: LocalVariable actualClass }
            && expected is MemoryOperand
            {
                Index: null, Scale: 0, Addend: ElementClassOffset,
                Base: LocalVariable { Type: RuntimeClassTypeAnalysisContext targetClass }
            })
        {
            actual = ResolveMove(actualClass, definitions, out classLoad);
            expected = targetClass;
        }

        if (actual is not MemoryOperand
            {
                Index: null, Scale: 0, Addend: 0,
                Base: LocalVariable { Type: { IsValueType: false, FullName: "System.Object" } } boxed
            })
            return null;

        var type = expected switch
        {
            RuntimeClassTypeAnalysisContext runtimeClass => runtimeClass.RepresentedType,
            TypeAnalysisContext directType => directType,
            LocalVariable { Type: RuntimeClassTypeAnalysisContext runtimeClass } => runtimeClass.RepresentedType,
            _ => null
        };

        return type == null ? null : (boxed, type, classLoad);
    }

    private static IOperand ResolveMove(IOperand operand, Dictionary<LocalVariable, Instruction?> definitions, out Instruction? load)
    {
        load = null;
        for (var hops = 0; hops < 8 && operand is LocalVariable local; hops++)
        {
            if (!definitions.TryGetValue(local, out var definition)
                || definition is not { OpCode: OpCode.Move, Operands: [_, var source] })
                break;
            load = definition;
            operand = source;
        }
        return operand;
    }
}
