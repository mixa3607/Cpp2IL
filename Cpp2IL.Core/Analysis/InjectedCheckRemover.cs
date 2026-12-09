using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// Remove null and bounds checks which are explicit in il2cpp but implicit in IL
public static class InjectedCheckRemover
{
    private const string ArrayTypeMismatch = "System.ArrayTypeMismatchException";

    public static void Run(MethodAnalysisContext method) => Run(method.ControlFlowGraph!, method.AppContext.Binary.PointerSizeBytes);

    public static void Run(ISILControlFlowGraph cfg, int pointerSize = 0)
    {
        var defOf = MetadataResolver.GetSsaDefinitions(cfg);
        var removedAny = false;

        foreach (var block in cfg.Blocks)
        {
            if (block.BlockType != BlockType.TwoWay || block.Instructions.Count == 0
                || block.Successors is not [var first, var second])
                continue;

            var terminator = block.Instructions[^1];

            if (terminator is not { OpCode: OpCode.ConditionalJump, Operands: [Block taken, LocalVariable condition] }
                || !defOf.TryGetValue(condition, out var definition))
                continue;

            var other = taken == first ? second : first;
            Block target;
            Block continuation;
            if (IsInjectedCheck(cfg, block, taken, other, definition, true, pointerSize, defOf))
                (target, continuation) = (taken, other);
            else if (IsInjectedCheck(cfg, block, other, taken, definition, false, pointerSize, defOf))
                (target, continuation) = (other, taken);
            else
                continue;

            terminator.OpCode = OpCode.Jump;
            terminator.SetOperands(continuation);

            block.Successors.Remove(target);
            var predecessor = target.Predecessors.IndexOf(block);
            foreach (var phi in target.Instructions)
                if (phi.OpCode == OpCode.Phi)
                    phi.RemoveOperandAt(predecessor + 1);
            target.Predecessors.RemoveAt(predecessor);
            block.CalculateBlockType();
            removedAny = true;
        }

        if (!removedAny)
            return;

        // delete any throw blocks; keep stack-slot writes alive until StackStructRecovery runs
        cfg.RemoveUnreachableBlocks();
        DeadCodeEliminator.EliminateDeadRegisters(cfg);
    }

    private static bool IsInjectedCheck(ISILControlFlowGraph cfg, Block guard, Block target, Block continuation,
        Instruction definition, bool taken, int pointerSize, Dictionary<LocalVariable, Instruction> defs)
    {
        var thrownType = GetInjectedThrowType(cfg, target, defs);
        if (thrownType == "System.IndexOutOfRangeException")
            return definition.OpCode.IsComparison();

        if (definition.Operands is not [_, var left, var right]
            || definition.OpCode != (taken ? OpCode.CheckEqual : OpCode.CheckNotEqual))
            return false;

        var tested = right is Immediate { Value: 0 } ? left : left is Immediate { Value: 0 } ? right : null;
        return tested != null && thrownType switch
        {
            // A failed native class check can share the null exception path. A recovered isinst also
            // fails for non-null objects of a different type, so its failure edge is only redundant
            // when the cast result is dereferenced straight away - that is what the check was for.
            "System.NullReferenceException" => MetadataResolver.ChaseCopies(defs, tested) is not LocalVariable result
                || !defs.TryGetValue(result, out var producer) || producer.OpCode != OpCode.IsInst
                || DereferencesImmediately(result, continuation, defs),
            ArrayTypeMismatch when pointerSize == 8 => TryRemoveArrayCovarianceCheck(tested, guard, continuation, defs),
            _ => false
        };
    }

    // An `as` cast does not throw, so il2cpp emits an explicit null test before the first use of its
    // result. That test is only the implicit null check when the code dereferences the result before
    // doing anything observable - a cast whose result is instead returned, compared or stored must
    // keep the failure edge, because the cast really can fail on a non-null object of another type.
    private static bool DereferencesImmediately(LocalVariable result, Block continuation, Dictionary<LocalVariable, Instruction> defs)
    {
        var values = new HashSet<LocalVariable> { result };
        var visited = new HashSet<Block>();

        for (Block? block = continuation; block != null && visited.Add(block);)
        {
            if (Walk(block, values, defs, out block) is { } decided)
                return decided;
        }

        return false;
    }

    // Returns null while the walk has to continue through `next`, or whether the value is dereferenced
    // before anything else observable happens. Only trivia and copies are stepped over: a branch on a
    // constant is followed down the arm that can actually be taken, because simplification leaves
    // dead arms joined back into the value's phi.
    private static bool? Walk(Block block, HashSet<LocalVariable> values, Dictionary<LocalVariable, Instruction> defs, out Block? next)
    {
        next = null;

        foreach (var instruction in block.Instructions)
        {
            if (instruction.OpCode is OpCode.Nop)
                continue;

            if (instruction is { OpCode: OpCode.Phi, Operands: [LocalVariable phiDestination, ..] } phi)
            {
                if (phi.Operands.Skip(1).Any(input => input is LocalVariable inputLocal && values.Contains(inputLocal)))
                    values.Add(phiDestination);

                continue;
            }

            if (IsDereference(instruction, values))
                return true;

            if (IsCopy(instruction, values))
                continue;

            switch (instruction)
            {
                case { OpCode: OpCode.Jump, Operands: [Block jumpTarget] }:
                    next = jumpTarget;
                    return null;
                case { OpCode: OpCode.ConditionalJump, Operands: [Block branchTarget, LocalVariable condition] }
                    when ConstantValue(condition, defs) is { } constant:
                    next = constant != 0 ? branchTarget : BlockOtherThan(block, branchTarget);
                    return null;
                default:
                    return false;
            }
        }

        if (block.Successors.Count != 1)
            return false;

        next = block.Successors[0];
        return null;
    }

    private static Block? BlockOtherThan(Block block, Block excluded) =>
        block.Successors.FirstOrDefault(successor => successor != excluded);

    private static long? ConstantValue(LocalVariable local, Dictionary<LocalVariable, Instruction> defs) =>
        defs.TryGetValue(local, out var definition) && definition is { OpCode: OpCode.Move, Operands: [_, Immediate immediate] }
            ? immediate.Value
            : null;

    private static bool IsDereference(Instruction instruction, HashSet<LocalVariable> values)
    {
        foreach (var operand in instruction.Operands)
        {
            switch (operand)
            {
                case FieldReference { RootField.IsStatic: false } field when values.Contains(field.Local):
                case MemoryOperand { Base: LocalVariable memoryBase } when values.Contains(memoryBase):
                case ArrayLength { Array: var array } when values.Contains(array):
                case ArrayAccess { Array: var elementArray } when values.Contains(elementArray):
                    return true;
            }
        }

        // An instance call on a class receiver dereferences it to read the method pointer.
        if (instruction.OpCode is OpCode.Call or OpCode.CallVoid
            && instruction.Operands[0] is MethodAnalysisContext { IsStatic: false, DeclaringType.IsValueType: false })
        {
            var receiverIndex = instruction.OpCode == OpCode.Call ? 2 : 1;
            if (receiverIndex < instruction.Operands.Count)
                return instruction.Operands[receiverIndex] is LocalVariable receiver && values.Contains(receiver);
        }

        return false;
    }

    private static bool IsCopy(Instruction instruction, HashSet<LocalVariable> values)
    {
        if (instruction is not { OpCode: OpCode.Move, Operands: [LocalVariable destination, var source] })
            return false;

        if (source is LocalVariable local)
        {
            if (values.Contains(local))
                values.Add(destination);
            else
                values.Remove(destination);

            return true;
        }

        if (source is not (Immediate or FloatLiteral or DoubleLiteral or StringLiteral))
            return false;

        values.Remove(destination);
        return true;
    }

    private static bool TryRemoveArrayCovarianceCheck(IOperand tested, Block guard, Block continuation, Dictionary<LocalVariable, Instruction> defs)
    {
        if (MetadataResolver.ChaseCopies(defs, tested) is not LocalVariable result || !defs.TryGetValue(result, out var call)
            || call is not { OpCode: OpCode.Call, Operands: [StringLiteral { Value: "il2cpp_vm_object_is_inst" }, _, var value, var elementClass, ..] }
            || !InstructionReachesGuard(call, guard)
            || ExactTypeCastRecovery.ChaseMoves(elementClass, defs) is not MemoryOperand { Addend: 0x40, Index: null, Scale: 0, Base: LocalVariable klass }
            || ExactTypeCastRecovery.ChaseMoves(klass, defs) is not MemoryOperand { Addend: 0, Index: null, Scale: 0, Base: LocalVariable array }
            || MetadataResolver.ChaseCopies(defs, array) is not LocalVariable arrayRoot
            || !IsReferenceArray(arrayRoot, defs))
            return false;

        // The successful path must reach a store of this exact value to this exact array.
        // The checked call is pure and stelem.ref reproduces its only observable effect.
        var valueRoot = MetadataResolver.ChaseCopies(defs, value);
        var incoming = guard;
        var visited = new HashSet<Block>();
        for (var block = continuation; visited.Add(block); block = block.Successors[0])
        {
            foreach (var instruction in block.Instructions)
            {
                if (StoresValueInto(instruction, block, incoming, arrayRoot, valueRoot, defs))
                {
                    call.OpCode = OpCode.Move;
                    call.SetOperands(result, value);
                    return true;
                }

                // Only trivia may run first, plus pure flag arithmetic: the bounds check il2cpp pairs
                // with the store is one of those comparisons and cannot be observed on its own.
                if (instruction.OpCode is OpCode.Nop or OpCode.Phi or OpCode.Jump or OpCode.ConditionalJump
                    || instruction is { OpCode: OpCode.Move, Operands: [LocalVariable, LocalVariable or Immediate] }
                    || instruction.OpCode.IsComparison() && instruction.Destination is LocalVariable)
                    continue;

                return false;
            }

            if (block.Successors.Count != 1)
                break;
            incoming = block;
        }

        return false;
    }

    // The call the test reads can be in the guard itself or in the straight-line run of blocks that
    // feeds it - lifting spills the comparison into its own block once the call has many arguments.
    private static bool InstructionReachesGuard(Instruction instruction, Block guard)
    {
        var block = guard;

        for (var hops = 0; block != null && hops < 16; hops++)
        {
            if (block.Instructions.Contains(instruction))
                return true;

            block = block.Predecessors is [var only] ? only : null;
        }

        return false;
    }

    private static bool StoresValueInto(Instruction instruction, Block block, Block predecessor, LocalVariable arrayRoot,
        IOperand? valueRoot, Dictionary<LocalVariable, Instruction> defs)
    {
        switch (instruction)
        {
            case { OpCode: OpCode.Move, Operands: [var target, var stored] }:
                if (!Equals(StoreValueOnEdge(stored, block, predecessor, defs), valueRoot))
                    return false;

                return target switch
                {
                    ArrayAccess access => IsArrayLocal(access.Array, arrayRoot, defs),
                    MemoryOperand memory => MemoryTargetsArray(memory, arrayRoot, defs),
                    _ => false,
                };

            // An array store il2cpp left as a helper call takes the array, the element index and the
            // value in that order.
            case { OpCode: OpCode.Call or OpCode.CallVoid }:
                for (var i = 0; i + 2 < instruction.Operands.Count; i++)
                {
                    if (IsArrayLocal(instruction.Operands[i], arrayRoot, defs)
                        && Equals(StoreValueOnEdge(instruction.Operands[i + 2], block, predecessor, defs), valueRoot))
                        return true;
                }

                return false;

            default:
                return false;
        }
    }

    // A folded array element access addresses the array's data area, so the array is one end of the
    // addressing mode - which end depends on how the lifter folded the element offset.
    private static bool MemoryTargetsArray(MemoryOperand memory, LocalVariable arrayRoot, Dictionary<LocalVariable, Instruction> defs)
    {
        if (IsArrayLocal(memory.Base, arrayRoot, defs))
            return memory.Index != null || memory is { Scale: 0, Addend: >= 0x20 };

        return memory.Index != null && IsArrayLocal(memory.Index, arrayRoot, defs);
    }

    private static bool IsArrayLocal(IOperand? operand, LocalVariable arrayRoot, Dictionary<LocalVariable, Instruction> defs) =>
        operand != null && ReferenceEquals(MetadataResolver.ChaseCopies(defs, operand), arrayRoot);

    private static IOperand? StoreValueOnEdge(IOperand value, Block block, Block predecessor, Dictionary<LocalVariable, Instruction> defs)
    {
        var root = MetadataResolver.ChaseCopies(defs, value);
        if (root is LocalVariable local && defs.TryGetValue(local, out var phi) && phi.OpCode == OpCode.Phi
            && block.Instructions.Contains(phi))
            return MetadataResolver.ChaseCopies(defs, phi.Operands[1 + block.Predecessors.IndexOf(predecessor)]);

        return root;
    }

    private static bool IsReferenceArray(LocalVariable array, Dictionary<LocalVariable, Instruction> defs)
    {
        var type = array.Type as SzArrayTypeAnalysisContext;

        if (type == null && defs.TryGetValue(array, out var definition))
        {
            switch (definition)
            {
                // An array the code allocated itself names its element type.
                case { OpCode: OpCode.Call,
                    Operands: [StringLiteral { Value: "SzArrayNew" or "il2cpp_vm_array_new_specific" or "il2cpp_array_new_specific" }, _, var allocated, ..] }
                    when ExactTypeCastRecovery.ChaseMoves(allocated, defs) is SzArrayTypeAnalysisContext allocatedArray:
                    type = allocatedArray;
                    break;

                // Otherwise the signature it came from does; the element type is resolved lazily.
                case { OpCode: OpCode.Call, Operands: [MethodAnalysisContext { ReturnType: SzArrayTypeAnalysisContext returned }, ..] }:
                    type = returned;
                    break;

                case { OpCode: OpCode.Move, Operands: [_, FieldReference { Field.FieldType: SzArrayTypeAnalysisContext fieldArray }] }:
                    type = fieldArray;
                    break;
            }
        }

        return type?.ElementType is { IsValueType: false }
            and not (PointerTypeAnalysisContext or ByRefTypeAnalysisContext or GenericParameterTypeAnalysisContext);
    }

    // Accept a direct injected throw or the standard parameterless ArrayTypeMismatchException construction.
    private static string? GetInjectedThrowType(ISILControlFlowGraph cfg, Block start, Dictionary<LocalVariable, Instruction> defs)
    {
        LocalVariable? arrayException = null;
        string? thrown = null;
        var visited = new HashSet<Block>();
        for (var block = start; block != cfg.ExitBlock && visited.Add(block); block = block.Successors[0])
        {
            foreach (var instruction in block.Instructions)
            {
                if (instruction.OpCode is OpCode.Nop or OpCode.Interrupt or OpCode.Jump
                    || instruction.OpCode == OpCode.Return && thrown != null)
                    continue;

                if (thrown != null)
                    return null;

                switch (instruction)
                {
                    case { OpCode: OpCode.Newobj, Operands: [LocalVariable allocation, var target] } when arrayException == null
                        && (target is MethodAnalysisContext { Name: ".ctor", Parameters.Count: 0, DeclaringType.FullName: ArrayTypeMismatch }
                            || KeyFunctionRecovery.ResolveClassMetadata(target, defs)?.FullName == ArrayTypeMismatch):
                        arrayException = allocation;
                        break;
                    case { OpCode: OpCode.CallVoid, Operands: [MethodAnalysisContext { Name: ".ctor", Parameters.Count: 0, DeclaringType.FullName: ArrayTypeMismatch }, var receiver, ..] }
                        when arrayException != null && ReferenceEquals(arrayException, MetadataResolver.ChaseCopies(defs, receiver)):
                        break;
                    case { OpCode: OpCode.Move, Operands: [LocalVariable, LocalVariable or Immediate or TypeAnalysisContext] }:
                        break;
                    case { OpCode: OpCode.Throw, Operands: [var operand] }:
                        thrown = arrayException == null
                            ? (ExactTypeCastRecovery.ChaseMoves(operand, defs) as TypeAnalysisContext)?.FullName
                            : ReferenceEquals(arrayException, MetadataResolver.ChaseCopies(defs, operand)) ? ArrayTypeMismatch : null;
                        if (thrown == null)
                            return null;
                        break;
                    default:
                        return null;
                }
            }

            if (thrown != null)
                return block.Successors.All(successor => successor == cfg.ExitBlock) ? thrown : null;
            if (block.Successors.Count != 1)
                break;
        }
        return null;
    }
}
