using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>Restores managed string operations after MSVC has inlined their IL2CPP implementations.</summary>
public static class StringIdiomRecovery
{
    private const int StringLengthOffset = 0x10;
    private const int StringCharsOffset = 0x14;
    private const long HashSeed = 2166136261;
    private const long SignedHashSeed = -2128831035;
    private const long HashPrime = 16777619;

    public static void Run(MethodAnalysisContext method)
    {
        if (method.AppContext.Binary.PointerSizeBytes != 8)
            return;

        var cfg = method.ControlFlowGraph!;
        var instructions = cfg.Instructions;
        if (!instructions.Any(i => IsSequenceEqual(i) || i is
                { OpCode: OpCode.Phi, Operands: [_, Immediate { Value: HashSeed or SignedHashSeed }, ..] }))
            return;

        // Known calls may still carry unused native argument registers across joins.
        CallArgumentTrimmer.Run(method);
        DeadCodeEliminator.EliminateDeadRegisters(cfg);

        var types = method.AppContext.SystemTypes;
        var equality = types.SystemStringType.Methods.FirstOrDefault(m => m.Name == "op_Equality" && m.IsStatic
            && m.ReturnType == types.SystemBooleanType && m.Parameters.Count == 2
            && m.Parameters.All(p => p.ParameterType == types.SystemStringType));

        var defs = Definitions(cfg);
        if (equality != null)
        {
            var changed = false;
            foreach (var block in cfg.Blocks.ToArray())
                foreach (var compare in block.Instructions.Where(IsSequenceEqual).ToArray())
                    changed |= TryRecoverEquality(method, block, compare, equality, defs);

            if (changed)
                DeadCodeEliminator.EliminateDeadRegisters(cfg);
        }

        // The existing helper has assembly visibility: only call the one in this assembly.
        var hash = method.DeclaringType?.DeclaringAssembly.GetTypeByFullName("<PrivateImplementationDetails>")?.Methods
            .FirstOrDefault(m => m.Name == "ComputeStringHash" && m.IsStatic && m.ReturnType == types.SystemUInt32Type
                && m.Parameters.Count == 1 && m.Parameters[0].ParameterType == types.SystemStringType);
        if (hash != null && instructions.Any(i => i.OpCode == OpCode.Phi))
        {
            var lengthGetter = types.SystemStringType.Methods.FirstOrDefault(m => m.Name == "get_Length"
                && !m.IsStatic && m.Parameters.Count == 0 && m.ReturnType == types.SystemInt32Type);
            if (lengthGetter != null && RecoverHashLoops(method, hash, lengthGetter))
                DeadCodeEliminator.EliminateDeadRegisters(cfg);
        }
    }

    private static bool IsSequenceEqual(Instruction instruction) =>
        instruction is { OpCode: OpCode.Call, Operands: [MethodAnalysisContext
        {
            Name: "SequenceEqual", IsStatic: true, Parameters.Count: 3,
            DeclaringType.FullName: "System.SpanHelpers", ReturnType.FullName: "System.Boolean"
        } target, LocalVariable, _, _, _, ..] }
        && target.Parameters[0].ParameterType is ByRefTypeAnalysisContext { ElementType.FullName: "System.Byte" }
        && target.Parameters[1].ParameterType is ByRefTypeAnalysisContext { ElementType.FullName: "System.Byte" }
        && target.Parameters[2].ParameterType.FullName is "System.UInt64" or "System.UIntPtr";

    private static Dictionary<LocalVariable, Instruction> Definitions(ISILControlFlowGraph cfg) =>
        cfg.Instructions.Where(i => i.Destination is LocalVariable)
            .ToDictionary(i => (LocalVariable)i.Destination!, i => i);

    private static Instruction? Definition(IOperand? operand, Dictionary<LocalVariable, Instruction> defs) =>
        operand is LocalVariable local ? defs.GetValueOrDefault(local) : null;

    private static IOperand TraceCopy(IOperand operand, Dictionary<LocalVariable, Instruction> defs)
    {
        while (Definition(operand, defs) is { OpCode: OpCode.Move, Operands: [_, LocalVariable or StringLiteral or Immediate] } copy)
            operand = copy.Operands[1];
        return operand;
    }

    private static bool Same(IOperand first, IOperand second, Dictionary<LocalVariable, Instruction> defs) =>
        Equals(TraceCopy(first, defs), TraceCopy(second, defs));

    private static IOperand? CharAddress(IOperand operand, Dictionary<LocalVariable, Instruction> defs) =>
        Definition(TraceCopy(operand, defs), defs) is
            { OpCode: OpCode.Add, Operands: [_, var text, Immediate { Value: StringCharsOffset }] }
            ? TraceCopy(text, defs) : null;

    private static bool IsLength(IOperand operand, IOperand text, Dictionary<LocalVariable, Instruction> defs)
    {
        operand = TraceCopy(operand, defs);
        if (Definition(operand, defs) is { OpCode: OpCode.Move, Operands: [_, var load] })
            operand = load;
        return operand switch
        {
            MemoryOperand { Base: { } receiver, Index: null, Addend: StringLengthOffset } => Same(receiver, text, defs),
            FieldReference { Field.Name: "_stringLength", Field.DeclaringType.FullName: "System.String" } field => Same(field.Local, text, defs),
            Immediate length when text is StringLiteral literal => length.Value == literal.Value.Length,
            _ => false
        };
    }

    private static bool IsByteLength(IOperand operand, IOperand text, Dictionary<LocalVariable, Instruction> defs)
    {
        if (text is StringLiteral literal && operand is Immediate count)
            return count.Value == literal.Value.Length * 2L;
        return Definition(TraceCopy(operand, defs), defs) switch
        {
            { OpCode: OpCode.Add, Operands: [_, var a, var b] } => Same(a, b, defs) && IsLength(a, text, defs),
            { OpCode: OpCode.ShiftLeft, Operands: [_, var length, Immediate { Value: 1 }] } => IsLength(length, text, defs),
            { OpCode: OpCode.Multiply, Operands: [_, var length, Immediate { Value: 2 }] } => IsLength(length, text, defs),
            _ => false
        };
    }

    private static bool TryRecoverEquality(MethodAnalysisContext method, Block compareBlock, Instruction compare,
        MethodAnalysisContext equality, Dictionary<LocalVariable, Instruction> defs)
    {
        var left = CharAddress(compare.Operands[2], defs);
        var right = CharAddress(compare.Operands[3], defs);
        var byteLength = compare.Operands[4];
        if (left == null || right == null || Equals(left, right)
            || !CanBeString(left) || !CanBeString(right)
            || (!IsKnownString(left) && !IsKnownString(right))
            || (!IsByteLength(byteLength, left, defs) && !IsByteLength(byteLength, right, defs))
            || compareBlock.Predecessors is not [var lengthBlock]
            || !TryComparison(lengthBlock, defs, out var lengthA, out var lengthB, out var lengthEqual, out var lengthUnequal)
            || lengthEqual != compareBlock
            || !(IsLength(lengthA, left, defs) && IsLength(lengthB, right, defs)
                || IsLength(lengthA, right, defs) && IsLength(lengthB, left, defs)))
            return false;

        var result = (LocalVariable)compare.Operands[1];
        if (TryResultBranch(compareBlock, result, defs, out var equal, out var unequal) && unequal == lengthUnequal
            && TryCollapseComparison(method, compareBlock, lengthBlock, compare, equal, unequal, left, right, defs, equality))
            return true;

        // The original length guard is still required for other incoming paths/phi values.
        // At this call site both strings have equal length, so ordinal equality gives the same result.
        var index = compareBlock.Instructions.IndexOf(compare);
        left = AsString(method, compareBlock, ref index, compare.Index, left);
        right = AsString(method, compareBlock, ref index, compare.Index, right);
        compare.SetOperands(equality, result, left, right);
        return true;
    }

    private static bool CanBeString(IOperand operand) =>
        operand is StringLiteral or LocalVariable { Type: null } or LocalVariable { Type.FullName: "System.String" or "System.Object" };

    private static bool IsKnownString(IOperand operand) => operand is StringLiteral or LocalVariable { Type.FullName: "System.String" };

    private static IOperand AsString(MethodAnalysisContext method, Block block, ref int index, int ip, IOperand operand)
    {
        if (operand is not LocalVariable source || source.Type == method.AppContext.SystemTypes.SystemStringType)
            return operand;
        var stringType = method.AppContext.SystemTypes.SystemStringType;
        var cast = new LocalVariable($"string_{method.Locals.Count}", new Register(null, "TEMP"), stringType);
        method.Locals.Add(cast);
        block.Instructions.Insert(index++, new Instruction(ip, OpCode.IsInst, cast, stringType, source));
        return cast;
    }

    private static bool TryComparison(Block block, Dictionary<LocalVariable, Instruction> defs,
        out IOperand left, out IOperand right, out Block equal, out Block unequal)
    {
        left = right = null!;
        equal = unequal = null!;
        if (!TryBranch(block, out var condition, out var taken, out var fallthrough)
            || Definition(condition, defs) is not
                { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, var a, var b] } compare)
            return false;
        (left, right) = (a, b);
        (equal, unequal) = compare.OpCode == OpCode.CheckEqual ? (taken, fallthrough) : (fallthrough, taken);
        return true;
    }

    private static bool TryBranch(Block block, out IOperand condition, out Block taken, out Block fallthrough)
    {
        condition = null!;
        taken = fallthrough = null!;
        if (block.Successors is not [var first, var second] || first == second || block.Instructions.Count == 0
            || block.Instructions[^1] is not { OpCode: OpCode.ConditionalJump, Operands: [Block target, var value] }
            || (target != first && target != second))
            return false;
        (condition, taken, fallthrough) = (value, target, first == target ? second : first);
        return true;
    }

    private static IOperand StripSelfAnd(IOperand operand, Dictionary<LocalVariable, Instruction> defs) =>
        Definition(operand, defs) is { OpCode: OpCode.And, Operands: [_, var a, var b] } && Same(a, b, defs)
            ? a : operand;

    private static bool TryResultBranch(Block block, LocalVariable result, Dictionary<LocalVariable, Instruction> defs,
        out Block equal, out Block unequal)
    {
        equal = unequal = null!;
        if (!TryBranch(block, out var condition, out var taken, out var fallthrough))
            return false;
        if (Same(condition, result, defs))
            (equal, unequal) = (taken, fallthrough);
        else if (Definition(condition, defs) is { OpCode: OpCode.Not, Operands: [_, var value] } && Same(value, result, defs))
            (equal, unequal) = (fallthrough, taken);
        else if (TryComparison(block, defs, out var left, out var right, out var zero, out var nonzero)
            && right is Immediate { Value: 0 } && Same(StripSelfAnd(left, defs), result, defs))
            (equal, unequal) = (nonzero, zero);
        else
            return false;
        return true;
    }

    private static bool TryCollapseComparison(MethodAnalysisContext method, Block compareBlock, Block length, Instruction compare,
        Block equal, Block unequal, IOperand left, IOperand right, Dictionary<LocalVariable, Instruction> defs,
        MethodAnalysisContext equality)
    {
        // First extend the length/contents pair across consecutive reference guards. We may
        // stop partway if incoming edges disagree at a join, leaving the outer guards intact.
        var blocks = new List<Block> { compareBlock, length };
        while (blocks[^1].Predecessors is [var parent] && !blocks.Contains(parent) && parent != equal && parent != unequal
            && TryComparison(parent, defs, out var a, out var b, out var whenEqual, out var whenUnequal))
        {
            var next = blocks[^1];
            var nullCheck = whenEqual == unequal && whenUnequal == next && b is Immediate { Value: 0 }
                && (Same(StripSelfAnd(a, defs), left, defs) || Same(StripSelfAnd(a, defs), right, defs));
            var refCheck = whenEqual == equal && whenUnequal == next
                && (Same(a, left, defs) && Same(b, right, defs) || Same(a, right, defs) && Same(b, left, defs));
            if (!nullCheck && !refCheck)
                break;
            blocks.Add(parent);
        }

        var cfg = method.ControlFlowGraph!;
        var uses = CollectionIdiomRecovery.IndexUses(cfg.Instructions);
        while (blocks.Count >= 2)
        {
            var entry = blocks[^1];
            var removed = blocks.SkipLast(1).ToArray();
            var internalInstructions = blocks.SelectMany(b => b.Instructions).ToHashSet();
            // Only drop side-effect-free intermediates, and never strand a live definition.
            // Keep everything in the first block other than its branch.
            if (equal != unequal && !blocks.Contains(equal) && !blocks.Contains(unequal)
                && removed.SelectMany(b => b.Instructions).All(i => i == compare || IsGuardInstruction(i))
                && removed.SelectMany(b => b.Instructions).All(i => i.Destination is not LocalVariable l
                    || !uses.TryGetValue(l, out var readers) || readers.All(internalInstructions.Contains))
                && !removed.SelectMany(b => b.Instructions).Any(i => ReferenceEquals(i.Destination, left) || ReferenceEquals(i.Destination, right))
                && CompatiblePhiInputs(equal, blocks) && CompatiblePhiInputs(unequal, blocks)
                && HasNullProtection(entry, left, right, blocks, equal, unequal, defs))
            {
                var ip = entry.Instructions[^1].Index;
                entry.Instructions.RemoveAt(entry.Instructions.Count - 1);
                var index = entry.Instructions.Count;
                left = AsString(method, entry, ref index, ip, left);
                right = AsString(method, entry, ref index, ip, right);
                entry.Instructions.Add(new Instruction(ip, OpCode.Call, equality, compare.Operands[1], left, right));
                entry.Instructions.Add(new Instruction(ip, OpCode.ConditionalJump, equal, compare.Operands[1]));
                RemapPredecessors(equal, blocks, entry);
                RemapPredecessors(unequal, blocks, entry);
                entry.Successors = [unequal, equal];
                cfg.Blocks.RemoveAll(removed.Contains);
                return true;
            }
            blocks.RemoveAt(blocks.Count - 1);
        }
        return false;
    }

    private static bool HasNullProtection(Block entry, IOperand left, IOperand right, List<Block> blocks,
        Block equal, Block unequal, Dictionary<LocalVariable, Instruction> defs)
    {
        var leftChecked = left is StringLiteral;
        var rightChecked = right is StringLiteral;
        var refChecked = false;
        foreach (var block in blocks.Skip(2))
        {
            if (!TryComparison(block, defs, out var a, out var b, out var whenEqual, out _))
                return false;
            if (whenEqual == equal)
                refChecked = true;
            if (whenEqual == unequal && b is Immediate { Value: 0 })
            {
                a = StripSelfAnd(a, defs);
                leftChecked |= Same(a, left, defs);
                rightChecked |= Same(a, right, defs);
            }
        }
        // Other null checks are kept, so they may establish non-null on entry.
        for (var block = entry; block.Predecessors is [var parent] && parent != entry; block = parent)
        {
            if (!TryComparison(parent, defs, out var a, out var b, out _, out var whenUnequal) || whenUnequal != block
                || b is not Immediate { Value: 0 })
                break;
            a = StripSelfAnd(a, defs);
            leftChecked |= Same(a, left, defs);
            rightChecked |= Same(a, right, defs);
        }
        return leftChecked && rightChecked && (refChecked || left is StringLiteral || right is StringLiteral);
    }

    private static bool IsGuardInstruction(Instruction i) => i.OpCode switch
    {
        OpCode.Nop or OpCode.ConditionalJump => true,
        OpCode.Move or OpCode.And or OpCode.Not or OpCode.Add or OpCode.ShiftLeft or OpCode.Multiply
            or OpCode.CheckEqual or OpCode.CheckNotEqual => i.Destination is LocalVariable,
        _ => false
    };

    private static bool CompatiblePhiInputs(Block successor, List<Block> region)
    {
        var inputs = Enumerable.Range(0, successor.Predecessors.Count)
            .Where(i => region.Contains(successor.Predecessors[i])).ToArray();
        return inputs.Length > 0 && successor.Instructions.Where(i => i.OpCode == OpCode.Phi).All(phi =>
            phi.Operands.Count == successor.Predecessors.Count + 1
            && inputs.All(i => Equals(phi.Operands[i + 1], phi.Operands[inputs[0] + 1])));
    }

    private static void RemapPredecessors(Block successor, List<Block> region, Block? replacement)
    {
        for (var i = successor.Predecessors.Count - 1; i >= 0; i--)
        {
            if (!region.Contains(successor.Predecessors[i]))
                continue;
            if (replacement != null)
            {
                successor.Predecessors[i] = replacement;
                replacement = null;
                continue;
            }
            foreach (var phi in successor.Instructions.Where(i => i.OpCode == OpCode.Phi))
                phi.RemoveOperandAt(i + 1);
            successor.Predecessors.RemoveAt(i);
        }
    }

    private static bool RecoverHashLoops(MethodAnalysisContext method, MethodAnalysisContext hash, MethodAnalysisContext lengthGetter)
    {
        var cfg = method.ControlFlowGraph!;
        var changed = false;
        foreach (var header in cfg.Blocks.ToArray())
        {
            if (!cfg.Blocks.Contains(header) || !header.Instructions.Any(i => i is
                { OpCode: OpCode.Phi, Operands: [_, Immediate { Value: HashSeed or SignedHashSeed }, ..] }))
                continue;

            var defs = Definitions(cfg);
            if (TryRecoverHashLoop(method, header, hash, lengthGetter, defs))
                changed = true;
        }
        return changed;
    }

    private static bool TryRecoverHashLoop(MethodAnalysisContext method, Block header, MethodAnalysisContext hash,
        MethodAnalysisContext lengthGetter, Dictionary<LocalVariable, Instruction> defs)
    {
        // The header has three induction variables: UTF-16 index, character pointer, and hash.
        // MSVC preserves the redundant bounds check between the loop test and the body.
        if (header.Predecessors is not [var preheader, var body]
            || preheader.Successors is not [var preheaderSuccessor] || preheaderSuccessor != header
            || body.Successors is not [var backEdge] || backEdge != header
            || !TryGreaterOrEqual(header, defs, out var index, out var length, out var done, out var bounds)
            || bounds.Predecessors is not [var boundsPredecessor] || boundsPredecessor != header
            || !TryGreaterOrEqual(bounds, defs, out var boundsIndex, out var boundsLength, out var fail, out var boundsSuccess)
            || boundsSuccess != body || !Same(index, boundsIndex, defs)
            || body.Predecessors is not [var bodyPredecessor] || bodyPredecessor != bounds
            || fail.Predecessors is not [var failPredecessor] || failPredecessor != bounds
            || !IsBoundsFailure(fail)
            || Definition(index, defs) is not { OpCode: OpCode.Phi, Operands: [LocalVariable counter, Immediate { Value: 0 }, var nextIndex] } indexPhi
            || !IsUpdate(nextIndex, OpCode.Add, counter, 1, defs)
            || !TryHashUpdate(header, defs, out var hashPhi, out var hashResult, out var pointerPhi, out var characterLoad, out var text)
            || !IsLength(length, text, defs) || !IsLength(boundsLength, text, defs)
            || !CanBeString(text)
            || preheader.Predecessors is not [var guard]
            || !TryComparison(guard, defs, out var tested, out var zero, out _, out var nonNull)
            || nonNull != preheader || zero is not Immediate { Value: 0 } || !Same(tested, text, defs))
            return false;

        var region = new List<Block> { header, bounds, body, fail };
        if (region.Contains(done) || region.Contains(preheader) || region.Distinct().Count() != region.Count
            || !header.Instructions.Contains(indexPhi) || !body.Instructions.Contains(characterLoad)
            || !body.Instructions.Contains(Definition(nextIndex, defs)!))
            return false;

        if (method == hash)
            return LiftHashHelper(method, header, bounds, body, fail, length, boundsLength,
                hashPhi, indexPhi, characterLoad, text, lengthGetter, defs);

        var cfg = method.ControlFlowGraph!;
        var uses = CollectionIdiomRecovery.IndexUses(cfg.Instructions);
        var inside = region.SelectMany(b => b.Instructions).ToHashSet();
        foreach (var instruction in header.Instructions.Concat(bounds.Instructions).Concat(body.Instructions))
        {
            if (instruction == hashPhi || instruction == indexPhi || instruction == pointerPhi)
                continue;
            if (!IsGuardInstruction(instruction) && instruction.OpCode is not
                (OpCode.CheckGreaterOrEqual or OpCode.Jump or OpCode.Xor or OpCode.Phi))
                return false;
            if (instruction.Destination is { } destination && (destination is not LocalVariable local
                || uses.TryGetValue(local, out var readers) && readers.Any(i => !inside.Contains(i))))
                return false;
        }
        if (pointerPhi.Destination is LocalVariable pointer && uses.TryGetValue(pointer, out var pointerUses)
            && pointerUses.Any(i => !inside.Contains(i)))
            return false;

        var survivors = uses.TryGetValue(counter, out var counterUses) && counterUses.Any(i => !inside.Contains(i));
        var ip = header.Instructions[^1].Index;
        header.Instructions.Clear();
        var appendIndex = 0;
        text = AsString(method, header, ref appendIndex, ip, text);
        if (survivors)
        {
            // Some callers still read the physical index register after the loop. It exits at Length.
            counter.Type = lengthGetter.ReturnType;
            header.Instructions.Add(new Instruction(ip, OpCode.Call, lengthGetter, counter, text));
        }
        hashResult.Type = hash.ReturnType;
        header.Instructions.Add(new Instruction(ip, OpCode.Call, hash, hashResult, text));
        header.Instructions.Add(new Instruction(ip, OpCode.Jump, done));
        header.Predecessors = [preheader];
        header.Successors = [done];
        header.CalculateBlockType();
        foreach (var successor in fail.Successors)
            RemapPredecessors(successor, [fail], null);
        cfg.Blocks.Remove(bounds);
        cfg.Blocks.Remove(body);
        cfg.Blocks.Remove(fail);
        NormalizeHashComparisons(method, header, hashResult);
        return true;
    }

    private static void NormalizeHashComparisons(MethodAnalysisContext method, Block header, LocalVariable hash)
    {
        // A CIL I4 compare needs two 32-bit operands. The x86 lifter records an unsigned
        // immediate as a positive long and models JBE as CF || ZF. Bias ordered operands
        // by the sign bit so that a signed comparison has the original unsigned ordering.
        var defs = Definitions(method.ControlFlowGraph!);
        LocalVariable? orderedHash = null;
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (instruction is { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, var a, var b] })
            {
                var constantIndex = ReferenceEquals(a, hash) ? 2 : ReferenceEquals(b, hash) ? 1 : -1;
                if (constantIndex >= 0 && instruction.Operands[constantIndex] is Immediate { Value: > int.MaxValue and <= uint.MaxValue } imm)
                    instruction.SetOperand(constantIndex, new Immediate(unchecked((int)imm.Value)));
            }
            else if (instruction is { OpCode: OpCode.Or, Operands: [LocalVariable result, var first, var second] }
                && (TryHashUpperBound(first, second, hash, defs, out var limit)
                    || TryHashUpperBound(second, first, hash, defs, out limit)))
            {
                if (orderedHash == null)
                {
                    orderedHash = new LocalVariable($"orderedHash_{method.Locals.Count}", new Register(null, "TEMP"),
                        method.AppContext.SystemTypes.SystemInt32Type);
                    method.Locals.Add(orderedHash);
                    var insert = header.Instructions.Count - 1;
                    header.Instructions.Insert(insert, new Instruction(header.Instructions[insert].Index, OpCode.Xor,
                        orderedHash, hash, new Immediate(int.MinValue)));
                }
                instruction.OpCode = OpCode.CheckLessOrEqual;
                instruction.SetOperands(result, orderedHash, new Immediate(unchecked((int)limit) ^ int.MinValue));
            }
        }
    }

    private static bool TryHashUpperBound(IOperand carry, IOperand zero, LocalVariable hash,
        Dictionary<LocalVariable, Instruction> defs, out long limit)
    {
        limit = 0;
        if (carry is not LocalVariable { Register.Name: "CF" }
            || Definition(carry, defs) is not { OpCode: OpCode.CheckLess or OpCode.CheckLessUnsigned, Operands: [_, var a, Immediate bound] }
            || !ReferenceEquals(a, hash) || bound.Value is < int.MinValue or > uint.MaxValue
            || Definition(zero, defs) is not { OpCode: OpCode.CheckEqual, Operands: [_, var difference, Immediate { Value: 0 }] }
            || Definition(difference, defs) is not { OpCode: OpCode.Subtract, Operands: [_, var source, Immediate subtraction] }
            || !ReferenceEquals(source, hash) || subtraction.Value != bound.Value)
            return false;
        limit = bound.Value;
        return true;
    }

    private static bool TryGreaterOrEqual(Block block, Dictionary<LocalVariable, Instruction> defs,
        out IOperand index, out IOperand length, out Block yes, out Block no)
    {
        index = length = null!;
        if (!TryBranch(block, out var condition, out yes, out no)
            || Definition(condition, defs) is not { OpCode: OpCode.CheckGreaterOrEqual or OpCode.CheckGreaterOrEqualUnsigned, Operands: [_, var i, var n] })
            return false;
        (index, length) = (i, n);
        return true;
    }

    private static bool IsBoundsFailure(Block block) =>
        block.Instructions.Where(i => i.OpCode != OpCode.Nop).ToArray() is
        [{ OpCode: OpCode.CallVoid, Operands: [MethodAnalysisContext
        {
            Name: "ThrowIndexOutOfRangeException", DeclaringType.FullName: "System.ThrowHelper"
        }, ..] }];

    private static bool TryHashUpdate(Block header, Dictionary<LocalVariable, Instruction> defs,
        out Instruction hashPhi, out LocalVariable hash, out Instruction pointerPhi, out Instruction characterLoad, out IOperand text)
    {
        hashPhi = pointerPhi = characterLoad = null!;
        hash = null!;
        text = null!;
        foreach (var instruction in header.Instructions)
        {
            if (instruction is not { OpCode: OpCode.Phi, Operands: [LocalVariable value,
                    Immediate { Value: HashSeed or SignedHashSeed }, var nextHash] }
                || Definition(nextHash, defs) is not { OpCode: OpCode.Multiply, Operands: [_, var xor, Immediate { Value: HashPrime }] }
                || Definition(xor, defs) is not { OpCode: OpCode.Xor, Operands: [_, var a, var b] })
                continue;

            var character = Same(a, value, defs) ? b : Same(b, value, defs) ? a : null;
            if (Definition(character, defs) is not { OpCode: OpCode.Move, Operands: [_, MemoryOperand
                { Base: LocalVariable cursor, Index: null, Addend: 0 }] } load
                || Definition(cursor, defs) is not { OpCode: OpCode.Phi, Operands: [_, var initialPointer, var nextPointer] } pointer
                || !header.Instructions.Contains(pointer) || !IsUpdate(nextPointer, OpCode.Add, cursor, 2, defs)
                || CharAddress(initialPointer, defs) is not { } input)
                continue;

            (hashPhi, hash, pointerPhi, characterLoad, text) = (instruction, value, pointer, load, input);
            return true;
        }
        return false;
    }

    private static bool IsUpdate(IOperand operand, OpCode opcode, LocalVariable value, int amount, Dictionary<LocalVariable, Instruction> defs) =>
        Definition(operand, defs) is { Operands: [_, var source, Immediate step] } update
        && update.OpCode == opcode && step.Value == amount && Same(source, value, defs);

    private static bool LiftHashHelper(MethodAnalysisContext method, Block header, Block bounds, Block body, Block fail,
        IOperand length, IOperand boundsLength, Instruction hashPhi, Instruction indexPhi, Instruction characterLoad,
        IOperand text, MethodAnalysisContext lengthGetter, Dictionary<LocalVariable, Instruction> defs)
    {
        // The retained helper must itself be callable. Lift its private string length field and
        // native UTF-16 pointer load into public accessors, leaving its FNV-1a arithmetic intact.
        var types = method.AppContext.SystemTypes;
        var charGetter = types.SystemStringType.Methods.FirstOrDefault(m => m.Name == "get_Chars" && !m.IsStatic
            && m.ReturnType == types.SystemCharType && m.Parameters.Count == 1
            && m.Parameters[0].ParameterType == types.SystemInt32Type);
        if (charGetter == null || text is not LocalVariable { Type.FullName: "System.String" }
            || !Same(length, boundsLength, defs) || Definition(length, defs) is not { OpCode: OpCode.Move } lengthLoad
            || hashPhi.Operands[2] is not LocalVariable updatedHash || Definition(updatedHash, defs)?.Operands[1] is not LocalVariable xor
            || indexPhi.Operands[0] is not LocalVariable index || indexPhi.Operands[2] is not LocalVariable updatedIndex
            || characterLoad.Destination is not LocalVariable character)
            return false;

        var lengthLocal = (LocalVariable)lengthLoad.Operands[0];
        lengthLoad.OpCode = OpCode.Call;
        lengthLoad.SetOperands(lengthGetter, lengthLocal, text);
        character.Type = charGetter.ReturnType;
        characterLoad.OpCode = OpCode.Call;
        characterLoad.SetOperands(charGetter, character, text, index);
        index.Type = updatedIndex.Type = types.SystemInt32Type;
        ((LocalVariable)hashPhi.Operands[0]).Type = updatedHash.Type = xor.Type = types.SystemUInt32Type;
        hashPhi.SetOperand(1, new Immediate(SignedHashSeed));

        header.Successors[header.Successors.IndexOf(bounds)] = body;
        body.Predecessors[0] = header;
        foreach (var successor in fail.Successors)
            RemapPredecessors(successor, [fail], null);
        var cfg = method.ControlFlowGraph!;
        cfg.Blocks.Remove(bounds);
        cfg.Blocks.Remove(fail);
        return true;
    }
}
