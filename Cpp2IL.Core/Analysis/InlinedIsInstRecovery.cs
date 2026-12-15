using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// Recovers IL2CPP's inlined class type-hierarchy fast path (<c>typeHierarchyDepth</c> at +0x130
/// and <c>typeHierarchy[depth - 1]</c> at +0xC8) back into <see cref="OpCode.IsInst"/> while in SSA.
/// </summary>
public static class InlinedIsInstRecovery
{
    private const long TypeHierarchyOffset64 = Il2CppRuntimeOffsets.ClassTypeHierarchy64;

    public static void Run(MethodAnalysisContext method)
    {
        if (method.AppContext.Binary.PointerSizeBytes != 8)
            return;

        var depthOffset = Il2CppRuntimeOffsets.ClassTypeHierarchyDepth64(method.AppContext);
        var hierarchyOffset = Il2CppRuntimeOffsets.ClassTypeHierarchy(method.AppContext);
        var cfg = method.ControlFlowGraph!;
        var changed = false;
        var provenOnOkBlocks = new List<(Block Guard, Block OkBlock, LocalVariable ObjLocal, LocalVariable IsInstResult)>();

        // Iterate until no more inlined fast-path checks remain (methods often have multiple casts).
        while (TryRewriteOnce(cfg, method, depthOffset, hierarchyOffset, provenOnOkBlocks) || TryRewriteBooleanDiamond(cfg, method, depthOffset, hierarchyOffset))
            changed = true;

        if (FoldDominatedHierarchyChecks(cfg, depthOffset, hierarchyOffset, provenOnOkBlocks))
            changed = true;

        if (changed)
        {
            var defs = MetadataResolver.GetSsaDefinitions(cfg);
            foreach (var (guard, okBlock, obj, result) in provenOnOkBlocks)
                if (cfg.Blocks.Contains(guard) && guard.Successors.Contains(okBlock))
                    ExactTypeCastRecovery.NarrowUses(cfg, guard, okBlock, obj, result, defs);
            DeadCodeEliminator.EliminateDeadRegisters(cfg);
        }
    }

    private static bool TryRewriteOnce(
        ISILControlFlowGraph cfg,
        MethodAnalysisContext method,
        long depthOffset,
        long hierarchyOffset,
        List<(Block Guard, Block OkBlock, LocalVariable ObjLocal, LocalVariable IsInstResult)> provenOnOkBlocks)
    {
        var defs = MetadataResolver.GetSsaDefinitions(cfg);

        foreach (var hierarchyBlock in cfg.Blocks.ToList())
        {
            if (hierarchyBlock == cfg.EntryBlock || hierarchyBlock == cfg.ExitBlock
                || hierarchyBlock.BlockType != BlockType.TwoWay
                || hierarchyBlock.Predecessors.Count != 1
                || hierarchyBlock.Successors.Count != 2
                || hierarchyBlock.Instructions.Count == 0
                || hierarchyBlock.Instructions[^1] is not { OpCode: OpCode.ConditionalJump, Operands: [Block takenFromHierarchy, LocalVariable hierCondLocal] })
                continue;

            var depthGuard = hierarchyBlock.Predecessors[0];
            if (depthGuard == cfg.EntryBlock || depthGuard == hierarchyBlock
                || depthGuard.BlockType != BlockType.TwoWay
                || depthGuard.Successors.Count != 2
                || depthGuard.Instructions.Count == 0
                || depthGuard.Instructions[^1] is not { OpCode: OpCode.ConditionalJump, Operands: [Block takenFromDepth, LocalVariable depthCondLocal] })
                continue;

            if (!defs.TryGetValue(hierCondLocal, out var hierCondDef))
                continue;

            bool hierBranchOnEqual;
            IOperand hierLeft, hierRight;
            switch (hierCondDef)
            {
                case { OpCode: OpCode.CheckEqual, Operands: [_, var l, var r] }:
                    hierBranchOnEqual = true;
                    (hierLeft, hierRight) = (l, r);
                    break;
                case { OpCode: OpCode.CheckNotEqual, Operands: [_, var l, var r] }:
                    hierBranchOnEqual = false;
                    (hierLeft, hierRight) = (l, r);
                    break;
                default:
                    continue;
            }

            var otherFromHierarchy = hierarchyBlock.Successors[0] == takenFromHierarchy
                ? hierarchyBlock.Successors[1]
                : hierarchyBlock.Successors[0];
            var okBlock = hierBranchOnEqual ? takenFromHierarchy : otherFromHierarchy;
            var failFromHierarchy = hierBranchOnEqual ? otherFromHierarchy : takenFromHierarchy;

            var otherFromDepth = depthGuard.Successors[0] == takenFromDepth
                ? depthGuard.Successors[1]
                : depthGuard.Successors[0];
            var failFromDepth = takenFromDepth == hierarchyBlock ? otherFromDepth : takenFromDepth;

            if (failFromDepth != failFromHierarchy || okBlock == failFromHierarchy || okBlock == hierarchyBlock)
                continue;

            if (!TryMatchTypeCheck(hierLeft, hierRight, depthCondLocal, takenFromDepth == hierarchyBlock, depthOffset, hierarchyOffset, defs,
                    out var objLocal, out var targetType))
                continue;

            // Keep successful-edge definitions (e.g. the constant 1 used by a Boolean
            // test's merge phi). Only the duplicate failure edge is removed.
            if (!IsCleanHierarchyBlock(hierarchyBlock))
                continue;

            if (!FailPhisCompatible(failFromHierarchy, depthGuard, hierarchyBlock, defs))
                continue;

            var result = RewriteBlocks(method, depthGuard, hierarchyBlock, okBlock, failFromHierarchy, objLocal, targetType);
            provenOnOkBlocks.Add((depthGuard, hierarchyBlock, objLocal, result));
            return true;
        }

        return false;
    }

    private static bool TryRewriteBooleanDiamond(ISILControlFlowGraph cfg, MethodAnalysisContext method, long depthOffset, long hierarchyOffset)
    {
        var defs = MetadataResolver.GetSsaDefinitions(cfg);
        foreach (var hierarchy in cfg.Blocks)
        {
            if (hierarchy.Predecessors is not [var guard] || hierarchy.Successors is not [var merge]
                || hierarchy == merge || guard == merge || guard == hierarchy || merge == cfg.ExitBlock
                || guard.Successors.Count != 2 || !guard.Successors.Contains(merge)
                || guard.Instructions.Count == 0
                || guard.Instructions[^1] is not { OpCode: OpCode.ConditionalJump, Operands: [Block taken, LocalVariable depthTest] } branch
                || !IsCleanHierarchyBlock(hierarchy))
                continue;

            var depthIndex = 1 + merge.Predecessors.IndexOf(guard);
            var hierarchyIndex = 1 + merge.Predecessors.IndexOf(hierarchy);
            if (depthIndex == 0 || hierarchyIndex == 0)
                continue;

            var values = new List<(Instruction Phi, LocalVariable Obj, TypeAnalysisContext Type, OpCode Test)>();
            var compatible = true;
            foreach (var phi in merge.Instructions.Where(i => i.OpCode == OpCode.Phi))
            {
                if (phi.Operands.Count != merge.Predecessors.Count + 1)
                {
                    compatible = false;
                    break;
                }

                var tooShallow = ExactTypeCastRecovery.ChaseMoves(phi.Operands[depthIndex], defs);
                var deepEnough = ExactTypeCastRecovery.ChaseMoves(phi.Operands[hierarchyIndex], defs);
                if (Equals(tooShallow, deepEnough))
                    continue;

                if (deepEnough is not LocalVariable condition || !defs.TryGetValue(condition, out var compare)
                    || !hierarchy.Instructions.Contains(compare)
                    || compare is not { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, var left, var right] }
                    || tooShallow is not Immediate fallback || fallback.Value != (compare.OpCode == OpCode.CheckEqual ? 0 : 1)
                    || !TryMatchTypeCheck(left, right, depthTest, taken == hierarchy, depthOffset, hierarchyOffset, defs, out var obj, out var target))
                {
                    compatible = false;
                    break;
                }

                values.Add((phi, obj, target, compare.OpCode == OpCode.CheckEqual ? OpCode.CheckNotEqual : OpCode.CheckEqual));
            }
            if (!compatible || values.Count == 0)
                continue;

            foreach (var (phi, obj, target, test) in values)
            {
                var result = InsertIsInst(method, guard, obj, target);
                var flag = new LocalVariable($"ismatch_{method.Locals.Count}", new Register(null, "TEMP"), method.AppContext.SystemTypes.SystemBooleanType);
                method.Locals.Add(flag);
                guard.Instructions.Insert(guard.Instructions.Count - 1, new Instruction(branch.Index, test, flag, result, new Immediate(0)));
                phi.SetOperand(depthIndex, flag);
            }
            DropEdge(guard, hierarchy);
            DropEdge(hierarchy, merge);
            branch.OpCode = OpCode.Jump;
            branch.SetOperands(merge);
            guard.CalculateBlockType();
            cfg.Blocks.Remove(hierarchy);
            return true;
        }
        return false;
    }

    private static bool TryMatchTypeCheck(IOperand left, IOperand right, LocalVariable depthTest, bool takenIsHierarchy,
        long depthOffset, long hierarchyOffset, Dictionary<LocalVariable, Instruction> defs, out LocalVariable obj, out TypeAnalysisContext target)
    {
        obj = null!;
        if (!TryMatchHierarchyCheck(left, right, defs, out var hierarchy, out var depthIndex, out target)
            && !TryMatchHierarchyCheck(right, left, defs, out hierarchy, out depthIndex, out target))
            return false;

        if (target is { IsValueType: true } or { IsInterface: true } or WrappedTypeAnalysisContext or GenericParameterTypeAnalysisContext
            || ChaseMoveToMem(hierarchy, defs) is not { Index: null, Scale: 0, Base: LocalVariable objKlass } hierarchyMem
            || hierarchyMem.Addend != hierarchyOffset
            || ChaseMoveToMem(objKlass, defs) is not { Index: null, Scale: 0, Addend: 0, Base: LocalVariable receiver }
            || receiver.Type is { IsValueType: true } or RuntimeClassTypeAnalysisContext or StaticFieldStorageTypeAnalysisContext
                or RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext or RuntimeTypeAnalysisContext
            || ChaseMoveToMem(depthIndex, defs) is not { Index: null, Scale: 0, Base: LocalVariable targetKlass } depthMem
            || depthMem.Addend != depthOffset
            || !IsKlassForTargetType(targetKlass, target, defs)
            || !IsDepthComparisonFor(depthTest, takenIsHierarchy, objKlass, targetKlass, depthOffset, defs))
            return false;

        obj = receiver;
        return true;
    }

    private static bool TryMatchHierarchyCheck(
        IOperand memSide,
        IOperand targetSide,
        Dictionary<LocalVariable, Instruction> defs,
        out LocalVariable hierarchyLocal,
        out LocalVariable depthIndexLocal,
        out TypeAnalysisContext targetType)
    {
        hierarchyLocal = null!;
        depthIndexLocal = null!;
        targetType = null!;

        if (ExactTypeCastRecovery.ChaseMoves(memSide, defs)
            is not MemoryOperand { Base: LocalVariable h, Index: LocalVariable d, Scale: 8, Addend: -8 or 0xFFFFFFF8L })
            return false;

        if (ResolveTargetType(targetSide, defs) is not { } resolved)
            return false;

        hierarchyLocal = h;
        depthIndexLocal = d;
        targetType = resolved;
        return true;
    }

    private static TypeAnalysisContext? ResolveTargetType(IOperand operand, Dictionary<LocalVariable, Instruction> defs) =>
        KeyFunctionRecovery.ResolveClassMetadata(operand, defs);

    private static bool IsKlassForTargetType(LocalVariable targetKlassLocal, TypeAnalysisContext targetType, Dictionary<LocalVariable, Instruction> defs)
        => ReferenceEquals(ResolveTargetType(targetKlassLocal, defs), targetType);

    private static MemoryOperand? ChaseMoveToMem(LocalVariable local, Dictionary<LocalVariable, Instruction> defs)
    {
        var visited = new HashSet<LocalVariable>();
        var cur = local;
        while (visited.Add(cur))
        {
            if (!defs.TryGetValue(cur, out var def) || def.OpCode != OpCode.Move)
                return null;

            if (def.Operands[1] is MemoryOperand mem)
                return mem;

            if (def.Operands[1] is LocalVariable next)
            {
                cur = next;
                continue;
            }

            return null;
        }
        return null;
    }

    private static bool IsDepthComparisonFor(
        LocalVariable depthCondLocal,
        bool takenIsHierarchyBlock,
        LocalVariable objKlassLocal,
        LocalVariable targetKlassLocal,
        long depthOffset,
        Dictionary<LocalVariable, Instruction> defs)
    {
        if (!defs.TryGetValue(depthCondLocal, out var condDef))
            return false;

        var negated = false;
        if (condDef.OpCode == OpCode.Not && condDef.Operands[1] is LocalVariable inner)
        {
            if (!defs.TryGetValue(inner, out condDef))
                return false;
            negated = true;
        }

        if (condDef.OpCode is not (OpCode.CheckLess or OpCode.CheckGreaterOrEqual or OpCode.CheckLessOrEqual or OpCode.CheckGreater
                or OpCode.CheckLessUnsigned or OpCode.CheckGreaterOrEqualUnsigned or OpCode.CheckLessOrEqualUnsigned or OpCode.CheckGreaterUnsigned)
            || condDef.Operands.Count < 3)
            return false;

        var m1 = condDef.Operands[1] is LocalVariable l1 ? ChaseMoveToMem(l1, defs) : condDef.Operands[1] as MemoryOperand?;
        var m2 = condDef.Operands[2] is LocalVariable l2 ? ChaseMoveToMem(l2, defs) : condDef.Operands[2] as MemoryOperand?;

        if (m1 is not { Index: null, Scale: 0, Base: LocalVariable b1 } || m1.Value.Addend != depthOffset
            || m2 is not { Index: null, Scale: 0, Base: LocalVariable b2 } || m2.Value.Addend != depthOffset)
            return false;

        bool objIsLeft;
        var targetType = ResolveTargetType(targetKlassLocal, defs);
        if (SameSsaValue(b1, objKlassLocal, defs) && ReferenceEquals(ResolveTargetType(b2, defs), targetType))
            objIsLeft = true;
        else if (SameSsaValue(b2, objKlassLocal, defs) && ReferenceEquals(ResolveTargetType(b1, defs), targetType))
            objIsLeft = false;
        else
            return false;

        // Normalize condition meaning when true: does condDef being true mean objDepth >= targetDepth?
        var condMeansObjGeTarget = (condDef.OpCode, objIsLeft) switch
        {
            (OpCode.CheckGreaterOrEqual or OpCode.CheckGreaterOrEqualUnsigned, true) => true,
            (OpCode.CheckLessOrEqual or OpCode.CheckLessOrEqualUnsigned, false) => true,
            (OpCode.CheckLess or OpCode.CheckLessUnsigned, true) => false,
            (OpCode.CheckGreater or OpCode.CheckGreaterUnsigned, false) => false,
            _ => (bool?)null,
        };
        if (condMeansObjGeTarget is not { } meansGe)
            return false;

        if (negated)
            meansGe = !meansGe;

        return meansGe == takenIsHierarchyBlock;
    }

    private static bool FailPhisCompatible(Block failBlock, Block depthGuard, Block hierarchyBlock,
        Dictionary<LocalVariable, Instruction> defs)
    {
        var guardIdx = failBlock.Predecessors.IndexOf(depthGuard);
        var hierIdx = failBlock.Predecessors.IndexOf(hierarchyBlock);
        if (guardIdx < 0 || hierIdx < 0)
            return false;

        foreach (var insn in failBlock.Instructions)
        {
            if (insn.OpCode != OpCode.Phi)
                continue;
            if (1 + guardIdx >= insn.Operands.Count || 1 + hierIdx >= insn.Operands.Count)
                return false;
            if (!Equals(MetadataResolver.ChaseCopies(defs, insn.Operands[1 + guardIdx]),
                        MetadataResolver.ChaseCopies(defs, insn.Operands[1 + hierIdx])))
                return false;
        }

        return true;
    }

    private static bool FoldDominatedHierarchyChecks(
        ISILControlFlowGraph cfg,
        long depthOffset,
        long hierarchyOffset,
        List<(Block Guard, Block OkBlock, LocalVariable ObjLocal, LocalVariable IsInstResult)> provenOnOkBlocks)
    {
        if (provenOnOkBlocks.Count == 0)
            return false;

        var defs = MetadataResolver.GetSsaDefinitions(cfg);
        var instructions = cfg.Instructions;

        var changed = false;

        foreach (var (guard, okBlock, objLocal, result) in provenOnOkBlocks)
        {
            if (!cfg.Blocks.Contains(guard) || !guard.Successors.Contains(okBlock))
                continue;

            foreach (var b in ExactTypeCastRecovery.EdgeDominatedBlocks(cfg, guard, okBlock))
            {
                foreach (var insn in b.Instructions)
                {
                    if (insn.OpCode is not (OpCode.CheckEqual or OpCode.CheckNotEqual)
                        || insn.Operands is not [LocalVariable dest, var left, var right])
                        continue;

                    if ((!TryMatchHierarchyCheck(left, right, defs, out var hierarchyLocal, out var depthIndexLocal, out var matchedTarget)
                         && !TryMatchHierarchyCheck(right, left, defs, out hierarchyLocal, out depthIndexLocal, out matchedTarget))
                        || !ReferenceEquals(matchedTarget, result.Type))
                        continue;

                    if (ChaseMoveToMem(hierarchyLocal, defs) is not { Index: null, Scale: 0, Base: LocalVariable objKlassLocal } hierarchyMem
                        || hierarchyMem.Addend != hierarchyOffset
                        || ChaseMoveToMem(objKlassLocal, defs) is not { Index: null, Scale: 0, Addend: 0, Base: LocalVariable checkedObj }
                        || !SameSsaValue(checkedObj, objLocal, defs))
                        continue;

                    if (ChaseMoveToMem(depthIndexLocal, defs) is not { Index: null, Scale: 0, Base: LocalVariable targetKlassLocal } depthMem
                        || depthMem.Addend != depthOffset
                        || !IsKlassForTargetType(targetKlassLocal, matchedTarget, defs))
                        continue;

                    var resultVal = insn.OpCode == OpCode.CheckEqual ? 1L : 0L;
                    // The lifter uses Not for logical negation of a flag, but its IL
                    // lowering becomes bitwise NOT if constant propagation substitutes
                    // an untyped integer. Fold these flag consumers first.
                    foreach (var consumer in instructions)
                    {
                        if (consumer is not { OpCode: OpCode.Not, Operands: [LocalVariable { Register.Name: "ZF" or "TEMP" } negated, LocalVariable input] }
                            || input != dest)
                            continue;
                        consumer.OpCode = OpCode.Move;
                        consumer.SetOperands(negated, new Immediate(1 - resultVal));
                    }
                    insn.OpCode = OpCode.Move;
                    insn.SetOperands(dest, new Immediate(resultVal));
                    changed = true;
                }
            }
        }

        return changed;
    }

    private static bool SameSsaValue(LocalVariable a, LocalVariable b, Dictionary<LocalVariable, Instruction> defs)
    {
        LocalVariable Root(LocalVariable v)
        {
            var visited = new HashSet<LocalVariable>();
            var cur = v;
            while (visited.Add(cur) && defs.TryGetValue(cur, out var d) && d is { OpCode: OpCode.Move, Operands: [_, LocalVariable src] })
                cur = src;
            return cur;
        }
        return ReferenceEquals(Root(a), Root(b));
    }

    private static bool IsCleanHierarchyBlock(Block hierarchyBlock) =>
        hierarchyBlock.Instructions.All(instruction => instruction.OpCode switch
        {
            OpCode.Nop or OpCode.Jump or OpCode.ConditionalJump => true,
            OpCode.Move => instruction.Destination is LocalVariable,
            _ when instruction.OpCode.IsComparison() => instruction.Destination is LocalVariable,
            _ => false,
        });

    private static LocalVariable RewriteBlocks(
        MethodAnalysisContext method,
        Block depthGuard,
        Block hierarchyBlock,
        Block okBlock,
        Block failBlock,
        LocalVariable objLocal,
        TypeAnalysisContext targetType)
    {
        var isInstRes = InsertIsInst(method, depthGuard, objLocal, targetType);
        var isMatch = new LocalVariable($"ismatch_{method.Locals.Count}", new Register(null, "TEMP")) { Type = method.AppContext.SystemTypes.SystemBooleanType };
        method.Locals.Add(isMatch);

        var term = depthGuard.Instructions[^1];
        var ip = term.Index;
        depthGuard.Instructions.RemoveAt(depthGuard.Instructions.Count - 1);
        depthGuard.Instructions.Add(new Instruction(ip, OpCode.CheckNotEqual, isMatch, isInstRes, new Immediate(0)));
        depthGuard.Instructions.Add(new Instruction(ip, OpCode.ConditionalJump, hierarchyBlock, isMatch));

        DropEdge(hierarchyBlock, failBlock);
        hierarchyBlock.Instructions[^1].OpCode = OpCode.Jump;
        hierarchyBlock.Instructions[^1].SetOperands(okBlock);
        hierarchyBlock.CalculateBlockType();
        return isInstRes;
    }

    private static LocalVariable InsertIsInst(MethodAnalysisContext method, Block block, LocalVariable obj, TypeAnalysisContext target)
    {
        var result = new LocalVariable($"isinst_{method.Locals.Count}", obj.Register, target);
        method.Locals.Add(result);
        block.Instructions.Insert(block.Instructions.Count - 1,
            new Instruction(block.Instructions[^1].Index, OpCode.IsInst, result, target, obj));
        return result;
    }

    private static void DropEdge(Block from, Block to)
    {
        var index = to.Predecessors.IndexOf(from);
        foreach (var phi in to.Instructions)
            if (phi.OpCode == OpCode.Phi)
                phi.RemoveOperandAt(1 + index);
        to.Predecessors.RemoveAt(index);
        from.Successors.Remove(to);
    }
}
