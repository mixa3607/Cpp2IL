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
    private const long TypeHierarchyOffset64 = 0xC8;
    private const long TypeHierarchyDepthOffset64 = 0x130;

    public static void Run(MethodAnalysisContext method)
    {
        if (method.AppContext.Binary.PointerSizeBytes != 8)
            return;

        var cfg = method.ControlFlowGraph!;
        var changed = false;

        // Iterate until no more inlined fast-path checks remain (methods often have multiple casts).
        while (TryRewriteOnce(cfg, method))
            changed = true;

        if (changed)
            DeadCodeEliminator.Run(cfg);
    }

    private static bool TryRewriteOnce(ISILControlFlowGraph cfg, MethodAnalysisContext method)
    {
        var defs = new Dictionary<LocalVariable, Instruction>();
        var homeBlock = new Dictionary<Instruction, Block>();
        foreach (var block in cfg.Blocks)
        {
            foreach (var insn in block.Instructions)
            {
                homeBlock[insn] = block;
                if (insn.Destination is LocalVariable d)
                    defs[d] = insn;
            }
        }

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

            // Match [hierarchy + depth * 8 - 8] == targetKlass
            if (!TryMatchHierarchyCheck(hierLeft, hierRight, defs, out var hierarchyLocal, out var depthIndexLocal, out var targetType)
                && !TryMatchHierarchyCheck(hierRight, hierLeft, defs, out hierarchyLocal, out depthIndexLocal, out targetType))
                continue;

            if (targetType.IsValueType || targetType.IsInterface || targetType is SzArrayTypeAnalysisContext
                || targetType is PointerTypeAnalysisContext or ByRefTypeAnalysisContext or PinnedTypeAnalysisContext or BoxedTypeAnalysisContext)
                continue;

            // Trace hierarchyLocal = [objKlass + 0xC8], objKlass = [objLocal]
            if (ChaseMoveToMem(hierarchyLocal, defs) is not { Index: null, Scale: 0, Addend: TypeHierarchyOffset64, Base: LocalVariable objKlassLocal })
                continue;

            if (ChaseMoveToMem(objKlassLocal, defs) is not { Index: null, Scale: 0, Addend: 0, Base: LocalVariable objLocal }
                || objLocal.Type is { IsValueType: true }
                or RuntimeClassTypeAnalysisContext or StaticFieldStorageTypeAnalysisContext
                or RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext)
                continue;

            // Trace depthIndexLocal = [targetKlass + 0x130] where targetKlass represents targetType
            if (ChaseMoveToMem(depthIndexLocal, defs) is not { Index: null, Scale: 0, Addend: TypeHierarchyDepthOffset64, Base: LocalVariable targetKlassLocal }
                || !IsKlassForTargetType(targetKlassLocal, targetType, defs))
                continue;

            // Verify depthGuard condition tests [objKlass + 0x130] vs [targetKlass + 0x130] (CheckLess or CheckGreaterOrEqual)
            if (!IsDepthComparisonFor(depthCondLocal, objKlassLocal, targetKlassLocal, defs))
                continue;

            // Ensure hierarchyBlock contains only side-effect-free ops + Jump/ConditionalJump and no local defined in hierarchyBlock escapes.
            if (!IsCleanHierarchyBlock(cfg, hierarchyBlock))
                continue;

            // Rewrite depthGuard to: IsInst(isInstRes, targetType, objLocal); CheckNotEqual(isMatch, isInstRes, 0); ConditionalJump(okBlock, isMatch);
            RewriteBlocks(cfg, method, depthGuard, hierarchyBlock, okBlock, failFromHierarchy, objLocal, targetType);
            return true;
        }

        return false;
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

        if (memSide is not MemoryOperand { Base: LocalVariable h, Index: LocalVariable d, Scale: 8, Addend: -8 or 0xFFFFFFF8L })
            return false;

        if (ResolveTargetType(targetSide, defs) is not { } resolved)
            return false;

        hierarchyLocal = h;
        depthIndexLocal = d;
        targetType = resolved;
        return true;
    }

    private static TypeAnalysisContext? ResolveTargetType(IOperand operand, Dictionary<LocalVariable, Instruction> defs)
    {
        var visited = new HashSet<LocalVariable>();
        var cur = operand;
        while (true)
        {
            switch (cur)
            {
                case RuntimeClassTypeAnalysisContext { RepresentedType: var rt }:
                    return rt;
                case TypeAnalysisContext t when t is not (RgctxTableTypeAnalysisContext or MethodRgctxTableTypeAnalysisContext
                    or StaticFieldStorageTypeAnalysisContext or RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext):
                    return t;
                case LocalVariable local when visited.Add(local):
                    if (local.Type is RuntimeClassTypeAnalysisContext { RepresentedType: var lt })
                        return lt;
                    if (defs.TryGetValue(local, out var def) && def is { OpCode: OpCode.Move, Operands: [_, var src] })
                    {
                        cur = src;
                        continue;
                    }
                    return null;
                default:
                    return null;
            }
        }
    }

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
        LocalVariable objKlassLocal,
        LocalVariable targetKlassLocal,
        Dictionary<LocalVariable, Instruction> defs)
    {
        if (!defs.TryGetValue(depthCondLocal, out var condDef))
            return false;

        if (condDef.OpCode == OpCode.Not && condDef.Operands[1] is LocalVariable inner)
        {
            if (!defs.TryGetValue(inner, out condDef))
                return false;
        }

        if (condDef.OpCode is not (OpCode.CheckLess or OpCode.CheckGreaterOrEqual or OpCode.CheckLessOrEqual or OpCode.CheckGreater)
            || condDef.Operands.Count < 3)
            return false;

        var m1 = condDef.Operands[1] is LocalVariable l1 ? ChaseMoveToMem(l1, defs) : condDef.Operands[1] as MemoryOperand?;
        var m2 = condDef.Operands[2] is LocalVariable l2 ? ChaseMoveToMem(l2, defs) : condDef.Operands[2] as MemoryOperand?;

        return m1 is { Index: null, Scale: 0, Addend: TypeHierarchyDepthOffset64, Base: LocalVariable b1 }
            && m2 is { Index: null, Scale: 0, Addend: TypeHierarchyDepthOffset64, Base: LocalVariable b2 }
            && ((ReferenceEquals(b1, objKlassLocal) && ReferenceEquals(b2, targetKlassLocal))
                || (ReferenceEquals(b2, objKlassLocal) && ReferenceEquals(b1, targetKlassLocal)));
    }

    private static bool IsCleanHierarchyBlock(ISILControlFlowGraph cfg, Block hierarchyBlock)
    {
        var defined = new HashSet<LocalVariable>();
        foreach (var insn in hierarchyBlock.Instructions)
        {
            if (insn.Destination is LocalVariable d)
                defined.Add(d);

            var ok = insn.OpCode switch
            {
                OpCode.Nop or OpCode.Jump or OpCode.ConditionalJump => true,
                OpCode.Move or (>= OpCode.CheckEqual and <= OpCode.CheckLessOrEqual) => insn.Operands[0] is LocalVariable,
                _ => false,
            };
            if (!ok)
                return false;
        }

        foreach (var block in cfg.Blocks)
        {
            if (block == hierarchyBlock) continue;
            foreach (var u in block.Use.OfType<LocalVariable>())
                if (defined.Contains(u))
                    return false;
        }

        return true;
    }

    private static void RewriteBlocks(
        ISILControlFlowGraph cfg,
        MethodAnalysisContext method,
        Block depthGuard,
        Block hierarchyBlock,
        Block okBlock,
        Block failBlock,
        LocalVariable objLocal,
        TypeAnalysisContext targetType)
    {
        var isInstRes = new LocalVariable($"isinst_{method.Locals.Count}", new Register(null, "rax")) { Type = targetType };
        var isMatch = new LocalVariable($"ismatch_{method.Locals.Count}", new Register(null, "TEMP")) { Type = method.AppContext.SystemTypes.SystemBooleanType };
        method.Locals.Add(isInstRes);
        method.Locals.Add(isMatch);

        var term = depthGuard.Instructions[^1];
        var ip = term.Index;
        depthGuard.Instructions.RemoveAt(depthGuard.Instructions.Count - 1);
        depthGuard.Instructions.Add(new Instruction(ip, OpCode.IsInst, isInstRes, targetType, objLocal));
        depthGuard.Instructions.Add(new Instruction(ip, OpCode.CheckNotEqual, isMatch, isInstRes, new Immediate(0)));
        depthGuard.Instructions.Add(new Instruction(ip, OpCode.ConditionalJump, okBlock, isMatch));

        // Wire depthGuard -> [okBlock, failBlock] and drop hierarchyBlock.
        var hierIdxInGuard = depthGuard.Successors.IndexOf(hierarchyBlock);
        depthGuard.Successors[hierIdxInGuard] = okBlock;

        var hierIdxInOk = okBlock.Predecessors.IndexOf(hierarchyBlock);
        if (hierIdxInOk >= 0)
            okBlock.Predecessors[hierIdxInOk] = depthGuard;

        // Remove hierarchyBlock from failBlock's predecessors & positional phis.
        for (var i = failBlock.Predecessors.Count - 1; i >= 0; i--)
        {
            if (failBlock.Predecessors[i] != hierarchyBlock)
                continue;

            foreach (var phi in failBlock.Instructions)
                if (phi.OpCode == OpCode.Phi && 1 + i < phi.Operands.Count)
                    phi.RemoveOperandAt(1 + i);

            failBlock.Predecessors.RemoveAt(i);
        }

        hierarchyBlock.Predecessors.Clear();
        hierarchyBlock.Successors.Clear();
        cfg.Blocks.Remove(hierarchyBlock);
    }
}
