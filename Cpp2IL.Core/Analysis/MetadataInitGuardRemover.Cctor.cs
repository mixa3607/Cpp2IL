using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Instruction = Cpp2IL.Core.ISIL.Instruction;
using MemoryOperand = Cpp2IL.Core.ISIL.MemoryOperand;

namespace Cpp2IL.Core.Analysis;

public static partial class MetadataInitGuardRemover
{
    private static bool TryRemoveTailCctorGuard(ISILControlFlowGraph cfg, Block guard, long cctorFinishedOffset)
    {
        if (guard.BlockType != BlockType.TwoWay || guard.Successors.Count != 2
            || guard.Instructions.Count == 0
            || guard.Instructions[^1] is not { OpCode: OpCode.ConditionalJump, Operands: [Block takenTarget, LocalVariable condLocal] })
            return false;

        var defs = new Dictionary<LocalVariable, Instruction>();
        foreach (var insn in cfg.Instructions)
            if (insn.Destination is LocalVariable d)
                defs[d] = insn;

        if (!defs.TryGetValue(condLocal, out var condDef))
            return false;

        bool jumpIfZero;
        IOperand? testLeft, testRight;
        switch (condDef)
        {
            case { OpCode: OpCode.CheckEqual, Operands: [_, var l, var r] }:
                jumpIfZero = true;
                (testLeft, testRight) = (l, r);
                break;
            case { OpCode: OpCode.CheckNotEqual, Operands: [_, var l, var r] }:
                jumpIfZero = false;
                (testLeft, testRight) = (l, r);
                break;
            default:
                return false;
        }

        var cctorLoad = IsCctorLoad(testLeft, defs, cctorFinishedOffset) && IsZero(testRight)
            ? testLeft
            : IsCctorLoad(testRight, defs, cctorFinishedOffset) && IsZero(testLeft)
                ? testRight
                : null;

        if (cctorLoad == null || ExtractKlassLocal(cctorLoad, defs, cctorFinishedOffset) is not { } guardedKlass)
            return false;

        var otherTarget = guard.Successors[0] == takenTarget ? guard.Successors[1] : guard.Successors[0];
        var initEntry = jumpIfZero ? takenTarget : otherTarget;
        var bypassEntry = jumpIfZero ? otherTarget : takenTarget;

        if (initEntry == guard || initEntry == cfg.EntryBlock || initEntry == cfg.ExitBlock || initEntry == bypassEntry)
            return false;

        // Collect linear acyclic init-only chain on initEntry: either reaches bypassEntry (shared tail block)
        // or reaches cfg.ExitBlock via operandless Return while bypassEntry also reaches cfg.ExitBlock via void Return.
        var initRegion = new HashSet<Block>();
        var cur = initEntry;
        var sawClassInit = false;
        var reachedBypass = false;
        var reachedVoidReturn = false;

        while (true)
        {
            if (cur == bypassEntry)
            {
                reachedBypass = true;
                break;
            }

            if (cur == cfg.EntryBlock || cur == guard || cur == cfg.ExitBlock || !initRegion.Add(cur))
                return false;

            if (cur.Predecessors.Any(p => p != guard && !initRegion.Contains(p)))
                return false;

            foreach (var insn in cur.Instructions)
            {
                switch (insn.OpCode)
                {
                    case OpCode.Jump:
                        break;
                    case OpCode.Call or OpCode.CallVoid
                        when insn.Operands is [StringLiteral { Value: ClassInitExport or ClassInitActual or ClassInitCodegen }, ..]
                             && CallsSameKlass(insn, guardedKlass, defs):
                        sawClassInit = true;
                        break;
                    case OpCode.Return when insn.Operands.Count == 0:
                        reachedVoidReturn = true;
                        break;
                    default:
                        if (!IsSideEffectFree(insn))
                            return false;
                        break;
                }
            }

            if (reachedVoidReturn)
                break;

            if (cur.Successors.Count != 1)
                return false;

            cur = cur.Successors[0];
        }

        if (!sawClassInit)
            return false;

        if (!reachedBypass)
        {
            if (!reachedVoidReturn || !EndsInVoidReturn(cfg, bypassEntry))
                return false;
        }

        // Reject if any local defined inside initRegion escapes outside initRegion.
        var definedInRegion = new HashSet<LocalVariable>();
        foreach (var b in initRegion)
            foreach (var insn in b.Instructions)
                if (insn.Destination is LocalVariable d)
                    definedInRegion.Add(d);

        foreach (var b in cfg.Blocks)
        {
            if (initRegion.Contains(b)) continue;
            foreach (var u in b.Use.OfType<LocalVariable>())
                if (definedInRegion.Contains(u))
                    return false;
        }

        Excise(cfg, guard, initEntry, bypassEntry, initRegion);
        return true;
    }

    private static bool IsCctorLoad(IOperand op, Dictionary<LocalVariable, Instruction> defs, long cctorFinishedOffset) =>
        ExtractKlassLocal(op, defs, cctorFinishedOffset) != null;

    private static LocalVariable? ExtractKlassLocal(IOperand op, Dictionary<LocalVariable, Instruction> defs, long cctorFinishedOffset)
    {
        var visited = new HashSet<LocalVariable>();
        var cur = op;
        while (true)
        {
            if (cur is MemoryOperand { Index: null, Scale: 0, Base: LocalVariable klass } m && m.Addend == cctorFinishedOffset)
                return klass;
            if (cur is LocalVariable l && visited.Add(l) && defs.TryGetValue(l, out var d)
                && d is { OpCode: OpCode.Move, Operands: [_, var src] })
            {
                cur = src;
                continue;
            }
            return null;
        }
    }

    private static bool CallsSameKlass(Instruction call, LocalVariable guardedKlass, Dictionary<LocalVariable, Instruction> defs)
    {
        var argIdx = call.OpCode == OpCode.CallVoid ? 1 : 2;
        if (call.Operands.Count <= argIdx)
            return false;

        var arg = call.Operands[argIdx];
        if (ReferenceEquals(arg, guardedKlass))
            return true;

        // Allow copy of the same klass local or same underlying static type metadata
        if (arg is LocalVariable l && defs.TryGetValue(l, out var d) && d is { OpCode: OpCode.Move, Operands: [_, var src] })
        {
            if (ReferenceEquals(src, guardedKlass))
                return true;
            if (defs.TryGetValue(guardedKlass, out var gd) && gd is { OpCode: OpCode.Move, Operands: [_, var gsrc] }
                && ReferenceEquals(src, gsrc))
                return true;
        }

        return arg is LocalVariable al && guardedKlass.Type != null && al.Type != null && ReferenceEquals(al.Type, guardedKlass.Type);
    }

    private static bool EndsInVoidReturn(ISILControlFlowGraph cfg, Block start)
    {
        var visited = new HashSet<Block>();
        var cur = start;
        while (true)
        {
            if (cur == cfg.ExitBlock)
                return true;
            if (cur == cfg.EntryBlock || !visited.Add(cur))
                return false;

            var hasReturn = false;
            foreach (var insn in cur.Instructions)
            {
                if (insn.OpCode == OpCode.Return && insn.Operands.Count == 0)
                    hasReturn = true;
                else if (insn.OpCode != OpCode.Jump && !IsSideEffectFree(insn))
                    return false;
            }

            if (hasReturn)
                return cur.Successors is [var s] && s == cfg.ExitBlock;
            if (cur.Successors.Count != 1)
                return false;
            cur = cur.Successors[0];
        }
    }

    // wasm keeps the initialized-flag check inside the class-init function, so callers make bare unguarded
    // calls with no region to excise (just drop the call)
    private static bool RemoveBareClassInitCalls(ISILControlFlowGraph cfg)
    {
        var removedAny = false;

        foreach (var block in cfg.Blocks)
        {
            foreach (var instruction in block.Instructions)
            {
                if (!instruction.IsCall
                    || instruction.Operands[0] is not StringLiteral { Value: ClassInitExport or ClassInitActual or ClassInitCodegen })
                    continue;

                instruction.OpCode = OpCode.Nop;
                instruction.SetOperands();
                removedAny = true;
            }
        }

        return removedAny;
    }
}
