using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// Removes the IL2CPP runtime-metadata initialization guards the compiler emits near the top of
/// (almost) every method, plus il2cpp_runtime_class_init blocks.
/// </summary>
public static class MetadataInitGuardRemover
{
    private const string InitializeRuntimeMetadata = "il2cpp_codegen_initialize_runtime_metadata";
    private const string InitializeMethod = "il2cpp_codegen_initialize_method";
    private const string ClassInitExport = "il2cpp_runtime_class_init_export";
    private const string ClassInitActual = "il2cpp_runtime_class_init_actual";
    private const string ClassInitCodegen = "il2cpp_codegen_runtime_class_init";

    // Byte holding Il2CppClass's bitfield, of which bit 0 is initialized_and_no_error.
    // TODO this is almost certainly not correct on every version... but which?
    private const long InitialisedFlagOffset64 = 0x135;
    private const long InitialisedFlagOffset32 = 0xBD;

    // Offset of MethodInfo::rgctx_data
    private const long MethodRgctxOffset64 = 0x38;
    private const long MethodRgctxOffset32 = 0x1C;
    // The Unity 2022.3 Win64 helper in this image lazily populates MethodInfo::rgctx_data.
    private const long InitializeMethodRgctxAddress = 0x1803204F0;

    // Offset of Il2CppClass::cctor_finished
    private const long CctorFinishedOffset64 = 0xE0;
    private const long CctorFinishedOffset32 = 0x74;

    public static void Run(MethodAnalysisContext method)
        => Run(
            method.ControlFlowGraph!,
            method.AppContext.Binary.is32Bit ? InitialisedFlagOffset32 : InitialisedFlagOffset64,
            method.AppContext.Binary.is32Bit ? CctorFinishedOffset32 : CctorFinishedOffset64);

    // Rewrite any metadata init calls we didn't remove into movs.
    public static void RewriteUnguardedInits(MethodAnalysisContext method)
    {
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (instruction.OpCode != OpCode.Call || instruction.Operands is not [StringLiteral { Value: InitializeRuntimeMetadata or InitializeMethod }, var result, var handle, ..])
                continue;

            instruction.OpCode = OpCode.Move;
            instruction.SetOperands(result, handle);
        }
    }
    
    // Removes the lazy-init guards protecting a generic method's inlined RGCTX metadata lookups.
    public static void RunRgctx(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        var rgctxOffset = method.AppContext.Binary.is32Bit ? MethodRgctxOffset32 : MethodRgctxOffset64;
        // A raw call with stale MethodInfo register operands may already have been
        // mislabeled as a managed generic call by the metadata resolver.
        var originalInitializers = new System.Lazy<HashSet<int>>(() => method.RawBytes.Length == 0 ? []
            : method.AppContext.InstructionSet.GetIsilFromMethod(method)
                .Where(i => i.IsCall && i.Operands[0] is Immediate { Value: InitializeMethodRgctxAddress })
                .Select(i => i.Index).ToHashSet());

        var changed = true;
        var removedAny = false;
        while (changed)
        {
            changed = false;
            var defs = MetadataResolver.GetSsaDefinitions(cfg);
            foreach (var guard in cfg.Blocks.ToList())
                if (cfg.Blocks.Contains(guard))
                    changed |= TryRemoveRgctxGuard(cfg, guard, rgctxOffset, defs, originalInitializers);
            removedAny |= changed;
        }

        if (removedAny)
            DeadCodeEliminator.EliminateDeadRegisters(cfg);
    }

    private static bool TryRemoveRgctxGuard(ISILControlFlowGraph cfg, Block guard, long rgctxOffset,
        Dictionary<LocalVariable, Instruction> defs, System.Lazy<HashSet<int>> originalInitializers)
    {
        if (!TryMatchZeroBranch(guard, defs, out var load, out var init, out var merge))
            return false;

        var traced = ExactTypeCastRecovery.ChaseMoves(load, defs);
        var methodInfo = traced is MemoryOperand { Index: null, Scale: 0, Base: LocalVariable receiver } memory
            && memory.Addend == rgctxOffset ? receiver : null;
        var typed = IsRgctxLoad(load, traced, methodInfo);
        if (!typed && methodInfo == null)
            return false;

        var region = new HashSet<Block>();
        var sawInitializer = false;
        for (var block = init; block != merge; block = block.Successors[0])
        {
            if (block == guard || block == cfg.ExitBlock || block == cfg.EntryBlock
                || block.Successors.Count != 1 || !region.Add(block)
                || block.Predecessors.Any(p => p != guard && !region.Contains(p)))
                return false;

            foreach (var instruction in block.Instructions)
            {
                if (instruction.IsCall
                    && (instruction.Operands[0] is Immediate { Value: InitializeMethodRgctxAddress }
                        || instruction.Operands[0] is MethodAnalysisContext && originalInitializers.Value.Contains(instruction.Index))
                    && (methodInfo is { } receiverLocal
                        ? CallsWithMethodInfo(instruction, receiverLocal, defs)
                        : typed))
                    sawInitializer = true;
                else if (instruction.OpCode != OpCode.Jump && !IsSideEffectFree(instruction)
                    && !IsStackBarrier(instruction, defs)
                    && !(typed && instruction.IsCall && instruction.Operands[0] is StringLiteral { Value: InitializeRuntimeMetadata or InitializeMethod }))
                    return false;
            }
        }

        // For unresolved MethodInfo, the helper provides the evidence that this is an RGCTX guard.
        if (!typed && !sawInitializer)
            return false;

        Excise(cfg, guard, init, merge, region);
        return true;
    }

    private static bool IsRgctxLoad(IOperand operand, IOperand? traced, LocalVariable? methodInfo) =>
        operand is LocalVariable { Type: MethodRgctxTableTypeAnalysisContext }
        || traced is MethodRgctxTableTypeAnalysisContext or LocalVariable { Type: MethodRgctxTableTypeAnalysisContext }
        || methodInfo?.Type is RuntimeMethodInfoAnalysisContext;

    private static bool CallsWithMethodInfo(Instruction call, LocalVariable methodInfo, Dictionary<LocalVariable, Instruction> defs)
    {
        var index = call.OpCode == OpCode.CallVoid ? 1 : 2;
        return call.Operands.Count > index
               && ReferenceEquals(MetadataResolver.ChaseCopies(defs, call.Operands[index]), MetadataResolver.ChaseCopies(defs, methodInfo));
    }

    private static bool IsZero(IOperand? operand) => operand is Immediate { Value: 0 };

    public static void Run(ISILControlFlowGraph cfg, long initialisedFlagOffset, long cctorFinishedOffset = CctorFinishedOffset64)
    {
        var removedAny = false;

        var defs = MetadataResolver.GetSsaDefinitions(cfg);
        foreach (var guard in cfg.Blocks.ToList())
            if (cfg.Blocks.Contains(guard))
                removedAny |= TryRemoveGuard(cfg, guard, initialisedFlagOffset, defs)
                              || TryRemoveTailCctorGuard(cfg, guard, cctorFinishedOffset);

        removedAny |= RemoveBareClassInitCalls(cfg);

        if (removedAny)
            DeadCodeEliminator.EliminateDeadRegisters(cfg);
    }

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

    private static bool TryMatchZeroBranch(Block guard, Dictionary<LocalVariable, Instruction> defs,
        out IOperand operand, out Block zero, out Block nonzero, bool useIncomingProof = false)
    {
        operand = null!;
        zero = nonzero = null!;
        if (guard.Successors is not [var first, var second] || guard.Instructions.Count == 0
            || guard.Instructions[^1] is not { OpCode: OpCode.ConditionalJump, Operands: [Block taken, LocalVariable condition] }
            || taken != first && taken != second)
            return false;

        // A `jne` on a folded comparison reaches the branch as the negation of the test, so the
        // taken arm is the one where the tested value is not zero.
        var negated = false;
        for (var depth = 0; depth < 4
             && defs.TryGetValue(condition, out var negation)
             && negation is { OpCode: OpCode.Not, Operands: [_, LocalVariable negatedTest] }; depth++)
        {
            negated = !negated;
            condition = negatedTest;
        }

        if (!defs.TryGetValue(condition, out var test) || test.OpCode is not (OpCode.CheckEqual or OpCode.CheckNotEqual)
            || test.Operands is not [_, var left, var right])
            return false;

        var value = IsZero(ExactTypeCastRecovery.ChaseMoves(right, defs)) ? left
            : IsZero(ExactTypeCastRecovery.ChaseMoves(left, defs)) ? right : null;
        if (value == null && useIncomingProof)
        {
            if (TraceMetadataFlag(left, defs) != null && IsZeroOnEntry(guard, right, defs))
                value = left;
            else if (TraceMetadataFlag(right, defs) != null && IsZeroOnEntry(guard, left, defs))
                value = right;
        }
        if (value == null)
            return false;

        var other = taken == first ? second : first;
        (zero, nonzero) = (test.OpCode == OpCode.CheckEqual) != negated ? (taken, other) : (other, taken);
        operand = value;
        return true;
    }

    // Inlined methods can reuse a register known to be zero on the incoming edge as the
    // comparison operand. Follow single-predecessor edges and compare the SSA values, so
    // a register reassignment or an alternate path cannot supply the proof.
    private static bool IsZeroOnEntry(Block block, IOperand value, Dictionary<LocalVariable, Instruction> defs)
    {
        var local = MetadataResolver.ChaseCopies(defs, value) as LocalVariable;
        if (local == null)
            return false;

        for (var depth = 0; depth < 16 && block.Predecessors is [var predecessor]; depth++)
        {
            if (TryMatchZeroBranch(predecessor, defs, out var tested, out var zero, out _)
                && zero == block && ReferenceEquals(MetadataResolver.ChaseCopies(defs, tested), local))
                return true;
            block = predecessor;
        }
        return false;
    }

    private static bool TryRemoveGuard(ISILControlFlowGraph cfg, Block guard, long initialisedFlagOffset,
        Dictionary<LocalVariable, Instruction> defs)
    {
        if (guard.BlockType != BlockType.TwoWay || guard.Successors.Count != 2
            || guard.Instructions.Count == 0 || guard.Instructions[^1].OpCode != OpCode.ConditionalJump)
            return false;

        // see if we're checking Il2CppClass::initialized_and_no_error
        // that means this is runtime_init boilerplate and we can drop the block
        var initialisedFlagTest = guard.Instructions.Any(i => i.OpCode == OpCode.And
            && i.Operands is [_, MemoryOperand { Index: null, Scale: 0, Base: LocalVariable } flag, { } mask]
            && flag.Addend == initialisedFlagOffset && IsOne(mask));

        if (TryMatchZeroBranch(guard, defs, out var operand, out var init, out var merge, useIncomingProof: true)
            && TraceMetadataFlag(operand, defs) is { } metadataFlag
            && (TryExcise(cfg, guard, init, merge, false, defs, metadataFlag)
                || TryRemoveMetadataReturn(cfg, guard, init, merge, metadataFlag, defs)))
            return true;

        // Either successor of the class-init test could be the init entry.
        var first = guard.Successors[0];
        var second = guard.Successors[1];

        return TryExcise(cfg, guard, first, second, initialisedFlagTest, defs)
            || TryExcise(cfg, guard, second, first, initialisedFlagTest, defs);
    }

    private static bool IsOne(IOperand operand) => operand is Immediate { Value: 1 };

    private static bool TryRemoveMetadataReturn(ISILControlFlowGraph cfg, Block guard, Block init, Block bypass,
        MemoryOperand flag, Dictionary<LocalVariable, Instruction> defs)
    {
        // A tiny accessor can duplicate its return on both arms, leaving no
        // common merge block. Only bypass the arm if it returns the same value.
        if (init.Predecessors is not [var pred] || pred != guard
            || init.Successors is not [var initExit] || initExit != cfg.ExitBlock
            || bypass.Successors is not [var bypassExit] || bypassExit != cfg.ExitBlock
            || cfg.ExitBlock.Instructions.Any(i => i.OpCode == OpCode.Phi)
            || init.Instructions.Count == 0 || bypass.Instructions.Count == 0
            || init.Instructions[^1] is not { OpCode: OpCode.Return } initReturn
            || bypass.Instructions[^1] is not { OpCode: OpCode.Return } bypassReturn
            || !bypass.Instructions.Take(bypass.Instructions.Count - 1).All(i => i.OpCode == OpCode.Nop
                || i is { OpCode: OpCode.Move, Destination: LocalVariable })
            || initReturn.Operands.Count != bypassReturn.Operands.Count
            || initReturn.Operands.Count == 1 && !Equals(ReturnValue(initReturn.Operands[0]), ReturnValue(bypassReturn.Operands[0]))
            || !init.Instructions.Any(i => i.IsCall && i.Operands[0] is StringLiteral { Value: InitializeRuntimeMetadata or InitializeMethod }))
            return false;

        var sawMetadataInit = false;
        var sawClassInit = false;
        var sawFlagStore = false;
        if (!ClassifyBlock(init, false, flag, defs, ref sawMetadataInit, ref sawClassInit, ref sawFlagStore, allowReturn: true)
            || !sawFlagStore || sawClassInit)
            return false;

        Excise(cfg, guard, init, bypass, [init]);
        return true;

        IOperand? ReturnValue(IOperand operand)
        {
            var value = ExactTypeCastRecovery.ChaseMoves(operand, defs);
            if (value is not MemoryOperand memory)
                return value;

            if (memory.Base is { } baseOperand)
                memory.Base = MetadataResolver.ChaseCopies(defs, baseOperand);
            if (memory.Index is { } index)
                memory.Index = MetadataResolver.ChaseCopies(defs, index);
            return memory;
        }
    }

    // A repeated guard may use the register joined from the flag load and the
    // first initializer's store of 1. Follow that phi without equating arbitrary
    // memory reads or accepting a different flag on another incoming edge.
    private static MemoryOperand? TraceMetadataFlag(IOperand operand, Dictionary<LocalVariable, Instruction> defs)
    {
        var visited = new HashSet<LocalVariable>();
        var inputs = new Stack<IOperand>();
        inputs.Push(operand);
        MemoryOperand? result = null;
        while (inputs.TryPop(out var input))
        {
            switch (ExactTypeCastRecovery.ChaseMoves(input, defs))
            {
                case Immediate { Value: 1 }:
                    break;
                case MemoryOperand { IsConstant: true } flag when result == null || result.Value.Equals(flag):
                    result = flag;
                    break;
                // `cmp flag, 0` folds into a zero-flag computation over the value itself, so the
                // guard tests `flag & flag == 0`; that is the same test as `flag == 0`.
                case LocalVariable local when defs.TryGetValue(local, out var selfOp)
                    && selfOp.OpCode is OpCode.And or OpCode.Or
                    && selfOp.Operands is [_, var left, var right] && Equals(left, right):
                    inputs.Push(left);
                    break;
                case LocalVariable local when defs.TryGetValue(local, out var phi) && phi.OpCode == OpCode.Phi:
                    if (!visited.Add(local))
                        return null;
                    foreach (var incoming in phi.Operands.Skip(1))
                        inputs.Push(incoming);
                    break;
                default:
                    return null;
            }
        }
        return result;
    }

    private static bool TryExcise(ISILControlFlowGraph cfg, Block guard, Block initEntry, Block merge, bool initialisedFlagTest,
        Dictionary<LocalVariable, Instruction> defs, MemoryOperand? metadataFlag = null)
    {
        if (merge == cfg.EntryBlock)
            return false;

        if (merge == cfg.ExitBlock)
        {
            // Tail-call class-init guard at method exit: `if (cctor_finished == 0) il2cpp_runtime_class_init(...)`
            // where the init block immediately returns void after calling class init.
            if (initEntry != guard
                && initEntry.Predecessors.Count == 1
                && initEntry.Successors is [var exitSucc] && exitSucc == cfg.ExitBlock
                && TryClassifyTailClassInitBlock(initEntry, initialisedFlagTest))
            {
                Excise(cfg, guard, initEntry, merge, [initEntry]);
                return true;
            }
            return false;
        }

        if (!TryCollectRegion(cfg, guard, initEntry, merge, initialisedFlagTest, metadataFlag, defs, out var region))
            return false;

        Excise(cfg, guard, initEntry, merge, region);
        return true;
    }

    private static bool TryClassifyTailClassInitBlock(Block block, bool initialisedFlagTest)
    {
        var sawClassInit = false;
        var sawReturn = false;

        foreach (var instruction in block.Instructions)
        {
            switch (instruction.OpCode)
            {
                case OpCode.Call or OpCode.CallVoid when initialisedFlagTest:
                    sawClassInit = true;
                    break;
                case OpCode.Call or OpCode.CallVoid:
                    if (instruction.Operands is not [StringLiteral { Value: ClassInitExport or ClassInitActual or ClassInitCodegen }, ..])
                        return false;
                    sawClassInit = true;
                    break;
                case OpCode.Return when instruction.Operands.Count == 0:
                    sawReturn = true;
                    break;
                default:
                    if (!IsSideEffectFree(instruction))
                        return false;
                    break;
            }
        }

        return sawClassInit && sawReturn;
    }

    private static bool TryCollectRegion(ISILControlFlowGraph cfg, Block guard, Block initEntry, Block merge,
        bool initialisedFlagTest, MemoryOperand? metadataFlag, Dictionary<LocalVariable, Instruction> defs, out HashSet<Block> region)
    {
        region = [];

        if (initEntry == merge || initEntry == guard)
            return false;

        var sawMetadataInit = false;
        var sawClassInit = false;
        var sawFlagStore = false;
        for (var block = initEntry; block != merge; block = block.Successors[0])
        {
            // The region must not run into the method boundary or loop back through the guard.
            if (block == cfg.EntryBlock || block == cfg.ExitBlock || block == guard
                || !region.Add(block) || block.Successors.Count != 1)
                return false;

            if (!ClassifyBlock(block, initialisedFlagTest, metadataFlag, defs, ref sawMetadataInit, ref sawClassInit, ref sawFlagStore))
                return false;
        }

        var collected = region;
        // A `.data` flag can guard either a metadata initializer or a class initializer; both are
        // one-time initialisers, and the flag store the region performs is the proof it only runs
        // once. Without a flag, only the class-init form is recognised.
        var recognised = sawClassInit || metadataFlag != null && sawMetadataInit;
        return recognised && (metadataFlag == null || sawFlagStore)
               && collected.All(block => block.Predecessors.All(predecessor => predecessor == guard || collected.Contains(predecessor)));
    }

    // A region block is acceptable only if every instruction is intra-region control flow, an init
    // call, the flag store, or otherwise side-effect-free (writes a local, not memory). A managed call
    // or any other store would have an effect we cannot silently drop, so it disqualifies the region.
    private static bool ClassifyBlock(Block block, bool initialisedFlagTest, MemoryOperand? metadataFlag,
        Dictionary<LocalVariable, Instruction> defs, ref bool sawMetadataInit, ref bool sawClassInit, ref bool sawFlagStore,
        bool allowReturn = false)
    {
        foreach (var instruction in block.Instructions)
        {
            switch (instruction.OpCode)
            {
                case OpCode.Jump:
                case OpCode.Return when allowReturn && instruction == block.Instructions[^1]:
                    break;

                // Behind an initialized_and_no_error test the callee is the class initializer, even if we didn't resolve it.
                // If we didn't, that's fine, just skip.
                case OpCode.Call or OpCode.CallVoid when initialisedFlagTest:
                    sawClassInit = true;
                    break;

                case OpCode.Call or OpCode.CallVoid:
                    if (instruction.Operands is not [StringLiteral { Value: var name }, ..])
                    {
                        // The compiler batches the initializers of every generic method a body
                        // uses behind one .data flag. The helpers are internal and stay
                        // unresolved, but the flag guard plus a metadata handle argument is
                        // already proof that the region only initializes metadata.
                        if (metadataFlag == null || !InitializesMetadataHandle(instruction, defs))
                            return false;
                        sawMetadataInit = true;
                        break;
                    }

                    if (name is InitializeRuntimeMetadata or InitializeMethod)
                        sawMetadataInit = true;
                    else if (name is ClassInitExport or ClassInitActual or ClassInitCodegen)
                        sawClassInit = true;
                    else
                        return false;

                    break;

                case OpCode.Move when metadataFlag is { } flag
                    && instruction.Operands is [MemoryOperand destination, var value] && destination.Equals(flag)
                    && IsOne(ExactTypeCastRecovery.ChaseMoves(value, defs) ?? value):
                    sawFlagStore = true;
                    break;

                // x64's lock or [rsp], 0 serializes metadata initialization. The lifted stack SSA
                // versions differ, but it only reads and writes the same slot without changing it.
                case OpCode.Or when metadataFlag != null && IsStackBarrier(instruction, defs):
                    sawMetadataInit = true;
                    break;

                case OpCode.Move when metadataFlag != null && instruction.Operands is [LocalVariable, var source]
                    && ExactTypeCastRecovery.ChaseMoves(source, defs) is StringLiteral or TypeAnalysisContext:
                    sawMetadataInit = true;
                    break;

                default:
                    if (!IsSideEffectFree(instruction))
                        return false;
                    break;
            }
        }

        return true;
    }

    // A shared metadata initializer receives the runtime handle whose metadata it populates: the
    // Il2CppClass* of a type or the MethodInfo* of a generic instantiation.
    private static bool InitializesMetadataHandle(Instruction call, Dictionary<LocalVariable, Instruction> defs)
    {
        if (call.Operands[0] is not Immediate)
            return false;

        var first = call.OpCode == OpCode.CallVoid ? 1 : 2;
        for (var i = first; i < call.Operands.Count; i++)
            if (ExactTypeCastRecovery.ChaseMoves(call.Operands[i], defs) is RuntimeClassTypeAnalysisContext or RuntimeMethodInfoAnalysisContext)
                return true;

        return false;
    }

    private static bool IsStackBarrier(Instruction instruction, Dictionary<LocalVariable, Instruction> defs)
    {
        if (instruction.OpCode != OpCode.Or || instruction.Operands is not [var write, var read, var mask]
            || ExactTypeCastRecovery.ChaseMoves(mask, defs) is not Immediate { Value: 0 })
            return false;

        return write switch
        {
            LocalVariable slot when read is LocalVariable source
                => slot.Register.Copy() == source.Register.Copy() && slot.Register.Name.StartsWith("stack_", System.StringComparison.Ordinal),
            MemoryOperand { Index: null, Scale: 0, Base: LocalVariable { Register.Name: "rsp" or "esp" } } memory => memory.Equals(read),
            _ => false,
        };
    }

    // True for instructions that only compute a value into a local (or do nothing). A store - any
    // instruction whose destination operand is a memory or field reference rather than a local - is
    // excluded, as is anything that transfers control or merges values (phi/return/indirect).
    private static bool IsSideEffectFree(Instruction instruction) =>
        instruction.OpCode switch
        {
            OpCode.Nop => true,
            OpCode.Move or OpCode.Add or OpCode.Subtract or OpCode.Multiply
                or OpCode.Divide or OpCode.DivideUnsigned or OpCode.Modulo or OpCode.ModuloUnsigned
                or OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.ShiftRightUnsigned
                or OpCode.And or OpCode.Or or OpCode.Xor
                or OpCode.Not or OpCode.BitwiseNot or OpCode.Negate
                => instruction.Operands is [LocalVariable, ..],
            _ when instruction.OpCode.IsComparison()
                => instruction.Operands is [LocalVariable, ..],
            _ => false,
        };

    internal static void Excise(ISILControlFlowGraph cfg, Block guard, Block initEntry, Block merge, HashSet<Block> region)
    {
        // 1. Repair the merge's phis: drop the inputs from the region's back-edges.
        for (var i = merge.Predecessors.Count - 1; i >= 0; i--)
        {
            if (!region.Contains(merge.Predecessors[i]))
                continue;

            foreach (var phi in merge.Instructions)
                if (phi.OpCode == OpCode.Phi && 1 + i < phi.Operands.Count)
                    phi.RemoveOperandAt(1 + i);

            merge.Predecessors.RemoveAt(i);
        }

        // 2. Fold the guard so it goes straight to the merge.
        guard.Successors.Remove(initEntry);
        initEntry.Predecessors.Remove(guard);

        var terminator = guard.Instructions[^1];
        terminator.OpCode = OpCode.Jump;
        terminator.SetOperands(merge);
        guard.CalculateBlockType();

        // 3. Delete the region. 
        foreach (var block in region)
        {
            foreach (var successor in block.Successors)
                successor.Predecessors.Remove(block);
            foreach (var predecessor in block.Predecessors)
                predecessor.Successors.Remove(block);

            block.Successors.Clear();
            block.Predecessors.Clear();
            cfg.Blocks.Remove(block);
        }
    }
}
