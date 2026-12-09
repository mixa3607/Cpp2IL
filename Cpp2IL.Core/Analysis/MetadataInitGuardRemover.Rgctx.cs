using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Iced.Intel;
using LibCpp2IL.PE;
using Instruction = Cpp2IL.Core.ISIL.Instruction;
using MemoryOperand = Cpp2IL.Core.ISIL.MemoryOperand;
using NativeRegister = Iced.Intel.Register;

namespace Cpp2IL.Core.Analysis;

public static partial class MetadataInitGuardRemover
{
    private static readonly ConcurrentDictionary<(ApplicationAnalysisContext App, ulong Address), bool> MethodRgctxInitializerCache = new();

    // Removes the lazy-init guards protecting a generic method's inlined RGCTX metadata lookups.
    public static void RunRgctx(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        var rgctxOffset = Il2CppRuntimeOffsets.MethodInfoRgctxData(method.AppContext);
        // A raw call with stale MethodInfo register operands may already have been
        // mislabeled as a managed generic call by the metadata resolver.
        var originalInitializers = new System.Lazy<HashSet<int>>(() => method.RawBytes.Length == 0 ? []
            : method.AppContext.InstructionSet.GetIsilFromMethod(method)
                .Where(i => i.IsCall && i.Operands[0] is Immediate target && IsMethodRgctxInitializer(method.AppContext, target.UnsignedValue, rgctxOffset))
                .Select(i => i.Index).ToHashSet());

        var changed = true;
        var removedAny = false;
        while (changed)
        {
            changed = false;
            var defs = MetadataResolver.GetSsaDefinitions(cfg);
            foreach (var guard in cfg.Blocks.ToList())
                if (cfg.Blocks.Contains(guard))
                    changed |= TryRemoveRgctxGuard(method.AppContext, cfg, guard, rgctxOffset, defs, originalInitializers);
            removedAny |= changed;
        }

        if (removedAny)
            DeadCodeEliminator.EliminateDeadRegisters(cfg);
    }

    // Detects the IL2CPP runtime helper that lazily initializes MethodInfo::rgctx_data from
    // MethodInfo::genericMethod (double-checked lock reading [rcx+rgctx], reading [reg+genericMethod],
    // calling into metadata cache, and storing back to [reg+rgctx]).
    private static bool IsMethodRgctxInitializer(ApplicationAnalysisContext app, ulong address, long rgctxOffset)
    {
        if (address == 0 || app.Binary is not PE || app.Binary.PointerSizeBytes != 8 || app.InstructionSet is not X86InstructionSet)
            return false;

        return MethodRgctxInitializerCache.GetOrAdd((app, address), key =>
        {
            try
            {
                var insns = NativeHelperRecovery.ReadInstructions(key.App, key.Address, 0xE0);
                if (insns.Count < 10)
                    return false;

                var rgctxDisp = (ulong)rgctxOffset;
                var genericMethodDisp = (ulong)Il2CppRuntimeOffsets.MethodInfoGenericMethod64(key.App);
                var readsInitialRgctx = false;
                var readsGenericMethod = false;
                var writesRgctx = false;
                var hasCall = false;

                foreach (var insn in insns)
                {
                    if (insn.Mnemonic is Mnemonic.Int3 or Mnemonic.INVALID)
                        break;

                    if (insn.Mnemonic == Mnemonic.Call)
                        hasCall = true;

                    if (insn.Mnemonic == Mnemonic.Mov && insn.Op0Kind == OpKind.Register && insn.Op1Kind == OpKind.Memory
                        && insn.MemoryIndex == NativeRegister.None)
                    {
                        if (insn.MemoryBase == NativeRegister.RCX && insn.MemoryDisplacement64 == rgctxDisp)
                            readsInitialRgctx = true;
                        else if (insn.MemoryDisplacement64 == genericMethodDisp)
                            readsGenericMethod = true;
                    }
                    else if (insn.Mnemonic == Mnemonic.Mov && insn.Op0Kind == OpKind.Memory && insn.Op1Kind == OpKind.Register
                             && insn.MemoryIndex == NativeRegister.None && insn.MemoryDisplacement64 == rgctxDisp)
                    {
                        writesRgctx = true;
                    }
                }

                return readsInitialRgctx && readsGenericMethod && writesRgctx && hasCall;
            }
            catch
            {
                return false;
            }
        });
    }

    private static bool TryRemoveRgctxGuard(ApplicationAnalysisContext app, ISILControlFlowGraph cfg, Block guard, long rgctxOffset,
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
                    && (instruction.Operands[0] is Immediate target && IsMethodRgctxInitializer(app, target.UnsignedValue, rgctxOffset)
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
}
