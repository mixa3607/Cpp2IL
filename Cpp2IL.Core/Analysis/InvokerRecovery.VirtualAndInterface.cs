using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Iced.Intel;
using Instruction = Cpp2IL.Core.ISIL.Instruction;

namespace Cpp2IL.Core.Analysis;

public static partial class InvokerRecovery
{
    private static readonly ConcurrentDictionary<ApplicationAnalysisContext, ConcurrentDictionary<ulong, MethodAnalysisContext?>> HiddenInterfaceInvokers = new();

    private static bool TryRecoverInterfaceInvoker(
        Instruction call,
        Dictionary<LocalVariable, Instruction> defs,
        BaseCallingConventionResolver cc)
    {
        var argBase = call.OpCode == OpCode.CallVoid ? 1 : 2;
        if (ResolveArgument(defs, call.Operands[argBase]) is not Immediate { Value: >= 0 and <= ushort.MaxValue } slotImm)
            return false;

        var iface = ResolveArgument(defs, call.Operands[argBase + 1]) switch
        {
            RuntimeClassTypeAnalysisContext { RepresentedType: var t } => t,
            LocalVariable { Type: RuntimeClassTypeAnalysisContext { RepresentedType: var t } } => t,
            TypeAnalysisContext t => t,
            _ => null,
        };

        if (iface == null || !(iface.IsInterface || iface is GenericInstanceTypeAnalysisContext { GenericType.IsInterface: true }))
            return false;

        var resolved = InterfaceDispatchRecovery.ResolveInterfaceSlot(iface, (int)slotImm.Value);
        if (resolved == null || resolved.IsStatic || cc.ReturnsViaHiddenBuffer(resolved))
            return false;

        // Remapping rejects methods whose receiver and arguments do not fit after the slot and klass.
        return RewriteWrapper(call, resolved, cc, prefixSlots: 2, isVirtual: true);
    }

    /// <summary>
    /// <c>InterfaceFuncInvoker0&lt;T&gt;::Invoke(retBuffer, obj)</c> for a T too large to return in
    /// registers. The interface and slot are compiled into the wrapper rather than passed, so the
    /// callee is read from its body; the caller's buffer is the first argument and the object the
    /// fourth, after two unused prefix slots.
    /// </summary>
    private static bool TryRecoverHiddenBufferInterfaceInvoker(MethodAnalysisContext method, ISILControlFlowGraph cfg,
        Instruction call, Dictionary<LocalVariable, Instruction> defs, BaseCallingConventionResolver cc)
    {
        var argBase = call.OpCode == OpCode.CallVoid ? 1 : 2;
        if (call.OpCode != OpCode.Call || call.Operands.Count < argBase + 4
            || call.Operands[0] is not Immediate target || call.Destination is not LocalVariable echoed
            || call.Operands[argBase + 3] is not LocalVariable
            || ResolveHiddenBufferInterfaceInvoker(method.AppContext, target.UnsignedValue) is not { } resolved
            || !cc.ReturnsViaHiddenBuffer(resolved)
            || !IsReturnBufferAddress(defs, call.Operands[argBase]))
            return false;

        // The struct the callee wrote replaces the address the native return echoed. Only fold the
        // reads if the echoed pointer is used for nothing else.
        var returnSize = GenericInstanceFieldLayout.ValueTypeSize(resolved.ReturnType,
            method.AppContext.Binary.PointerSizeBytes);
        var reads = new List<(Instruction Instruction, int Index, int Addend, bool Whole)>();
        foreach (var instruction in cfg.Instructions)
        {
            for (var index = 0; index < instruction.Operands.Count; index++)
            {
                if (instruction == call && index <= argBase + 3)
                    continue;

                switch (instruction.Operands[index])
                {
                    case ISIL.MemoryOperand { Base: LocalVariable baseLocal, Index: null } memory when baseLocal == echoed:
                        // A read that covers the whole returned struct is the struct, not its
                        // leading field: the 16-byte SIMD load of a KeyValuePair is what the
                        // packed-slice extraction slices, and naming .key would destroy its type.
                        var whole = memory.Addend == 0 && returnSize > 0
                            && MetadataResolver.NativeAccessWidth(method, instruction) == returnSize;
                        if (!whole && MetadataResolver.FindFieldChain(resolved.ReturnType, false, memory.Addend) is not { })
                            return false;
                        reads.Add((instruction, index, (int)memory.Addend, whole));
                        break;
                    case LocalVariable used when used == echoed:
                        return false;
                }
            }
        }

        if (reads.Count == 0)
            return false;

        // The native buffer is stack storage the lifter also used for unrelated values, so give the
        // returned struct a local of its own instead of retyping that slot.
        var name = $"hiddenBuffer{method.Locals.Count}";
        var buffer = new LocalVariable(name, new ISIL.Register(null, name), resolved.ReturnType);
        method.Locals.Add(buffer);

        call.Destination = buffer;
        foreach (var (instruction, index, addend, whole) in reads)
            instruction.SetOperand(index, whole
                ? buffer
                : new FieldReference(MetadataResolver.FindFieldChain(resolved.ReturnType, false, addend)!, buffer, addend));

        return RewriteWrapper(call, resolved, cc, prefixSlots: 2, isVirtual: true);
    }

    private static MethodAnalysisContext? ResolveHiddenBufferInterfaceInvoker(ApplicationAnalysisContext app, ulong address)
    {
        var cache = HiddenInterfaceInvokers.GetOrAdd(app, _ => new ConcurrentDictionary<ulong, MethodAnalysisContext?>());
        return cache.GetOrAdd(address, candidate => ReadHiddenBufferInterfaceInvoker(app, candidate));
    }

    private static MethodAnalysisContext? ReadHiddenBufferInterfaceInvoker(ApplicationAnalysisContext app, ulong address)
    {
        var insns = X86Utils.GetMethodBodyAtVirtAddressNew(address, false, app);
        if (insns.Count is < 8 or > 80)
            return null;

        var typeInfo = insns.FirstOrDefault(i => i.Mnemonic == Mnemonic.Mov && i.Op0Kind == OpKind.Register
            && i.Op1Kind == OpKind.Memory && i.IsIPRelativeMemoryOperand);
        if (!typeInfo.IsIPRelativeMemoryOperand
            || app.LibCpp2IlContext.GetTypeGlobalByAddress(typeInfo.IPRelativeMemoryAddress) is not { } typeGlobal
            || app.ResolveIl2CppType(typeGlobal) is not { } declaringInterface
            || !(declaringInterface.IsInterface
                || declaringInterface is GenericInstanceTypeAnalysisContext { GenericType.IsInterface: true }))
            return null;

        // The interface's vtable index is its offset in the receiver's class plus the constant
        // slot the wrapper was generated for; only a slot other than the first is added.
        var slot = 0;
        for (var i = 0; i < insns.Count - 1; i++)
        {
            var index = insns[i];
            if (index.Mnemonic != Mnemonic.Movsxd || index.Op1Kind != OpKind.Memory || index.MemoryIndexScale != 8)
                continue;

            var add = insns[i + 1];
            if (add.Mnemonic == Mnemonic.Add && add.Op0Kind == OpKind.Register
                && add.Op1Kind is OpKind.Immediate8 or OpKind.Immediate32)
                slot = (int)add.GetImmediate(1);
            break;
        }

        var resolved = InterfaceDispatchRecovery.ResolveInterfaceSlot(declaringInterface, slot);
        return resolved is { IsStatic: false, Parameters.Count: 0, ReturnType.IsValueType: true } ? resolved : null;
    }

    // A hidden return buffer is the address of stack storage, passed directly or through a carrier.
    private static bool IsReturnBufferAddress(Dictionary<LocalVariable, Instruction> defs, IOperand operand) => operand switch
    {
        AddressOf { Target: LocalVariable } => true,
        LocalVariable carrier when defs.TryGetValue(carrier, out var definition)
            && definition is { OpCode: OpCode.Move, Operands: [_, AddressOf { Target: LocalVariable }] } => true,
        _ => false,
    };

    /// <summary>
    /// Branches that only choose which interface or vtable slot to invoke leave one shared call
    /// block receiving the slot through a phi or a merged local. Give every incoming edge its own
    /// call with that edge's constant, so each one names the method it reached.
    /// </summary>
    private static bool TrySplitMergedSlotInvoker(ISILControlFlowGraph cfg, Instruction call,
        Dictionary<LocalVariable, Instruction> defs, BaseCallingConventionResolver cc, WrapperKind kind)
    {
        var argBase = call.OpCode == OpCode.CallVoid ? 1 : 2;
        if (call.OpCode is not (OpCode.Call or OpCode.CallVoid) || call.Operands.Count <= argBase + 1
            || call.Operands[argBase] is not LocalVariable slot
            || cfg.FindBlockByInstruction(call) is not { Predecessors.Count: >= 2 } merge
            // Hoisting the call requires that nothing in the merge block defines what it reads.
            // The merge block opens with the phi nodes and any nops left by earlier lowering, so
            // skip those instead of requiring the call to be the very first instruction.
            || merge.Instructions.SkipWhile(i => i.OpCode is OpCode.Phi or OpCode.Nop)
                .FirstOrDefault() != call)
            return false;

        var pending = new List<(Block Predecessor, Instruction Edge)>();
        foreach (var predecessor in merge.Predecessors)
        {
            if (predecessor.Successors is not [var successor] || successor != merge
                || ReachingConstant(predecessor, slot, 0) is not { } constant)
                return false;

            // The clone reads the same raw argument registers, so has no tracked layout of its own.
            var edge = new Instruction(call.Index, call.OpCode, call.Operands.ToList());
            edge.SetOperand(argBase, new Immediate(constant));
            cc.TrackRawArgumentLayout(edge);

            var resolved = kind == WrapperKind.InterfaceInvoker
                ? TryRecoverInterfaceInvoker(edge, defs, cc)
                : TryRecoverVirtSlotInvoker(edge, defs, cc);
            if (!resolved || edge.Operands[0] is not MethodAnalysisContext)
                return false;

            pending.Add((predecessor, edge));
        }

        foreach (var (predecessor, edge) in pending)
        {
            var index = predecessor.Instructions.Count;
            if (index > 0 && !predecessor.Instructions[index - 1].IsFallThrough)
                index--;
            predecessor.Instructions.Insert(index, edge);
            predecessor.CalculateBlockType();
        }

        call.OpCode = OpCode.Nop;
        call.SetOperands();
        return true;
    }

    // The one constant the slot holds on every way into the block, or null when they disagree.
    private static long? ReachingConstant(Block block, LocalVariable local, int depth)
    {
        if (depth > 16)
            return null;

        for (var i = block.Instructions.Count - 1; i >= 0; i--)
        {
            var instruction = block.Instructions[i];
            if (instruction.Destination is not LocalVariable written || !ReferenceEquals(written, local))
                continue;

            return instruction switch
            {
                { OpCode: OpCode.Move, Operands: [_, Immediate { Value: >= 0 and <= ushort.MaxValue } constant] } => constant.Value,
                { OpCode: OpCode.Move, Operands: [_, LocalVariable copy] } => ReachingConstant(block, copy, depth + 1),
                _ => null,
            };
        }

        if (block.Predecessors.Count == 0)
            return null;

        long? agreed = null;
        foreach (var predecessor in block.Predecessors)
        {
            if (ReachingConstant(predecessor, local, depth + 1) is not { } constant
                || agreed != null && agreed != constant)
                return null;
            agreed = constant;
        }
        return agreed;
    }

    // Recovers il2cpp_codegen_get_interface_method(Il2CppObject* obj, uint16_t slot, Il2CppClass* iface)
    // which returns VirtualInvokeData::method (const MethodInfo*) for delegate construction.
    private static bool TryRecoverGetInterfaceMethod(
        MethodAnalysisContext method,
        Instruction call,
        Dictionary<LocalVariable, Instruction> defs)
    {
        if (call.OpCode != OpCode.Call || call.Operands.Count < 5 || call.Operands[1] is not LocalVariable result)
            return false;

        if (ResolveArgument(defs, call.Operands[3]) is not Immediate { Value: >= 0 and <= ushort.MaxValue } slotImm)
            return false;

        var iface = ResolveArgument(defs, call.Operands[4]) switch
        {
            RuntimeClassTypeAnalysisContext { RepresentedType: var t } => t,
            LocalVariable { Type: RuntimeClassTypeAnalysisContext { RepresentedType: var t } } => t,
            TypeAnalysisContext t => t,
            _ => null,
        };

        if (iface == null || !(iface.IsInterface || iface is GenericInstanceTypeAnalysisContext { GenericType.IsInterface: true }))
            return false;

        if (InterfaceDispatchRecovery.ResolveInterfaceSlot(iface, (int)slotImm.Value) is not { } resolved)
            return false;

        var assembly = resolved.DeclaringType?.DeclaringAssembly ?? method.DeclaringType?.DeclaringAssembly;
        if (assembly == null)
            return false;

        var methodInfo = new RuntimeMethodInfoAnalysisContext(resolved, assembly);
        call.OpCode = OpCode.Move;
        call.SetOperands(result, methodInfo);
        result.Type = methodInfo;
        return true;
    }
}
