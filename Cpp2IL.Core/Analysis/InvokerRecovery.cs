using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Extensions;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Iced.Intel;
using LibCpp2IL.PE;
using IcedReg = Iced.Intel.Register;
using Instruction = Cpp2IL.Core.ISIL.Instruction;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// Recovers IL2CPP compiler-generated virtual/interface invoker wrappers and shared array/List&lt;T&gt;
/// element helpers while unresolved calls still carry their raw SSA register layout.
/// </summary>
public static class InvokerRecovery
{
    private enum WrapperKind
    {
        None,
        VirtInvoker,
        VirtSlotInvoker,
        HiddenBufferVirtInvoker,
        InterfaceInvoker,
        HiddenBufferInterfaceInvoker,
        SzArrayRefSet,
        ListRefGetItem,
        ListRefAdd,
    }

    private static readonly ConcurrentDictionary<ApplicationAnalysisContext, ConcurrentDictionary<ulong, WrapperKind>> Cache = new();
    private static readonly ConcurrentDictionary<ApplicationAnalysisContext, ConcurrentDictionary<ulong, MethodAnalysisContext?>> HiddenInterfaceInvokers = new();

    public static bool Run(MethodAnalysisContext method) =>
        Run(method, MetadataResolver.GetSsaDefinitions(method.ControlFlowGraph!), late: false);

    /// <summary>
    /// Second pass once the type fixpoint has finished. A wrapper's receiver, interface or array
    /// type is often only known by then, and SSA is gone, so only locals with a single remaining
    /// definition are trusted to still name a value.
    /// </summary>
    internal static bool RunAfterTypesSettled(MethodAnalysisContext method) =>
        Run(method, MetadataResolver.GetSingleDefinitions(method.ControlFlowGraph!), late: true);

    private static bool Run(MethodAnalysisContext method, Dictionary<LocalVariable, Instruction> defs, bool late)
    {
        var app = method.AppContext;
        if (app.Binary is not PE || app.Binary.PointerSizeBytes != 8 || app.InstructionSet is not X86InstructionSet)
            return false;

        var callingConventions = app.InstructionSet.CallingConventionResolver;
        if (callingConventions == null)
            return false;

        var cfg = method.ControlFlowGraph!;

        var changed = false;

        foreach (var instruction in cfg.Instructions.ToArray())
        {
            if (!instruction.IsCall || instruction.Operands[0] is not Immediate target)
                continue;

            if (!callingConventions.HasRawArgumentLayout(instruction, app))
                continue;

            if (late && MetadataResolver.ResolveEmbeddedMethodInfoCall(method, instruction))
            {
                changed = true;
                continue;
            }

            var kind = Classify(app, target.UnsignedValue);
            if (kind == WrapperKind.None)
                continue;

            switch (kind)
            {
                case WrapperKind.VirtInvoker:
                case WrapperKind.HiddenBufferVirtInvoker:
                    var hiddenBuffer = kind == WrapperKind.HiddenBufferVirtInvoker;
                    changed |= TryRecoverVirtInvoker(instruction, defs, callingConventions, hiddenBuffer)
                        || TryRecoverTailPhiInvoker(method, cfg, instruction, defs, callingConventions, hiddenBuffer);
                    break;
                case WrapperKind.VirtSlotInvoker:
                    changed |= TryRecoverVirtSlotInvoker(instruction, defs, callingConventions)
                        || late && TrySplitMergedSlotInvoker(cfg, instruction, defs, callingConventions, WrapperKind.VirtSlotInvoker);
                    break;
                case WrapperKind.InterfaceInvoker:
                    changed |= TryRecoverInterfaceInvoker(instruction, defs, callingConventions)
                        || late && TrySplitMergedSlotInvoker(cfg, instruction, defs, callingConventions, WrapperKind.InterfaceInvoker);
                    break;
                case WrapperKind.HiddenBufferInterfaceInvoker:
                    changed |= TryRecoverHiddenBufferInterfaceInvoker(method, cfg, instruction, defs, callingConventions);
                    break;
                case WrapperKind.SzArrayRefSet:
                    changed |= TryRecoverSzArraySet(instruction, defs);
                    break;
                case WrapperKind.ListRefGetItem:
                    changed |= TryRecoverListMethod(instruction, defs, callingConventions, "get_Item");
                    break;
                case WrapperKind.ListRefAdd:
                    changed |= TryRecoverListMethod(instruction, defs, callingConventions, "Add");
                    break;
            }
        }

        return changed;
    }

    private static bool TryRecoverVirtInvoker(Instruction call, Dictionary<LocalVariable, Instruction> defs, BaseCallingConventionResolver cc, bool hasHiddenBuffer)
    {
        var argBase = call.OpCode == OpCode.CallVoid ? 1 : 2;
        // A hidden return buffer comes before the wrapper's MethodInfo, followed by the receiver.
        var resolved = ResolveArgument(defs, call.Operands[argBase + (hasHiddenBuffer ? 1 : 0)]) switch
        {
            RuntimeMethodInfoAnalysisContext { RepresentedMethod: var m } => m,
            LocalVariable { Type: RuntimeMethodInfoAnalysisContext { RepresentedMethod: var m } } => m,
            _ => null,
        };
        if (resolved is not { IsVirtual: true, IsStatic: false } || cc.ReturnsViaHiddenBuffer(resolved) != hasHiddenBuffer)
            return false;

        return RewriteWrapper(call, resolved, cc, prefixSlots: 1, isVirtual: true);
    }

    private static bool TryRecoverTailPhiInvoker(MethodAnalysisContext method, ISILControlFlowGraph cfg,
        Instruction call, Dictionary<LocalVariable, Instruction> defs, BaseCallingConventionResolver cc, bool hiddenBuffer)
    {
        // A shared tail may select different MethodInfos on different paths. Resolve each whole
        // invocation on its incoming edge so the receiver/arguments stay paired with its method.
        if (hiddenBuffer || call.IsTerminalCall || call.Destination is not LocalVariable result
            || cfg.FindBlockByInstruction(call) is not { Predecessors.Count: > 1 } tail
            || tail.Successors is not [var exit] || exit != cfg.ExitBlock
            || tail.Predecessors.Any(p => p.Successors is not [var next] || next != tail)
            || tail.Predecessors.Any(p => p.Instructions.LastOrDefault() is { IsFallThrough: false, OpCode: not OpCode.Jump })
            || tail.Instructions.Where(i => i.OpCode is not (OpCode.Phi or OpCode.Nop)).ToArray()
                is not [var onlyCall, { OpCode: OpCode.Return, Operands: [LocalVariable returned] }]
            || !ReferenceEquals(onlyCall, call) || !ReferenceEquals(returned, result))
            return false;

        var phis = tail.Instructions.Where(i => i is { OpCode: OpCode.Phi, Destination: LocalVariable })
            .ToDictionary(i => (LocalVariable)i.Destination!, i => i);
        if (call.Operands[2] is not LocalVariable info || !phis.ContainsKey(info)
            || phis.Values.Any(phi => phi.Operands.Count != tail.Predecessors.Count + 1))
            return false;

        var pending = new List<(Block Predecessor, Instruction Call, LocalVariable Result)>();
        for (var index = 0; index < tail.Predecessors.Count; index++)
        {
            var operands = call.Operands.Select(operand =>
                operand is LocalVariable local && phis.TryGetValue(local, out var phi) ? phi.Operands[index + 1] : operand).ToList();
            var edgeResult = new LocalVariable($"tailCall_{method.Locals.Count + index}", result.Register, method.ReturnType);
            operands[1] = edgeResult;

            var edgeCall = new Instruction(-1, OpCode.Call, operands);
            if (!TryRecoverVirtInvoker(edgeCall, defs, cc, hasHiddenBuffer: false)
                || edgeCall.Operands[0] is not MethodAnalysisContext target
                || target.IsVoid || !ReferenceEquals(target.ReturnType, method.ReturnType))
                return false;

            pending.Add((tail.Predecessors[index], edgeCall, edgeResult));
        }

        foreach (var (predecessor, edgeCall, edgeResult) in pending)
        {
            if (predecessor.Instructions.LastOrDefault()?.OpCode == OpCode.Jump)
                predecessor.Instructions.RemoveAt(predecessor.Instructions.Count - 1);
            predecessor.AddInstruction(edgeCall);
            predecessor.AddInstruction(new Instruction(-1, OpCode.Return, edgeResult));
            predecessor.Successors[0] = exit;
            exit.Predecessors.Add(predecessor);
            predecessor.CalculateBlockType();
            method.Locals.Add(edgeResult);
        }
        exit.Predecessors.Remove(tail);
        cfg.Blocks.Remove(tail);
        return true;
    }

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

    private static bool TryRecoverSzArraySet(Instruction call, Dictionary<LocalVariable, Instruction> defs)
    {
        var argBase = call.OpCode == OpCode.CallVoid ? 1 : 2;
        if (call.Operands[argBase] is not LocalVariable array
            || (MetadataResolver.ChaseCopies(defs, array) as LocalVariable ?? array) is not { } source
            || ResolveArrayType(array, source, call.Operands[argBase + 2], defs) is not { ElementType.IsValueType: false } arrayType)
            return false;

        array.Type = arrayType;
        source.Type = arrayType;
        var index = call.Operands[argBase + 1];
        if (ResolveArgument(defs, index) is Immediate constantIndex)
            index = constantIndex;
        var value = call.Operands[argBase + 2];

        // Keep the base and index visible to SSA rewriting. ArrayRecovery will emit the managed
        // array store (including its bounds check) when it lifts other inline element accesses.
        call.OpCode = OpCode.Move;
        call.SetOperands(new ISIL.MemoryOperand(array, index, addend: 0x20, scale: 8), value);
        return true;
    }

    private static SzArrayTypeAnalysisContext? ResolveArrayType(LocalVariable array, LocalVariable source, IOperand value,
        Dictionary<LocalVariable, Instruction> defs)
    {
        if (source.Type is SzArrayTypeAnalysisContext sourceType)
            return sourceType;
        if (array.Type is SzArrayTypeAnalysisContext arrayType)
            return arrayType;

        // The stored element is often a value read out of the very same array, and that read
        // already names the array's type.
        if (MetadataResolver.ChaseCopies(defs, value) is LocalVariable element
            && defs.TryGetValue(element, out var load)
            && load is { OpCode: OpCode.Move, Operands: [_, ISIL.MemoryOperand { Base: LocalVariable { Type: SzArrayTypeAnalysisContext readArray },
                Addend: 0x20, Scale: 8 }] })
            return readArray;

        // ArrayRecovery lifts allocations after SSA is gone. Read the allocator's known klass
        // now when local type inference has only inferred System.Object or nothing yet.
        if (!defs.TryGetValue(source, out var definition)
            || definition is not { OpCode: OpCode.Call, Operands: [StringLiteral { Value: "SzArrayNew" or
                "il2cpp_array_new_specific" or "il2cpp_vm_array_new_specific" }, _, var klass, ..] })
            return null;

        return ResolveArgument(defs, klass) switch
        {
            SzArrayTypeAnalysisContext allocated => allocated,
            RuntimeClassTypeAnalysisContext { RepresentedType: SzArrayTypeAnalysisContext allocated } => allocated,
            LocalVariable { Type: RuntimeClassTypeAnalysisContext { RepresentedType: SzArrayTypeAnalysisContext allocated } } => allocated,
            _ => null,
        };
    }

    // The slot-only virtual invoker indexes the receiver's vtable directly, so the slot names the
    // method without a MethodInfo argument. It passes no parameters, so the callee is
    // parameterless; a struct return too large for a register would need a buffer it never passes.
    private static bool TryRecoverVirtSlotInvoker(Instruction call, Dictionary<LocalVariable, Instruction> defs,
        BaseCallingConventionResolver cc)
    {
        var argBase = call.OpCode == OpCode.CallVoid ? 1 : 2;
        if (call.Operands.Count <= argBase + 1
            || ResolveArgument(defs, call.Operands[argBase]) is not Immediate { Value: >= 0 and <= ushort.MaxValue } slot
            || ReceiverType(defs, call.Operands[argBase + 1]) is not { } receiverType)
            return false;

        var resolved = MetadataResolver.ResolveVirtualSlot(receiverType, (int)slot.Value);
        if (resolved is not { IsStatic: false, Parameters.Count: 0 } || cc.ReturnsViaHiddenBuffer(resolved))
            return false;

        return RewriteWrapper(call, resolved, cc, prefixSlots: 1, isVirtual: true);
    }

    private static TypeAnalysisContext? ReceiverType(Dictionary<LocalVariable, Instruction> defs, IOperand operand) => operand switch
    {
        LocalVariable local => (MetadataResolver.ChaseCopies(defs, local) as LocalVariable ?? local).Type,
        // A field already names its value, which is enough to pick the vtable.
        ISIL.FieldReference { Field.FieldType.IsValueType: false } field => field.Field.FieldType,
        _ => null,
    };

    private static bool TryRecoverListMethod(Instruction call, Dictionary<LocalVariable, Instruction> defs, BaseCallingConventionResolver cc, string name)
    {
        var argBase = call.OpCode == OpCode.CallVoid ? 1 : 2;
        if (call.Operands[argBase] is not LocalVariable receiver
            || (receiver.Type ?? (MetadataResolver.ChaseCopies(defs, receiver) as LocalVariable)?.Type)
                is not GenericInstanceTypeAnalysisContext { GenericType.FullName: "System.Collections.Generic.List`1" } listType
            || listType.GenericArguments is not [_])
            return false;

        var matches = listType.GenericType.Methods.Where(m => m.Name == name && m.Parameters.Count == 1).ToList();
        if (matches is not [{ } baseMethod])
            return false;

        var resolved = new ConcreteGenericMethodAnalysisContext(baseMethod, listType.GenericArguments, []);
        return RewriteWrapper(call, resolved, cc, prefixSlots: 0, isVirtual: false);
    }

    private static bool RewriteWrapper(Instruction call, MethodAnalysisContext resolved, BaseCallingConventionResolver cc, int prefixSlots, bool isVirtual)
    {
        if ((!resolved.IsVoid && call.OpCode == OpCode.CallVoid) || !call.TrySelectFloatingCallResult(resolved, validateOnly: true))
            return false;

        // RemapWrapperArguments skips both the wrapper's prefix and the hidden return buffer.
        if (!cc.RemapWrapperArguments(call, resolved, prefixSlots))
            return false;

        call.TrySelectFloatingCallResult(resolved);

        if (resolved.IsVoid && call.OpCode == OpCode.Call)
        {
            call.RemoveOperandAt(1);
            call.OpCode = OpCode.CallVoid;
        }
        call.SetOperand(0, resolved);
        call.IsVirtualCall = isVirtual;
        return true;
    }

    private static IOperand? ResolveArgument(Dictionary<LocalVariable, Instruction> defs, IOperand operand)
    {
        // A typed copy may know more than the original local; keep it when it names metadata.
        if (operand is LocalVariable { Type: RuntimeMethodInfoAnalysisContext or RuntimeClassTypeAnalysisContext })
            return operand;

        return ReachingValue(defs, operand, []) ?? MetadataResolver.ChaseCopies(defs, operand);
    }

    // A register the lifter re-uses for the wrapper's prefix can reach the call as an SSA phi.
    // When every incoming arm names the same value, that value is what the call receives.
    private static IOperand? ReachingValue(Dictionary<LocalVariable, Instruction> defs, IOperand operand,
        HashSet<LocalVariable> active)
    {
        if (MetadataResolver.ChaseCopies(defs, operand) is not LocalVariable local || !defs.TryGetValue(local, out var definition))
            return operand is LocalVariable or Immediate or TypeAnalysisContext ? operand : null;

        if (!active.Add(local))
            return null;

        IOperand? resolved = definition switch
        {
            { OpCode: OpCode.Move, Operands: [_, Immediate or TypeAnalysisContext] } => definition.Operands[1],
            { OpCode: OpCode.Phi, Operands: [_, ..] } => AgreedPhiInput(defs, definition, active),
            _ => null,
        };

        active.Remove(local);
        return resolved;
    }

    private static IOperand? AgreedPhiInput(Dictionary<LocalVariable, Instruction> defs, Instruction phi,
        HashSet<LocalVariable> active)
    {
        IOperand? agreed = null;
        for (var i = 1; i < phi.Operands.Count; i++)
        {
            if (ReachingValue(defs, phi.Operands[i], active) is not { } input)
                return null;
            if (agreed == null)
                agreed = input;
            else if (!agreed.Equals(input))
                return null;
        }

        return agreed;
    }

    private static WrapperKind Classify(ApplicationAnalysisContext app, ulong va)
    {
        var map = Cache.GetOrAdd(app, _ => new ConcurrentDictionary<ulong, WrapperKind>());
        return map.GetOrAdd(va, addr => ClassifyUncached(app, addr));
    }

    private static WrapperKind ClassifyUncached(ApplicationAnalysisContext app, ulong va)
    {
        var insns = X86Utils.GetMethodBodyAtVirtAddressNew(va, false, app);
        if (insns.Count is < 4 or > 80)
            return WrapperKind.None;

        var methodInfoRegister = IcedReg.None;
        var hasGenericFlag53 = false;
        var hasInvoker40Load = false;
        var hasGenericDispatch = false;
        var hasInterfaceOffsets = false;
        var hasInterfaceCount = false;
        var hasVtableAdd = false;
        var hasShift4 = false;
        var hasInterfaceDispatch = false;
        var hasArrayLenCmp = false;
        var hasListItemsLoad = false;
        var listItemsRegister = IcedReg.None;
        var hasListCapacityCmp = false;
        var hasListVersionInc = false;
        var hasListSizeLoad = false;
        var hasListSizeStore = false;
        var hasArrayRefLoadToRax = false;
        var hasRet = false;

        foreach (var i in insns)
        {
            if (i.Mnemonic == Mnemonic.Ret)
                hasRet = true;

            if (i.Mnemonic is Mnemonic.Call or Mnemonic.Jmp)
            {
                var registerTarget = i.Op0Kind == OpKind.Register;
                var invokeData = i.Op0Kind == OpKind.Memory && i.MemoryBase == IcedReg.RAX && i.MemoryIndex == IcedReg.None;
                hasGenericDispatch |= registerTarget || invokeData && i.MemoryDisplacement64 == 8;
                hasInterfaceDispatch |= registerTarget || invokeData && i.MemoryDisplacement64 == 0;
            }

            if (i.Mnemonic == Mnemonic.Movzx && i.Op1Kind == OpKind.Memory
                && i.MemoryBase is IcedReg.RCX or IcedReg.RDX && i.MemoryDisplacement64 == 0x50)
                methodInfoRegister = i.MemoryBase;

            if (i.Mnemonic == Mnemonic.Test && i.Op0Kind == OpKind.Memory
                && i.MemoryDisplacement64 == 0x53 && i.Op1Kind == OpKind.Immediate8 && i.Immediate8 == 2)
                hasGenericFlag53 = true;

            if (i.Mnemonic == Mnemonic.Mov && i.Op1Kind == OpKind.Memory
                && methodInfoRegister != IcedReg.None && i.MemoryBase == methodInfoRegister && i.MemoryDisplacement64 == 0x40)
                hasInvoker40Load = true;

            if (i.Op1Kind == OpKind.Memory && i.MemoryDisplacement64 == 0xB0)
                hasInterfaceOffsets = true;

            if (i.Mnemonic == Mnemonic.Movzx && i.Op1Kind == OpKind.Memory
                && i.MemoryDisplacement64 is 0x12A or 0x12E)
                hasInterfaceCount = true;

            if (i.Mnemonic == Mnemonic.Shl && i.Op1Kind == OpKind.Immediate8 && i.Immediate8 == 4)
                hasShift4 = true;

            if (i.Mnemonic == Mnemonic.Add && i.Op1Kind.IsImmediate() && i.GetImmediate(1) is 0x138 or 0x128)
                hasVtableAdd = true;

            if (i.Mnemonic == Mnemonic.Cmp && i.MemoryBase == IcedReg.RCX && i.MemoryDisplacement64 == 0x18)
                hasArrayLenCmp = true;

            if (i.Mnemonic == Mnemonic.Mov && i.Op0Kind == OpKind.Register && i.Op1Kind == OpKind.Memory
                && i.MemoryBase == IcedReg.RCX && i.MemoryDisplacement64 == 0x10)
            {
                listItemsRegister = i.Op0Register;
                hasListItemsLoad |= i.Op0Register == IcedReg.RCX;
            }

            if (i.Mnemonic == Mnemonic.Cmp && listItemsRegister != IcedReg.None
                && i.MemoryBase == listItemsRegister && i.MemoryDisplacement64 == 0x18)
                hasListCapacityCmp = true;

            if (i.Mnemonic == Mnemonic.Inc && i.Op0Kind == OpKind.Memory
                && i.MemoryBase == IcedReg.RCX && i.MemoryDisplacement64 == 0x1C)
                hasListVersionInc = true;

            if (i.Mnemonic is Mnemonic.Mov or Mnemonic.Movsxd && i.Op1Kind == OpKind.Memory
                && i.MemoryBase == IcedReg.RCX && i.MemoryDisplacement64 == 0x18)
                hasListSizeLoad = true;

            if (i.Mnemonic == Mnemonic.Mov && i.Op0Kind == OpKind.Memory
                && i.MemoryBase == IcedReg.RCX && i.MemoryDisplacement64 == 0x18)
                hasListSizeStore = true;

            if (i.Mnemonic == Mnemonic.Mov && i.Op0Register == IcedReg.RAX && i.Op1Kind == OpKind.Memory
                && i.MemoryBase == IcedReg.RCX && i.MemoryIndexScale == 8 && i.MemoryDisplacement64 == 0x20)
                hasArrayRefLoadToRax = true;
        }

        if (methodInfoRegister != IcedReg.None && hasGenericFlag53 && hasInvoker40Load && hasGenericDispatch)
            return methodInfoRegister == IcedReg.RDX ? WrapperKind.HiddenBufferVirtInvoker : WrapperKind.VirtInvoker;

        if (hasInterfaceOffsets && hasInterfaceCount && hasShift4 && hasVtableAdd && hasInterfaceDispatch)
            return IsHiddenBufferInterfaceInvoker(insns) ? WrapperKind.HiddenBufferInterfaceInvoker : WrapperKind.InterfaceInvoker;

        if (IsVirtSlotInvoker(insns))
            return WrapperKind.VirtSlotInvoker;

        if (IsSzArrayRefSet(insns))
            return WrapperKind.SzArrayRefSet;

        if (hasArrayLenCmp && hasListItemsLoad && hasArrayRefLoadToRax && hasRet)
            return WrapperKind.ListRefGetItem;

        if (hasListVersionInc && hasListSizeLoad && !hasArrayLenCmp)
        {
            if (hasRet)
                return WrapperKind.ListRefAdd;

            if (hasListCapacityCmp && hasListSizeStore)
            {
                var tailTargets = insns.Where(i => i.Mnemonic == Mnemonic.Jmp && i.Op0Kind == OpKind.NearBranch64
                                                  && (i.NearBranchTarget < va || i.NearBranchTarget >= insns[^1].NextIP))
                    .Select(i => i.NearBranchTarget).ToList();
                if (tailTargets.Count == 2 && tailTargets.All(t => t != va)
                    && tailTargets.Any(t => app.MethodsByAddress.TryGetValue(t, out var methods)
                        && methods.Any(m => m.Name == "AddWithResize" && m.DeclaringType is
                            GenericInstanceTypeAnalysisContext { GenericType.FullName: "System.Collections.Generic.List`1" }))
                    && tailTargets.Any(t => IsSzArrayRefSet(X86Utils.GetMethodBodyAtVirtAddressNew(t, false, app))))
                    return WrapperKind.ListRefAdd;
            }
        }

        return WrapperKind.None;
    }

    // VirtActionInvoker0::Invoke(uint16_t slot, Il2CppObject* obj) indexes
    // obj->klass->vtable[slot] without any MethodInfo argument.
    private static bool IsVirtSlotInvoker(InstructionList instructions) =>
        instructions.Count <= 12
        && instructions.Count(i => i.Mnemonic == Mnemonic.Jmp && i.Op0Kind == OpKind.Register) == 1
        && instructions.Count(i => i is { Mnemonic: Mnemonic.Mov, Op1Kind: OpKind.Memory, MemoryIndexScale: 8,
            MemoryDisplacement64: 0x138 or 0x140 }) == 2
        && instructions.Any(i => i is { Mnemonic: Mnemonic.Movzx, Op1Kind: OpKind.Register, Op1Register: IcedReg.CX });

    // The hidden-buffer interface invoker copies the callee's result out of its own buffer, and
    // takes its slot from the class's interface table rather than from a register argument.
    private static bool IsHiddenBufferInterfaceInvoker(InstructionList instructions) =>
        instructions.Any(i => i.Mnemonic == Mnemonic.Movups && i.Op0Kind == OpKind.Memory && i.Op1Kind == OpKind.Register)
        && !instructions.Any(i => i is { Mnemonic: Mnemonic.Movzx, Op1Kind: OpKind.Register, Op1Register: IcedReg.CX });

    private static bool IsSzArrayRefSet(InstructionList instructions) =>
        instructions.Any(i => i.Mnemonic == Mnemonic.Cmp && i.MemoryBase == IcedReg.RCX
            && i.MemoryDisplacement64 == 0x18 && i.Op0Register == IcedReg.EDX)
        && instructions.Any(i => i.Mnemonic == Mnemonic.Mov && i.Op0Kind == OpKind.Memory
            && i.MemoryBase == IcedReg.RCX && i.MemoryIndex == IcedReg.RDX && i.MemoryIndexScale == 8
            && i.MemoryDisplacement64 == 0x20 && i.Op1Register == IcedReg.R8)
        && instructions.Any(i => i.Mnemonic == Mnemonic.Ret);
}
