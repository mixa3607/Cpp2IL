using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Extensions;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using LibCpp2IL.PE;
using Instruction = Cpp2IL.Core.ISIL.Instruction;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// Recovers IL2CPP compiler-generated virtual/interface invoker wrappers and shared array/List&lt;T&gt;
/// element helpers while unresolved calls still carry their raw SSA register layout.
/// </summary>
public static partial class InvokerRecovery
{
    private enum WrapperKind
    {
        None,
        VirtInvoker,
        VirtSlotInvoker,
        HiddenBufferVirtInvoker,
        InterfaceInvoker,
        HiddenBufferInterfaceInvoker,
        GetInterfaceMethod,
        SzArrayRefSet,
        ListRefGetItem,
        ListRefAdd,
        OutlinedRefFieldSetter,
    }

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

            if (app.NativeHints?.OutlinedHelpers.TryGetValue(target.UnsignedValue, out var outlinedHint) == true
                && TryRecoverHintedOutlinedHelper(method, cfg, instruction, outlinedHint, defs, callingConventions, late))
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
                case WrapperKind.GetInterfaceMethod:
                    changed |= TryRecoverGetInterfaceMethod(method, instruction, defs);
                    break;
                case WrapperKind.SzArrayRefSet:
                    changed |= TryRecoverSzArraySet(instruction, defs);
                    break;
                case WrapperKind.OutlinedRefFieldSetter:
                    changed |= TryRecoverOutlinedRefFieldSetter(app, cfg, instruction, target.UnsignedValue, defs);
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
}
