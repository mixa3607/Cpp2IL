using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Extensions;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Iced.Intel;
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
        InterfaceActionInvoker0,
        SzArrayRefSet,
        ListRefGetItem,
        ListRefAdd,
    }

    private static readonly ConcurrentDictionary<ApplicationAnalysisContext, ConcurrentDictionary<ulong, WrapperKind>> Cache = new();

    public static bool Run(MethodAnalysisContext method)
    {
        var app = method.AppContext;
        if (app.Binary.PointerSizeBytes != 8 || app.InstructionSet is not X86InstructionSet)
            return false;

        var callingConventions = app.InstructionSet.CallingConventionResolver;
        if (callingConventions == null)
            return false;

        var cfg = method.ControlFlowGraph!;
        var defs = new Dictionary<LocalVariable, Instruction>();
        foreach (var insn in cfg.Instructions)
        {
            if (insn.Destination is LocalVariable dest)
                defs[dest] = insn;
        }

        var changed = false;

        foreach (var instruction in cfg.Instructions)
        {
            if (!instruction.IsCall || instruction.Operands[0] is not Immediate target)
                continue;

            if (!callingConventions.HasRawArgumentLayout(instruction, app))
                continue;

            var kind = Classify(app, target.UnsignedValue);
            if (kind == WrapperKind.None)
                continue;

            switch (kind)
            {
                case WrapperKind.VirtInvoker:
                    changed |= TryRecoverVirtInvoker(instruction, app, callingConventions);
                    break;
                case WrapperKind.InterfaceActionInvoker0:
                    changed |= TryRecoverInterfaceInvoker0(instruction, defs, callingConventions);
                    break;
                case WrapperKind.SzArrayRefSet:
                    changed |= TryRecoverSzArraySet(instruction);
                    break;
                case WrapperKind.ListRefGetItem:
                    changed |= TryRecoverListGetItem(instruction, callingConventions);
                    break;
                case WrapperKind.ListRefAdd:
                    changed |= TryRecoverListAdd(instruction, callingConventions);
                    break;
            }
        }

        return changed;
    }

    private static bool TryRecoverVirtInvoker(Instruction call, ApplicationAnalysisContext app, BaseCallingConventionResolver cc)
    {
        var argBase = call.OpCode == OpCode.CallVoid ? 1 : 2;
        if (call.Operands.Count < argBase + 2)
            return false;

        var resolved = call.Operands[argBase] switch
        {
            RuntimeMethodInfoAnalysisContext { RepresentedMethod: var m } => m,
            LocalVariable { Type: RuntimeMethodInfoAnalysisContext { RepresentedMethod: var m } } => m,
            _ => null,
        };

        if (resolved == null || resolved.IsStatic)
            return false;

        if (BaseCallingConventionResolver.IsFloatingPoint(resolved.ReturnType) || cc.ReturnsViaHiddenBuffer(resolved))
            return false;

        // prefixSlots = 1 (rcx = MethodInfo*), then `this` + parameters must fit in the 4 register slots.
        if (1 + 1 + resolved.Parameters.Count > 4)
            return false;

        if (!cc.RemapWrapperArguments(call, resolved, prefixSlots: 1))
            return false;

        call.SetOperand(0, resolved);
        call.IsVirtualCall = true;
        return true;
    }

    private static bool TryRecoverInterfaceInvoker0(
        Instruction call,
        Dictionary<LocalVariable, Instruction> defs,
        BaseCallingConventionResolver cc)
    {
        var argBase = call.OpCode == OpCode.CallVoid ? 1 : 2;
        if (call.Operands.Count < argBase + 3)
            return false;

        if (ChaseImmediate(defs, call.Operands[argBase]) is not { Value: >= 0 and <= ushort.MaxValue } slotImm)
            return false;

        var iface = call.Operands[argBase + 1] switch
        {
            RuntimeClassTypeAnalysisContext { RepresentedType: var t } => t,
            LocalVariable { Type: RuntimeClassTypeAnalysisContext { RepresentedType: var t } } => t,
            TypeAnalysisContext t => t,
            _ => null,
        };

        if (iface == null || !(iface.IsInterface || iface is GenericInstanceTypeAnalysisContext { GenericType.IsInterface: true }))
            return false;

        var resolved = InterfaceDispatchRecovery.ResolveInterfaceSlot(iface, (int)slotImm.Value);
        if (resolved == null || resolved.IsStatic || resolved.Parameters.Count != 0)
            return false;

        if (BaseCallingConventionResolver.IsFloatingPoint(resolved.ReturnType) || cc.ReturnsViaHiddenBuffer(resolved))
            return false;

        // prefixSlots = 2 (cx = slot, rdx = interfaceClass), r8 = this.
        if (!cc.RemapWrapperArguments(call, resolved, prefixSlots: 2))
            return false;

        call.SetOperand(0, resolved);
        call.IsVirtualCall = true;
        return true;
    }

    private static bool TryRecoverSzArraySet(Instruction call)
    {
        var argBase = call.OpCode == OpCode.CallVoid ? 1 : 2;
        if (call.Operands.Count < argBase + 3)
            return false;

        if (call.Operands[argBase] is not LocalVariable { Type: SzArrayTypeAnalysisContext { ElementType.IsValueType: false } } array)
            return false;

        var index = call.Operands[argBase + 1];
        var value = call.Operands[argBase + 2];

        call.OpCode = OpCode.Move;
        call.SetOperands(new ArrayAccess(array, index), value);
        return true;
    }

    private static bool TryRecoverListGetItem(Instruction call, BaseCallingConventionResolver cc)
    {
        if (call.OpCode != OpCode.Call || call.Operands.Count < 4)
            return false;

        if (call.Operands[2] is not LocalVariable { Type: GenericInstanceTypeAnalysisContext { GenericType.FullName: "System.Collections.Generic.List`1" } listType })
            return false;

        if (listType.GenericArguments.Count == 1 && listType.GenericArguments[0].IsValueType)
            return false;

        var baseMethod = listType.GenericType.Methods.FirstOrDefault(m => m is { Name: "get_Item", Parameters.Count: 1 });
        if (baseMethod == null)
            return false;

        var resolved = new ConcreteGenericMethodAnalysisContext(baseMethod, listType.GenericArguments, []);
        if (cc.ReturnsViaHiddenBuffer(resolved))
            return false;

        if (!cc.RemapWrapperArguments(call, resolved, prefixSlots: 0))
            return false;

        call.SetOperand(0, resolved);
        return true;
    }

    private static bool TryRecoverListAdd(Instruction call, BaseCallingConventionResolver cc)
    {
        var argBase = call.OpCode == OpCode.CallVoid ? 1 : 2;
        if (call.Operands.Count < argBase + 2)
            return false;

        if (call.Operands[argBase] is not LocalVariable { Type: GenericInstanceTypeAnalysisContext { GenericType.FullName: "System.Collections.Generic.List`1" } listType })
            return false;

        if (listType.GenericArguments.Count == 1 && listType.GenericArguments[0].IsValueType)
            return false;

        var baseMethod = listType.GenericType.Methods.FirstOrDefault(m => m is { Name: "Add", Parameters.Count: 1 });
        if (baseMethod == null)
            return false;

        var resolved = new ConcreteGenericMethodAnalysisContext(baseMethod, listType.GenericArguments, []);
        if (!cc.RemapWrapperArguments(call, resolved, prefixSlots: 0))
            return false;

        if (resolved.IsVoid)
            call.OpCode = OpCode.CallVoid;
        call.SetOperand(0, resolved);
        return true;
    }

    private static Immediate? ChaseImmediate(Dictionary<LocalVariable, Instruction> defs, IOperand operand)
    {
        var visited = new HashSet<LocalVariable>();
        var cur = operand;
        while (true)
        {
            if (cur is Immediate imm)
                return imm;
            if (cur is LocalVariable local && visited.Add(local) && defs.TryGetValue(local, out var def)
                && def is { OpCode: OpCode.Move, Operands: [_, var src] })
            {
                cur = src;
                continue;
            }
            return null;
        }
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

        var hasSlot50Load = false;
        var hasGenericFlag53 = false;
        var hasInvoker40Load = false;
        var hasCallReg = false;
        var hasInterfaceOffsets = false;
        var hasInterfaceCount = false;
        var hasVtableAdd = false;
        var hasShift4 = false;
        var hasTailJmpReg = false;
        var hasArrayLenCmp = false;
        var hasListItemsLoad = false;
        var hasListVersionInc = false;
        var hasListSizeLoad = false;
        var hasArrayRefStore = false;
        var hasArrayRefLoadToRax = false;
        var hasRet = false;

        foreach (var i in insns)
        {
            if (i.Mnemonic == Mnemonic.Ret)
                hasRet = true;

            if (i.Mnemonic == Mnemonic.Jmp && i.Op0Kind == OpKind.Register)
                hasTailJmpReg = true;

            if (i.Mnemonic == Mnemonic.Call && i.Op0Kind == OpKind.Register)
                hasCallReg = true;

            if (i.Mnemonic == Mnemonic.Movzx && i.Op1Kind == OpKind.Memory
                && i.MemoryBase == IcedReg.RCX && i.MemoryDisplacement64 == 0x50)
                hasSlot50Load = true;

            if (i.Mnemonic == Mnemonic.Test && i.Op0Kind == OpKind.Memory
                && i.MemoryDisplacement64 == 0x53 && i.Op1Kind == OpKind.Immediate8 && i.Immediate8 == 2)
                hasGenericFlag53 = true;

            if (i.Mnemonic == Mnemonic.Mov && i.Op1Kind == OpKind.Memory
                && i.MemoryBase == IcedReg.RCX && i.MemoryDisplacement64 == 0x40)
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

            if (i.Mnemonic == Mnemonic.Mov && i.Op0Register == IcedReg.RCX && i.Op1Kind == OpKind.Memory
                && i.MemoryBase == IcedReg.RCX && i.MemoryDisplacement64 == 0x10)
                hasListItemsLoad = true;

            if (i.Mnemonic == Mnemonic.Inc && i.Op0Kind == OpKind.Memory
                && i.MemoryBase == IcedReg.RCX && i.MemoryDisplacement64 == 0x1C)
                hasListVersionInc = true;

            if (i.Mnemonic == Mnemonic.Mov && i.Op1Kind == OpKind.Memory
                && i.MemoryBase == IcedReg.RCX && i.MemoryDisplacement64 == 0x18)
                hasListSizeLoad = true;

            if (i.Mnemonic == Mnemonic.Mov && i.Op0Kind == OpKind.Memory
                && i.MemoryBase == IcedReg.RCX && i.MemoryIndex == IcedReg.RDX && i.MemoryIndexScale == 8
                && i.MemoryDisplacement64 == 0x20 && i.Op1Register == IcedReg.R8)
                hasArrayRefStore = true;

            if (i.Mnemonic == Mnemonic.Mov && i.Op0Register == IcedReg.RAX && i.Op1Kind == OpKind.Memory
                && i.MemoryBase == IcedReg.RCX && i.MemoryIndexScale == 8 && i.MemoryDisplacement64 == 0x20)
                hasArrayRefLoadToRax = true;
        }

        if (hasSlot50Load && hasGenericFlag53 && hasInvoker40Load && (hasCallReg || hasTailJmpReg))
            return WrapperKind.VirtInvoker;

        if (hasInterfaceOffsets && hasInterfaceCount && hasShift4 && hasVtableAdd && hasTailJmpReg)
            return WrapperKind.InterfaceActionInvoker0;

        if (hasArrayLenCmp && hasArrayRefStore && !hasListItemsLoad && hasRet)
            return WrapperKind.SzArrayRefSet;

        if (hasArrayLenCmp && hasListItemsLoad && hasArrayRefLoadToRax && hasRet)
            return WrapperKind.ListRefGetItem;

        if (hasListVersionInc && hasListSizeLoad && !hasArrayLenCmp && hasRet)
            return WrapperKind.ListRefAdd;

        return WrapperKind.None;
    }
}
