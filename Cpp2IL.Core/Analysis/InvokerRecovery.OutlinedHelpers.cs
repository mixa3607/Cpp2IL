using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Extensions;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Iced.Intel;
using IcedReg = Iced.Intel.Register;
using Instruction = Cpp2IL.Core.ISIL.Instruction;

namespace Cpp2IL.Core.Analysis;

public static partial class InvokerRecovery
{
    private static readonly ConcurrentDictionary<ApplicationAnalysisContext, ConcurrentDictionary<ulong, WrapperKind>> Cache = new();
    private static readonly ConcurrentDictionary<(ApplicationAnalysisContext App, ulong Address), long?> OutlinedFieldSetterOffsets = new();

    // Recovers MSVC ICF-outlined reference field setters (`this->field_at_off = value; GC_WriteBarrier(...)`).
    private static bool TryRecoverOutlinedRefFieldSetter(
        ApplicationAnalysisContext app,
        ISILControlFlowGraph cfg,
        Instruction call,
        ulong targetAddress,
        Dictionary<LocalVariable, Instruction> defs)
    {
        if (OutlinedFieldSetterOffsets.GetOrAdd((app, targetAddress), key => ReadOutlinedRefFieldSetterOffset(key.App, key.Address)) is not { } offset)
            return false;

        var argBase = call.OpCode == OpCode.CallVoid ? 1 : 2;
        if (call.Operands.Count < argBase + 2 || call.Operands[argBase] is not LocalVariable receiver)
            return false;

        // A field setter returns void; only rewrite Call if its dummy rax destination is never read.
        if (call.OpCode == OpCode.Call && call.Operands[1] is LocalVariable dest && IsLocalUsed(cfg, dest))
            return false;

        var receiverType = ReceiverType(defs, receiver);
        if (receiverType == null || receiverType.IsValueType
            || MetadataResolver.FindFieldChain(receiverType, isStatic: false, offset) is not { Count: > 0 } chain
            || chain[^1].FieldType.IsValueType)
            return false;

        var value = call.Operands[argBase + 1];
        call.OpCode = OpCode.Move;
        call.SetOperands(new ISIL.MemoryOperand(receiver, addend: offset), value);
        return true;
    }

    private static bool IsLocalUsed(ISILControlFlowGraph cfg, LocalVariable local)
    {
        foreach (var instruction in cfg.Instructions)
            if (DeadCodeEliminator.UsedLocals(instruction).Contains(local))
                return true;
        return false;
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

        var slotOffset = (ulong)Il2CppRuntimeOffsets.MethodInfoSlot64(app);
        var bitflagsOffset = (ulong)Il2CppRuntimeOffsets.MethodInfoBitflags64(app);
        var genericMethodOffset = (ulong)Il2CppRuntimeOffsets.MethodInfoGenericMethod64(app);

        var methodInfoRegister = IcedReg.None;
        var hasGenericFlag = false;
        var hasGenericMethodLoad = false;
        var hasGenericDispatch = false;
        var hasInterfaceOffsets = false;
        var hasInterfaceCount = false;
        var hasVtableAdd = false;
        var hasShift4 = false;
        var hasInterfaceDispatch = false;
        var readsSlotFromDx = false;
        var returnsInvokeDataMethod = false;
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
                && i.MemoryBase is IcedReg.RCX or IcedReg.RDX && i.MemoryDisplacement64 == slotOffset)
                methodInfoRegister = i.MemoryBase;

            if (i.Mnemonic == Mnemonic.Test && i.Op0Kind == OpKind.Memory
                && i.MemoryDisplacement64 == bitflagsOffset && i.Op1Kind == OpKind.Immediate8 && i.Immediate8 == 2)
                hasGenericFlag = true;

            if (i.Mnemonic == Mnemonic.Mov && i.Op1Kind == OpKind.Memory
                && methodInfoRegister != IcedReg.None && i.MemoryBase == methodInfoRegister && i.MemoryDisplacement64 == genericMethodOffset)
                hasGenericMethodLoad = true;

            if (i.Mnemonic == Mnemonic.Movzx && i.Op1Kind == OpKind.Register && i.Op1Register == IcedReg.DX)
                readsSlotFromDx = true;

            if (i.Mnemonic == Mnemonic.Mov && i.Op0Register == IcedReg.RAX && i.Op1Kind == OpKind.Memory
                && i.MemoryBase == IcedReg.RAX && i.MemoryIndex == IcedReg.None && i.MemoryDisplacement64 == 8)
                returnsInvokeDataMethod = true;

            if (i.Op1Kind == OpKind.Memory && i.MemoryDisplacement64 == 0xB0)
                hasInterfaceOffsets = true;

            if (i.Mnemonic == Mnemonic.Movzx && i.Op1Kind == OpKind.Memory
                && i.MemoryDisplacement64 is 0x126 or 0x12A or 0x12E)
                hasInterfaceCount = true;

            if (i.Mnemonic == Mnemonic.Shl && i.Op1Kind == OpKind.Immediate8 && i.Immediate8 == 4)
                hasShift4 = true;

            if (i.Mnemonic == Mnemonic.Add && i.Op1Kind.IsImmediate() && i.GetImmediate(1) is 0x138 or 0x130 or 0x128)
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

        if (methodInfoRegister != IcedReg.None && hasGenericFlag && hasGenericMethodLoad && hasGenericDispatch)
            return methodInfoRegister == IcedReg.RDX ? WrapperKind.HiddenBufferVirtInvoker : WrapperKind.VirtInvoker;

        if (hasInterfaceOffsets && hasInterfaceCount && hasShift4 && hasVtableAdd)
        {
            if (hasInterfaceDispatch)
                return IsHiddenBufferInterfaceInvoker(insns) ? WrapperKind.HiddenBufferInterfaceInvoker : WrapperKind.InterfaceInvoker;
            if (hasRet && readsSlotFromDx && returnsInvokeDataMethod)
                return WrapperKind.GetInterfaceMethod;
        }

        if (IsVirtSlotInvoker(insns))
            return WrapperKind.VirtSlotInvoker;

        if (IsSzArrayRefSet(insns))
            return WrapperKind.SzArrayRefSet;

        if (OutlinedFieldSetterOffsets.GetOrAdd((app, va), _ => MatchOutlinedRefFieldSetterOffset(insns)) != null)
            return WrapperKind.OutlinedRefFieldSetter;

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
    internal static bool IsVirtSlotInvoker(InstructionList instructions) =>
        instructions.Count <= 12
        && instructions.Count(i => i.Mnemonic == Mnemonic.Jmp && i.Op0Kind == OpKind.Register) == 1
        && instructions.Count(i => i is { Mnemonic: Mnemonic.Mov, Op1Kind: OpKind.Memory, MemoryIndexScale: 8,
            MemoryDisplacement64: 0x130 or 0x138 or 0x140 }) == 2
        && instructions.Any(i => i is { Mnemonic: Mnemonic.Movzx, Op1Kind: OpKind.Register, Op1Register: IcedReg.CX });

    // The hidden-buffer interface invoker copies the callee's result out of its own buffer, and
    // takes its slot from the class's interface table rather than from a register argument.
    private static bool IsHiddenBufferInterfaceInvoker(InstructionList instructions) =>
        instructions.Any(i => i.Mnemonic == Mnemonic.Movups && i.Op0Kind == OpKind.Memory && i.Op1Kind == OpKind.Register)
        && !instructions.Any(i => i is { Mnemonic: Mnemonic.Movzx, Op1Kind: OpKind.Register, Op1Register: IcedReg.CX });

    private static long? ReadOutlinedRefFieldSetterOffset(ApplicationAnalysisContext app, ulong address)
    {
        var insns = X86Utils.GetMethodBodyAtVirtAddressNew(address, false, app);
        return MatchOutlinedRefFieldSetterOffset(insns);
    }

    // Matches a leaf ICF-merged reference field setter:
    //   cmp dword ptr [rip+GC_incremental], 0
    //   [lea r8, [rcx+off]; mov [r8], rdx]  OR  [mov [rcx+off], rdx]
    //   je <ret>
    //   <inlined Boehm write barrier with lock cmpxchg>
    //   ret
    private static long? MatchOutlinedRefFieldSetterOffset(InstructionList insns)
    {
        if (insns.Count < 4 || insns.Count > 35)
            return null;

        if (insns[0] is not { Code: Code.Cmp_rm32_imm8, IsIPRelativeMemoryOperand: true, Immediate8: 0 })
            return null;

        long? fieldOffset = null;
        var slotReg = IcedReg.None;
        var sawStore = false;
        var jeIndex = -1;

        for (var i = 1; i < insns.Count && i <= 5; i++)
        {
            var insn = insns[i];
            if (insn.Mnemonic == Mnemonic.Je)
            {
                jeIndex = i;
                break;
            }

            if (insn.Mnemonic is Mnemonic.Call or Mnemonic.Jmp or Mnemonic.Ret)
                return null;

            if (!sawStore && slotReg == IcedReg.None && insn is { Mnemonic: Mnemonic.Lea, Op0Kind: OpKind.Register, Op1Kind: OpKind.Memory,
                    MemoryBase: IcedReg.RCX, MemoryIndex: IcedReg.None }
                && insn.MemoryDisplacement64 is >= 0x10 and <= 0x10000)
            {
                slotReg = insn.Op0Register;
                fieldOffset = (long)insn.MemoryDisplacement64;
                continue;
            }

            if (!sawStore && insn is { Code: Code.Mov_rm64_r64, Op0Kind: OpKind.Memory, MemoryIndex: IcedReg.None, Op1Register: IcedReg.RDX })
            {
                if (slotReg != IcedReg.None && insn.MemoryBase == slotReg && insn.MemoryDisplacement64 == 0)
                {
                    sawStore = true;
                    continue;
                }

                if (slotReg == IcedReg.None && insn.MemoryBase == IcedReg.RCX && insn.MemoryDisplacement64 is >= 0x10 and <= 0x10000)
                {
                    fieldOffset = (long)insn.MemoryDisplacement64;
                    sawStore = true;
                    continue;
                }
            }

            return null;
        }

        if (!sawStore || fieldOffset == null || jeIndex < 0)
            return null;

        var jeTarget = insns[jeIndex].NearBranchTarget;
        var sawPageShift = false;
        var sawCmpxchg = false;

        for (var j = jeIndex + 1; j < insns.Count; j++)
        {
            var insn = insns[j];
            if (insn.IP == jeTarget)
                return insn.Mnemonic == Mnemonic.Ret && sawPageShift && sawCmpxchg ? fieldOffset : null;

            if (insn.IP > jeTarget || insn.Mnemonic is Mnemonic.Call or Mnemonic.Ret)
                return null;

            if (insn.Mnemonic == Mnemonic.Shr && insn.GetOpKind(1).IsImmediate() && insn.GetImmediate(1) == 12)
                sawPageShift = true;
            else if (insn.Mnemonic == Mnemonic.Cmpxchg)
                sawCmpxchg = true;
            else if (insn.OpCount > 0 && insn.Op0Kind == OpKind.Memory && insn.Mnemonic is not (Mnemonic.Prefetchw or Mnemonic.Nop))
                return null;
        }

        return null;
    }

    private static bool IsSzArrayRefSet(InstructionList instructions)
    {
        if (!instructions.Any(i => i.Mnemonic == Mnemonic.Cmp && i.MemoryBase == IcedReg.RCX
                && i.MemoryDisplacement64 == 0x18 && i.Op0Register == IcedReg.EDX)
            || !instructions.Any(i => i.Mnemonic == Mnemonic.Ret))
            return false;

        // Direct store form (v29+): `mov [rcx + rdx*8 + 0x20], r8`
        if (instructions.Any(i => i.Mnemonic == Mnemonic.Mov && i.Op0Kind == OpKind.Memory
                && i.MemoryBase == IcedReg.RCX && i.MemoryIndex == IcedReg.RDX && i.MemoryIndexScale == 8
                && i.MemoryDisplacement64 == 0x20 && i.Op1Register == IcedReg.R8))
            return true;

        // Address-materialized store form (v27.1 with inlined write barrier):
        // `mov rax, r8; ... lea r8, [rdx+4]; lea r8, [rcx+r8*8]; mov [r8], rax`
        return instructions.Any(i => i.Mnemonic == Mnemonic.Mov && i.Op0Register == IcedReg.RAX && i.Op1Register == IcedReg.R8)
            && instructions.Any(i => i.Mnemonic == Mnemonic.Lea && i.Op0Register == IcedReg.R8
                && i.MemoryBase == IcedReg.RDX && i.MemoryIndex == IcedReg.None && i.MemoryDisplacement64 == 4)
            && instructions.Any(i => i.Mnemonic == Mnemonic.Lea && i.Op0Register == IcedReg.R8
                && i.MemoryBase == IcedReg.RCX && i.MemoryIndex == IcedReg.R8 && i.MemoryIndexScale == 8 && i.MemoryDisplacement64 == 0)
            && instructions.Any(i => i.Mnemonic == Mnemonic.Mov && i.Op0Kind == OpKind.Memory
                && i.MemoryBase == IcedReg.R8 && i.MemoryIndex == IcedReg.None && i.MemoryDisplacement64 == 0
                && i.Op1Register == IcedReg.RAX);
    }
}
