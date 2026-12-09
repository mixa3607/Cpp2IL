using System.Collections.Concurrent;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Iced.Intel;
using LibCpp2IL.PE;
using NativeRegister = Iced.Intel.Register;

namespace Cpp2IL.Core.Analysis;

public static partial class InterfaceDispatchRecovery
{
    private static readonly ConcurrentDictionary<(ApplicationAnalysisContext App, ulong Address), bool> SlowPathCache = new();
    private static readonly ConcurrentDictionary<(ApplicationAnalysisContext App, ulong Address), bool> TwoArgDispatchHelperCache = new();

    // Detects GetInterfaceInvokeDataFromVTableSlowPath(Il2CppObject* obj, Il2CppClass* itf, uint32_t slot):
    // loads obj->klass ([rcx]), zero-extends slot (r8w), calls vtable lookup, checks COM bitflags2
    // (+0x136 mask 0x10 on v29+, +0x133 mask 0x08 on v<29) and COM identity ([obj+0x10]).
    internal static bool IsInterfaceSlowPath(ApplicationAnalysisContext app, ulong address)
    {
        if (address == 0 || app.Binary is not PE || app.Binary.PointerSizeBytes != 8 || app.InstructionSet is not X86InstructionSet)
            return false;

        return SlowPathCache.GetOrAdd((app, address), key =>
        {
            try
            {
                var insns = NativeHelperRecovery.ReadInstructions(key.App, key.Address, 0xA0);
                if (insns.Count < 10)
                    return false;

                var bitflags2Offset = (ulong)Il2CppRuntimeOffsets.ClassBitflags2_64(key.App);
                var comMask = Il2CppRuntimeOffsets.ClassComBitflags2Mask(key.App);

                var loadsObjKlass = false;
                var zeroExtendsSlot = false;
                var hasLookupCall = false;
                var testsComFlag = false;
                var checksComIdentity = false;

                foreach (var insn in insns)
                {
                    if (insn.Mnemonic == Mnemonic.Mov && insn.Op0Kind == OpKind.Register && insn.Op1Kind == OpKind.Memory
                        && insn.MemoryBase == NativeRegister.RCX && insn.MemoryIndex == NativeRegister.None && insn.MemoryDisplacement64 == 0)
                        loadsObjKlass = true;
                    else if (insn.Mnemonic == Mnemonic.Movzx && insn.Op1Kind == OpKind.Register && insn.Op1Register == NativeRegister.R8W)
                        zeroExtendsSlot = true;
                    else if (insn.Mnemonic == Mnemonic.Call)
                        hasLookupCall = true;
                    else if (insn.Mnemonic == Mnemonic.Test && insn.Op0Kind == OpKind.Memory
                             && insn.MemoryIndex == NativeRegister.None && insn.MemoryDisplacement64 == bitflags2Offset
                             && insn.Op1Kind == OpKind.Immediate8 && insn.Immediate8 == comMask)
                        testsComFlag = true;
                    else if (insn.Mnemonic == Mnemonic.Cmp && insn.Op0Kind == OpKind.Memory
                             && insn.MemoryIndex == NativeRegister.None && insn.MemoryDisplacement64 == 0x10
                             && insn.Op1Kind == OpKind.Register && insn.Op1Register == NativeRegister.RAX)
                        checksComIdentity = true;
                }

                return loadsObjKlass && zeroExtendsSlot && hasLookupCall && testsComFlag && checksComIdentity;
            }
            catch
            {
                return false;
            }
        });
    }

    // Detects two-argument virtual dispatch thunks (slot-only VirtActionInvoker0 and fixed-MethodInfo
    // generic virtual dispatch thunks) so stale third/fourth register operands are trimmed cleanly.
    private static bool IsTwoArgVirtualDispatchHelper(ApplicationAnalysisContext app, ulong address)
    {
        if (address == 0 || app.Binary is not PE || app.Binary.PointerSizeBytes != 8 || app.InstructionSet is not X86InstructionSet)
            return false;

        return TwoArgDispatchHelperCache.GetOrAdd((app, address), key =>
        {
            try
            {
                var raw = NativeHelperRecovery.ReadInstructions(key.App, key.Address, 0x80);
                var insns = new InstructionList();
                foreach (var insn in raw)
                {
                    if (insn.Mnemonic is Mnemonic.Int3 or Mnemonic.INVALID)
                        break;
                    insns.Add(insn);
                    if (insn.Mnemonic is Mnemonic.Ret or Mnemonic.Jmp && insn.Op0Kind == OpKind.Register)
                        break;
                }
                if (insns.Count is < 4 or > 80)
                    return false;

                if (InvokerRecovery.IsVirtSlotInvoker(insns))
                    return true;

                var slotOffset = (ulong)Il2CppRuntimeOffsets.MethodInfoSlot64(key.App);
                var bitflagsOffset = (ulong)Il2CppRuntimeOffsets.MethodInfoBitflags64(key.App);
                var genericMethodOffset = (ulong)Il2CppRuntimeOffsets.MethodInfoGenericMethod64(key.App);

                var loadsGlobalMethodInfo = false;
                var readsSlot = false;
                var testsGenericBit = false;
                var readsGenericMethod = false;

                foreach (var insn in insns)
                {
                    if (insn.Mnemonic == Mnemonic.Mov && insn.Op0Kind == OpKind.Register && insn.Op1Kind == OpKind.Memory
                        && insn.IsIPRelativeMemoryOperand)
                        loadsGlobalMethodInfo = true;
                    else if (insn.Mnemonic == Mnemonic.Movzx && insn.Op1Kind == OpKind.Memory
                             && insn.MemoryIndex == NativeRegister.None && insn.MemoryDisplacement64 == slotOffset)
                        readsSlot = true;
                    else if (insn.Mnemonic == Mnemonic.Test && insn.Op0Kind == OpKind.Memory
                             && insn.MemoryIndex == NativeRegister.None && insn.MemoryDisplacement64 == bitflagsOffset
                             && insn.Op1Kind == OpKind.Immediate8 && insn.Immediate8 == 2)
                        testsGenericBit = true;
                    else if (insn.Mnemonic == Mnemonic.Mov && insn.Op1Kind == OpKind.Memory
                             && insn.MemoryIndex == NativeRegister.None && insn.MemoryDisplacement64 == genericMethodOffset)
                        readsGenericMethod = true;
                }

                return loadsGlobalMethodInfo && readsSlot && testsGenericBit && readsGenericMethod;
            }
            catch
            {
                return false;
            }
        });
    }

    // The lifter preserves every argument register on unknown calls. These helpers
    // have fixed native signatures; a fourth register carried from a prior lookup
    // (for example, its MethodInfo pointer) is not a use by a three-argument helper.
    private static void TrimKnownHelperArguments(ApplicationAnalysisContext app, ISILControlFlowGraph cfg)
    {
        foreach (var call in cfg.Instructions.Where(i => i.IsCall))
        {
            var args = call.Operands[0] switch
            {
                Immediate target when IsInterfaceSlowPath(app, target.UnsignedValue) => 3,
                Immediate target when IsTwoArgVirtualDispatchHelper(app, target.UnsignedValue) => 2,
                StringLiteral { Value: "il2cpp_codegen_initialize_runtime_metadata" or "il2cpp_codegen_initialize_method" } => 1,
                StringLiteral { Value: "il2cpp_vm_array_new_specific" or "il2cpp_vm_object_is_inst" } => 2,
                StringLiteral { Value: "InternalCalls_Resolve" } => 1,
                _ => -1,
            };
            if (args < 0)
                continue;
            var end = args + (call.OpCode == OpCode.Call ? 2 : 1);
            for (var index = call.Operands.Count - 1; index >= end; index--)
                call.RemoveOperandAt(index);
        }
    }
}
