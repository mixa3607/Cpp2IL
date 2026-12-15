using System.Collections.Concurrent;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Iced.Intel;
using Instruction = Cpp2IL.Core.ISIL.Instruction;
using NativeInstruction = Iced.Intel.Instruction;
using NativeRegister = Iced.Intel.Register;

namespace Cpp2IL.Core.Analysis;

internal static partial class DelegateConstructorRecovery
{
    private static readonly ConcurrentDictionary<(ApplicationAnalysisContext App, ulong Address), bool> OutlinedHelpers = new();

    internal static bool IsOutlinedHelper(ApplicationAnalysisContext app, ulong address) =>
        NativeHelperRecovery.IsWin64(app) && OutlinedHelpers.GetOrAdd((app, address),
            key => MatchOutlined(key.App, NativeHelperRecovery.ReadInstructions(key.App, key.Address, 0xCA)));

    private static bool MatchOutlined(ApplicationAnalysisContext app, InstructionList body)
    {
        var pointerOffset = (ulong)Il2CppRuntimeOffsets.MethodInfoCallPointer64(app);
        var flagsOffset = (ulong)Il2CppRuntimeOffsets.MethodInfoFlags64(app);
        var paramCountOffset = (ulong)Il2CppRuntimeOffsets.MethodInfoParametersCount64(app);

        if (body.Count >= 30
            && body[0] is { Code: Code.Sub_rm64_imm8, Op0Register: NativeRegister.RSP, Immediate8: 0x28 }
            && body[1] is { Code: Code.Cmp_rm32_imm8, IsIPRelativeMemoryOperand: true, Immediate8: 0 }
            && body[2] is { Mnemonic: Mnemonic.Mov, Op0Register: NativeRegister.R11, Op1Register: NativeRegister.RDX }
            && body[3] is { Code: Code.Mov_r64_rm64, Op0Register: NativeRegister.RAX, Op1Kind: OpKind.Memory,
                MemoryBase: NativeRegister.R8, MemoryIndex: NativeRegister.None }
            && body[3].MemoryDisplacement64 == pointerOffset
            && body[4] is { Mnemonic: Mnemonic.Mov, Op0Register: NativeRegister.R9, Op1Register: NativeRegister.RCX }
            && IsNativeStore(body[5], NativeRegister.RCX, MethodPointer, NativeRegister.RAX)
            && IsNativeStore(body[6], NativeRegister.RCX, Method, NativeRegister.R8)
            && IsNativeStore(body[7], NativeRegister.RCX, Target, NativeRegister.RDX))
        {
            return body.Any(i => i is { Code: Code.Test_rm8_imm8, Op0Kind: OpKind.Memory, MemoryBase: NativeRegister.R8,
                       MemoryIndex: NativeRegister.None, Immediate8: StaticFlag } && i.MemoryDisplacement64 == flagsOffset)
                && body.Any(i => i is { Code: Code.Movzx_r32_rm8, Op1Kind: OpKind.Memory, MemoryBase: NativeRegister.R8,
                       MemoryIndex: NativeRegister.None } && i.MemoryDisplacement64 == paramCountOffset)
                && body.Any(i => IsNativeStore(i, NativeRegister.R9, InvokeImpl, NativeRegister.RAX))
                && body.Any(i => IsNativeStore(i, NativeRegister.R9, InterpreterInvoke, NativeRegister.RAX));
        }

        // Pre-v29 leaf outlined Delegate..ctor(object target, IntPtr method):
        // copies method->methodPointer to this->method_ptr (+0x10), stores method to +0x28,
        // stores target to +0x20 (directly or via `lea r8, [rcx+0x20]; mov [r8], rdx`),
        // optionally followed by an inlined GC write barrier and `ret`.
        return !Il2CppRuntimeOffsets.IsV29OrNewer(app) && MatchLeafOutlinedPreV29(body, pointerOffset);
    }

    private static bool MatchLeafOutlinedPreV29(InstructionList body, ulong pointerOffset)
    {
        var idx = 0;
        var hasBarrierCmp = false;
        if (body.Count > 0 && body[0] is { Code: Code.Cmp_rm32_imm8, IsIPRelativeMemoryOperand: true, Immediate8: 0 })
        {
            hasBarrierCmp = true;
            idx = 1;
        }

        var loadedMethodPtr = false;
        var storedMethod = false;
        var storedMethodPtr = false;
        var storedTarget = false;
        var targetAddrReg = NativeRegister.None;
        var sawRet = false;

        for (var i = idx; i < body.Count; i++)
        {
            var insn = body[i];
            if (insn.Mnemonic == Mnemonic.Call)
                return false;

            if (insn.Mnemonic == Mnemonic.Ret)
            {
                sawRet = true;
                break;
            }

            if (insn.Mnemonic == Mnemonic.Je && hasBarrierCmp)
            {
                // Everything after the write-barrier branch must be the card-marking body up to ret.
                for (var j = i + 1; j < body.Count; j++)
                {
                    var b = body[j];
                    if (b.Mnemonic == Mnemonic.Call)
                        return false;
                    if (b.Mnemonic == Mnemonic.Ret)
                    {
                        sawRet = true;
                        break;
                    }
                    if (b.OpCount > 0 && b.Op0Kind == OpKind.Memory
                        && b.Mnemonic is not (Mnemonic.Prefetchw or Mnemonic.Cmpxchg or Mnemonic.Nop))
                        return false;
                }
                break;
            }

            if (!loadedMethodPtr && insn is { Code: Code.Mov_r64_rm64, Op0Register: NativeRegister.RAX, Op1Kind: OpKind.Memory,
                    MemoryBase: NativeRegister.R8, MemoryIndex: NativeRegister.None }
                && insn.MemoryDisplacement64 == pointerOffset)
            {
                loadedMethodPtr = true;
                continue;
            }

            if (!storedMethod && IsNativeStore(insn, NativeRegister.RCX, Method, NativeRegister.R8))
            {
                storedMethod = true;
                continue;
            }

            if (!storedMethodPtr && loadedMethodPtr && IsNativeStore(insn, NativeRegister.RCX, MethodPointer, NativeRegister.RAX))
            {
                storedMethodPtr = true;
                continue;
            }

            if (targetAddrReg == NativeRegister.None && insn is { Mnemonic: Mnemonic.Lea, Op0Kind: OpKind.Register, Op1Kind: OpKind.Memory,
                    MemoryBase: NativeRegister.RCX, MemoryIndex: NativeRegister.None, MemoryDisplacement64: Target })
            {
                targetAddrReg = insn.Op0Register;
                continue;
            }

            if (!storedTarget && (IsNativeStore(insn, NativeRegister.RCX, Target, NativeRegister.RDX)
                || targetAddrReg != NativeRegister.None && IsNativeStore(insn, targetAddrReg, 0, NativeRegister.RDX)))
            {
                storedTarget = true;
                continue;
            }

            return false;
        }

        return sawRet && loadedMethodPtr && storedMethod && storedMethodPtr && storedTarget;
    }

    private static bool IsNativeStore(NativeInstruction instruction, NativeRegister @base, ulong offset, NativeRegister source) =>
        instruction is { Code: Code.Mov_rm64_r64, Op0Kind: OpKind.Memory, MemoryIndex: NativeRegister.None }
        && instruction.MemoryBase == @base && instruction.MemoryDisplacement64 == offset && instruction.Op1Register == source;

    private static bool IsInitializedClosureSingleton(Instruction definition)
    {
        if (definition is not { OpCode: OpCode.Move, Operands: [_, FieldReference { Chain.Count: 1,
                RootField: { IsStatic: true, Name: "<>9", DeclaringType: { Name: "<>c" } closure } field } reference] }
            || (field.Attributes & FieldAttributes.InitOnly) == 0 || field.FieldType != closure
            || closure.Methods.FirstOrDefault(m => m is { Name: ".cctor", IsStatic: true }) is not { } initializer
            || initializer.UnderlyingPointer == 0)
            return false;

        // The generated type initializer allocates the closure and publishes it before its GC
        // barrier. Check the allocator and the exact static slot rather than assuming a name is non-null.
        // Types are analyzed in parallel, so the initializer's body may not have been read into
        // RawBytes yet: disassemble it straight from the binary, which never changes.
        var app = closure.AppContext;
        var functions = app.GetOrCreateKeyFunctionAddresses();
        var body = NativeHelperRecovery.ReadInstructions(app, initializer.UnderlyingPointer, 0x80)
            .TakeWhile(i => i.Mnemonic != Mnemonic.Ret).ToArray();
        if (body is not
            [
                { Code: Code.Sub_rm64_imm8, Op0Register: NativeRegister.RSP },
                { Code: Code.Cmp_rm8_imm8, IsIPRelativeMemoryOperand: true, Immediate8: 0 },
                { Mnemonic: Mnemonic.Jne, NearBranchTarget: var initialized },
                { Mnemonic: Mnemonic.Lea, IsIPRelativeMemoryOperand: true, IPRelativeMemoryAddress: var typeSlot },
                { Code: Code.Call_rel32_64, NearBranchTarget: var metadataInit },
                { Mnemonic: Mnemonic.Or, HasLockPrefix: true, MemoryBase: NativeRegister.RSP },
                { Code: Code.Mov_rm8_imm8, IsIPRelativeMemoryOperand: true, Immediate8: 1 },
                { Code: Code.Mov_r64_rm64, Op0Register: NativeRegister.RCX, IsIPRelativeMemoryOperand: true,
                    IP: var typeLoad, IPRelativeMemoryAddress: var allocType },
                { Code: Code.Call_rel32_64, NearBranchTarget: var allocate },
                { Code: Code.Mov_r64_rm64, Op0Register: NativeRegister.RCX, IsIPRelativeMemoryOperand: true, IPRelativeMemoryAddress: var storeType },
                { Code: Code.Mov_r64_rm64, Op0Register: NativeRegister.RDX, Op1Kind: OpKind.Memory, MemoryBase: NativeRegister.RCX,
                    MemoryIndex: NativeRegister.None, MemoryDisplacement64: var sfOffset },
                var publish,
                ..
            ])
            return false;

        return sfOffset == (ulong)Il2CppRuntimeOffsets.ClassStaticFields(app) && typeLoad == initialized && typeSlot == allocType && allocType == storeType
               && (metadataInit == functions.il2cpp_codegen_initialize_runtime_metadata
                   || metadataInit == functions.il2cpp_codegen_initialize_runtime_metadata_inline)
               && (allocate == functions.il2cpp_vm_object_new || allocate == functions.il2cpp_object_new)
               && app.LibCpp2IlContext.GetTypeGlobalByAddress(allocType) is { } type
               && app.ResolveIl2CppType(type) == closure
               && IsNativeStore(publish, NativeRegister.RDX, (ulong)reference.Offset, NativeRegister.RAX)
               && body.Skip(12).All(i => i.Mnemonic != Mnemonic.Call
                   && (i.OpCount == 0 || i.Op0Kind != OpKind.Memory
                       || i.Mnemonic is Mnemonic.Cmp or Mnemonic.Prefetchw or Mnemonic.Cmpxchg or Mnemonic.Nop));
    }
}
