using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Linq;
using System.Runtime.CompilerServices;
using System.Text;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Iced.Intel;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.Analysis;

public static partial class MetadataResolver
{
    private static readonly ConditionalWeakTable<ApplicationAnalysisContext, ConcurrentDictionary<ulong, MethodAnalysisContext?>> IcallCache = new();

    private static MethodAnalysisContext? MatchIcallCandidate(ApplicationAnalysisContext app, ulong target, List<MethodAnalysisContext> candidates)
    {
        var cache = IcallCache.GetOrCreateValue(app);
        var resolved = cache.GetOrAdd(target, address =>
        {
            var name = app.NativeHints?.IcallThunks.TryGetValue(address, out var hint) == true
                ? hint : ReadCachedIcallName(app, address);
            return name == null ? null : KeyFunctionRecovery.ResolveInternalCallName(app, name);
        });
        return resolved != null && candidates.Contains(resolved) ? resolved : null;
    }

    private static string? ReadCachedIcallName(ApplicationAnalysisContext app, ulong target)
    {
        var binary = app.Binary;
        if (binary is not PE || binary.PointerSizeBytes != 8 || !binary.TryMapVirtualAddressToRaw(target, out var raw))
            return null;

        var keyFunctions = app.GetOrCreateKeyFunctionAddresses();
        var resolver = keyFunctions.il2cpp_resolve_icall;
        if (resolver == 0)
            return null;

        const int maxThunkBytes = 120;
        var content = binary.GetRawBinaryContent();
        if (raw < 0 || raw >= content.Length)
            return null;

        var length = Math.Min(maxThunkBytes, content.Length - raw);
        var end = app.NativeHints?.Functions.TryGetValue(target, out var hintedEnd) == true
            ? hintedEnd : app.GetAddressOfNextFunctionStart(target);
        if (end > target && end - target < (ulong)length)
            length = (long)(end - target);
        if (length <= 0)
            return null;

        var code = X86Utils.Disassemble(content.Slice((int)raw, (int)length), target, false);
        // Match the whole normal path: use the cached pointer if initialized, otherwise resolve
        // one literal name, cache the result, then tail-jump through that same pointer.
        var body = code.SkipWhile(i => IsStackAdjustment(i, Mnemonic.Sub) || i.Mnemonic == Mnemonic.Push).ToArray();
        if (body.Length < 9 || !IsCacheRead(body[0]))
            return null;

        var cacheAddress = body[0].IPRelativeMemoryAddress;
        var index = 1;
        while (index < body.Length && IsRegisterMove(body[index]))
            index++;

        if (body.Length - index < 8
            || !TestsRax(body[index++])
            || body[index] is not { Mnemonic: Mnemonic.Jne } initialized)
            return null;
        index++;

        var loadName = body[index++];
        var call = body[index++];
        if (loadName is not { Mnemonic: Mnemonic.Lea, Op0Register: Register.RCX, IsIPRelativeMemoryOperand: true }
            || call is not { Mnemonic: Mnemonic.Call, Op0Kind: OpKind.NearBranch64 }
            || (call.NearBranchTarget != resolver && call.NearBranchTarget != keyFunctions.InternalCalls_Resolve)
            || !TestsRax(body[index++])
            || body[index++] is not { Mnemonic: Mnemonic.Je } failure
            || body[index++] is not { Mnemonic: Mnemonic.Mov, IsIPRelativeMemoryOperand: true, Op0Kind: OpKind.Memory, Op1Register: Register.RAX } cacheWrite
            || cacheWrite.IPRelativeMemoryAddress != cacheAddress
            || body[index].IP != initialized.NearBranchTarget)
            return null;

        while (index < body.Length && (IsRegisterMove(body[index]) || IsStackAdjustment(body[index], Mnemonic.Add)
                                       || body[index] is { Mnemonic: Mnemonic.Pop, Op0Kind: OpKind.Register, Op0Register: not Register.RAX }))
            index++;
        if (index == body.Length || body[index] is not { Mnemonic: Mnemonic.Jmp, Op0Register: Register.RAX }
            || failure.NearBranchTarget <= body[index].IP)
            return null;

        if (!binary.TryMapVirtualAddressToRaw(loadName.IPRelativeMemoryAddress, out var nameRaw) || nameRaw < 0 || nameRaw >= content.Length)
            return null;

        var bytes = content.Slice((int)nameRaw, Math.Min(512, content.Length - (int)nameRaw));
        var terminator = bytes.IndexOf((byte)0);
        return terminator > 0 ? Encoding.UTF8.GetString(bytes[..terminator].ToArray()) : null;
    }

    private static bool IsCacheRead(Iced.Intel.Instruction instruction) =>
        instruction is { Mnemonic: Mnemonic.Mov, Op0Register: Register.RAX, IsIPRelativeMemoryOperand: true, Op1Kind: OpKind.Memory };

    private static bool IsRegisterMove(Iced.Intel.Instruction instruction) =>
        instruction is { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Register, Op1Kind: OpKind.Register }
        && instruction.Op0Register.GetFullRegister() != Register.RAX;

    private static bool IsStackAdjustment(Iced.Intel.Instruction instruction, Mnemonic mnemonic) =>
        instruction.Mnemonic == mnemonic && instruction.Op0Register == Register.RSP && instruction.Op1Kind is OpKind.Immediate8to64 or OpKind.Immediate32to64;

    private static bool TestsRax(Iced.Intel.Instruction instruction) =>
        instruction is { Mnemonic: Mnemonic.Test, Op0Register: Register.RAX, Op1Register: Register.RAX };
}
