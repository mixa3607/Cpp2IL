using System;
using System.Collections.Generic;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Iced.Intel;

namespace Cpp2IL.Core.InstructionSets;

public partial class X86InstructionSet
{
    private static void ApplyNativeSwitchHints(
        List<Instruction> x86Insns,
        HashSet<ulong> validIps,
        IReadOnlyDictionary<ulong, NativeSwitchHint> nativeSwitches,
        ref SwitchPlan? plan)
    {
        var ipToIndex = new Dictionary<ulong, int>(x86Insns.Count);
        for (var i = 0; i < x86Insns.Count; i++)
            ipToIndex.TryAdd(x86Insns[i].IP, i);

        for (var jmpIdx = 0; jmpIdx < x86Insns.Count; jmpIdx++)
        {
            if (plan?.JmpCascades.ContainsKey(jmpIdx) == true)
                continue;

            var jmpInsn = x86Insns[jmpIdx];
            if (jmpInsn.Mnemonic != Mnemonic.Jmp || jmpInsn.Op0Kind != OpKind.Register)
                continue;

            if (!nativeSwitches.TryGetValue(jmpInsn.IP, out var swHint) || swHint.Cases.Count == 0)
                continue;

            if (!ipToIndex.TryGetValue(swHint.Start, out var startIdx) || startIdx > jmpIdx)
                continue;

            ulong defaultTarget;
            if (swHint.Default is { } defVa)
            {
                if (!validIps.Contains(defVa))
                    continue;
                defaultTarget = defVa;
            }
            else
            {
                // When IDA leaves defjump unset, require a single `ja`/`jae` bounds guard in [startIdx, jmpIdx)
                // whose branch target stays inside the method.
                ulong? jaTarget = null;
                var multipleGuards = false;
                for (var k = startIdx; k < jmpIdx; k++)
                {
                    var cur = x86Insns[k];
                    if (cur.Mnemonic is Mnemonic.Ja or Mnemonic.Jae && cur.Op0Kind is OpKind.NearBranch16 or OpKind.NearBranch32 or OpKind.NearBranch64)
                    {
                        if (jaTarget != null)
                        {
                            multipleGuards = true;
                            break;
                        }
                        jaTarget = cur.NearBranchTarget;
                    }
                }
                if (multipleGuards || jaTarget is not { } resolvedDefault || !validIps.Contains(resolvedDefault))
                    continue;
                defaultTarget = resolvedDefault;
            }

            var pairs = new List<(long Value, ulong Target)>();
            var allTargetsValid = true;
            foreach (var c in swHint.Cases)
            {
                if (!validIps.Contains(c.Target))
                {
                    allTargetsValid = false;
                    break;
                }
                foreach (var v in c.Values)
                    pairs.Add((v, c.Target));
            }
            if (!allTargetsValid || pairs.Count == 0)
                continue;

            var switchReg = $"SWITCH_IDX_HINT_{jmpIdx}";
            plan ??= new SwitchPlan();
            if (!plan.PreCaptures.TryGetValue(startIdx, out var list))
                plan.PreCaptures[startIdx] = list = [];
            list.Add((switchReg, new ISIL.Register(null, NormalizeSwitchRegister(swHint.Reg))));
            plan.JmpCascades[jmpIdx] = (switchReg, defaultTarget, pairs);
        }
    }

    internal static string NormalizeSwitchRegister(string registerName)
    {
        if (string.IsNullOrWhiteSpace(registerName))
            return registerName;

        if (Enum.TryParse<Register>(registerName, ignoreCase: true, out var icedRegister) && icedRegister != Register.None)
            return X86Utils.GetRegisterName(icedRegister);

        var lower = registerName.ToLowerInvariant();
        if (lower.Length >= 3 && lower[0] == 'r' && char.IsDigit(lower[1]) && lower[^1] is 'b' or 'w' or 'd')
            return lower[..^1];

        return X86Utils.UpscaleRegisters(lower);
    }
}
