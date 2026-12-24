using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Extensions;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Iced.Intel;

namespace Cpp2IL.Core.InstructionSets;

public partial class X86InstructionSet
{
    private sealed class SwitchPlan
    {
        public readonly Dictionary<int, List<(string SwitchReg, ISIL.IOperand Source)>> PreCaptures = new();
        public readonly Dictionary<int, (string SwitchReg, ISIL.IOperand IndexOperand)> JaCaptures = new();
        public readonly HashSet<int> NopIndices = [];
        public readonly Dictionary<int, (string SwitchReg, ulong DefaultTarget, List<(long Value, ulong Target)> Cases)> JmpCascades = new();
    }

    private SwitchPlan? DetectRvaSwitches(List<Instruction> x86Insns, MethodAnalysisContext context)
    {
        var validIps = new HashSet<ulong>();
        var branchTargets = new HashSet<ulong>();
        foreach (var insn in x86Insns)
        {
            validIps.Add(insn.IP);
            if (insn.FlowControl is FlowControl.ConditionalBranch or FlowControl.UnconditionalBranch
                && insn.Op0Kind is OpKind.NearBranch16 or OpKind.NearBranch32 or OpKind.NearBranch64)
            {
                branchTargets.Add(insn.NearBranchTarget);
            }
        }

        var binary = context.AppContext.Binary;
        var textVa = binary.GetVirtualAddressOfPrimaryExecutableSection();
        var imageBase = textVa - binary.GetRva(textVa);
        var rawContent = binary.GetRawBinaryContent();
        SwitchPlan? plan = null;

        for (var jmpIdx = 3; jmpIdx < x86Insns.Count; jmpIdx++)
        {
            var jmpInsn = x86Insns[jmpIdx];
            if (jmpInsn.Mnemonic != Mnemonic.Jmp || jmpInsn.Op0Kind != OpKind.Register)
                continue;

            var targetReg = CanonicalReg64(jmpInsn.Op0Register);

            // Find `add targetReg, baseReg` immediately above
            var addIdx = -1;
            var baseReg = Register.None;
            for (var k = jmpIdx - 1; k >= Math.Max(0, jmpIdx - 6); k--)
            {
                var cur = x86Insns[k];
                if (cur.FlowControl != FlowControl.Next)
                    break;
                if (cur.Mnemonic == Mnemonic.Add
                    && cur.Op0Kind == OpKind.Register && cur.Op1Kind == OpKind.Register
                    && CanonicalReg64(cur.Op0Register) == targetReg)
                {
                    addIdx = k;
                    baseReg = CanonicalReg64(cur.Op1Register);
                    break;
                }
                if (WritesRegister(cur, targetReg))
                    break;
            }
            if (addIdx < 0 || baseReg == Register.None)
                continue;

            // Find `mov targetReg32, [baseReg + idxReg * 4 + tableRva]`
            var movIdx = -1;
            var idxReg = Register.None;
            ulong tableRva = 0;
            for (var k = addIdx - 1; k >= Math.Max(0, addIdx - 6); k--)
            {
                var cur = x86Insns[k];
                if (cur.FlowControl != FlowControl.Next)
                    break;
                if (cur.Mnemonic == Mnemonic.Mov
                    && cur.Op0Kind == OpKind.Register && CanonicalReg64(cur.Op0Register) == targetReg
                    && cur.Op1Kind == OpKind.Memory
                    && cur.MemoryBase != Register.None && CanonicalReg64(cur.MemoryBase) == baseReg
                    && cur.MemoryIndex != Register.None && cur.MemoryIndexScale == 4)
                {
                    movIdx = k;
                    idxReg = CanonicalReg64(cur.MemoryIndex);
                    tableRva = cur.MemoryDisplacement64;
                    break;
                }
                if (WritesRegister(cur, targetReg) || WritesRegister(cur, baseReg))
                    break;
            }
            if (movIdx < 0 || idxReg == Register.None)
                continue;

            // Verify baseReg holds imageBase from an earlier `lea baseReg, [rip+disp]`
            var hasImageBase = false;
            var nonVolatileBase = IsNonVolatile(baseReg);
            var minSearch = nonVolatileBase ? 0 : Math.Max(0, movIdx - 80);
            for (var k = movIdx - 1; k >= minSearch; k--)
            {
                var cur = x86Insns[k];
                if (!nonVolatileBase && (cur.Mnemonic == Mnemonic.Call || cur.FlowControl == FlowControl.Return))
                    break;
                if (cur.Mnemonic == Mnemonic.Lea && cur.Op0Kind == OpKind.Register && CanonicalReg64(cur.Op0Register) == baseReg)
                {
                    hasImageBase = cur.IsIPRelativeMemoryOperand && cur.IPRelativeMemoryAddress == imageBase;
                    break;
                }
                if (WritesRegister(cur, baseReg))
                    break;
            }
            if (!hasImageBase)
                continue;

            // Walk back from movIdx - 1 tracking idxReg back to `cmp cmpReg, maxCase; ja/jae defaultTarget`
            var trackedIdx = idxReg;
            var jaIdx = -1;
            var cmpPreIdx = -1;
            for (var k = movIdx - 1; k >= Math.Max(1, movIdx - 12); k--)
            {
                var cur = x86Insns[k];
                if (cur.Mnemonic is Mnemonic.Ja or Mnemonic.Jae && cur.Op0Kind is OpKind.NearBranch16 or OpKind.NearBranch32 or OpKind.NearBranch64)
                {
                    jaIdx = k;
                    cmpPreIdx = k - 1;
                    break;
                }
            }
            if (jaIdx <= 0)
                continue;

            if (x86Insns[cmpPreIdx].Mnemonic == Mnemonic.Nop && cmpPreIdx > 0)
                cmpPreIdx--;
            var cmpInsn = x86Insns[cmpPreIdx];

            for (var k = movIdx - 1; k > jaIdx; k--)
            {
                var cur = x86Insns[k];
                if (cur.FlowControl != FlowControl.Next)
                {
                    trackedIdx = Register.None;
                    break;
                }

                if (cur.Mnemonic == Mnemonic.Cdqe && trackedIdx == Register.RAX)
                    continue;

                if (cur.Mnemonic is Mnemonic.Mov or Mnemonic.Movsxd or Mnemonic.Movzx
                    && cur.Op0Kind == OpKind.Register && CanonicalReg64(cur.Op0Register) == trackedIdx
                    && cur.Op1Kind == OpKind.Register)
                {
                    trackedIdx = CanonicalReg64(cur.Op1Register);
                    continue;
                }

                // Allow re-computation of trackedIdx via `lea` identical to the instruction right before `cmp`
                if (cur.Mnemonic == Mnemonic.Lea
                    && cur.Op0Kind == OpKind.Register && CanonicalReg64(cur.Op0Register) == trackedIdx
                    && cmpPreIdx > 0
                    && x86Insns[cmpPreIdx - 1].Mnemonic == Mnemonic.Lea
                    && x86Insns[cmpPreIdx - 1].Op0Kind == OpKind.Register
                    && CanonicalReg64(x86Insns[cmpPreIdx - 1].Op0Register) == trackedIdx
                    && SameMemOperand(cur, x86Insns[cmpPreIdx - 1]))
                    continue;

                if (WritesRegister(cur, trackedIdx))
                {
                    trackedIdx = Register.None;
                    break;
                }
            }
            if (trackedIdx == Register.None)
                continue;

            if (cmpInsn.Mnemonic != Mnemonic.Cmp || cmpInsn.Op0Kind != OpKind.Register || !cmpInsn.Op1Kind.IsImmediate())
                continue;
            if (CanonicalReg64(cmpInsn.Op0Register) != trackedIdx)
                continue;

            var cmpLimit = cmpInsn.GetImmediate(1);
            var isExclusiveBound = x86Insns[jaIdx].Mnemonic == Mnemonic.Jae;
            if (isExclusiveBound && cmpLimit == 0)
                continue;
            var maxCase = isExclusiveBound ? cmpLimit - 1 : cmpLimit;
            if (maxCase == 0 || maxCase > 2048)
                continue;

            // Ensure no branch lands in the middle of the switch dispatch sequence
            var interiorJump = false;
            for (var k = jaIdx + 1; k <= jmpIdx; k++)
            {
                if (branchTargets.Contains(x86Insns[k].IP))
                {
                    interiorJump = true;
                    break;
                }
            }
            if (interiorJump)
                continue;

            var tableVa = imageBase + tableRva;
            if (!binary.TryMapVirtualAddressToRaw(tableVa, out var rawTable)
                || rawTable < 0
                || rawTable + (long)((maxCase + 1) * 4) > rawContent.Length)
                continue;

            var caseTargets = new ulong[maxCase + 1];
            var allValid = true;
            for (var c = 0; c < caseTargets.Length; c++)
            {
                var entryRva = (ulong)rawContent.ReadUInt((int)rawTable + c * 4);
                var entryTarget = imageBase + entryRva;
                if (!validIps.Contains(entryTarget))
                {
                    allValid = false;
                    break;
                }
                caseTargets[c] = entryTarget;
            }
            if (!allValid)
                continue;

            var jaInsn = x86Insns[jaIdx];
            var defaultTarget = jaInsn.NearBranchTarget;
            var switchReg = $"SWITCH_IDX_{jaIdx}";
            var pairs = new List<(long Value, ulong Target)>(caseTargets.Length);
            for (var c = 0; c < caseTargets.Length; c++)
                pairs.Add((c, caseTargets[c]));

            plan ??= new SwitchPlan();
            plan.JaCaptures[jaIdx] = (switchReg, ConvertOperand(cmpInsn, 0));
            plan.NopIndices.Add(movIdx);
            plan.NopIndices.Add(addIdx);
            plan.JmpCascades[jmpIdx] = (switchReg, defaultTarget, pairs);
        }

        if (context.AppContext.NativeHints?.Switches is { Count: > 0 } nativeSwitches)
            ApplyNativeSwitchHints(x86Insns, validIps, nativeSwitches, ref plan);

        return plan;
    }

    private static bool IsNonVolatile(Register canonical64) =>
        canonical64 is Register.RBX or Register.RBP or Register.RDI or Register.RSI
            or Register.R12 or Register.R13 or Register.R14 or Register.R15;

    private static bool SameMemOperand(Instruction a, Instruction b) =>
        a.Op1Kind == OpKind.Memory && b.Op1Kind == OpKind.Memory
        && a.MemoryBase == b.MemoryBase && a.MemoryIndex == b.MemoryIndex
        && a.MemoryIndexScale == b.MemoryIndexScale && a.MemoryDisplacement64 == b.MemoryDisplacement64;

    private static bool WritesRegister(Instruction insn, Register canonical64) =>
        insn.OpCount > 0 && insn.Op0Kind == OpKind.Register && CanonicalReg64(insn.Op0Register) == canonical64
        && insn.Mnemonic is not (Mnemonic.Cmp or Mnemonic.Test);

    private static Register CanonicalReg64(Register r) => r switch
    {
        Register.AL or Register.AH or Register.AX or Register.EAX or Register.RAX => Register.RAX,
        Register.BL or Register.BH or Register.BX or Register.EBX or Register.RBX => Register.RBX,
        Register.CL or Register.CH or Register.CX or Register.ECX or Register.RCX => Register.RCX,
        Register.DL or Register.DH or Register.DX or Register.EDX or Register.RDX => Register.RDX,
        Register.SIL or Register.SI or Register.ESI or Register.RSI => Register.RSI,
        Register.DIL or Register.DI or Register.EDI or Register.RDI => Register.RDI,
        Register.BPL or Register.BP or Register.EBP or Register.RBP => Register.RBP,
        Register.SPL or Register.SP or Register.ESP or Register.RSP => Register.RSP,
        Register.R8L or Register.R8W or Register.R8D or Register.R8 => Register.R8,
        Register.R9L or Register.R9W or Register.R9D or Register.R9 => Register.R9,
        Register.R10L or Register.R10W or Register.R10D or Register.R10 => Register.R10,
        Register.R11L or Register.R11W or Register.R11D or Register.R11 => Register.R11,
        Register.R12L or Register.R12W or Register.R12D or Register.R12 => Register.R12,
        Register.R13L or Register.R13W or Register.R13D or Register.R13 => Register.R13,
        Register.R14L or Register.R14W or Register.R14D or Register.R14 => Register.R14,
        Register.R15L or Register.R15W or Register.R15D or Register.R15 => Register.R15,
        _ => r,
    };
}
