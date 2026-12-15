using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Iced.Intel;
using LibCpp2IL.BinaryStructures;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.InstructionSets;

public partial class X86InstructionSet
{
    private sealed partial class InstructionLifter
    {
        /// <summary>
        /// A 64-bit store of a register that provably holds two packed <see cref="float"/> lanes:
        /// Win64 returns and passes a <c>Vector2</c> this way, and the compiler interleaves two
        /// scalar differences into one <c>unpcklps</c> before storing them. The two lanes are
        /// captured before the packer overwrites them and the store becomes two scalar stores.
        ///
        /// Only a proven packer is split: an <c>movsd</c> pair is indistinguishable from an 8-byte
        /// <see cref="double"/> or <see cref="long"/> copy, so those are left whole.
        /// </summary>
        private void PlanPackedPairStores(List<Instruction> native, List<int>[] predecessors,
            InstructionInfoFactory infoFactory)
        {
            for (var index = 0; index < native.Count; index++)
            {
                var store = native[index];
                if (store.Mnemonic is not (Mnemonic.Movsd or Mnemonic.Movq)
                    || store.Op0Kind != OpKind.Memory || store.Op1Kind != OpKind.Register
                    || !store.Op1Register.IsVectorRegister())
                    continue;

                if (!TryFindPackedPair(native, predecessors, index, store.Op1Register, infoFactory,
                        out var packer, out var low, out var high))
                    continue;

                var lowRegister = new ISIL.Register(null, $"PAIR_LO_{index}_{store.Op1Register}");
                var highRegister = new ISIL.Register(null, $"PAIR_HI_{index}_{store.Op1Register}");
                if (!_packedCaptures.TryGetValue(packer, out var captures))
                    _packedCaptures[packer] = captures = [];
                captures.Add((lowRegister, low));
                captures.Add((highRegister, high));
                _consumedPackers.Add(packer);
                _packedPairStores[index] = (lowRegister, highRegister);
            }
        }

        // Every path that reaches the store must arrive at one and the same packer, so the two
        // captured lanes describe the value on all of them.
        private bool TryFindPackedPair(List<Instruction> native, List<int>[] predecessors, int index, Register value,
            InstructionInfoFactory infoFactory, out int packer, out ISIL.IOperand low, out ISIL.IOperand high)
        {
            packer = -1;
            low = high = Imm(0L);
            var pending = new Stack<(int Index, Register Value)>();
            var visited = new HashSet<(int Index, Register Value)>();
            pending.Push((index, value));
            while (pending.TryPop(out var state))
            {
                if (!visited.Add(state))
                    continue;
                if (state.Index == 0 || predecessors[state.Index].Count == 0)
                    return false;

                foreach (var predecessor in predecessors[state.Index])
                {
                    var candidate = native[predecessor];
                    var register = state.Value;
                    if (candidate.FlowControl is FlowControl.Call or FlowControl.IndirectCall
                        && !(register is >= Register.XMM6 and <= Register.XMM15 && context?.AppContext.Binary is PE))
                        return false;
                    if (!WritesVectorRegister(candidate, register, infoFactory))
                    {
                        pending.Push((predecessor, register));
                        continue;
                    }

                    if (candidate.Op0Kind != OpKind.Register || candidate.Op0Register != register)
                        return false;

                    // A wide register copy carries the packed pair along with it.
                    if (candidate.Op1Kind == OpKind.Register
                        && candidate.Mnemonic is Mnemonic.Movaps or Mnemonic.Movups or Mnemonic.Movdqa or Mnemonic.Movdqu)
                    {
                        pending.Push((predecessor, candidate.Op1Register));
                        continue;
                    }

                    if (packer >= 0 && packer != predecessor)
                        return false;

                    if (candidate.Mnemonic == Mnemonic.Unpcklps && candidate.Op1Kind == OpKind.Register)
                    {
                        packer = predecessor;
                        low = ConvertOperand(candidate, 0);
                        high = ConvertOperand(candidate, 1);
                        continue;
                    }

                    // shufps xmm, xmm, 0 duplicates the low lane into both.
                    if (candidate.Mnemonic == Mnemonic.Shufps && candidate.Op1Kind == OpKind.Register
                        && (candidate.Immediate8 & 3) == 0 && ((candidate.Immediate8 >> 2) & 3) == 0)
                    {
                        packer = predecessor;
                        low = high = ConvertOperand(candidate, 0);
                        continue;
                    }

                    return false;
                }
            }

            return packer >= 0;
        }

        // MSVC stages a static Vector3's `.y`/`.z` pair via an 8-byte GPR load + stack spill, then
        // reads `.z` as a 32-bit GPR load from `[rsp+S+8]` (`mov rcx, [static+10h]; mov [rsp+S+4], rcx;
        // mov eax, [rsp+S+8]`). Resolve the 32-bit load directly to `[static+14h]` captured at the
        // 8-byte load so `.z` is never left reading an uninitialized/zeroed sub-slot.
        private void PlanSpilledHighDwordLoads(List<Instruction> native, List<int>[] predecessors,
            InstructionInfoFactory infoFactory)
        {
            for (var index = 0; index < native.Count; index++)
            {
                var load = native[index];
                if (load.Mnemonic != Mnemonic.Mov
                    || load.Op0Kind != OpKind.Register || !load.Op0Register.IsGPR32()
                    || load.Op1Kind != OpKind.Memory || !IsStackRelative(load)
                    || load.MemoryIndex != Register.None
                    || load.MemorySize is not (MemorySize.UInt32 or MemorySize.Int32 or MemorySize.DwordOffset)
                    || _packedExtracts.ContainsKey(index))
                    continue;

                var expectedStoreDisp = unchecked((int)load.MemoryDisplacement32) - 4;
                var currentIndex = index;
                for (var steps = 0; steps < 8; steps++)
                {
                    if (predecessors[currentIndex] is not [var pred])
                        break;

                    var candidate = native[pred];
                    if (candidate.FlowControl is FlowControl.Call or FlowControl.IndirectCall)
                        break;

                    if (candidate.OpCount > 0 && candidate.Op0Kind == OpKind.Memory
                        && candidate.Mnemonic is not (Mnemonic.Cmp or Mnemonic.Test or Mnemonic.Prefetchw))
                    {
                        var loadDisp = unchecked((int)load.MemoryDisplacement32);
                        if (candidate.Mnemonic == Mnemonic.Mov
                            && candidate.MemoryBase == load.MemoryBase
                            && candidate.MemoryIndex == Register.None
                            && candidate.MemorySize is MemorySize.UInt64 or MemorySize.Int64 or MemorySize.QwordOffset
                            && unchecked((int)candidate.MemoryDisplacement32) == expectedStoreDisp
                            && candidate.Op1Kind == OpKind.Register
                            && candidate.Op1Register.IsGPR64()
                            && TryFindGprMemoryLoad(native, predecessors, pred, candidate.Op1Register, infoFactory, out var load64Index, out var load64))
                        {
                            var sliceReg = new ISIL.Register(null, $"PACKED_SLICE_{index}_{load.Op0Register}");
                            if (!_packedCaptures.TryGetValue(load64Index, out var captures))
                                _packedCaptures[load64Index] = captures = [];
                            captures.Add((sliceReg, PackedMemorySlice(load64, 4)));
                            _packedExtracts[index] = sliceReg;
                            break;
                        }

                        // Allow intervening non-overlapping stack stores (e.g. `movsd [rsp+S], xmm7`
                        // writing `[S..S+8)` between `mov [rsp+S+4], rcx` and `mov eax, [rsp+S+8]`).
                        if (candidate.MemoryBase == load.MemoryBase
                            && candidate.MemoryIndex == Register.None
                            && candidate.MemorySize.GetSize() is > 0 and var storeSize)
                        {
                            var storeDisp = unchecked((int)candidate.MemoryDisplacement32);
                            if (storeDisp + storeSize <= loadDisp || storeDisp >= loadDisp + 4)
                            {
                                currentIndex = pred;
                                continue;
                            }
                        }

                        break;
                    }

                    currentIndex = pred;
                }
            }
        }

        private static bool TryFindGprMemoryLoad(List<Instruction> native, List<int>[] predecessors, int startIndex,
            Register gpr, InstructionInfoFactory infoFactory, out int loadIndex, out Instruction loadInsn)
        {
            loadIndex = -1;
            loadInsn = default;
            var currentIndex = startIndex;
            var currentGpr = gpr;

            for (var steps = 0; steps < 16; steps++)
            {
                if (predecessors[currentIndex] is not [var pred])
                    return false;

                var candidate = native[pred];
                if (candidate.FlowControl is FlowControl.Call or FlowControl.IndirectCall)
                    return false;

                if (WritesGpr(candidate, currentGpr, infoFactory))
                {
                    if (candidate.Mnemonic == Mnemonic.Mov && candidate.Op0Kind == OpKind.Register
                        && candidate.Op0Register.GetFullRegister() == currentGpr.GetFullRegister())
                    {
                        if (candidate.Op1Kind == OpKind.Register && candidate.Op1Register.IsGPR64())
                        {
                            currentGpr = candidate.Op1Register;
                            currentIndex = pred;
                            continue;
                        }

                        if (candidate.Op1Kind == OpKind.Memory
                            && !IsStackRelative(candidate)
                            && candidate.MemoryIndex == Register.None
                            && candidate.MemorySize is MemorySize.UInt64 or MemorySize.Int64 or MemorySize.QwordOffset)
                        {
                            loadIndex = pred;
                            loadInsn = candidate;
                            return true;
                        }
                    }

                    return false;
                }

                if (candidate.OpCount > 0 && candidate.Op0Kind == OpKind.Memory
                    && candidate.Mnemonic is not (Mnemonic.Cmp or Mnemonic.Test or Mnemonic.Prefetchw))
                    return false;

                currentIndex = pred;
            }

            return false;
        }

        // MSVC stages a static Vector3's `.y`/`.z` pair via an 8-byte GPR load + stack spill
        // (`mov rcx, [static+10h]; mov [rsp+S+4], rcx; movsd xmm2, [rsp+S]; movss xmm2, xmm0`).
        // Reading back from `[rsp+S+4]` directly is fragile when `[rsp+S]` is later reused as a
        // call's Vector3 buffer; resolve through the immediately preceding GPR spill to `[static+10h]`.
        private bool TryResolveSpilledStackSlice(List<Instruction> native, List<int>[] predecessors, int loadIndex,
            Instruction load, int offset, InstructionInfoFactory infoFactory, out ISIL.IOperand source)
        {
            source = Imm(0L);
            if (!IsStackRelative(load))
                return false;

            var targetDisp = unchecked((int)load.MemoryDisplacement32) + offset;
            var currentIndex = loadIndex;
            for (var steps = 0; steps < 8; steps++)
            {
                if (predecessors[currentIndex] is not [var pred])
                    return false;

                var candidate = native[pred];
                if (candidate.FlowControl is FlowControl.Call or FlowControl.IndirectCall)
                    return false;

                if (candidate.OpCount > 0 && candidate.Op0Kind == OpKind.Memory
                    && candidate.Mnemonic is not (Mnemonic.Cmp or Mnemonic.Test or Mnemonic.Prefetchw))
                {
                    if (candidate.Mnemonic == Mnemonic.Mov
                        && candidate.MemoryBase == load.MemoryBase
                        && candidate.MemoryIndex == Register.None
                        && unchecked((int)candidate.MemoryDisplacement32) == targetDisp
                        && candidate.Op1Kind == OpKind.Register
                        && candidate.Op1Register.IsGPR64()
                        && TryResolveGprPackedSlice(native, predecessors, pred, candidate.Op1Register, 0, infoFactory, out var gprSource))
                    {
                        source = gprSource;
                        return true;
                    }

                    return false;
                }

                currentIndex = pred;
            }

            return false;
        }

        private bool TryResolveGprPackedSlice(List<Instruction> native, List<int>[] predecessors, int movqIndex,
            Register gpr, int offset, InstructionInfoFactory infoFactory, out ISIL.IOperand source)
        {
            source = Imm(0L);
            var originalGpr = gpr;
            var currentIndex = movqIndex;
            var currentGpr = gpr;
            var sawMemoryStore = false;

            for (var steps = 0; steps < 64; steps++)
            {
                if (currentIndex == 0)
                {
                    if (context != null && IsWin64EightByteStructParameter(context, currentGpr))
                    {
                        source = new ISIL.MemoryOperand(new ISIL.Register(null, X86Utils.GetRegisterName(originalGpr)), addend: offset);
                        return true;
                    }
                    return false;
                }

                if (predecessors[currentIndex] is not [var pred])
                    return false;

                var candidate = native[pred];
                if (candidate.FlowControl is FlowControl.Call or FlowControl.IndirectCall)
                {
                    if (currentGpr == Register.RAX && candidate.FlowControl == FlowControl.Call
                        && candidate.Op0Kind == OpKind.NearBranch64 && context != null
                        && ReturnsEightByteStruct(context.AppContext, candidate.NearBranchTarget))
                    {
                        source = new ISIL.MemoryOperand(new ISIL.Register(null, X86Utils.GetRegisterName(originalGpr)), addend: offset);
                        return true;
                    }

                    if (IsWin64VolatileGpr(currentGpr))
                        return false;

                    sawMemoryStore = true;
                    currentIndex = pred;
                    continue;
                }

                if (WritesGpr(candidate, currentGpr, infoFactory))
                {
                    if (candidate.Mnemonic == Mnemonic.Mov && candidate.Op0Kind == OpKind.Register
                        && candidate.Op0Register.GetFullRegister() == currentGpr.GetFullRegister())
                    {
                        if (candidate.Op1Kind == OpKind.Register && candidate.Op1Register.IsGPR64())
                        {
                            currentGpr = candidate.Op1Register;
                            currentIndex = pred;
                            continue;
                        }

                        if (!sawMemoryStore && candidate.Op1Kind == OpKind.Memory
                            && candidate.MemorySize is MemorySize.UInt64 or MemorySize.Int64 or MemorySize.QwordOffset)
                        {
                            source = PackedMemorySlice(candidate, offset);
                            return true;
                        }
                    }

                    return false;
                }

                if (candidate.OpCount > 0 && candidate.Op0Kind == OpKind.Memory
                    && candidate.Mnemonic is not (Mnemonic.Cmp or Mnemonic.Test or Mnemonic.Prefetchw))
                    sawMemoryStore = true;

                currentIndex = pred;
            }

            return false;
        }

        private static bool IsWin64EightByteStructParameter(MethodAnalysisContext method, Register gpr)
        {
            if (method.AppContext.Binary is not PE || method.AppContext.Binary.is32Bit)
                return false;

            var slot = gpr switch
            {
                Register.RCX => 0,
                Register.RDX => 1,
                Register.R8 => 2,
                Register.R9 => 3,
                _ => -1,
            };
            if (slot < 0)
                return false;

            var hiddenBuffer = method.AppContext.InstructionSet.CallingConventionResolver?.ReturnsViaHiddenBuffer(method) == true ? 1 : 0;
            var thisSlot = method.IsStatic ? 0 : 1;
            var paramIndex = slot - hiddenBuffer - thisSlot;
            if (paramIndex < 0 || paramIndex >= method.Parameters.Count)
                return false;

            return IsEightByteStruct(method.Parameters[paramIndex].ParameterType);
        }

        private static bool ReturnsEightByteStruct(ApplicationAnalysisContext app, ulong targetAddress)
        {
            if (app.Binary is not PE || app.Binary.is32Bit)
                return false;

            if (!app.MethodsByAddress.TryGetValue(targetAddress, out var methods) || methods.Count == 0)
                return false;

            return methods.All(m => IsEightByteStruct(m.ReturnType));
        }

        private static bool IsEightByteStruct(TypeAnalysisContext type) =>
            type.IsValueType && !type.IsEnumType && !type.Type.IsIl2CppPrimitive()
            && GenericInstanceFieldLayout.ValueTypeSize(type, 8) == 8;

        private static bool IsWin64VolatileGpr(Register reg) => reg.GetFullRegister() is
            Register.RAX or Register.RCX or Register.RDX or Register.R8 or Register.R9 or Register.R10 or Register.R11;

        private static bool WritesGpr(Instruction instruction, Register register, InstructionInfoFactory infoFactory)
        {
            var info = infoFactory.GetInfo(instruction);
            var full = register.GetFullRegister();
            foreach (var operation in info.GetUsedRegisters())
                if (operation.Register.GetFullRegister() == full
                    && operation.Access is OpAccess.Write or OpAccess.CondWrite or OpAccess.ReadWrite or OpAccess.ReadCondWrite)
                    return true;
            return false;
        }
    }
}
