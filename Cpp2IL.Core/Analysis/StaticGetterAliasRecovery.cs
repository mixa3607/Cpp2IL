using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Extensions;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Iced.Intel;
using IcedReg = Iced.Intel.Register;
using Instruction = Cpp2IL.Core.ISIL.Instruction;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// Resolves calls to unlisted compiler-outlined static property getter stubs
/// (e.g. duplicated <c>Singleton.get_Instance()</c> / <c>InputManager.get_IsGamePad()</c> copies)
/// back to the managed static <c>get_*</c> method on the same declaring type.
/// </summary>
public static class StaticGetterAliasRecovery
{
    private static readonly ConcurrentDictionary<ApplicationAnalysisContext, ConcurrentDictionary<ulong, MethodAnalysisContext?>> Cache = new();

    public static void Run(MethodAnalysisContext method)
    {
        var app = method.AppContext;
        if (app.Binary.PointerSizeBytes != 8 || app.InstructionSet is not X86InstructionSet)
            return;

        var cc = app.InstructionSet.CallingConventionResolver;
        var cfg = method.ControlFlowGraph!;

        foreach (var instruction in cfg.Instructions)
        {
            if (!instruction.IsCall || instruction.Operands[0] is not Immediate target)
                continue;

            if (app.MethodsByAddress.ContainsKey(target.UnsignedValue))
                continue;

            if (ResolveAlias(app, target.UnsignedValue) is not { } getter)
                continue;

            if (BaseCallingConventionResolver.IsFloatingPoint(getter.ReturnType) || cc?.ReturnsViaHiddenBuffer(getter) == true)
                continue;

            if (getter.IsVoid)
                instruction.OpCode = OpCode.CallVoid;

            instruction.SetOperand(0, getter);
            cc?.RemapRawArguments(instruction, getter);
        }
    }

    private static MethodAnalysisContext? ResolveAlias(ApplicationAnalysisContext app, ulong va)
    {
        var map = Cache.GetOrAdd(app, _ => new ConcurrentDictionary<ulong, MethodAnalysisContext?>());
        return map.GetOrAdd(va, addr => ResolveAliasUncached(app, addr));
    }

    private static MethodAnalysisContext? ResolveAliasUncached(ApplicationAnalysisContext app, ulong va)
    {
        var insns = X86Utils.GetMethodBodyAtVirtAddressNew(va, false, app);
        var count = insns.Count;
        while (count > 0 && insns[count - 1].Mnemonic is Mnemonic.Int3 or Mnemonic.Nop)
            count--;

        if (count is < 4 or > 32 || insns[count - 1].Mnemonic != Mnemonic.Ret)
            return null;

        var kfa = app.GetOrCreateKeyFunctionAddresses();
        var endIp = insns[count - 1].IP;
        var lib = app.LibCpp2IlContext;

        ulong typeInfoAddr = 0;
        var typeInfoRegs = new HashSet<IcedReg>();
        var staticFieldsRegs = new HashSet<IcedReg>();
        ulong? returnOffset = null;

        for (var idx = 0; idx < count; idx++)
        {
            var i = insns[idx];
            switch (i.Mnemonic)
            {
                case Mnemonic.Sub when i.Op0Register == IcedReg.RSP:
                case Mnemonic.Add when i.Op0Register == IcedReg.RSP:
                case Mnemonic.Or when i.HasLockPrefix && i.Op0Kind == OpKind.Memory && i.MemoryBase == IcedReg.RSP:
                case Mnemonic.Nop:
                case Mnemonic.Ret:
                    break;

                case Mnemonic.Cmp when i.Op0Kind == OpKind.Memory && i.IsIPRelativeMemoryOperand:
                case Mnemonic.Cmp when i.Op0Kind == OpKind.Memory && i.MemoryDisplacement64 == (ulong)Il2CppRuntimeOffsets.ClassCctorFinished(app) && typeInfoRegs.Contains(i.MemoryBase):
                case Mnemonic.Mov when i.Op0Kind == OpKind.Memory && i.IsIPRelativeMemoryOperand && i.Op1Kind.IsImmediate():
                    break;

                case Mnemonic.Je:
                case Mnemonic.Jne:
                {
                    var br = i.NearBranchTarget;
                    if (br < va || br > endIp)
                        return null;
                    break;
                }

                case Mnemonic.Call:
                {
                    if (i.Op0Kind is OpKind.Register or OpKind.Memory)
                        return null;
                    var callee = i.NearBranchTarget;
                    if (callee != kfa.il2cpp_codegen_initialize_runtime_metadata
                        && callee != kfa.il2cpp_codegen_initialize_runtime_metadata_inline
                        && callee != kfa.il2cpp_codegen_initialize_method
                        && callee != kfa.il2cpp_runtime_class_init_export
                        && callee != kfa.il2cpp_runtime_class_init_actual
                        && callee != kfa.il2cpp_codegen_runtime_class_init)
                        return null;
                    typeInfoRegs.Clear();
                    staticFieldsRegs.Clear();
                    break;
                }

                case Mnemonic.Lea when i.Op0Kind == OpKind.Register && i.IsIPRelativeMemoryOperand:
                {
                    var addr = i.IPRelativeMemoryAddress;
                    if (lib.GetTypeGlobalByAddress(addr) != null)
                    {
                        if (typeInfoAddr != 0 && typeInfoAddr != addr)
                            return null;
                        typeInfoAddr = addr;
                    }
                    break;
                }

                case Mnemonic.Mov or Mnemonic.Movzx or Mnemonic.Movsx:
                {
                    if (i.Op0Kind != OpKind.Register)
                        return null;

                    var dst = CanonicalReg(i.Op0Register);

                    if (i.Op1Kind == OpKind.Register)
                    {
                        var src = CanonicalReg(i.Op1Register);
                        var wasTypeInfo = typeInfoRegs.Contains(src);
                        var wasStaticFields = staticFieldsRegs.Contains(src);
                        typeInfoRegs.Remove(dst);
                        staticFieldsRegs.Remove(dst);
                        if (wasTypeInfo)
                            typeInfoRegs.Add(dst);
                        if (wasStaticFields)
                            staticFieldsRegs.Add(dst);
                        break;
                    }

                    if (i.Op1Kind != OpKind.Memory)
                        return null;

                    if (i.IsIPRelativeMemoryOperand)
                    {
                        typeInfoRegs.Remove(dst);
                        staticFieldsRegs.Remove(dst);
                        var addr = i.IPRelativeMemoryAddress;
                        if (lib.GetTypeGlobalByAddress(addr) == null)
                            return null;
                        if (typeInfoAddr != 0 && typeInfoAddr != addr)
                            return null;
                        typeInfoAddr = addr;
                        typeInfoRegs.Add(dst);
                        break;
                    }

                    if (i.MemoryIndex != IcedReg.None)
                        return null;

                    var memBase = CanonicalReg(i.MemoryBase);
                    var baseIsTypeInfo = typeInfoRegs.Contains(memBase);
                    var baseIsStaticFields = staticFieldsRegs.Contains(memBase);

                    typeInfoRegs.Remove(dst);
                    staticFieldsRegs.Remove(dst);

                    if (i.MemoryDisplacement64 == (ulong)Il2CppRuntimeOffsets.ClassStaticFields(app) && baseIsTypeInfo)
                    {
                        staticFieldsRegs.Add(dst);
                        break;
                    }

                    if (dst == IcedReg.RAX && baseIsStaticFields)
                    {
                        returnOffset = i.MemoryDisplacement64;
                        break;
                    }

                    return null;
                }

                default:
                    return null;
            }
        }

        if (typeInfoAddr == 0 || returnOffset is not { } fieldOffset)
            return null;

        if (lib.GetTypeGlobalByAddress(typeInfoAddr) is not { } typeGlobal)
            return null;

        var ownerType = app.ResolveIl2CppType(typeGlobal);
        if (ownerType == null)
            return null;

        var field = ownerType.Fields.FirstOrDefault(f =>
            f.IsStatic
            && (f.Attributes & FieldAttributes.Literal) == 0
            && f.BackingData?.FieldOffset == (long)fieldOffset);

        if (field == null)
            return null;

        if (!field.Name.StartsWith("<", StringComparison.Ordinal)
            || !field.Name.EndsWith(">k__BackingField", StringComparison.Ordinal))
            return null;

        var propName = field.Name[1..^">k__BackingField".Length];
        var getterName = $"get_{propName}";

        return ownerType.Methods.FirstOrDefault(m =>
            m.IsStatic
            && m.Parameters.Count == 0
            && m.Name == getterName
            && ReferenceEquals(m.ReturnType, field.FieldType));
    }

    private static IcedReg CanonicalReg(IcedReg r) => r switch
    {
        IcedReg.AL or IcedReg.AX or IcedReg.EAX or IcedReg.RAX => IcedReg.RAX,
        IcedReg.BL or IcedReg.BX or IcedReg.EBX or IcedReg.RBX => IcedReg.RBX,
        IcedReg.CL or IcedReg.CX or IcedReg.ECX or IcedReg.RCX => IcedReg.RCX,
        IcedReg.DL or IcedReg.DX or IcedReg.EDX or IcedReg.RDX => IcedReg.RDX,
        IcedReg.SIL or IcedReg.SI or IcedReg.ESI or IcedReg.RSI => IcedReg.RSI,
        IcedReg.DIL or IcedReg.DI or IcedReg.EDI or IcedReg.RDI => IcedReg.RDI,
        IcedReg.BPL or IcedReg.BP or IcedReg.EBP or IcedReg.RBP => IcedReg.RBP,
        IcedReg.SPL or IcedReg.SP or IcedReg.ESP or IcedReg.RSP => IcedReg.RSP,
        IcedReg.R8L or IcedReg.R8W or IcedReg.R8D or IcedReg.R8 => IcedReg.R8,
        IcedReg.R9L or IcedReg.R9W or IcedReg.R9D or IcedReg.R9 => IcedReg.R9,
        IcedReg.R10L or IcedReg.R10W or IcedReg.R10D or IcedReg.R10 => IcedReg.R10,
        IcedReg.R11L or IcedReg.R11W or IcedReg.R11D or IcedReg.R11 => IcedReg.R11,
        IcedReg.R12L or IcedReg.R12W or IcedReg.R12D or IcedReg.R12 => IcedReg.R12,
        IcedReg.R13L or IcedReg.R13W or IcedReg.R13D or IcedReg.R13 => IcedReg.R13,
        IcedReg.R14L or IcedReg.R14W or IcedReg.R14D or IcedReg.R14 => IcedReg.R14,
        IcedReg.R15L or IcedReg.R15W or IcedReg.R15D or IcedReg.R15 => IcedReg.R15,
        _ => r,
    };
}
