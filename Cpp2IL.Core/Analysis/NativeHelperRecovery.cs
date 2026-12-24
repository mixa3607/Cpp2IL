using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Iced.Intel;
using LibCpp2IL.PE;
using NativeInstruction = Iced.Intel.Instruction;
using Instruction = Cpp2IL.Core.ISIL.Instruction;
using MemoryOperand = Cpp2IL.Core.ISIL.MemoryOperand;
using Register = Iced.Intel.Register;

namespace Cpp2IL.Core.Analysis;

internal static class NativeHelperRecovery
{
    private const string Vector3 = "UnityEngine.Vector3";
    private static readonly ConcurrentDictionary<ApplicationAnalysisContext, (MethodAnalysisContext Method, NativeInstruction[] Body)[]> VectorBodies = new();
    private static readonly ConcurrentDictionary<(ApplicationAnalysisContext App, ulong Address), MethodAnalysisContext?> VectorMatches = new();
    private static readonly ConcurrentDictionary<ApplicationAnalysisContext, TypeAnalysisContext?> VectorTypes = new();
    private static readonly ConcurrentDictionary<(ApplicationAnalysisContext App, ulong Address), bool> ClassInitWrappers = new();

    internal static bool IsWin64(ApplicationAnalysisContext app) =>
        app.Binary is PE { is32Bit: false } && app.InstructionSet is X86InstructionSet;

    internal static InstructionList ReadInstructions(ApplicationAnalysisContext app, ulong address, int limit)
    {
        if (!app.Binary.TryMapVirtualAddressToRaw(address, out var offset) || offset < 0)
            return new();

        var bytes = app.Binary.GetRawBinaryContent();
        if (offset >= bytes.Length)
            return new();

        return X86Utils.Disassemble(bytes.Slice((int)offset, Math.Min(bytes.Length - (int)offset, limit)), address, false);
    }

    internal static bool IsClassInitWrapper(ApplicationAnalysisContext app, ulong address) =>
        IsWin64(app) && ClassInitWrappers.GetOrAdd((app, address), key => MatchClassInitWrapper(key.App, key.Address));

    private static bool MatchClassInitWrapper(ApplicationAnalysisContext app, ulong address)
    {
        var instructions = ReadInstructions(app, address, 55).ToArray();
        if (instructions is not
            [
                { Code: Code.Push_r64, Op0Register: Register.RBX },
                { Code: Code.Sub_rm64_imm8, Op0Register: Register.RSP, Immediate8: 0x20 },
                { Mnemonic: Mnemonic.Mov, Op0Register: Register.RBX, Op1Register: Register.RCX },
                { Code: Code.Call_rel32_64, NearBranchTarget: var initialize },
                { Code: Code.Cmp_rm32_imm8, Op0Kind: OpKind.Memory, MemoryBase: Register.RBX, MemoryIndex: Register.None, MemoryDisplacement64: 0xD8, Immediate8: 0 },
                { Mnemonic: Mnemonic.Jne, NearBranchTarget: var failure },
                { Mnemonic: Mnemonic.Mov, Op0Register: Register.RAX, Op1Register: Register.RBX },
                { Code: Code.Add_rm64_imm8, Op0Register: Register.RSP, Immediate8: 0x20 },
                { Code: Code.Pop_r64, Op0Register: Register.RBX },
                { Mnemonic: Mnemonic.Ret },
                { Code: Code.Mov_r32_rm32, Op0Register: Register.ECX, Op1Kind: OpKind.Memory, MemoryBase: Register.RBX, MemoryIndex: Register.None, MemoryDisplacement64: 0xD8, IP: var failureStart },
                { Code: Code.Call_rel32_64, NearBranchTarget: var handleTarget },
                { Mnemonic: Mnemonic.Mov, Op0Register: Register.RCX, Op1Register: Register.RAX },
                { Mnemonic: Mnemonic.Xor, Op0Register: Register.EDX, Op1Register: Register.EDX },
                { Code: Code.Call_rel32_64, NearBranchTarget: var raise },
                ..
            ] || failure != failureStart)
            return false;

        var getHandle = app.Binary.GetVirtualAddressOfExportedFunctionByName("il2cpp_gchandle_get_target");
        if (getHandle == 0 || (handleTarget != getHandle && handleTarget != app.InstructionSet.GetThunkTarget(app, getHandle)))
            return false;

        var known = app.GetOrCreateKeyFunctionAddresses();
        // The exported entry point can be a thunk of the same runtime initializer.
        return (initialize == known.il2cpp_runtime_class_init_actual
                || initialize == known.il2cpp_runtime_class_init_export
                || IsClassMetadataInitializer(app, initialize))
            && (raise == known.il2cpp_vm_exception_raise || ThrowHelperRecovery.IsExceptionRaiser(app, raise));
    }

    private static bool IsClassMetadataInitializer(ApplicationAnalysisContext app, ulong address)
    {
        // The codegen wrapper can initialize Il2CppClass metadata instead of running the
        // static constructor. Its inner helper tests the initialized bit and immediately
        // returns on that path.
        var initFlagOffset = (ulong)Il2CppRuntimeOffsets.ClassInitialisedFlag(app);
        var body = ReadInstructions(app, address, 0x60)
            .TakeWhile(i => i.Mnemonic is not (Mnemonic.Int3 or Mnemonic.INVALID)).ToArray();
        return body is
            [
                { Code: Code.Push_r64, Op0Register: Register.RBX },
                { Code: Code.Sub_rm64_imm8, Op0Register: Register.RSP, Immediate8: 0x20 },
                { Mnemonic: Mnemonic.Mov, Op0Register: Register.RBX, Op1Register: Register.RCX },
                { Code: Code.Test_rm8_imm8, Op0Kind: OpKind.Memory, MemoryBase: Register.RCX, MemoryIndex: Register.None, MemoryDisplacement64: var flagDisp, Immediate8: 2 },
                { Mnemonic: Mnemonic.Jne, NearBranchTarget: var initialized },
                ..,
                { Code: Code.Add_rm64_imm8, Op0Register: Register.RSP, Immediate8: 0x20, IP: var epilogue },
                { Code: Code.Pop_r64, Op0Register: Register.RBX },
                { Mnemonic: Mnemonic.Ret }
            ] && flagDisp == initFlagOffset && initialized == epilogue;
    }

    internal static MethodAnalysisContext? ResolveVectorHelper(ApplicationAnalysisContext app, ulong address) =>
        IsWin64(app) ? VectorMatches.GetOrAdd((app, address), key => MatchVectorBody(key.App, key.Address)) : null;

    private static MethodAnalysisContext? MatchVectorBody(ApplicationAnalysisContext app, ulong address)
    {
        var templates = VectorBodies.GetOrAdd(app, GetVectorBodies);
        if (templates.Length == 0)
            return null;

        var body = NormalizeVectorBody(ReadInstructions(app, address, 0x180), address);
        return body == null ? null : templates.FirstOrDefault(template => body.SequenceEqual(template.Body)).Method;
    }

    private static (MethodAnalysisContext Method, NativeInstruction[] Body)[] GetVectorBodies(ApplicationAnalysisContext app)
    {
        if (app.LibCpp2IlContext.ReflectionCache.GetTypeByFullName(Vector3) is not { } vectorDefinition
            || app.ResolveContextForType(vectorDefinition) is not { } vector)
            return [];

        List<(MethodAnalysisContext, NativeInstruction[])> bodies = [];
        foreach (var method in vector.Methods)
        {
            if (method is not ({ Name: "get_magnitude", IsStatic: false, Parameters.Count: 0 }
                    or { Name: "Angle", IsStatic: true, Parameters: [{ ParameterType.FullName: Vector3 }, { ParameterType.FullName: Vector3 }] })
                || method.ReturnType.FullName != "System.Single" || method.UnderlyingPointer == 0)
                continue;

            var address = method.UnderlyingPointer;
            if (NormalizeVectorBody(ReadInstructions(app, address, 0x180), address) is { } body)
                bodies.Add((method, body));
        }
        return bodies.ToArray();
    }

    private static NativeInstruction[]? NormalizeVectorBody(InstructionList decoded, ulong start)
    {
        var body = decoded.TakeWhile(i => i.Mnemonic is not (Mnemonic.Ret or Mnemonic.Int3 or Mnemonic.INVALID)).ToArray();
        if (body.Length == 0 || decoded.Count <= body.Length || decoded[body.Length].Mnemonic != Mnemonic.Ret)
            return null;

        // Clones have their own once-only metadata flag. Keep every other data reference
        // and call target exact, including the float constants and the CRT sqrt/acos.
        var guard = body.FirstOrDefault(i => i.IsIPRelativeMemoryOperand);
        if (guard is not { Code: Code.Cmp_rm8_imm8, Immediate8: 0 } ||
            body.Count(i => i.IsIPRelativeMemoryOperand && i.IPRelativeMemoryAddress == guard.IPRelativeMemoryAddress) != 2 ||
            !body.Any(i => i is { Code: Code.Mov_rm8_imm8, Immediate8: 1, IsIPRelativeMemoryOperand: true }
                           && i.IPRelativeMemoryAddress == guard.IPRelativeMemoryAddress))
            return null;

        var end = decoded[body.Length].NextIP;
        return decoded.Take(body.Length + 1).Select(i =>
        {
            if (i.IsIPRelativeMemoryOperand && i.IPRelativeMemoryAddress == guard.IPRelativeMemoryAddress)
                i.MemoryDisplacement64 = 0;
            if (i.Op0Kind == OpKind.NearBranch64 && i.NearBranch64 >= start && i.NearBranch64 < end)
                i.NearBranch64 -= start;
            i.NextIP -= start;
            return i;
        }).ToArray();
    }

    internal static void RecoverValueCopies(MethodAnalysisContext method)
    {
        if (!IsWin64(method.AppContext))
            return;

        var cfg = method.ControlFlowGraph!;
        foreach (var call in cfg.Instructions)
        {
            if (call is not { OpCode: OpCode.Call, IsTerminalCall: false, Operands: [Immediate address, LocalVariable result, var dstOp, var arg1Op, Immediate length, ..] }
                || length.Value <= 0
                || cfg.Instructions.Any(other => !ReferenceEquals(other, call)
                    && other.Operands.Any(operand => References(operand, result))))
                continue;

            var sym = NativeHintMethodResolver.GetNormalizedSymbol(method.AppContext, address.UnsignedValue);
            if (sym is "memcpy" or "memmove")
            {
                if (dstOp is AddressOf { Target: LocalVariable destination }
                    && arg1Op is AddressOf { Target: LocalVariable source }
                    && destination.Register.Name != source.Register.Name
                    && destination.Type is { IsValueType: true, Definition: not null } type
                    && ReferenceEquals(source.Type, type)
                    && TypeSizes.UnboxedSize(type, 8) == length.Value)
                {
                    call.OpCode = OpCode.Move;
                    call.SetOperands(destination, source);
                    call.ImplicitDefinition = null;
                }
                else if (dstOp is AddressOf { Target: LocalVariable dstLocal }
                    && arg1Op is LocalVariable { Type: ByRefTypeAnalysisContext { ElementType: { IsValueType: true, Definition: not null } srcElem } } srcPtr
                    && ReferenceEquals(dstLocal.Type, srcElem)
                    && TypeSizes.UnboxedSize(srcElem, 8) == length.Value)
                {
                    call.OpCode = OpCode.Move;
                    call.SetOperands(dstLocal, new MemoryOperand(srcPtr));
                    call.ImplicitDefinition = null;
                }
                else if (dstOp is LocalVariable { Type: ByRefTypeAnalysisContext { ElementType: { IsValueType: true, Definition: not null } dstElem } } dstPtr
                    && arg1Op is AddressOf { Target: LocalVariable srcLocal }
                    && ReferenceEquals(srcLocal.Type, dstElem)
                    && TypeSizes.UnboxedSize(dstElem, 8) == length.Value)
                {
                    call.OpCode = OpCode.Move;
                    call.SetOperands(new MemoryOperand(dstPtr), srcLocal);
                    call.ImplicitDefinition = null;
                }
            }
            else if (sym == "memset"
                && dstOp is AddressOf { Target: LocalVariable zeroDst }
                && arg1Op is Immediate { Value: 0 }
                && zeroDst.Type is { IsValueType: true, Definition: not null } zeroType
                && !zeroType.HasAnyGenericParameters()
                && TypeSizes.UnboxedSize(zeroType, 8) == length.Value)
            {
                call.OpCode = OpCode.Newobj;
                call.SetOperands(zeroDst, zeroType);
                call.ImplicitDefinition = null;
            }
        }
    }

    private static bool References(IOperand operand, LocalVariable local) =>
        Instruction.EnumerateLocals(operand, includeStaticFieldReceivers: true).Any(used => ReferenceEquals(used, local));

    internal static void RecoverVectorAngles(MethodAnalysisContext method)
    {
        if (!IsWin64(method.AppContext) || ResolveVectorType(method.AppContext) is not { } vectorType)
            return;

        foreach (var call in method.ControlFlowGraph!.Instructions)
        {
            if (call is not { OpCode: OpCode.Call, Operands: [Immediate address, _, var left, var right, ..] }
                || ResolveVectorHelper(method.AppContext, address.UnsignedValue) is not { Name: "Angle" } angle
                || !TryVectorValue(vectorType, left, out var leftValue) || !TryVectorValue(vectorType, right, out var rightValue)
                || !call.TrySelectFloatingCallResult(angle))
                continue;

            call.SetOperands(angle, call.Operands[1], leftValue, rightValue);
        }
    }

    private static TypeAnalysisContext? ResolveVectorType(ApplicationAnalysisContext app) =>
        VectorTypes.GetOrAdd(app, application =>
            application.LibCpp2IlContext.ReflectionCache.GetTypeByFullName(Vector3) is { } definition
                ? application.ResolveContextForType(definition)
                : null);

    private static bool TryVectorValue(TypeAnalysisContext vectorType, IOperand operand, out IOperand value)
    {
        switch (operand)
        {
            case AddressOf { Target: LocalVariable addressed }:
                // Both parameters are by value, but a struct that does not fit an argument register
                // is passed by pointer. The callee reads all twelve bytes, so the referent is a
                // Vector3 even when inference typed the slot from an unrelated earlier write.
                if (!IsSameVector(addressed.Type) && !TakeOverLocal(addressed))
                {
                    value = null!;
                    return false;
                }

                value = addressed;
                return true;
            case LocalVariable local when IsSameVector(local.Type) || TakeOverLocal(local):
                value = local;
                return true;
            case LocalVariable { Type: ByRefTypeAnalysisContext { ElementType.FullName: Vector3 } } pointer:
                value = new MemoryOperand(pointer);
                return true;
            default:
                value = null!;
                return false;
        }

        bool IsSameVector(TypeAnalysisContext? type) => type != null && type.FullName == Vector3;

        // Only a slot with no evidence of its own, or one that only ever held a scalar, can be
        // adopted; a proven different struct would contradict what the callee reads.
        bool TakeOverLocal(LocalVariable local)
        {
            if (local.Type is { } type && (!type.IsValueType || TypeSizes.UnboxedSize(type, 8) > 8))
                return false;
            local.Type = vectorType;
            return true;
        }
    }
}
