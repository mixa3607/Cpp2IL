using System;
using System.Collections.Generic;
using System.Linq;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core;

public static partial class IlGenerator
{
    private enum StackKind
    {
        Unknown,
        Int32,
        Int64,
        NativeInt,
        Float32,
        Float64,
        ManagedPtr,
        Null,
        Object,
        ValueType,
        GenericParam,
    }

    private readonly record struct StackSlot(StackKind Kind, TypeSignature? Type = null, bool IsNewObjectCtor = false);

    private static void VerifyEmittedCil(MethodAnalysisContext context, MethodDefinition definition, CilMethodBody body, IMethodDescriptor writeLine)
    {
        var instructions = body.Instructions;
        if (instructions.Count == 0)
            return;

        var reported = new HashSet<string>(StringComparer.Ordinal);
        void Report(string code, string message)
        {
            if (reported.Add($"{code}:{message}"))
                context.RecordRecoveryIssue(code, message);
        }

        var runtimeContext = definition.DeclaringModule?.RuntimeContext;

        // 1. Check locals & instruction operands for leaked IL2CPP shared-generic stand-ins
        var declaringFullName = context.DeclaringType?.DefaultFullName ?? "";
        var insideSharedGenericType = declaringFullName is "System.__Canon" or "Unity.IL2CPP.Metadata.__Il2CppFullySharedGenericType";
        if (!insideSharedGenericType)
        {
            foreach (var local in body.LocalVariables)
            {
                if (ContainsSharedGenericPlaceholder(local.VariableType))
                    Report("SharedGenericLeak", $"Shared generic placeholder leaked in local type: {local.VariableType.FullName}");
            }

            foreach (var inst in instructions)
            {
                if (OperandContainsSharedGenericPlaceholder(inst.Operand, runtimeContext))
                    Report("SharedGenericLeak", $"Shared generic placeholder leaked in {inst.OpCode.Mnemonic} {inst.Operand}");
            }
        }

        // 2. Forward worklist stack-type verification over basic blocks
        instructions.CalculateOffsets();
        var indexByOffset = new Dictionary<int, int>(instructions.Count);
        for (var i = 0; i < instructions.Count; i++)
            indexByOffset[instructions[i].Offset] = i;

        var entryStacks = new Dictionary<int, StackSlot[]>();
        var worklist = new Queue<int>();
        entryStacks[0] = [];
        worklist.Enqueue(0);

        foreach (var handler in body.ExceptionHandlers)
        {
            if (handler.HandlerType == CilExceptionHandlerType.Finally
                && handler.HandlerStart != null
                && indexByOffset.TryGetValue(handler.HandlerStart.Offset, out var hIdx)
                && !entryStacks.ContainsKey(hIdx))
            {
                entryStacks[hIdx] = [];
                worklist.Enqueue(hIdx);
            }
        }

        var visits = new int[instructions.Count];
        const int maxVisitsPerBlock = 4;

        while (worklist.Count > 0)
        {
            var startIdx = worklist.Dequeue();
            if (visits[startIdx]++ >= maxVisitsPerBlock)
                continue;

            var stack = new List<StackSlot>(entryStacks[startIdx]);
            var constrained = false;

            for (var i = startIdx; i < instructions.Count; i++)
            {
                if (i > startIdx && entryStacks.ContainsKey(i))
                {
                    MergeState(i, stack, entryStacks, worklist);
                    break;
                }

                var inst = instructions[i];
                var op = inst.OpCode;

                if (op == CilOpCodes.Constrained)
                {
                    constrained = true;
                    continue;
                }

                var wasConstrained = constrained;
                constrained = false;

                var popped = StepInstruction(inst, definition, body, runtimeContext, writeLine, stack, wasConstrained, Report);
                if (!popped)
                    break;

                // Propagate to branch targets
                if (inst.Operand is ICilLabel singleLabel
                    && indexByOffset.TryGetValue(singleLabel.Offset, out var targetIdx))
                {
                    MergeState(targetIdx, stack, entryStacks, worklist);
                }
                else if (inst.Operand is IList<ICilLabel> switchLabels)
                {
                    foreach (var lbl in switchLabels)
                    {
                        if (indexByOffset.TryGetValue(lbl.Offset, out var sIdx))
                            MergeState(sIdx, stack, entryStacks, worklist);
                    }
                }

                if (op.FlowControl is CilFlowControl.Branch or CilFlowControl.Return or CilFlowControl.Throw)
                    break;
            }
        }
    }

    private static void MergeState(
        int targetIdx,
        List<StackSlot> current,
        Dictionary<int, StackSlot[]> entryStacks,
        Queue<int> worklist)
    {
        if (!entryStacks.TryGetValue(targetIdx, out var existing))
        {
            entryStacks[targetIdx] = current.ToArray();
            worklist.Enqueue(targetIdx);
            return;
        }

        if (existing.Length != current.Count)
            return;

        var changed = false;
        for (var j = 0; j < existing.Length; j++)
        {
            if (existing[j].Kind == StackKind.Unknown)
                continue;
            if (existing[j].Kind != current[j].Kind)
            {
                existing[j] = new StackSlot(StackKind.Unknown);
                changed = true;
            }
            else if (existing[j].Type != null && current[j].Type != null
                && !string.Equals(existing[j].Type!.FullName, current[j].Type!.FullName, StringComparison.Ordinal))
            {
                existing[j] = new StackSlot(existing[j].Kind);
                changed = true;
            }
            else if (existing[j].IsNewObjectCtor && !current[j].IsNewObjectCtor)
            {
                existing[j] = existing[j] with { IsNewObjectCtor = false };
                changed = true;
            }
        }

        if (changed)
            worklist.Enqueue(targetIdx);
    }

    private static bool StepInstruction(
        CilInstruction inst,
        MethodDefinition definition,
        CilMethodBody body,
        RuntimeContext? runtimeContext,
        IMethodDescriptor writeLine,
        List<StackSlot> stack,
        bool constrained,
        Action<string, string> report)
    {
        StackSlot Pop()
        {
            if (stack.Count == 0)
                return new StackSlot(StackKind.Unknown);
            var top = stack[^1];
            stack.RemoveAt(stack.Count - 1);
            return top;
        }

        var op = inst.OpCode;
        var code = op.Code;

        switch (code)
        {
            case CilCode.Nop:
            case CilCode.Break:
            case CilCode.Volatile:
            case CilCode.Tailcall:
            case CilCode.Readonly:
            case CilCode.Unaligned:
            case CilCode.Br:
            case CilCode.Br_S:
                return true;

            case CilCode.Leave:
            case CilCode.Leave_S:
                stack.Clear();
                return true;

            case CilCode.Endfinally:
                stack.Clear();
                return false;

            case CilCode.Pop:
                Pop();
                return true;

            case CilCode.Dup:
                if (stack.Count > 0)
                    stack.Add(stack[^1]);
                else
                    stack.Add(new StackSlot(StackKind.Unknown));
                return true;

            case CilCode.Ldnull:
                stack.Add(new StackSlot(StackKind.Null));
                return true;

            case CilCode.Ldc_I4:
            case CilCode.Ldc_I4_S:
            case CilCode.Ldc_I4_0:
            case CilCode.Ldc_I4_1:
            case CilCode.Ldc_I4_2:
            case CilCode.Ldc_I4_3:
            case CilCode.Ldc_I4_4:
            case CilCode.Ldc_I4_5:
            case CilCode.Ldc_I4_6:
            case CilCode.Ldc_I4_7:
            case CilCode.Ldc_I4_8:
            case CilCode.Ldc_I4_M1:
                stack.Add(new StackSlot(StackKind.Int32));
                return true;

            case CilCode.Ldc_I8:
                stack.Add(new StackSlot(StackKind.Int64));
                return true;

            case CilCode.Ldc_R4:
                stack.Add(new StackSlot(StackKind.Float32));
                return true;

            case CilCode.Ldc_R8:
                stack.Add(new StackSlot(StackKind.Float64));
                return true;

            case CilCode.Ldstr:
                stack.Add(new StackSlot(StackKind.Object, definition.DeclaringModule?.CorLibTypeFactory.String));
                return true;

            case CilCode.Ldtoken:
                stack.Add(new StackSlot(StackKind.ValueType));
                return true;

            case CilCode.Ldftn:
            case CilCode.Sizeof:
                stack.Add(new StackSlot(code == CilCode.Sizeof ? StackKind.Int32 : StackKind.NativeInt));
                return true;

            case CilCode.Ldvirtftn:
                Pop();
                stack.Add(new StackSlot(StackKind.NativeInt));
                return true;

            case CilCode.Ldarg:
            case CilCode.Ldarg_S:
            case CilCode.Ldarg_0:
            case CilCode.Ldarg_1:
            case CilCode.Ldarg_2:
            case CilCode.Ldarg_3:
                stack.Add(SlotFromType(ResolveArgType(inst, definition, runtimeContext), runtimeContext));
                return true;

            case CilCode.Ldarga:
            case CilCode.Ldarga_S:
                stack.Add(new StackSlot(StackKind.ManagedPtr, ResolveArgType(inst, definition, runtimeContext)));
                return true;

            case CilCode.Starg:
            case CilCode.Starg_S:
            {
                var val = Pop();
                var destType = ResolveArgType(inst, definition, runtimeContext);
                CheckAssignment(val, destType, $"starg {inst.Operand}", runtimeContext, report);
                return true;
            }

            case CilCode.Ldloc:
            case CilCode.Ldloc_S:
            case CilCode.Ldloc_0:
            case CilCode.Ldloc_1:
            case CilCode.Ldloc_2:
            case CilCode.Ldloc_3:
                stack.Add(SlotFromType(ResolveLocalType(inst, body), runtimeContext));
                return true;

            case CilCode.Ldloca:
            case CilCode.Ldloca_S:
                stack.Add(new StackSlot(StackKind.ManagedPtr, ResolveLocalType(inst, body)));
                return true;

            case CilCode.Stloc:
            case CilCode.Stloc_S:
            case CilCode.Stloc_0:
            case CilCode.Stloc_1:
            case CilCode.Stloc_2:
            case CilCode.Stloc_3:
            {
                var val = Pop();
                var destType = ResolveLocalType(inst, body);
                CheckAssignment(val, destType, $"stloc {destType?.FullName ?? "?"}", runtimeContext, report);
                return true;
            }

            case CilCode.Ldfld:
            {
                Pop();
                var fType = (inst.Operand as IFieldDescriptor)?.Signature?.FieldType;
                stack.Add(SlotFromType(fType, runtimeContext));
                return true;
            }

            case CilCode.Ldflda:
            {
                Pop();
                var fType = (inst.Operand as IFieldDescriptor)?.Signature?.FieldType;
                stack.Add(new StackSlot(StackKind.ManagedPtr, fType));
                return true;
            }

            case CilCode.Ldsfld:
            {
                var fType = (inst.Operand as IFieldDescriptor)?.Signature?.FieldType;
                stack.Add(SlotFromType(fType, runtimeContext));
                return true;
            }

            case CilCode.Ldsflda:
            {
                var fType = (inst.Operand as IFieldDescriptor)?.Signature?.FieldType;
                stack.Add(new StackSlot(StackKind.ManagedPtr, fType));
                return true;
            }

            case CilCode.Stfld:
            {
                var val = Pop();
                Pop();
                var fType = (inst.Operand as IFieldDescriptor)?.Signature?.FieldType;
                CheckAssignment(val, fType, $"stfld {(inst.Operand as IFieldDescriptor)?.Name}", runtimeContext, report);
                return true;
            }

            case CilCode.Stsfld:
            {
                var val = Pop();
                var fType = (inst.Operand as IFieldDescriptor)?.Signature?.FieldType;
                CheckAssignment(val, fType, $"stsfld {(inst.Operand as IFieldDescriptor)?.Name}", runtimeContext, report);
                return true;
            }

            case CilCode.Ldlen:
                Pop();
                stack.Add(new StackSlot(StackKind.NativeInt));
                return true;

            case CilCode.Newarr:
            {
                Pop();
                var elemSig = SafeToTypeSignature(inst.Operand as ITypeDefOrRef, runtimeContext);
                stack.Add(new StackSlot(StackKind.Object, elemSig != null ? new SzArrayTypeSignature(elemSig) : null));
                return true;
            }

            case CilCode.Ldelem_I1:
            case CilCode.Ldelem_U1:
            case CilCode.Ldelem_I2:
            case CilCode.Ldelem_U2:
            case CilCode.Ldelem_I4:
            case CilCode.Ldelem_U4:
                Pop();
                Pop();
                stack.Add(new StackSlot(StackKind.Int32));
                return true;

            case CilCode.Ldelem_I8:
                Pop();
                Pop();
                stack.Add(new StackSlot(StackKind.Int64));
                return true;

            case CilCode.Ldelem_I:
                Pop();
                Pop();
                stack.Add(new StackSlot(StackKind.NativeInt));
                return true;

            case CilCode.Ldelem_R4:
                Pop();
                Pop();
                stack.Add(new StackSlot(StackKind.Float32));
                return true;

            case CilCode.Ldelem_R8:
                Pop();
                Pop();
                stack.Add(new StackSlot(StackKind.Float64));
                return true;

            case CilCode.Ldelem_Ref:
                Pop();
                Pop();
                stack.Add(new StackSlot(StackKind.Object));
                return true;

            case CilCode.Ldelem:
                Pop();
                Pop();
                stack.Add(SlotFromType(SafeToTypeSignature(inst.Operand as ITypeDefOrRef, runtimeContext), runtimeContext));
                return true;

            case CilCode.Ldelema:
                Pop();
                Pop();
                stack.Add(new StackSlot(StackKind.ManagedPtr, SafeToTypeSignature(inst.Operand as ITypeDefOrRef, runtimeContext)));
                return true;

            case CilCode.Stelem:
            case CilCode.Stelem_I:
            case CilCode.Stelem_I1:
            case CilCode.Stelem_I2:
            case CilCode.Stelem_I4:
            case CilCode.Stelem_I8:
            case CilCode.Stelem_R4:
            case CilCode.Stelem_R8:
            case CilCode.Stelem_Ref:
                Pop();
                Pop();
                Pop();
                return true;

            case CilCode.Ldind_I1:
            case CilCode.Ldind_U1:
            case CilCode.Ldind_I2:
            case CilCode.Ldind_U2:
            case CilCode.Ldind_I4:
            case CilCode.Ldind_U4:
                Pop();
                stack.Add(new StackSlot(StackKind.Int32));
                return true;

            case CilCode.Ldind_I8:
                Pop();
                stack.Add(new StackSlot(StackKind.Int64));
                return true;

            case CilCode.Ldind_I:
                Pop();
                stack.Add(new StackSlot(StackKind.NativeInt));
                return true;

            case CilCode.Ldind_R4:
                Pop();
                stack.Add(new StackSlot(StackKind.Float32));
                return true;

            case CilCode.Ldind_R8:
                Pop();
                stack.Add(new StackSlot(StackKind.Float64));
                return true;

            case CilCode.Ldind_Ref:
                Pop();
                stack.Add(new StackSlot(StackKind.Object));
                return true;

            case CilCode.Ldobj:
                Pop();
                stack.Add(SlotFromType(SafeToTypeSignature(inst.Operand as ITypeDefOrRef, runtimeContext), runtimeContext));
                return true;

            case CilCode.Stind_I:
            case CilCode.Stind_I1:
            case CilCode.Stind_I2:
            case CilCode.Stind_I4:
            case CilCode.Stind_I8:
            case CilCode.Stind_R4:
            case CilCode.Stind_R8:
            case CilCode.Stind_Ref:
            case CilCode.Stobj:
            {
                var val = Pop();
                Pop();
                if (code == CilCode.Stobj)
                    CheckAssignment(val, SafeToTypeSignature(inst.Operand as ITypeDefOrRef, runtimeContext), $"stobj {inst.Operand}", runtimeContext, report);
                return true;
            }

            case CilCode.Initobj:
                Pop();
                return true;

            case CilCode.Localloc:
                Pop();
                stack.Add(new StackSlot(StackKind.NativeInt));
                return true;

            case CilCode.Box:
                Pop();
                stack.Add(new StackSlot(StackKind.Object, definition.DeclaringModule?.CorLibTypeFactory.Object));
                return true;

            case CilCode.Unbox:
                Pop();
                stack.Add(new StackSlot(StackKind.ManagedPtr, SafeToTypeSignature(inst.Operand as ITypeDefOrRef, runtimeContext)));
                return true;

            case CilCode.Unbox_Any:
                Pop();
                stack.Add(SlotFromType(SafeToTypeSignature(inst.Operand as ITypeDefOrRef, runtimeContext), runtimeContext));
                return true;

            case CilCode.Castclass:
            case CilCode.Isinst:
                Pop();
                stack.Add(SlotFromType(SafeToTypeSignature(inst.Operand as ITypeDefOrRef, runtimeContext), runtimeContext));
                return true;

            case CilCode.Conv_I1:
            case CilCode.Conv_U1:
            case CilCode.Conv_I2:
            case CilCode.Conv_U2:
            case CilCode.Conv_I4:
            case CilCode.Conv_U4:
            case CilCode.Conv_Ovf_I1:
            case CilCode.Conv_Ovf_U1:
            case CilCode.Conv_Ovf_I2:
            case CilCode.Conv_Ovf_U2:
            case CilCode.Conv_Ovf_I4:
            case CilCode.Conv_Ovf_U4:
            case CilCode.Conv_Ovf_I1_Un:
            case CilCode.Conv_Ovf_U1_Un:
            case CilCode.Conv_Ovf_I2_Un:
            case CilCode.Conv_Ovf_U2_Un:
            case CilCode.Conv_Ovf_I4_Un:
            case CilCode.Conv_Ovf_U4_Un:
                Pop();
                stack.Add(new StackSlot(StackKind.Int32));
                return true;

            case CilCode.Conv_I8:
            case CilCode.Conv_U8:
            case CilCode.Conv_Ovf_I8:
            case CilCode.Conv_Ovf_U8:
            case CilCode.Conv_Ovf_I8_Un:
            case CilCode.Conv_Ovf_U8_Un:
                Pop();
                stack.Add(new StackSlot(StackKind.Int64));
                return true;

            case CilCode.Conv_I:
            case CilCode.Conv_U:
            case CilCode.Conv_Ovf_I:
            case CilCode.Conv_Ovf_U:
            case CilCode.Conv_Ovf_I_Un:
            case CilCode.Conv_Ovf_U_Un:
                Pop();
                stack.Add(new StackSlot(StackKind.NativeInt));
                return true;

            case CilCode.Conv_R4:
                Pop();
                stack.Add(new StackSlot(StackKind.Float32));
                return true;

            case CilCode.Conv_R8:
            case CilCode.Conv_R_Un:
                Pop();
                stack.Add(new StackSlot(StackKind.Float64));
                return true;

            case CilCode.Neg:
            case CilCode.Not:
            {
                var v = Pop();
                if (code == CilCode.Not && v.Kind is StackKind.Float32 or StackKind.Float64 or StackKind.Object or StackKind.ValueType)
                    report("InvalidOperandType", $"Bitwise 'not' on {v.Kind}");
                stack.Add(v);
                return true;
            }

            case CilCode.Add:
            case CilCode.Sub:
            case CilCode.Mul:
            case CilCode.Div:
            case CilCode.Div_Un:
            case CilCode.Rem:
            case CilCode.Rem_Un:
            case CilCode.And:
            case CilCode.Or:
            case CilCode.Xor:
            case CilCode.Shl:
            case CilCode.Shr:
            case CilCode.Shr_Un:
            {
                var right = Pop();
                var left = Pop();
                var isBitwise = code is CilCode.And or CilCode.Or or CilCode.Xor or CilCode.Shl or CilCode.Shr or CilCode.Shr_Un;
                var isShift = code is CilCode.Shl or CilCode.Shr or CilCode.Shr_Un;

                if (left.Kind is StackKind.Object or StackKind.ValueType || right.Kind is StackKind.Object or StackKind.ValueType)
                    report("InvalidOperandType", $"Arithmetic/bitwise '{op.Mnemonic}' on {left.Kind} and {right.Kind}");
                else if (isBitwise && (left.Kind is StackKind.Float32 or StackKind.Float64 || right.Kind is StackKind.Float32 or StackKind.Float64))
                    report("InvalidOperandType", $"Bitwise '{op.Mnemonic}' on floating-point operand ({left.Kind}, {right.Kind})");
                else if (!isShift && ((left.Kind == StackKind.Int32 && right.Kind == StackKind.Int64)
                                      || (left.Kind == StackKind.Int64 && right.Kind == StackKind.Int32)))
                    report("InvalidStackType", $"Mixed Int32/Int64 operands in '{op.Mnemonic}'");

                stack.Add(BinaryResultSlot(code, left, right));
                return true;
            }

            case CilCode.Ceq:
            case CilCode.Cgt:
            case CilCode.Cgt_Un:
            case CilCode.Clt:
            case CilCode.Clt_Un:
            {
                var right = Pop();
                var left = Pop();
                if ((left.Kind == StackKind.Int32 && right.Kind == StackKind.Int64)
                    || (left.Kind == StackKind.Int64 && right.Kind == StackKind.Int32))
                    report("InvalidStackType", $"Mixed Int32/Int64 operands in '{op.Mnemonic}'");
                stack.Add(new StackSlot(StackKind.Int32));
                return true;
            }

            case CilCode.Beq:
            case CilCode.Beq_S:
            case CilCode.Bne_Un:
            case CilCode.Bne_Un_S:
            case CilCode.Bgt:
            case CilCode.Bgt_S:
            case CilCode.Bgt_Un:
            case CilCode.Bgt_Un_S:
            case CilCode.Bge:
            case CilCode.Bge_S:
            case CilCode.Bge_Un:
            case CilCode.Bge_Un_S:
            case CilCode.Blt:
            case CilCode.Blt_S:
            case CilCode.Blt_Un:
            case CilCode.Blt_Un_S:
            case CilCode.Ble:
            case CilCode.Ble_S:
            case CilCode.Ble_Un:
            case CilCode.Ble_Un_S:
            {
                var right = Pop();
                var left = Pop();
                if ((left.Kind == StackKind.Int32 && right.Kind == StackKind.Int64)
                    || (left.Kind == StackKind.Int64 && right.Kind == StackKind.Int32))
                    report("InvalidStackType", $"Mixed Int32/Int64 operands in '{op.Mnemonic}'");
                return true;
            }

            case CilCode.Brtrue:
            case CilCode.Brtrue_S:
            case CilCode.Brfalse:
            case CilCode.Brfalse_S:
            case CilCode.Switch:
            case CilCode.Throw:
                Pop();
                return true;

            case CilCode.Ret:
            {
                var retSig = definition.Signature?.ReturnType;
                if (retSig != null && retSig.ElementType != AsmResolver.PE.DotNet.Metadata.Tables.ElementType.Void)
                {
                    var val = Pop();
                    CheckReturn(val, retSig, runtimeContext, report);
                }
                return true;
            }

            case CilCode.Newobj:
            {
                if (inst.Operand is IMethodDescriptor ctor && ctor.Signature is { } ctorSig)
                {
                    var args = PopArgs(ctorSig.ParameterTypes.Count, Pop);
                    CheckCallArguments(ctor, ctorSig, args, runtimeContext, report);
                    var declType = SafeToTypeSignature(ctor.DeclaringType, runtimeContext);
                    var isSystemObject = declType?.FullName == "System.Object";
                    var slot = SlotFromType(declType, runtimeContext);
                    stack.Add(isSystemObject ? slot with { IsNewObjectCtor = true } : slot);
                }
                else
                {
                    stack.Add(new StackSlot(StackKind.Unknown));
                }
                return true;
            }

            case CilCode.Call:
            case CilCode.Callvirt:
            {
                if (inst.Operand is IMethodDescriptor target && target.Signature is { } targetSig)
                {
                    var isNoteIssue = ReferenceEquals(target, writeLine);
                    var args = PopArgs(targetSig.ParameterTypes.Count, Pop);
                    StackSlot? receiver = targetSig.HasThis ? Pop() : null;

                    if (!isNoteIssue)
                    {
                        CheckCallArguments(target, targetSig, args, runtimeContext, report);
                        if (receiver is { } recv)
                            CheckCallReceiver(definition, target, recv, constrained, runtimeContext, report);
                    }

                    if (targetSig.ReturnType.ElementType != AsmResolver.PE.DotNet.Metadata.Tables.ElementType.Void)
                        stack.Add(SlotFromType(SubstituteMethodType(targetSig.ReturnType, target), runtimeContext));
                }
                return true;
            }

            default:
                // Unknown/rare opcode: stop verifying this block conservatively to avoid false positives.
                return false;
        }
    }

    private static StackSlot[] PopArgs(int count, Func<StackSlot> pop)
    {
        var args = new StackSlot[count];
        for (var i = count - 1; i >= 0; i--)
            args[i] = pop();
        return args;
    }

    private static void CheckCallReceiver(MethodDefinition caller, IMethodDescriptor target, StackSlot receiver, bool constrained, RuntimeContext? runtimeContext, Action<string, string> report)
    {
        var declSig = SafeToTypeSignature(target.DeclaringType, runtimeContext);
        if (declSig == null || receiver.Kind == StackKind.Unknown)
            return;

        // Calling a reference-type `.ctor` via `call` outside a constructor produces invalid C# (`._002Ector()`)
        // and double-constructs an already-allocated object (e.g. Unity 6 SFR factories).
        if (target.Name == ".ctor" && !declSig.IsValueType && declSig is not GenericParameterSignature && caller.Name != ".ctor")
            report("InvalidCtorCall", $"Reference-type constructor '{declSig.FullName}::.ctor' called outside a constructor");

        if (!constrained && declSig.IsValueType && declSig is not GenericParameterSignature)
        {
            if (receiver.Kind is not (StackKind.ManagedPtr or StackKind.NativeInt))
                report("InvalidValueTypeThis", $"Value-type instance call '{target.Name}' on {receiver.Kind} receiver instead of managed pointer");
        }

        // Catch open-generic receiver vs closed/shared-generic target mismatch (e.g. Dictionary<TKey,TVal> calling Dictionary<object,Vector3>.set_Item)
        if (receiver.Type is GenericInstanceTypeSignature recvGen
            && declSig is GenericInstanceTypeSignature targetGen
            && string.Equals(recvGen.GenericType.FullName, targetGen.GenericType.FullName, StringComparison.Ordinal)
            && recvGen.TypeArguments.Count == targetGen.TypeArguments.Count)
        {
            for (var i = 0; i < recvGen.TypeArguments.Count; i++)
            {
                if (!string.Equals(recvGen.TypeArguments[i].FullName, targetGen.TypeArguments[i].FullName, StringComparison.Ordinal)
                    && (recvGen.TypeArguments[i] is GenericParameterSignature || targetGen.TypeArguments[i].FullName == "System.Object"))
                {
                    report("SharedGenericLeak",
                        $"Generic receiver '{recvGen.FullName}' called via mismatched instantiation '{targetGen.FullName}::{target.Name}'");
                    break;
                }
            }
        }
    }

    private static void CheckCallArguments(IMethodDescriptor target, MethodSignature sig, StackSlot[] args, RuntimeContext? runtimeContext, Action<string, string> report)
    {
        for (var i = 0; i < args.Length && i < sig.ParameterTypes.Count; i++)
        {
            var paramType = SubstituteMethodType(sig.ParameterTypes[i], target);
            CheckAssignment(args[i], paramType, $"arg {i} of {target.Name}", runtimeContext, report);
        }
    }

    private static void CheckReturn(StackSlot value, TypeSignature returnType, RuntimeContext? runtimeContext, Action<string, string> report)
    {
        if (value.Kind == StackKind.Unknown)
            return;

        if (value.Kind == StackKind.Object && IsExceptionSignature(value.Type)
            && !IsExceptionSignature(returnType)
            && returnType.FullName != "System.Object")
        {
            report("InvalidReturnType", $"Returning exception '{value.Type?.FullName}' from method returning '{returnType.FullName}'");
            return;
        }

        CheckAssignment(value, returnType, $"return {returnType.FullName}", runtimeContext, report, "InvalidReturnType");
    }

    private static void CheckAssignment(
        StackSlot value,
        TypeSignature? destType,
        string site,
        RuntimeContext? runtimeContext,
        Action<string, string> report,
        string issueCode = "InvalidStoreType")
    {
        if (value.Kind == StackKind.Unknown || destType == null)
            return;

        var destKind = KindFromType(destType, runtimeContext);
        if (destKind == StackKind.Unknown)
            return;

        // `new object()` assigned to a concrete non-Object subtype
        if (value.IsNewObjectCtor && destKind == StackKind.Object
            && destType.FullName != "System.Object"
            && destType is not GenericParameterSignature)
        {
            report("InvalidNewobjType", $"System.Object allocation assigned to '{destType.FullName}' at {site}");
            return;
        }

        // Open generic vs mismatched closed generic (e.g. new Dictionary<object, object>() -> Dictionary<TKey, LinkedListNode<Entry>>)
        if (value.Type is GenericInstanceTypeSignature srcGen
            && destType is GenericInstanceTypeSignature dstGen
            && string.Equals(srcGen.GenericType.FullName, dstGen.GenericType.FullName, StringComparison.Ordinal)
            && srcGen.TypeArguments.Count == dstGen.TypeArguments.Count)
        {
            for (var i = 0; i < srcGen.TypeArguments.Count; i++)
            {
                if (!string.Equals(srcGen.TypeArguments[i].FullName, dstGen.TypeArguments[i].FullName, StringComparison.Ordinal)
                    && (dstGen.TypeArguments[i] is GenericParameterSignature || srcGen.TypeArguments[i].FullName == "System.Object"))
                {
                    report("SharedGenericLeak", $"Mismatched generic instantiation '{srcGen.FullName}' assigned to '{dstGen.FullName}' at {site}");
                    return;
                }
            }
        }

        // Strict category incompatibilities (ECMA-335)
        switch (destKind)
        {
            case StackKind.ManagedPtr:
                // Passing raw value/object where managed ref is required
                if (value.Kind is StackKind.ValueType or StackKind.Object or StackKind.Float32 or StackKind.Float64)
                    report(issueCode, $"Incompatible {value.Kind} passed to managed pointer '{destType.FullName}' at {site}");
                break;

            case StackKind.ValueType:
                if (value.Kind is StackKind.ManagedPtr or StackKind.Object or StackKind.Null)
                    report(issueCode, $"Incompatible {value.Kind} assigned to value type '{destType.FullName}' at {site}");
                break;

            case StackKind.GenericParam:
                if (value.Kind is StackKind.ManagedPtr or StackKind.Int32 or StackKind.Int64 or StackKind.Float32 or StackKind.Float64)
                    report(issueCode, $"Incompatible {value.Kind} assigned to generic parameter '{destType.FullName}' at {site}");
                break;

            case StackKind.Object:
                if (value.Kind is StackKind.ManagedPtr or StackKind.Int32 or StackKind.Int64 or StackKind.Float32 or StackKind.Float64 or StackKind.ValueType)
                    report(issueCode, $"Incompatible {value.Kind} assigned to reference type '{destType.FullName}' at {site}");
                break;

            case StackKind.Int32:
            case StackKind.Int64:
                if (value.Kind is StackKind.Object or StackKind.Null or StackKind.ManagedPtr or StackKind.ValueType or StackKind.Float32 or StackKind.Float64)
                    report(issueCode, $"Incompatible {value.Kind} assigned to integer '{destType.FullName}' at {site}");
                break;

            case StackKind.Float32:
            case StackKind.Float64:
                if (value.Kind is StackKind.Object or StackKind.Null or StackKind.ManagedPtr or StackKind.ValueType or StackKind.Int32 or StackKind.Int64 or StackKind.NativeInt)
                    report(issueCode, $"Incompatible {value.Kind} assigned to floating-point '{destType.FullName}' at {site}");
                break;
        }
    }

    private static StackSlot BinaryResultSlot(CilCode code, StackSlot left, StackSlot right)
    {
        if (left.Kind == StackKind.ManagedPtr || right.Kind == StackKind.ManagedPtr)
            return new StackSlot(StackKind.ManagedPtr);
        if (left.Kind == StackKind.Float64 || right.Kind == StackKind.Float64)
            return new StackSlot(StackKind.Float64);
        if (left.Kind == StackKind.Float32 || right.Kind == StackKind.Float32)
            return new StackSlot(StackKind.Float32);
        if (left.Kind == StackKind.Int64 || right.Kind == StackKind.Int64)
            return new StackSlot(StackKind.Int64);
        if (left.Kind == StackKind.NativeInt || right.Kind == StackKind.NativeInt)
            return new StackSlot(StackKind.NativeInt);
        if (left.Kind == StackKind.Int32 && right.Kind == StackKind.Int32)
            return new StackSlot(StackKind.Int32);
        return new StackSlot(StackKind.Unknown);
    }

    private static StackSlot SlotFromType(TypeSignature? sig, RuntimeContext? runtimeContext) =>
        sig == null ? new StackSlot(StackKind.Unknown) : new StackSlot(KindFromType(sig, runtimeContext), sig);

    private static StackKind KindFromType(TypeSignature sig, RuntimeContext? runtimeContext)
    {
        while (sig is CustomModifierTypeSignature mod)
            sig = mod.BaseType;

        switch (sig)
        {
            case ByReferenceTypeSignature:
                return StackKind.ManagedPtr;
            case PointerTypeSignature or FunctionPointerTypeSignature:
                return StackKind.NativeInt;
            case GenericParameterSignature:
                return StackKind.GenericParam;
            case SzArrayTypeSignature or ArrayTypeSignature:
                return StackKind.Object;
        }

        switch (sig.ElementType)
        {
            case AsmResolver.PE.DotNet.Metadata.Tables.ElementType.Boolean:
            case AsmResolver.PE.DotNet.Metadata.Tables.ElementType.Char:
            case AsmResolver.PE.DotNet.Metadata.Tables.ElementType.I1:
            case AsmResolver.PE.DotNet.Metadata.Tables.ElementType.U1:
            case AsmResolver.PE.DotNet.Metadata.Tables.ElementType.I2:
            case AsmResolver.PE.DotNet.Metadata.Tables.ElementType.U2:
            case AsmResolver.PE.DotNet.Metadata.Tables.ElementType.I4:
            case AsmResolver.PE.DotNet.Metadata.Tables.ElementType.U4:
                return StackKind.Int32;
            case AsmResolver.PE.DotNet.Metadata.Tables.ElementType.I8:
            case AsmResolver.PE.DotNet.Metadata.Tables.ElementType.U8:
                return StackKind.Int64;
            case AsmResolver.PE.DotNet.Metadata.Tables.ElementType.I:
            case AsmResolver.PE.DotNet.Metadata.Tables.ElementType.U:
                return StackKind.NativeInt;
            case AsmResolver.PE.DotNet.Metadata.Tables.ElementType.R4:
                return StackKind.Float32;
            case AsmResolver.PE.DotNet.Metadata.Tables.ElementType.R8:
                return StackKind.Float64;
            case AsmResolver.PE.DotNet.Metadata.Tables.ElementType.String:
            case AsmResolver.PE.DotNet.Metadata.Tables.ElementType.Object:
            case AsmResolver.PE.DotNet.Metadata.Tables.ElementType.Class:
                return StackKind.Object;
            case AsmResolver.PE.DotNet.Metadata.Tables.ElementType.ValueType:
            {
                if (runtimeContext != null && sig.TryResolve(runtimeContext, out var def)
                    && def is { IsEnum: true } && def.GetEnumUnderlyingType() is { } underlying)
                    return KindFromType(underlying, runtimeContext);
                return StackKind.ValueType;
            }
            case AsmResolver.PE.DotNet.Metadata.Tables.ElementType.GenericInst:
                return sig.IsValueType ? StackKind.ValueType : StackKind.Object;
            default:
                return StackKind.Unknown;
        }
    }

    private static TypeSignature? ResolveArgType(CilInstruction inst, MethodDefinition definition, RuntimeContext? runtimeContext)
    {
        var idx = inst.OpCode.Code switch
        {
            CilCode.Ldarg_0 => 0,
            CilCode.Ldarg_1 => 1,
            CilCode.Ldarg_2 => 2,
            CilCode.Ldarg_3 => 3,
            _ => inst.Operand is AsmResolver.DotNet.Collections.Parameter p ? p.MethodSignatureIndex : -1,
        };
        if (idx < 0)
            return null;

        if (definition.Signature is { HasThis: true })
        {
            if (idx == 0)
            {
                var declSig = SafeToTypeSignature(definition.DeclaringType, runtimeContext);
                if (declSig == null)
                    return null;
                return declSig.IsValueType ? new ByReferenceTypeSignature(declSig) : declSig;
            }
            idx--;
        }

        return definition.Signature != null && idx < definition.Signature.ParameterTypes.Count
            ? definition.Signature.ParameterTypes[idx]
            : null;
    }

    private static TypeSignature? ResolveLocalType(CilInstruction inst, CilMethodBody body)
    {
        var idx = inst.OpCode.Code switch
        {
            CilCode.Ldloc_0 or CilCode.Stloc_0 => 0,
            CilCode.Ldloc_1 or CilCode.Stloc_1 => 1,
            CilCode.Ldloc_2 or CilCode.Stloc_2 => 2,
            CilCode.Ldloc_3 or CilCode.Stloc_3 => 3,
            _ => inst.Operand is CilLocalVariable local ? local.Index : -1,
        };
        return idx >= 0 && idx < body.LocalVariables.Count
            ? body.LocalVariables[idx].VariableType
            : null;
    }

    private static TypeSignature SubstituteMethodType(TypeSignature sig, IMethodDescriptor method)
    {
        IGenericArgumentsProvider? typeArgs = (method.DeclaringType as TypeSpecification)?.Signature as GenericInstanceTypeSignature;
        IGenericArgumentsProvider? methodArgs = (method as MethodSpecification)?.Signature;
        if (typeArgs == null && methodArgs == null)
            return sig;
        try
        {
            return sig.InstantiateGenericTypes(new GenericContext(typeArgs, methodArgs));
        }
        catch
        {
            return sig;
        }
    }

    private static bool IsExceptionSignature(TypeSignature? sig)
    {
        if (sig == null)
            return false;
        var fullName = sig.FullName;
        return fullName != null && (fullName == "System.Exception" || fullName.EndsWith("Exception", StringComparison.Ordinal));
    }

    private static TypeSignature? SafeToTypeSignature(ITypeDescriptor? desc, RuntimeContext? runtimeContext)
    {
        if (desc == null)
            return null;
        if (desc is TypeSpecification spec)
            return spec.Signature;
        try
        {
            return desc.ToTypeSignature(runtimeContext);
        }
        catch
        {
            return null;
        }
    }

    private static bool OperandContainsSharedGenericPlaceholder(object? operand, RuntimeContext? runtimeContext) => operand switch
    {
        TypeSignature sig => ContainsSharedGenericPlaceholder(sig),
        TypeSpecification ts => ContainsSharedGenericPlaceholder(ts.Signature),
        ITypeDefOrRef tdr => tdr.FullName is "System.__Canon" or "Unity.IL2CPP.Metadata.__Il2CppFullySharedGenericType",
        MethodSpecification ms =>
            (ms.Method != null && OperandContainsSharedGenericPlaceholder(ms.Method, runtimeContext))
            || (ms.Signature?.TypeArguments.Any(ContainsSharedGenericPlaceholder) ?? false),
        IMethodDescriptor md =>
            (md.DeclaringType != null && OperandContainsSharedGenericPlaceholder(md.DeclaringType, runtimeContext))
            || (md.Signature != null && (ContainsSharedGenericPlaceholder(md.Signature.ReturnType)
                || md.Signature.ParameterTypes.Any(ContainsSharedGenericPlaceholder))),
        IFieldDescriptor fd =>
            (fd.DeclaringType != null && OperandContainsSharedGenericPlaceholder(fd.DeclaringType, runtimeContext))
            || (fd.Signature != null && ContainsSharedGenericPlaceholder(fd.Signature.FieldType)),
        _ => false,
    };

    private static bool ContainsSharedGenericPlaceholder(TypeSignature? sig)
    {
        if (sig == null)
            return false;
        if (sig.FullName is "System.__Canon" or "Unity.IL2CPP.Metadata.__Il2CppFullySharedGenericType")
            return true;
        return sig switch
        {
            GenericInstanceTypeSignature gen => gen.TypeArguments.Any(ContainsSharedGenericPlaceholder),
            TypeSpecificationSignature spec => ContainsSharedGenericPlaceholder(spec.BaseType),
            _ => false,
        };
    }
}
