using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Iced.Intel;
using Instruction = Cpp2IL.Core.ISIL.Instruction;
using MemoryOperand = Cpp2IL.Core.ISIL.MemoryOperand;
using NativeInstruction = Iced.Intel.Instruction;
using NativeRegister = Iced.Intel.Register;

namespace Cpp2IL.Core.Analysis;

internal static class DelegateConstructorRecovery
{
    private const int MethodPointer = 0x10;
    private const int InvokeImpl = 0x18;
    private const int Target = 0x20;
    private const int Method = 0x28;
    private const int InterpreterInvoke = 0x38;
    private const int MethodCode = 0x40;
    private const int MethodInfoVirtualPointer = 8;
    private const int MethodInfoFlags = 0x4C;
    private const int MethodInfoParameterCount = 0x52;
    private const int StaticFlag = 0x10;

    private static readonly ConcurrentDictionary<(ApplicationAnalysisContext App, ulong Address), bool> OutlinedHelpers = new();

    internal static bool IsOutlinedHelper(ApplicationAnalysisContext app, ulong address) =>
        NativeHelperRecovery.IsWin64(app) && OutlinedHelpers.GetOrAdd((app, address),
            key => MatchOutlined(NativeHelperRecovery.ReadInstructions(key.App, key.Address, 0xCA)));

    private static bool MatchOutlined(InstructionList body)
    {
        if (body.Count < 30
            || body[0] is not { Code: Code.Sub_rm64_imm8, Op0Register: NativeRegister.RSP, Immediate8: 0x28 }
            || body[1] is not { Code: Code.Cmp_rm32_imm8, IsIPRelativeMemoryOperand: true, Immediate8: 0 }
            || body[2] is not { Mnemonic: Mnemonic.Mov, Op0Register: NativeRegister.R11, Op1Register: NativeRegister.RDX }
            || body[3] is not { Code: Code.Mov_r64_rm64, Op0Register: NativeRegister.RAX, Op1Kind: OpKind.Memory,
                MemoryBase: NativeRegister.R8, MemoryIndex: NativeRegister.None, MemoryDisplacement64: MethodInfoVirtualPointer }
            || body[4] is not { Mnemonic: Mnemonic.Mov, Op0Register: NativeRegister.R9, Op1Register: NativeRegister.RCX }
            || !IsNativeStore(body[5], NativeRegister.RCX, MethodPointer, NativeRegister.RAX)
            || !IsNativeStore(body[6], NativeRegister.RCX, Method, NativeRegister.R8)
            || !IsNativeStore(body[7], NativeRegister.RCX, Target, NativeRegister.RDX))
            return false;

        return body.Any(i => i is { Code: Code.Test_rm8_imm8, Op0Kind: OpKind.Memory, MemoryBase: NativeRegister.R8,
                   MemoryIndex: NativeRegister.None, MemoryDisplacement64: MethodInfoFlags, Immediate8: StaticFlag })
            && body.Any(i => i is { Code: Code.Movzx_r32_rm8, Op1Kind: OpKind.Memory, MemoryBase: NativeRegister.R8,
                   MemoryIndex: NativeRegister.None, MemoryDisplacement64: MethodInfoParameterCount })
            && body.Any(i => IsNativeStore(i, NativeRegister.R9, InvokeImpl, NativeRegister.RAX))
            && body.Any(i => IsNativeStore(i, NativeRegister.R9, InterpreterInvoke, NativeRegister.RAX));
    }

    private static bool IsNativeStore(NativeInstruction instruction, NativeRegister @base, ulong offset, NativeRegister source) =>
        instruction is { Code: Code.Mov_rm64_r64, Op0Kind: OpKind.Memory, MemoryIndex: NativeRegister.None }
        && instruction.MemoryBase == @base && instruction.MemoryDisplacement64 == offset && instruction.Op1Register == source;

    internal static void Run(MethodAnalysisContext method)
    {
        if (!NativeHelperRecovery.IsWin64(method.AppContext))
            return;

        var cfg = method.ControlFlowGraph!;
        var defs = MetadataResolver.GetSsaDefinitions(cfg);
        foreach (var call in cfg.Instructions)
        {
            if (call is not { OpCode: OpCode.Call, Operands: [Immediate address, _, LocalVariable receiver, var target, var methodInfo, ..] }
                || !IsOutlinedHelper(method.AppContext, address.UnsignedValue)
                || ResolveMethodInfo(methodInfo, defs) is not { } info)
                continue;

            var allocation = AllocationOf(receiver, defs);
            if (ResolveConstructor(receiver.Type ?? AllocatedType(allocation)) is not { } ctor)
                continue;

            call.OpCode = OpCode.CallVoid;
            call.SetOperands(ctor, receiver, ConstantOrCopy(target, defs), info);
        }

        foreach (var block in cfg.Blocks)
        {
            for (var i = 0; i < block.Instructions.Count; i++)
            {
                var first = block.Instructions[i];
                if (first.OpCode != OpCode.Move
                    || DelegateMember(first.Operands[0]) is not { Offset: MethodPointer, Receiver: var receiver }
                    || AllocationOf(receiver, defs) is not { } allocation
                    || ResolveConstructor(AllocatedType(allocation)) is not { } ctor
                    || LoadSource(first.Operands[1], defs) is not MemoryOperand { Index: null, Addend: MethodInfoVirtualPointer, Base: { } pointerOwner }
                    || ResolveMethodInfo(pointerOwner, defs) is not { } info)
                    continue;

                TryRecoverInline(block, i, allocation, ctor, info, defs);
            }
        }
    }

    private static void TryRecoverInline(Block start, int first, Instruction allocation, MethodAnalysisContext ctor,
        RuntimeMethodInfoAnalysisContext info, Dictionary<LocalVariable, Instruction> defs)
    {
        var allocationIndex = start.Instructions.IndexOf(allocation);
        if (allocationIndex < 0 || allocationIndex >= first)
            return;

        var initialStores = start.Instructions.Skip(first).Where(i => i.OpCode == OpCode.Move
            && DelegateMember(i.Operands[0]) is { Receiver: var receiver, Offset: MethodPointer or Method or Target }
            && ReferenceEquals(AllocationOf(receiver, defs), allocation)).Take(3).ToArray();
        if (initialStores is not [_, var methodStore, var targetStore]
            || DelegateMember(methodStore.Operands[0])?.Offset != Method
            || DelegateMember(targetStore.Operands[0])?.Offset != Target
            || !ReferenceEquals(ResolveMethodInfo(methodStore.Operands[1], defs)?.RepresentedMethod, info.RepresentedMethod))
            return;

        var target = ConstantOrCopy(targetStore.Operands[1], defs);
        if (info.RepresentedMethod.IsStatic
            ? target is not Immediate { Value: 0 }
            : target is not LocalVariable { IsThis: true } &&
              (target is not LocalVariable targetLocal || !defs.TryGetValue(targetLocal, out var definition)
               || definition.OpCode != OpCode.Newobj || definition.Index >= allocation.Index))
            return;

        // The stores and MethodInfo checks must all refer to this specific allocation and must
        // precede its first use outside the setup.
        var stores = new HashSet<Instruction>(initialStores);
        var checks = new List<(Instruction, int, long)>();
        var work = new Stack<(Block Block, int Start)>();
        var visited = new HashSet<Block>();
        work.Push((start, first));
        var foundInvoke = false;
        while (work.Count > 0)
        {
            var (block, begin) = work.Pop();
            if (!visited.Add(block))
                continue;

            var completedInBlock = false;
            for (var i = begin; i < block.Instructions.Count; i++)
            {
                var instruction = block.Instructions[i];
                if (instruction.OpCode == OpCode.Move
                    && DelegateMember(instruction.Operands[0]) is { Receiver: var receiver, Offset: var offset }
                    && ReferenceEquals(AllocationOf(receiver, defs), allocation)
                    && offset is MethodPointer or InvokeImpl or Target or Method or MethodCode or InterpreterInvoke)
                {
                    stores.Add(instruction);
                    foundInvoke |= offset == InvokeImpl;
                    completedInBlock |= offset == InvokeImpl;
                    continue;
                }

                if (instruction.OpCode == OpCode.Nop)
                    continue;

                if (instruction.IsCall || instruction.OpCode is OpCode.IndirectCall or OpCode.IndirectJump or OpCode.Newobj or OpCode.Throw or OpCode.Return
                    || instruction.OpCode == OpCode.Move && instruction.Destination is not LocalVariable)
                {
                    // The native error arm is a terminal ArgumentException; the static/target
                    // proof above makes that arm unreachable once its MethodInfo check folds.
                    if (instruction is { OpCode: OpCode.Newobj, Operands: [_, TypeAnalysisContext { FullName: "System.ArgumentException" }] }
                        || instruction is { OpCode: OpCode.Throw, Operands: [TypeAnalysisContext { FullName: "System.ArgumentException" }
                            or LocalVariable { Type.FullName: "System.ArgumentException" }] })
                    {
                        completedInBlock = true;
                        break;
                    }
                    if (!completedInBlock)
                        return;
                    break;
                }

                if (!info.RepresentedMethod.IsStatic && instruction.OpCode is OpCode.CheckEqual or OpCode.CheckNotEqual
                    && instruction.Operands is [_, var tested, Immediate { Value: 0 }]
                    && ReferenceEquals(ConstantOrCopy(tested, defs), target))
                    checks.Add((instruction, 1, 1));

                for (var operand = 1; operand < instruction.Operands.Count; operand++)
                {
                    if (instruction.Operands[operand] is not MemoryOperand { Index: null, Base: { } local, Addend: var addend }
                        || !ReferenceEquals(ResolveMethodInfo(local, defs)?.RepresentedMethod, info.RepresentedMethod))
                        continue;

                    if (addend == MethodInfoFlags && instruction is { OpCode: OpCode.And, Operands: [_, _, Immediate { Value: StaticFlag }] })
                        checks.Add((instruction, operand, info.RepresentedMethod.IsStatic ? StaticFlag : 0));
                    else if (addend == MethodInfoParameterCount && instruction.OpCode == OpCode.Move)
                        checks.Add((instruction, operand, info.RepresentedMethod.Parameters.Count));
                }
            }

            if (!completedInBlock)
            {
                if (block.Successors.Count == 0)
                    return;
                foreach (var successor in block.Successors)
                    work.Push((successor, 0));
            }
        }

        if (!foundInvoke || !checks.Any(check => check.Item1.OpCode == OpCode.And))
            return;

        allocation.SetOperands(allocation.Operands[0], ctor, target, info);
        foreach (var store in stores)
        {
            store.OpCode = OpCode.Nop;
            store.SetOperands();
        }
        foreach (var (check, operand, value) in checks)
            check.SetOperand(operand, new Immediate(value));
    }

    private static (LocalVariable Receiver, long Offset)? DelegateMember(IOperand? operand) => operand switch
    {
        MemoryOperand { Base: LocalVariable receiver, Index: null, Scale: 0, Addend: var offset } => (receiver, offset),
        FieldReference { Local: { } receiver, Field.DeclaringType.FullName: "System.Delegate", Field.Name: var field } => field switch
        {
            "method_ptr" => (receiver, MethodPointer),
            "invoke_impl" => (receiver, InvokeImpl),
            "m_target" => (receiver, Target),
            "method" => (receiver, Method),
            "interp_invoke_impl" or "extra_arg" => (receiver, InterpreterInvoke),
            "method_code" => (receiver, MethodCode),
            _ => null,
        },
        _ => null,
    };

    private static Instruction? AllocationOf(LocalVariable receiver, Dictionary<LocalVariable, Instruction> defs) =>
        MetadataResolver.ChaseCopies(defs, receiver) is LocalVariable original
        && defs.TryGetValue(original, out var allocation)
        && allocation is { OpCode: OpCode.Newobj, Operands: [_, TypeAnalysisContext or LocalVariable { Type: RuntimeClassTypeAnalysisContext }] }
            ? allocation
            : null;

    private static TypeAnalysisContext? AllocatedType(Instruction? allocation) => allocation?.Operands[1] switch
    {
        RuntimeClassTypeAnalysisContext klass => klass.RepresentedType,
        LocalVariable { Type: RuntimeClassTypeAnalysisContext klass } => klass.RepresentedType,
        TypeAnalysisContext type => type,
        _ => null,
    };

    private static MethodAnalysisContext? ResolveConstructor(TypeAnalysisContext? type)
    {
        var instance = type as GenericInstanceTypeAnalysisContext;
        var definition = instance?.GenericType ?? type;
        if (definition is not { IsDelegate: true }
            || definition.Methods.FirstOrDefault(m => m is { Name: ".ctor", IsStatic: false,
                Parameters: [{ ParameterType.FullName: "System.Object" }, { ParameterType.FullName: "System.IntPtr" }] }) is not { } ctor)
            return null;
        return instance == null ? ctor : new ConcreteGenericMethodAnalysisContext(ctor, instance.GenericArguments, []);
    }

    private static IOperand? LoadSource(IOperand operand, Dictionary<LocalVariable, Instruction> defs) =>
        MetadataResolver.ChaseCopies(defs, operand) is LocalVariable local
        && defs.TryGetValue(local, out var definition) && definition is { OpCode: OpCode.Move, Operands: [_, var loaded] }
            ? loaded
            : operand;

    private static IOperand ConstantOrCopy(IOperand operand, Dictionary<LocalVariable, Instruction> defs) =>
        LoadSource(operand, defs) is Immediate constant ? constant : MetadataResolver.ChaseCopies(defs, operand) ?? operand;

    private static RuntimeMethodInfoAnalysisContext? ResolveMethodInfo(IOperand operand, Dictionary<LocalVariable, Instruction> defs) =>
        operand as RuntimeMethodInfoAnalysisContext
        ?? (operand as LocalVariable)?.Type as RuntimeMethodInfoAnalysisContext
        ?? LoadSource(operand, defs) as RuntimeMethodInfoAnalysisContext;
}
