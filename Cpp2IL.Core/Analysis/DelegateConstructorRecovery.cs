using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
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

                TryRecoverInline(cfg, block, i, allocation, ctor, info, defs);
            }
        }

        // IL2CPP emits a delegate construction as il2cpp_object_new followed by a direct call to
        // the delegate constructor. Fold that call into the allocation: the argument loads sit
        // between the two instructions, so emitting the newobj at the allocation must not pull
        // them in front of their definitions.
        foreach (var call in cfg.Instructions.ToList())
            TryFuseDirectConstructor(cfg, call, defs);
    }

    private static void TryFuseDirectConstructor(ISILControlFlowGraph cfg, Instruction call,
        Dictionary<LocalVariable, Instruction> defs)
    {
        if (call is not { OpCode: OpCode.CallVoid, Operands: [_, LocalVariable receiver, var target, var methodInfo, ..] })
            return;

        var arms = ConstructorArms(cfg, receiver, target, methodInfo, defs);
        if (arms.Count == 0)
            return;

        var completions = new List<(Instruction Allocation, MethodAnalysisContext Constructor, IOperand Target, RuntimeMethodInfoAnalysisContext Info)>();
        foreach (var (allocation, armTarget, armMethodInfo) in arms)
        {
            if (AllocatedType(allocation) is not { } allocatedType
                || ResolveConstructor(allocatedType) is not { } ctor
                || ResolveMethodInfo(armMethodInfo, defs) is not { } info)
                return;

            var targetValue = ConstantOrCopy(armTarget, defs);
            if (info.RepresentedMethod.IsStatic ? targetValue is not Immediate { Value: 0 } : !IsManagedTarget(targetValue))
                return;

            // A target produced after the allocation cannot be read where the newobj is emitted.
            if (targetValue is LocalVariable targetLocal && defs.TryGetValue(targetLocal, out var targetDefinition)
                && DefinitionFollows(cfg, targetDefinition, allocation))
                return;

            completions.Add((allocation, ctor, targetValue, info));
        }

        foreach (var (allocation, ctor, targetValue, info) in completions)
            allocation.SetOperands(allocation.Operands[0], ctor, targetValue, info);

        call.OpCode = OpCode.Nop;
        call.SetOperands();
    }

    /// <summary>
    /// The allocations a delegate constructor call completes, with the target and method operands
    /// that belong to each. A switch that builds the same delegate in several arms leaves the
    /// constructor call reading a phi of the allocations, so every arm has its own construction.
    /// </summary>
    private static List<(Instruction Allocation, IOperand Target, IOperand MethodInfo)> ConstructorArms(
        ISILControlFlowGraph cfg, IOperand receiver, IOperand target, IOperand methodInfo, Dictionary<LocalVariable, Instruction> defs)
    {
        if (receiver is LocalVariable receiverLocal && AllocationOf(receiverLocal, defs) is { } single)
            return [(single, target, methodInfo)];

        var receiverPhi = PhiOf(receiver, defs);
        if (receiverPhi == null || cfg.FindBlockByInstruction(receiverPhi) == null)
            return [];

        var arms = new List<(Instruction, IOperand, IOperand)>();
        for (var i = 1; i < receiverPhi.Operands.Count; i++)
        {
            if (receiverPhi.Operands[i] is not LocalVariable input || AllocationOf(input, defs) is not { } allocation)
                return [];

            var armTarget = PhiInput(target, receiverPhi, i, cfg, defs);
            var armMethodInfo = PhiInput(methodInfo, receiverPhi, i, cfg, defs);
            if (armTarget == null || armMethodInfo == null)
                return [];

            arms.Add((allocation, armTarget, armMethodInfo));
        }

        return arms;
    }

    private static Instruction? PhiOf(IOperand operand, Dictionary<LocalVariable, Instruction> defs) =>
        MetadataResolver.ChaseCopies(defs, operand) is LocalVariable local
        && defs.TryGetValue(local, out var definition) && definition.OpCode == OpCode.Phi
            ? definition
            : null;

    // The input an operand contributes on the same merge edge as the receiver phi's input.
    private static IOperand? PhiInput(IOperand operand, Instruction receiverPhi, int index, ISILControlFlowGraph cfg,
        Dictionary<LocalVariable, Instruction> defs)
    {
        var phi = PhiOf(operand, defs);
        if (phi == null)
            return operand;

        if (phi.Operands.Count != receiverPhi.Operands.Count || cfg.FindBlockByInstruction(phi) != cfg.FindBlockByInstruction(receiverPhi))
            return null;

        return phi.Operands[index];
    }

    private static bool DefinitionFollows(ISILControlFlowGraph cfg, Instruction definition, Instruction allocation)
    {
        var instructions = cfg.Instructions;
        return instructions.IndexOf(definition) > instructions.IndexOf(allocation);
    }

    private static void TryRecoverInline(ISILControlFlowGraph cfg, Block start, int first, Instruction allocation, MethodAnalysisContext ctor,
        RuntimeMethodInfoAnalysisContext info, Dictionary<LocalVariable, Instruction> defs)
    {
        var allocationBlock = FindAllocationBlock(start, first, allocation, defs);
        if (allocationBlock == null)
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
            : !IsManagedTarget(target))
            return;

        // The target must already be available where the managed newobj will be emitted.
        var constructorTarget = target;
        var inlineTargetField = false;
        if (target is LocalVariable targetLocal && defs.TryGetValue(targetLocal, out var definition)
            && cfg.FindBlockByInstruction(definition) is { } targetBlock)
        {
            var availableAtAllocation = targetBlock == allocationBlock
                ? allocationBlock.Instructions.IndexOf(definition) < allocationBlock.Instructions.IndexOf(allocation)
                : new DominatorInfo(cfg).Dominates(targetBlock, allocationBlock);
            if (!availableAtAllocation)
            {
                // Cached lambdas load their closure singleton during setup. A static field needs
                // no receiver operand, so it can be evaluated inline as the newobj argument.
                if (definition is not { OpCode: OpCode.Move, Operands: [_, FieldReference { RootField.IsStatic: true } field] }
                    || !CanInlineTargetField(allocationBlock, allocation, start, targetStore, definition, initialStores))
                    return;
                constructorTarget = field;
                inlineTargetField = true;
            }
        }

        var nonNullTarget = target is LocalVariable { IsThis: true }
            || target is LocalVariable localTarget && defs.TryGetValue(localTarget, out var targetDefinition)
                && (targetDefinition.OpCode == OpCode.Newobj || IsInitializedClosureSingleton(targetDefinition));

        // The stores and MethodInfo checks must all refer to this specific allocation and must
        // precede its first use outside the setup.
        var stores = new HashSet<Instruction>(initialStores);
        var selfReads = new HashSet<LocalVariable>();
        var checks = new List<(Instruction, int, long)>();
        var nonNullChecks = new HashSet<Instruction>();
        var work = new Stack<(Block Block, int Start, bool Invoke, bool Interpreter)>();
        var visited = new HashSet<(Block, bool, bool)>();
        var region = new HashSet<Block>();
        work.Push((start, first, false, false));
        var foundInvoke = false;
        var foundFlags = false;
        var foundInterpreter = false;
        var exitsWithoutInterpreter = false;
        while (work.Count > 0)
        {
            var (block, begin, invoke, interpreter) = work.Pop();
            if (!visited.Add((block, invoke, interpreter)))
                continue;
            region.Add(block);

            var completed = false;
            for (var i = begin; i < block.Instructions.Count; i++)
            {
                var instruction = block.Instructions[i];
                if (instruction.OpCode == OpCode.Move
                    && SetupStoreOffset(cfg, instruction.Operands[0], allocation, defs) is { } offset)
                {
                    stores.Add(instruction);
                    foundInvoke |= invoke |= offset == InvokeImpl;
                    foundInterpreter |= interpreter |= offset == InterpreterInvoke;
                    if (invoke && interpreter)
                    {
                        completed = true;
                        break;
                    }
                    continue;
                }

                if (instruction.OpCode == OpCode.Nop)
                    continue;

                if (instruction is { OpCode: OpCode.Throw, Operands: [TypeAnalysisContext { FullName: "System.ArgumentException" }
                        or LocalVariable { Type.FullName: "System.ArgumentException" }] }
                    || instruction is { OpCode: OpCode.Newobj, Operands: [_, TypeAnalysisContext { FullName: "System.ArgumentException" }] })
                {
                    if (!info.RepresentedMethod.IsStatic && !nonNullTarget)
                        return;
                    completed = true;
                    break;
                }

                if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable result, var source] }
                    && DelegateMember(source) is { Receiver: var readReceiver, Offset: MethodPointer or Target }
                    && ReferenceEquals(AllocationOf(readReceiver, defs), allocation))
                {
                    selfReads.Add(result);
                    continue;
                }

                if (!IsSetupValue(instruction, allocation, defs))
                {
                    if (!invoke)
                        return;
                    exitsWithoutInterpreter |= !interpreter;
                    completed = true;
                    break;
                }

                if (nonNullTarget && instruction.OpCode is OpCode.CheckEqual or OpCode.CheckNotEqual
                    && instruction.Operands is [_, var left, var right])
                {
                    if (ConstantOrCopy(right, defs) is Immediate { Value: 0 } && ReferenceEquals(ConstantOrCopy(left, defs), target))
                    {
                        checks.Add((instruction, 1, 1));
                        nonNullChecks.Add(instruction);
                    }
                    if (ConstantOrCopy(left, defs) is Immediate { Value: 0 } && ReferenceEquals(ConstantOrCopy(right, defs), target))
                    {
                        checks.Add((instruction, 2, 1));
                        nonNullChecks.Add(instruction);
                    }
                }

                for (var operand = 1; operand < instruction.Operands.Count; operand++)
                {
                    if (instruction.Operands[operand] is not MemoryOperand { Index: null, Base: { } local, Addend: var addend }
                        || !ReferenceEquals(ResolveMethodInfo(local, defs)?.RepresentedMethod, info.RepresentedMethod))
                        continue;

                    if (addend == MethodInfoFlags && instruction is { OpCode: OpCode.And, Operands: [_, _, Immediate { Value: StaticFlag }] })
                    {
                        foundFlags = true;
                        checks.Add((instruction, operand, info.RepresentedMethod.IsStatic ? StaticFlag : 0));
                    }
                    else if (addend == MethodInfoFlags && instruction.OpCode == OpCode.Move)
                    {
                        foundFlags = true;
                        checks.Add((instruction, operand, (ushort)info.RepresentedMethod.Attributes));
                    }
                    else if (addend == MethodInfoParameterCount && instruction.OpCode == OpCode.Move)
                        checks.Add((instruction, operand, info.RepresentedMethod.Parameters.Count));
                }
            }

            if (!completed)
            {
                if (block.Successors.Count == 0 || block.Successors.Contains(start))
                    return;
                if (block.Successors.Count == 2
                    && block.Instructions[^1] is { OpCode: OpCode.ConditionalJump, Operands: [Block taken, LocalVariable condition] }
                    && block.Successors.Contains(taken)
                    && defs.TryGetValue(condition, out var check) && nonNullChecks.Contains(check))
                {
                    // The null-target arm throws before the invoke fields are assigned.
                    var nonNull = check.OpCode == OpCode.CheckNotEqual ? taken : block.Successors.First(s => s != taken);
                    work.Push((nonNull, 0, invoke, interpreter));
                }
                else
                {
                    foreach (var successor in block.Successors)
                        work.Push((successor, 0, invoke, interpreter));
                }
            }
        }

        if (!foundInvoke || !foundFlags || foundInterpreter && exitsWithoutInterpreter
            || region.Any(block => block != start && block.Predecessors.Any(predecessor => !region.Contains(predecessor)))
            || SetupValuesEscape(cfg, stores, selfReads))
            return;

        if (inlineTargetField && SetupValuesEscape(cfg, stores, [(LocalVariable)target]))
            return;

        allocation.SetOperands(allocation.Operands[0], ctor, constructorTarget, info);
        foreach (var store in stores)
        {
            store.OpCode = OpCode.Nop;
            store.SetOperands();
        }
        foreach (var (check, operand, value) in checks)
            check.SetOperand(operand, new Immediate(value));
    }

    private static long? SetupStoreOffset(ISILControlFlowGraph cfg, IOperand destination, Instruction allocation,
        Dictionary<LocalVariable, Instruction> defs)
    {
        if (DelegateMember(destination) is { Receiver: var receiver, Offset: var offset })
            return offset is MethodPointer or InvokeImpl or Target or Method or MethodCode or InterpreterInvoke
                   && ResolvesToAllocation(receiver, allocation, defs, 0) ? offset : null;

        // In one native merge the register holding the receiver and the register holding
        // +0x18 swap places between arms. Compare matching phi inputs, not the cross product.
        if (destination is not MemoryOperand { Base: { } @base, Index: { } index, Scale: 1, Addend: 0 }
            || PhiDefinition(@base) is not { } basePhi || PhiDefinition(index) is not { } indexPhi
            || cfg.FindBlockByInstruction(basePhi) is not { } join || join != cfg.FindBlockByInstruction(indexPhi)
            || join.Predecessors.Count == 0 || basePhi.Operands.Count != join.Predecessors.Count + 1
            || basePhi.Operands.Count != indexPhi.Operands.Count)
            return null;

        for (var i = 1; i < basePhi.Operands.Count; i++)
        {
            var left = basePhi.Operands[i];
            var right = indexPhi.Operands[i];
            if (!(ConstantOrCopy(left, defs) is Immediate { Value: InvokeImpl } && ResolvesToAllocation(right, allocation, defs, 0))
                && !(ConstantOrCopy(right, defs) is Immediate { Value: InvokeImpl } && ResolvesToAllocation(left, allocation, defs, 0)))
                return null;
        }
        return InvokeImpl;

        Instruction? PhiDefinition(IOperand operand) =>
            MetadataResolver.ChaseCopies(defs, operand) is LocalVariable local && defs.TryGetValue(local, out var definition)
            && definition.OpCode == OpCode.Phi ? definition : null;
    }

    private static bool ResolvesToAllocation(IOperand operand, Instruction allocation, Dictionary<LocalVariable, Instruction> defs, int depth)
    {
        if (depth >= 8 || MetadataResolver.ChaseCopies(defs, operand) is not LocalVariable local
            || !defs.TryGetValue(local, out var definition))
            return false;

        return definition == allocation
               || definition.OpCode == OpCode.Phi && definition.Operands.Count > 1
                   && definition.Operands.Skip(1).All(input => ResolvesToAllocation(input, allocation, defs, depth + 1));
    }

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
                    MemoryIndex: NativeRegister.None, MemoryDisplacement64: 0xB8 },
                var publish,
                ..
            ])
            return false;

        return typeLoad == initialized && typeSlot == allocType && allocType == storeType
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

    private static Block? FindAllocationBlock(Block block, int before, Instruction allocation, Dictionary<LocalVariable, Instruction> defs)
    {
        var visited = new HashSet<Block>();
        while (visited.Add(block))
        {
            for (var i = before - 1; i >= 0; i--)
            {
                var instruction = block.Instructions[i];
                if (instruction == allocation)
                    return block;

                if (instruction.OpCode is OpCode.Nop or OpCode.Jump)
                    continue;
                if (instruction is not { OpCode: OpCode.Move, Destination: LocalVariable }
                    || !IsSetupValue(instruction, allocation, defs))
                    return null;
            }

            if (block.Predecessors is not [var predecessor] || predecessor.Successors.Count != 1)
                return null;
            block = predecessor;
            before = block.Instructions.Count;
        }
        return null;
    }

    private static bool CanInlineTargetField(Block allocationBlock, Instruction allocation, Block start, Instruction targetStore,
        Instruction targetLoad, Instruction[] initialStores)
    {
        var block = allocationBlock;
        var begin = block.Instructions.IndexOf(allocation) + 1;
        var sawTargetLoad = false;
        // FindAllocationBlock already proved the path to start is straight-line.
        while (true)
        {
            for (var i = begin; i < block.Instructions.Count; i++)
            {
                var instruction = block.Instructions[i];
                if (instruction == targetStore)
                    return sawTargetLoad;
                if (instruction == targetLoad)
                    sawTargetLoad = true;
                else if (instruction.OpCode is not (OpCode.Nop or OpCode.Jump)
                    && instruction is not { OpCode: OpCode.Move, Destination: LocalVariable }
                    && !initialStores.Contains(instruction))
                    return false;
            }
            if (block == start)
                return false;
            block = block.Successors[0];
            begin = 0;
        }
    }

    private static bool IsManagedTarget(IOperand operand) =>
        operand is LocalVariable { Type: { IsValueType: false } type }
        && type is not (RuntimeClassTypeAnalysisContext or RuntimeTypeAnalysisContext or RuntimeMethodInfoAnalysisContext
            or RuntimeFieldInfoAnalysisContext or StaticFieldStorageTypeAnalysisContext or RgctxTableTypeAnalysisContext
            or MethodRgctxTableTypeAnalysisContext or PointerTypeAnalysisContext or ByRefTypeAnalysisContext);

    private static bool IsSetupValue(Instruction instruction, Instruction allocation, Dictionary<LocalVariable, Instruction> defs)
    {
        if (instruction.OpCode is OpCode.Jump or OpCode.ConditionalJump)
            return true;
        if (instruction.Destination is not LocalVariable
            || !(instruction.OpCode is OpCode.Move or OpCode.Phi or OpCode.And or OpCode.Or or OpCode.Xor or OpCode.Not or OpCode.BitwiseNot
                 || instruction.OpCode.IsComparison()))
            return false;

        foreach (var operand in instruction.Sources)
        {
            if (operand is MemoryOperand { Base: LocalVariable receiver }
                && ReferenceEquals(AllocationOf(receiver, defs), allocation))
                return false;
            if (operand is FieldReference { RootField.IsStatic: false, Local: var fieldReceiver }
                && ReferenceEquals(AllocationOf(fieldReceiver, defs), allocation))
                return false;
        }
        return true;
    }

    // Native method_ptr / m_target reads feed only the join's setup stores. Reject if their
    // result reaches any other observable instruction; DCE will then remove the reads and phi.
    private static bool SetupValuesEscape(ISILControlFlowGraph cfg, HashSet<Instruction> stores, HashSet<LocalVariable> values)
    {
        if (values.Count == 0)
            return false;

        var changed = true;
        while (changed)
        {
            changed = false;
            foreach (var instruction in cfg.Instructions)
            {
                if (stores.Contains(instruction) || !DeadCodeEliminator.UsedLocals(instruction).Any(values.Contains))
                    continue;
                if (instruction is not { OpCode: OpCode.Move or OpCode.Phi, Destination: LocalVariable destination })
                    return true;
                changed |= values.Add(destination);
            }
        }
        return false;
    }

    private static (LocalVariable Receiver, long Offset)? DelegateMember(IOperand? operand) => operand switch
    {
        MemoryOperand { Base: LocalVariable receiver, Index: null, Scale: 0, Addend: var offset } => (receiver, offset),
        FieldReference { Chain.Count: 1, RootField.IsStatic: false, Local: { } receiver,
            Field.DeclaringType.FullName: "System.Delegate", Field.Name: var field } => field switch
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
