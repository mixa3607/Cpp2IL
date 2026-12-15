using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using LibCpp2IL.PE;
using NativeCode = Iced.Intel.Code;
using NativeInstruction = Iced.Intel.Instruction;
using NativeMnemonic = Iced.Intel.Mnemonic;
using NativeOperandKind = Iced.Intel.OpKind;

namespace Cpp2IL.Core.Analysis;

public static partial class MetadataResolver
{
    // Il2CppClass::vtable is an array of {methodPtr, MethodInfo*}.
    private const long VTableOffset64 = 0x138;
    private const long VTableOffset32 = 0xC0;

    public static bool ResolveVirtualCalls(MethodAnalysisContext method)
    {
        var pointerSize = method.AppContext.Binary.PointerSizeBytes;
        var vtableOffset = Il2CppRuntimeOffsets.ClassVTable(method.AppContext);
        var invokeDataSize = 2L * pointerSize;
        var cfg = method.ControlFlowGraph!;
        var definitions = GetSingleDefinitions(cfg);
        var changed = false;

        foreach (var block in cfg.Blocks)
        {
            for (var index = 0; index < block.Instructions.Count; index++)
            {
                var instruction = block.Instructions[index];
                if (instruction.OpCode is not (OpCode.IndirectCall or OpCode.IndirectJump)
                    || !CollectSlotLoads(instruction.Operands[0], out var targets))
                    continue;

                var resolved = ResolveLoad(targets[0]);
                if (resolved == null || targets.Any(target => ResolveLoad(target) is not { } other || !IsSameMethod(resolved, other)))
                    continue;

                var genericReceiver = targets.Any(target => target.Base is LocalVariable klass
                    && GetRuntimeClassType(klass) is GenericParameterTypeAnalysisContext);
                var receiver = genericReceiver ? GetReceiver(instruction) : null;
                if (genericReceiver && receiver?.Type is not GenericParameterTypeAnalysisContext
                    && !ReferenceEquals(receiver?.Type, method.AppContext.SystemTypes.SystemObjectType))
                    continue;

                if (!RewriteIndirectDispatch(method, block, instruction, resolved))
                    continue;

                if (receiver?.Type is GenericParameterTypeAnalysisContext parameter)
                {
                    var boxed = new LocalVariable($"boxedReceiver_{method.Locals.Count}", receiver.Register, method.AppContext.SystemTypes.SystemObjectType);
                    method.Locals.Add(boxed);
                    block.Instructions.Insert(index++, new Instruction(-1, OpCode.Box, boxed, parameter, receiver));
                    instruction.SetOperand(resolved.IsVoid ? 1 : 2, boxed);
                }

                changed = true;
                var assembly = resolved.DeclaringType?.DeclaringAssembly ?? method.DeclaringType?.DeclaringAssembly;
                var methodInfoIndex = (resolved.IsVoid ? 1 : 2) + 1 + resolved.Parameters.Count;
                if (assembly != null && methodInfoIndex < instruction.Operands.Count
                    && CollectSlotLoads(instruction.Operands[methodInfoIndex], out var infoLoads)
                    && infoLoads.All(info => targets.Any(target => Corresponds(info, target)))
                    && targets.All(target => infoLoads.Any(info => Corresponds(info, target))))
                {
                    instruction.SetOperand(methodInfoIndex, new RuntimeMethodInfoAnalysisContext(resolved, assembly));
                }
            }
        }

        return changed;

        bool Corresponds(MemoryOperand info, MemoryOperand target) =>
            info.Addend == target.Addend + pointerSize
            && info.Base is LocalVariable infoClass && target.Base is LocalVariable targetClass
            && ReferenceEquals(ChaseCopies(definitions, infoClass), ChaseCopies(definitions, targetClass));

        MethodAnalysisContext? ResolveLoad(MemoryOperand target)
        {
            var offset = target.Addend - vtableOffset;
            return offset >= 0 && offset % invokeDataSize == 0 && offset / invokeDataSize <= ushort.MaxValue
                && target.Base is LocalVariable klass && GetRuntimeClassType(klass) is { } type
                && ResolveVTableSlot(type, (int)(offset / invokeDataSize)) is { IsStatic: false } callee
                ? callee : null;
        }

        bool CollectSlotLoads(IOperand operand, out List<MemoryOperand> loads)
        {
            loads = [];
            return AddSlotLoads(operand, loads, []);
        }

        bool AddSlotLoads(IOperand operand, List<MemoryOperand> loads, HashSet<LocalVariable> active)
        {
            var source = ChaseCallCopies(definitions, operand);
            if (source is LocalVariable local
                && definitions.TryGetValue(local, out var definition)
                && definition.OpCode == OpCode.Phi)
            {
                if (definition.Operands.Count < 2 || !active.Add(local))
                    return false;

                var allSlots = definition.Operands.Skip(1).All(arm => AddSlotLoads(arm, loads, active));
                active.Remove(local);
                return allSlots;
            }

            if (source is not MemoryOperand { Index: null, Scale: 0 } load)
                return false;

            loads.Add(load);
            return true;
        }

        TypeAnalysisContext? GetRuntimeClassType(LocalVariable local) =>
            (local.Type as RuntimeClassTypeAnalysisContext)?.RepresentedType
            ?? ((ChaseCopies(definitions, local) as LocalVariable)?.Type as RuntimeClassTypeAnalysisContext)?.RepresentedType;
    }

    // A generic tail call whose target is chosen per branch leaves the merge block jumping through
    // a value that each predecessor set to its own method. Give every predecessor its own call and
    // return, so the merge no longer dispatches indirectly.
    internal static bool LowerIndirectTailCalls(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        var cc = method.AppContext.InstructionSet.CallingConventionResolver;
        if (cc == null)
            return false;

        List<Block>? lowered = null;
        foreach (var block in cfg.Blocks)
        {
            if (block.Instructions.Count == 0 || block.Instructions[^1] is not { OpCode: OpCode.IndirectJump } tail
                || tail.Operands[0] is not LocalVariable target || block.Predecessors.Count < 2
                || !cc.HasRawArgumentLayout(tail, method.AppContext))
                continue;

            var arms = new List<(Block Block, MethodAnalysisContext Method)>();
            var valid = true;
            foreach (var predecessor in block.Predecessors)
            {
                if (ReachingMethod(predecessor, target) is not { } arm)
                {
                    valid = false;
                    break;
                }
                arms.Add((predecessor, arm));
            }
            if (!valid || arms.Select(arm => arm.Method).Distinct().Count() < 2)
                continue;

            foreach (var (predecessor, arm) in arms)
            {
                var loweredCall = new Instruction(tail.Index, tail.OpCode, tail.Operands.ToList());
                loweredCall.OpCode = arm.IsVoid ? OpCode.CallVoid : OpCode.Call;
                loweredCall.IsVirtualCall = false;

                LocalVariable? result = null;
                if (arm.IsVoid)
                {
                    loweredCall.RemoveOperandAt(1);
                }
                else
                {
                    result = new LocalVariable($"tailCall_{method.Locals.Count}", cc.ReturnRegister(arm))
                    {
                        Type = arm.ReturnType,
                    };
                    method.Locals.Add(result);
                    loweredCall.SetOperand(1, result);
                }

                loweredCall.SetOperand(0, arm);
                cc.RemapRawArguments(loweredCall, arm);

                // Drop the predecessor's jump to the merge and the value it selected;
                // the merge block keeps only the dispatch this replaces.
                while (predecessor.Instructions.Count > 0
                       && (predecessor.Instructions[^1].OpCode is OpCode.Jump or OpCode.ConditionalJump
                           || predecessor.Instructions[^1].Destination == target))
                    predecessor.Instructions.RemoveAt(predecessor.Instructions.Count - 1);

                predecessor.Instructions.Add(loweredCall);
                predecessor.Instructions.Add(new Instruction(-1, OpCode.Return, result == null ? [] : [result]));
                predecessor.CalculateBlockType();
            }

            tail.OpCode = OpCode.Nop;
            tail.SetOperands();
            (lowered ??= []).Add(block);
        }

        if (lowered == null)
            return false;

        cfg.RemoveEmptyBlocks();
        return true;
    }

    // The method a predecessor leaves in the dispatch slot, following copies and the ways in.
    private static MethodAnalysisContext? ReachingMethod(Block block, LocalVariable target)
    {
        HashSet<LocalVariable>? active = null;
        MethodAnalysisContext? match = null;
        return Follow(block, target);

        MethodAnalysisContext? Follow(Block current, LocalVariable local)
        {
            if (!(active ??= []).Add(local))
                return null;

            for (var i = current.Instructions.Count - 1; i >= 0; i--)
            {
                var instruction = current.Instructions[i];
                if (instruction.Destination is not LocalVariable written || !ReferenceEquals(written, local))
                    continue;

                var resolved = instruction switch
                {
                    { OpCode: OpCode.Move, Operands: [_, RuntimeMethodInfoAnalysisContext { RepresentedMethod: { } represented }] } => represented,
                    { OpCode: OpCode.Move, Operands: [_, MethodAnalysisContext direct] } => direct,
                    { OpCode: OpCode.Move, Operands: [_, LocalVariable copy] } => Follow(current, copy),
                    _ => null,
                };
                active.Remove(local);
                return resolved;
            }

            foreach (var predecessor in current.Predecessors)
            {
                if (Follow(predecessor, local) is not { } arm || match != null && !IsSameMethod(match, arm))
                {
                    active.Remove(local);
                    return null;
                }
                match = arm;
            }

            active.Remove(local);
            return match;
        }
    }

    private static MethodAnalysisContext? ResolveVTableSlot(TypeAnalysisContext type, int slot)
    {
        if (type is GenericParameterTypeAnalysisContext)
            type = type.AppContext.SystemTypes.SystemObjectType;

        var definition = ((type as GenericInstanceTypeAnalysisContext)?.GenericType ?? type).Definition;
        if (definition == null || slot >= definition.VtableCount)
            return null;

        if (type.AppContext.ResolveContextForMethod(definition.VTable[slot]) is { } implementation)
        {
            var baseMethod = BaseMethodOf(implementation);
            if (baseMethod.DeclaringType is not { GenericParameters.Count: > 0 } owner)
                return implementation;

            for (var declarer = type; declarer != null; declarer = DispatchBaseType(declarer))
            {
                if (declarer is GenericInstanceTypeAnalysisContext instance && ReferenceEquals(instance.GenericType, owner))
                {
                    var methodArguments = (implementation as ConcreteGenericMethodAnalysisContext)?.MethodGenericParameters;
                    return new ConcreteGenericMethodAnalysisContext(baseMethod, instance.GenericArguments, methodArguments ?? []);
                }
            }

            return implementation;
        }

        // The vtable entry for an abstract method may have no implementation.
        for (var declarer = type; declarer != null; declarer = DispatchBaseType(declarer))
        {
            var generic = declarer as GenericInstanceTypeAnalysisContext;
            var methods = generic?.GenericType.Methods ?? declarer.Methods;
            if (methods.FirstOrDefault(m => m.Definition?.slot == slot) is { } declaration)
                return generic == null ? declaration : new ConcreteGenericMethodAnalysisContext(declaration, generic.GenericArguments, []);
        }

        return null;
    }

    private static TypeAnalysisContext? DispatchBaseType(TypeAnalysisContext type)
    {
        if (type is not GenericInstanceTypeAnalysisContext generic)
            return type.BaseType;

        // Raw generic instances may have no BaseType, and synthetic instances may carry the open
        // base type from their definition. Substitute it before resolving the next vtable owner.
        var baseType = generic.BaseType ?? generic.GenericType.BaseType;
        return baseType == null ? null : GenericInstantiation.Instantiate(baseType, generic.GenericArguments, []);
    }

    private static MethodAnalysisContext? MatchClonedBaseMethod(MethodAnalysisContext caller, ulong target)
    {
        var app = caller.AppContext;
        if (!NativeHelperRecovery.IsWin64(app) || caller.IsStatic || caller.DeclaringType is not { } owner
            || caller.Definition?.slot is not { } slot || slot == ushort.MaxValue
            || DispatchBaseType(owner) is not { Definition: { } baseDefinition } baseType || slot >= baseDefinition.VtableCount
            || ResolveVTableSlot(baseType, slot) is not { UnderlyingPointer: not 0 } candidate
            || candidate.IsStatic || !candidate.IsVoid || candidate.Name != caller.Name
            || candidate.Parameters.Count != caller.Parameters.Count || !SameParameterTypes(candidate, caller))
            return null;

        // MSVC can outline an already inlined base call. Only the once-only metadata
        // initialization flag is private to the clone; preserve all other targets.
        var nativeBody = ReadGuardedBody(target);
        return nativeBody != null && ReadGuardedBody(candidate.UnderlyingPointer) is { } baseBody
            && nativeBody.SequenceEqual(baseBody) ? candidate : null;

        NativeInstruction[]? ReadGuardedBody(ulong start)
        {
            var code = NativeHelperRecovery.ReadInstructions(app, start, 0x180);
            var body = code.TakeWhile(i => i.Mnemonic is not (NativeMnemonic.Ret or NativeMnemonic.Int3 or NativeMnemonic.INVALID)).ToArray();
            if (body.Length == 0 || code.Count <= body.Length || code[body.Length].Mnemonic != NativeMnemonic.Ret
                || body.FirstOrDefault(i => i.IsIPRelativeMemoryOperand) is not { Code: NativeCode.Cmp_rm8_imm8, Immediate8: 0 } guard
                || body.Count(i => i.IsIPRelativeMemoryOperand && i.IPRelativeMemoryAddress == guard.IPRelativeMemoryAddress) != 2
                || !body.Any(i => i is { Code: NativeCode.Mov_rm8_imm8, Immediate8: 1, IsIPRelativeMemoryOperand: true }
                    && i.IPRelativeMemoryAddress == guard.IPRelativeMemoryAddress))
                return null;

            var end = code[body.Length].NextIP;
            return code.Take(body.Length + 1).Select(i =>
            {
                if (i.IsIPRelativeMemoryOperand && i.IPRelativeMemoryAddress == guard.IPRelativeMemoryAddress)
                    i.MemoryDisplacement64 = 0;
                if (i.Op0Kind == NativeOperandKind.NearBranch64 && i.NearBranch64 >= start && i.NearBranch64 < end)
                    i.NearBranch64 -= start;
                i.NextIP -= start;
                return i;
            }).ToArray();
        }
    }

    internal static Dictionary<LocalVariable, Instruction> GetSsaDefinitions(ISILControlFlowGraph cfg)
    {
        var definitions = new Dictionary<LocalVariable, Instruction>();
        foreach (var block in cfg.Blocks)
            foreach (var instruction in block.Instructions)
                if (instruction.Destination is LocalVariable local)
                    definitions[local] = instruction;

        return definitions;
    }

    /// <summary>
    /// The locals that still name exactly one value once SSA is gone. Removing SSA turns a phi
    /// into one definition of the same local per incoming edge, and chasing the last one would
    /// pair a value with a definition that does not reach its use.
    /// </summary>
    internal static Dictionary<LocalVariable, Instruction> GetSingleDefinitions(ISILControlFlowGraph cfg)
    {
        var definitions = new Dictionary<LocalVariable, Instruction>();
        var ambiguous = new HashSet<LocalVariable>();
        foreach (var instruction in cfg.Instructions)
        {
            if (instruction.Destination is not LocalVariable destination)
                continue;
            if (!definitions.TryAdd(destination, instruction))
                ambiguous.Add(destination);
        }

        foreach (var local in ambiguous)
            definitions.Remove(local);
        return definitions;
    }

    internal static IOperand? ChaseCopies(Dictionary<LocalVariable, Instruction> definitions, IOperand operand)
    {
        HashSet<LocalVariable>? visited = null;
        while (operand is LocalVariable local && definitions.TryGetValue(local, out var definition)
               && definition is { OpCode: OpCode.Move, Operands: [_, LocalVariable source] })
        {
            if (!(visited ??= []).Add(local))
                return null;

            operand = source;
        }
        return operand;
    }

    internal static bool RewriteIndirectDispatch(MethodAnalysisContext caller, Block block, Instruction call, MethodAnalysisContext resolved)
    {
        var app = resolved.AppContext;
        var cc = app.InstructionSet.CallingConventionResolver;
        if (cc == null || !cc.HasRawArgumentLayout(call, app))
            return false;

        var tail = call.OpCode == OpCode.IndirectJump;
        if (tail)
        {
            if (app.Binary is not PE || cc is not X64CallingConventionResolver
                || cc.ReturnsViaHiddenBuffer(resolved) || cc.ReturnsViaHiddenBuffer(caller)
                || (resolved.IsStatic ? 0 : 1) + resolved.Parameters.Count > 4
                || (!caller.IsVoid && (resolved.IsVoid || cc.ReturnRegister(caller).Name != cc.ReturnRegister(resolved).Name)))
                return false;

            if (!resolved.IsVoid)
            {
                var result = new LocalVariable($"tailCall_{caller.Locals.Count}", cc.ReturnRegister(resolved))
                {
                    Type = resolved.ReturnType,
                };
                caller.Locals.Add(result);
                call.SetOperand(1, result);
            }
        }
        else if (!call.TrySelectFloatingCallResult(resolved))
            return false;

        if (resolved.IsVoid)
            call.RemoveOperandAt(1);

        call.OpCode = resolved.IsVoid ? OpCode.CallVoid : OpCode.Call;
        call.SetOperand(0, resolved);
        call.IsVirtualCall = true;
        cc.RemapRawArguments(call, resolved);

        if (tail)
        {
            block.AddInstruction(new Instruction(-1, OpCode.Return, caller.IsVoid ? [] : [call.Operands[1]]));
            block.CalculateBlockType();
        }

        return true;
    }
}
