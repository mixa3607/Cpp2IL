using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.Analysis;

public static partial class MetadataResolver
{
    // Il2CppClass::vtable is an array of {methodPtr, MethodInfo*}.
    private const long VTableOffset64 = 0x138;
    private const long VTableOffset32 = 0xC0;

    public static bool ResolveVirtualCalls(MethodAnalysisContext method)
    {
        var pointerSize = method.AppContext.Binary.PointerSizeBytes;
        var vtableOffset = pointerSize == 8 ? VTableOffset64 : VTableOffset32;
        var invokeDataSize = 2L * pointerSize;
        var cfg = method.ControlFlowGraph!;
        var definitions = GetSsaDefinitions(cfg);
        var changed = false;

        foreach (var block in cfg.Blocks)
        {
            for (var index = 0; index < block.Instructions.Count; index++)
            {
                var instruction = block.Instructions[index];
                if (instruction.OpCode is not (OpCode.IndirectCall or OpCode.IndirectJump)
                    || SlotLoad(instruction.Operands[0]) is not { } target
                    || target.Base is not LocalVariable klassLocal
                    || GetRuntimeClassType(klassLocal) is not { } receiverType)
                    continue;

                var offset = target.Addend - vtableOffset;
                if (offset < 0 || offset % invokeDataSize != 0 || offset / invokeDataSize > ushort.MaxValue)
                    continue;

                var slot = (int)(offset / invokeDataSize);
                if (ResolveVTableSlot(receiverType, slot) is not { IsStatic: false } resolved
                    || !RewriteIndirectDispatch(method, block, instruction, resolved))
                    continue;

                changed = true;
                var assembly = resolved.DeclaringType?.DeclaringAssembly ?? method.DeclaringType?.DeclaringAssembly;
                for (var i = resolved.IsVoid ? 1 : 2; i < instruction.Operands.Count && assembly != null; i++)
                {
                    if (SlotLoad(instruction.Operands[i]) is { Base: LocalVariable loadBase } methodInfoLoad
                        && methodInfoLoad.Addend == target.Addend + pointerSize
                        && ReferenceEquals(ChaseCopies(definitions, loadBase), ChaseCopies(definitions, klassLocal)))
                        instruction.SetOperand(i, new RuntimeMethodInfoAnalysisContext(resolved, assembly));
                }
            }
        }

        return changed;

        MemoryOperand? SlotLoad(IOperand operand)
        {
            if (ChaseCopies(definitions, operand) is LocalVariable local
                && definitions.TryGetValue(local, out var definition)
                && definition is { OpCode: OpCode.Move, Operands: [_, MemoryOperand source] })
                operand = source;

            return operand is MemoryOperand { Index: null, Scale: 0 } load ? load : null;
        }

        TypeAnalysisContext? GetRuntimeClassType(LocalVariable local) =>
            (local.Type as RuntimeClassTypeAnalysisContext)?.RepresentedType
            ?? ((ChaseCopies(definitions, local) as LocalVariable)?.Type as RuntimeClassTypeAnalysisContext)?.RepresentedType;
    }

    private static MethodAnalysisContext? ResolveVTableSlot(TypeAnalysisContext type, int slot)
    {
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

    internal static Dictionary<LocalVariable, Instruction> GetSsaDefinitions(ISILControlFlowGraph cfg)
    {
        var definitions = new Dictionary<LocalVariable, Instruction>();
        foreach (var block in cfg.Blocks)
            foreach (var instruction in block.Instructions)
                if (instruction.Destination is LocalVariable local)
                    definitions[local] = instruction;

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
        else if (!resolved.IsVoid && BaseCallingConventionResolver.IsFloatingPoint(resolved.ReturnType)
                 && (call.Destination as LocalVariable)?.Register.Name != cc.ReturnRegister(resolved).Name)
        {
            // The unresolved x64 indirect call only defines rax in SSA. Rewriting it here would
            // leave xmm0 consumers reading a value from before the call.
            return false;
        }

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
