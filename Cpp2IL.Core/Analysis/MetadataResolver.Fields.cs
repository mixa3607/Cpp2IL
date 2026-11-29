using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using LibCpp2IL.BinaryStructures;

namespace Cpp2IL.Core.Analysis;

public static partial class MetadataResolver
{
    /// <summary>
    /// Replaces every <c>[base + addend]</c> memory operand whose base is a typed local with a
    /// <see cref="FieldReference"/> to the field at that offset. Returns whether any operand was
    /// resolved this pass, so the type/field fixpoint can detect convergence: as more bases become
    /// typed (a field load types its result, which is the base of the next load), more offsets
    /// resolve, so this is re-run until it stops finding new fields.
    /// </summary>
    public static bool ResolveFieldOffsets(MethodAnalysisContext method, bool includeNested = false)
    {
        var changed = false;

        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            for (var i = 0; i < instruction.Operands.Count; i++)
            {
                var operand = instruction.Operands[i];

                if (operand is not MemoryOperand memory)
                    continue;

                // Has to be [base (local) + addend (field offset)]
                if (memory.Index != null || memory.Scale != 0)
                    continue;

                if (memory.Base is not LocalVariable { Type: { } localType } local
                    || memory.Addend is < 0 or > int.MaxValue)
                    continue;

                var isStatic = localType is StaticFieldStorageTypeAnalysisContext;
                var owner = localType switch
                {
                    StaticFieldStorageTypeAnalysisContext storage => storage.OwnerType,
                    ByRefTypeAnalysisContext { ElementType: { IsValueType: true } element } => element,
                    _ => localType
                };

                if (localType is ByRefTypeAnalysisContext && memory.Addend == 0
                    && (owner.Type.IsIl2CppPrimitive() || owner.IsEnumType || IsWholeValueAccess(instruction, i, owner, method)))
                    continue;

                if (FindFieldChain(owner, isStatic, memory.Addend, includeNested) is not { } chain)
                    continue;

                instruction.SetOperand(i, new FieldReference(chain, local, (int)memory.Addend));
                changed = true;
            }
        }

        return (includeNested && ResolveConditionalFieldLoads(method, inSsa: false)) | changed;
    }

    internal static bool ResolveConditionalFieldLoads(MethodAnalysisContext method, bool inSsa)
    {
        var cfg = method.ControlFlowGraph!;
        var changed = false;
        HashSet<LocalVariable>? addressed = null;
        Dictionary<LocalVariable, Instruction>? definitions = null;
        foreach (var join in cfg.Blocks)
        {
            if (join.Predecessors.Count < 2
                || join.Predecessors.Any(predecessor => predecessor == join || !inSsa && predecessor.Successors.Count != 1)
                || inSsa && join.Instructions.FirstOrDefault()?.OpCode != OpCode.Phi)
                continue;

            // SSA lowering splits critical edges. Walk the straight-line,
            // side-effect-free prefix at the join, including unconditional jumps.
            var rewrittenLocals = new HashSet<Register>();
            var block = join;
            while (true)
            {
                var transparent = true;
                foreach (var instruction in block.Instructions.ToArray())
                {
                    var firstRead = instruction.OpCode switch
                    {
                        OpCode.Move when instruction.Destination is LocalVariable => 1,
                        OpCode.Call or OpCode.CallVoid when instruction.Operands[0] is MethodAnalysisContext
                            => instruction.OpCode == OpCode.Call ? 2 : 1,
                        OpCode.Return => 0,
                        >= OpCode.CheckEqual and <= OpCode.CheckLessOrEqual => 1,
                        _ => instruction.Operands.Count,
                    };
                    for (var i = firstRead; i < instruction.Operands.Count; i++)
                    {
                        if (instruction.Operands[i] is MemoryOperand { Base: LocalVariable left, Index: LocalVariable right,
                                Scale: 1, Addend: 0 })
                        {
                            if (right.Type is { } rightType && LocalVariables.IsReferenceClass(rightType))
                                (left, right) = (right, left);
                            var array = left.Type is SzArrayTypeAnalysisContext ? left
                                : right.Type is SzArrayTypeAnalysisContext ? right : null;
                            if (!rewrittenLocals.Contains(left.Register) && !rewrittenLocals.Contains(right.Register))
                            {
                                addressed ??= cfg.Instructions.SelectMany(insn => insn.Operands.OfType<AddressOf>())
                                    .Select(address => address.Target).OfType<LocalVariable>().ToHashSet();
                                if (left.Type is { } owner && LocalVariables.IsReferenceClass(owner)
                                    && (right.Type == null || right.Type.Type.IsIl2CppPrimitive()))
                                {
                                    var phi = inSsa ? join.Instructions.FirstOrDefault(i => i.OpCode == OpCode.Phi && i.Destination == right) : null;
                                    if (phi != null)
                                        definitions ??= GetSsaDefinitions(cfg);
                                    if (!addressed.Contains(right) && (!inSsa || phi != null)
                                        && TrySelectField(method, join, left, right, phi, definitions) is { } selected)
                                    {
                                        instruction.SetOperand(i, selected);
                                        changed = true;
                                    }
                                }
                                else if (array != null)
                                {
                                    var cursor = ReferenceEquals(array, left) ? right : left;
                                    var phi = inSsa ? join.Instructions.FirstOrDefault(i => i.OpCode == OpCode.Phi && i.Destination == cursor) : null;
                                    if (phi != null)
                                        definitions ??= GetSsaDefinitions(cfg);
                                    if (!addressed.Contains(cursor) && (!inSsa || phi != null)
                                        && TrySelectArrayElement(method, join, (SzArrayTypeAnalysisContext)array.Type!, array, cursor,
                                            phi, definitions) is { } element)
                                    {
                                        instruction.SetOperand(i, element);
                                        changed = true;
                                    }
                                }
                            }
                            break;
                        }
                        if (instruction.Operands[i] is AddressOf or MemoryOperand or ArrayAccess or ArrayLength)
                            break;
                    }

                    if (instruction is not ({ OpCode: OpCode.Nop or OpCode.Jump or OpCode.Phi }
                        or { OpCode: OpCode.Move, Operands: [LocalVariable, LocalVariable or Immediate
                            or FieldReference { Local.IsThis: true, RootField.IsStatic: false, Chain.Count: 1 }] }))
                    {
                        // In SSA the receiver and the offset being selected are immutable values,
                        // so an unrelated array or field load between the join and the use cannot
                        // change what the field read yields. Only a call or a store can.
                        if (!inSsa || instruction.IsCall || instruction.OpCode is OpCode.IndirectCall or OpCode.Return or OpCode.Throw
                            || instruction.Destination is FieldReference or MemoryOperand)
                        {
                            transparent = false;
                            break;
                        }
                    }

                    if (instruction.Destination is LocalVariable written && (instruction.OpCode != OpCode.Phi || block != join))
                        rewrittenLocals.Add(written.Register);
                    if (instruction.ImplicitDefinition is { } implicitDefinition)
                        rewrittenLocals.Add(implicitDefinition);
                }

                if (!transparent || block.Successors is not [var successor]
                    || successor.Predecessors.Count != 1 || successor == cfg.ExitBlock || successor == block)
                    break;
                block = successor;
            }
        }
        return changed;
    }

    private static LocalVariable? TrySelectField(MethodAnalysisContext method, Block join, LocalVariable receiver,
        LocalVariable offset, Instruction? phi, Dictionary<LocalVariable, Instruction>? definitions)
    {
        if (join.Instructions.Any(instruction => instruction.OpCode == OpCode.Phi && instruction.Destination == receiver)
            || !TryCollectArmConstants(join, offset, phi, definitions, out var arms))
            return null;

        var sources = new List<(Block Predecessor, FieldReference Field)>();
        TypeAnalysisContext? type = null;
        foreach (var (predecessor, constant) in arms)
        {
            if (FindFieldChain(receiver.Type!, false, constant) is not { } chain
                || type != null && !IsSameType(type, chain[^1].FieldType))
                return null;

            type = chain[^1].FieldType;
            sources.Add((predecessor, new FieldReference(chain, receiver, (int)constant)));
        }

        var name = $"selectedField{method.Locals.Count}";
        var selected = new LocalVariable(name, new Register(null, name), type);
        method.Locals.Add(selected);
        if (phi != null)
        {
            // SSA lowering evaluates each source on its incoming edge, including
            // edges that must be split to avoid reading on the other branch.
            join.Instructions.Insert(join.Instructions.IndexOf(phi), new Instruction(-1, OpCode.Phi,
                [selected, .. sources.Select(source => (IOperand)source.Field)]));
            return selected;
        }

        foreach (var (predecessor, field) in sources)
        {
            var index = predecessor.Instructions.Count;
            if (index > 0 && !predecessor.Instructions[index - 1].IsFallThrough)
                index--;
            predecessor.Instructions.Insert(index, new Instruction(-1, OpCode.Move, selected, field));
        }
        return selected;
    }

    // A switch commonly selects an element of one array by storing a byte offset into a
    // temporary in every arm. The array stride turns each arm's constant into an element index.
    private static LocalVariable? TrySelectArrayElement(MethodAnalysisContext method, Block join,
        SzArrayTypeAnalysisContext arrayType, LocalVariable array, LocalVariable cursor, Instruction? phi,
        Dictionary<LocalVariable, Instruction>? definitions)
    {
        if (join.Instructions.Any(instruction => instruction.OpCode == OpCode.Phi && instruction.Destination == array)
            || !TryCollectArmConstants(join, cursor, phi, definitions, out var arms))
            return null;

        var pointerSize = method.AppContext.Binary.PointerSizeBytes;
        var elementType = arrayType.ElementType;
        var stride = !elementType.IsValueType ? pointerSize : GenericInstanceFieldLayout.ValueTypeSize(elementType, pointerSize);
        var dataOffset = 4L * pointerSize;
        if (stride <= 0)
            return null;

        var sources = new List<(Block Predecessor, long Index)>();
        foreach (var (predecessor, constant) in arms)
        {
            if (constant < dataOffset || (constant - dataOffset) % stride != 0 || (constant - dataOffset) / stride > int.MaxValue)
                return null;
            sources.Add((predecessor, (constant - dataOffset) / stride));
        }

        var name = $"selectedElement{method.Locals.Count}";
        var selected = new LocalVariable(name, new Register(null, name), elementType);
        method.Locals.Add(selected);
        if (phi != null)
        {
            join.Instructions.Insert(join.Instructions.IndexOf(phi), new Instruction(-1, OpCode.Phi,
                [selected, .. sources.Select(source => (IOperand)new ArrayAccess(array, new Immediate(source.Index)))]));
            return selected;
        }

        foreach (var (predecessor, index) in sources)
        {
            var position = predecessor.Instructions.Count;
            if (position > 0 && !predecessor.Instructions[position - 1].IsFallThrough)
                position--;
            predecessor.Instructions.Insert(position, new Instruction(-1, OpCode.Move, selected,
                new ArrayAccess(array, new Immediate(index))));
        }
        return selected;
    }

    // Every incoming arm of the selected value must be a distinct, statically known constant,
    // so the whole selection can be rewritten without changing what any path computes.
    private static bool TryCollectArmConstants(Block join, LocalVariable offset, Instruction? phi,
        Dictionary<LocalVariable, Instruction>? definitions, out List<(Block Predecessor, long Constant)> arms)
    {
        arms = [];
        if (phi != null && phi.Operands.Count != join.Predecessors.Count + 1)
            return false;

        for (var i = 0; i < join.Predecessors.Count; i++)
        {
            var predecessor = join.Predecessors[i];
            var input = phi?.Operands[i + 1] ?? offset;
            for (var depth = 0; input is LocalVariable local && depth < 8; depth++)
            {
                var definition = phi == null
                    ? predecessor.Instructions.LastOrDefault(insn => insn.Destination == local || insn.ImplicitDefinition == local.Register)
                    : definitions!.GetValueOrDefault(local);
                if (definition is not { OpCode: OpCode.Move, Operands: [LocalVariable written, var value] } || written != local
                    || phi == null && value is not Immediate)
                    return false;
                input = value;
            }
            if (input is not Immediate { Value: >= 0 and <= int.MaxValue } constant)
                return false;
            arms.Add((predecessor, constant.Value));
        }
        return true;
    }

    private static bool IsWholeValueAccess(Instruction instruction, int operandIndex,
        TypeAnalysisContext element, MethodAnalysisContext method) =>
        instruction.OpCode switch
        {
            OpCode.Move => instruction.Operands[1 - operandIndex] switch
            {
                LocalVariable { Type: { } type } => type.FullName == element.FullName,
                FieldReference field => field.Field.FieldType.FullName == element.FullName,
                _ => false
            },
            OpCode.Return => method.ReturnType.FullName == element.FullName,
            _ => false
        };

    internal static IReadOnlyList<FieldAnalysisContext>? FindFieldChain(TypeAnalysisContext owner,
        bool isStatic, long targetOffset, bool includeNested = true)
    {
        if (FindExactField(owner, isStatic, targetOffset) is { } exact)
            return [exact];
        if (!includeNested || (owner.Attributes & TypeAttributes.LayoutMask) == TypeAttributes.ExplicitLayout)
            return null;

        var pointerSize = owner.AppContext.Binary.PointerSizeBytes;
        FieldAnalysisContext? match = null;
        long innerOffset = 0;

        foreach (var (field, offset) in EnumerateFields(owner, isStatic))
        {
            if (offset >= targetOffset || offset < 0)
                continue;

            var relativeOffset = targetOffset - offset;
            if (!field.FieldType.IsValueType
                || field.FieldType.IsEnumType
                || relativeOffset >= GenericInstanceFieldLayout.ValueTypeSize(field.FieldType, pointerSize))
                continue;

            // Never guess when two fields describe this address.
            if (match != null)
                return null;

            match = field;
            innerOffset = relativeOffset;
        }

        if (match == null || (match.FieldType.Attributes & TypeAttributes.LayoutMask) == TypeAttributes.ExplicitLayout)
            return null;

        return FindFieldChain(match.FieldType, false, innerOffset) is { } children
            ? [match, ..children]
            : null;
    }

    // At the start of a nested value both the whole value and its first field
    // share an address. An expected access type can distinguish those cases.
    internal static IReadOnlyList<FieldAnalysisContext>? FindFieldChainForAccess(
        TypeAnalysisContext owner, long targetOffset, TypeAnalysisContext? expectedType)
    {
        if (FindFieldChain(owner, false, targetOffset) is not { } chain)
            return null;
        var fieldType = chain[^1].FieldType;
        if (expectedType == null || fieldType.FullName == expectedType.FullName
            || expectedType.FullName == "System.Object" && !fieldType.IsValueType && fieldType is not GenericParameterTypeAnalysisContext
            || expectedType.IsInterface && IsAssignableTo(fieldType, expectedType))
            return chain;

        if (!fieldType.IsValueType || fieldType.IsEnumType || fieldType.FullName == owner.FullName
            || FindFieldChainForAccess(fieldType, 0, expectedType) is not { } firstField)
            return null;
        return [.. chain, .. firstField];
    }

    // An array's element type names the value more precisely than the type a shared result was
    // seeded with, whenever the element type is a strict subclass or interface implementation.
    internal static bool IsStrictSubtype(TypeAnalysisContext elementType, TypeAnalysisContext superType)
        => !IsSameType(elementType, superType) && IsAssignableTo(elementType, superType);

    // The reader's static type can be an interface the field's own type implements, for example
    // an enumerator's value passed to a parameter declared as an interface. The address then
    // still holds the field's value, not a value of that type.
    private static bool IsAssignableTo(TypeAnalysisContext fieldType, TypeAnalysisContext expectedType)
    {
        if (fieldType.IsValueType || expectedType.IsValueType)
            return false;

        var visited = new HashSet<string>();
        var pending = new Queue<TypeAnalysisContext>();
        pending.Enqueue(fieldType);
        while (pending.TryDequeue(out var type) && visited.Add(type.FullName) && visited.Count < 32)
        {
            if (type.FullName == expectedType.FullName)
                return true;
            if (type.BaseType is { } baseType)
                pending.Enqueue(baseType);
            var instance = type as GenericInstanceTypeAnalysisContext;
            foreach (var implemented in (instance?.GenericType ?? type).InterfaceContexts)
                pending.Enqueue(instance == null ? implemented
                    : GenericInstantiation.Instantiate(implemented, instance.GenericArguments, []));
        }
        return false;
    }

    private static FieldAnalysisContext? FindExactField(TypeAnalysisContext owner, bool isStatic, long offset)
    {
        if (!isStatic && owner is GenericInstanceTypeAnalysisContext instance)
            return GenericInstanceFieldLayout.FindFieldAtOffset(instance, offset) is { } field ? OnOwner(field, owner) : null;
        if (!isStatic && owner.GenericParameters.Count > 0)
            return GenericInstanceFieldLayout.FindFieldAtOffset(owner, offset);

        // Keep the existing nearest declaring type's exact match, except for an
        // ambiguous field in an explicit-layout value type.
        for (var current = owner; current != null; current = current.BaseType)
        {
            var matches = DeclaredFields(current, isStatic).Where(field => field.Offset == offset);
            var match = current.IsValueType && (current.Attributes & TypeAttributes.LayoutMask) == TypeAttributes.ExplicitLayout
                ? matches.Take(2).ToArray() is [var unique] ? unique : null
                : matches.FirstOrDefault();
            if (match != null)
                return OnOwner(match, current);
        }
        return null;
    }

    private static IEnumerable<(FieldAnalysisContext Field, long Offset)> EnumerateFields(TypeAnalysisContext owner, bool isStatic)
    {
        if (!isStatic && (owner is GenericInstanceTypeAnalysisContext || owner.GenericParameters.Count > 0))
        {
            foreach (var (field, offset) in GenericInstanceFieldLayout.FieldsWithOffsets(owner))
                yield return (OnOwner(field, owner), offset);
            yield break;
        }

        // Field offsets from metadata already have the object header removed for value types.
        for (var current = owner; current != null; current = isStatic ? null : current.BaseType)
        {
            foreach (var field in DeclaredFields(current, isStatic))
                yield return (OnOwner(field, current), field.Offset);
        }
    }

    private static IEnumerable<FieldAnalysisContext> DeclaredFields(TypeAnalysisContext owner, bool isStatic)
        => ((owner as GenericInstanceTypeAnalysisContext)?.GenericType ?? owner).Fields
            .Where(field => field.IsStatic == isStatic && (field.Attributes & FieldAttributes.Literal) == 0);

    private static FieldAnalysisContext OnOwner(FieldAnalysisContext field, TypeAnalysisContext owner)
        => owner is GenericInstanceTypeAnalysisContext instance
            ? new ConcreteGenericFieldAnalysisContext(field, instance)
            : field;

    // Because of il2cpp fields (like cctor_finished_or_no_cctor) [local @ reg+offset] sometimes can't be resolved, but this works for now
    private static void ResolveGetter(MethodAnalysisContext method)
    {
        if (!method.Name.StartsWith("get_"))
            return;

        // Default get: Return [this @ reg+offset]
        var instructions = method.ControlFlowGraph!.Instructions;
        if (instructions.Count == 1)
        {
            var instr = instructions[0];

            if (instr.OpCode != OpCode.Return
                || instr.Operands.Count < 1
                || instr.Operands[0] is not MemoryOperand memory
                || memory.Index != null || memory.Scale != 0
                || memory.Base is not LocalVariable local)
                return;

            var fieldName = $"<{method.Name[4..]}>k__BackingField";

            var field = method.DeclaringType!.Fields.Find(f => f.Name == fieldName);
            if (field == null)
                return;

            instr.SetOperand(0, new FieldReference(field, local, (int)memory.Addend));
        }
    }
}
