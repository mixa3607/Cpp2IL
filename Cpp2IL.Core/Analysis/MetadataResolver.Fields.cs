using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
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

        return changed;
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
            || expectedType.FullName == "System.Object" && !fieldType.IsValueType && fieldType is not GenericParameterTypeAnalysisContext)
            return chain;

        if (!fieldType.IsValueType || fieldType.IsEnumType || fieldType.FullName == owner.FullName
            || FindFieldChainForAccess(fieldType, 0, expectedType) is not { } firstField)
            return null;
        return [.. chain, .. firstField];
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
