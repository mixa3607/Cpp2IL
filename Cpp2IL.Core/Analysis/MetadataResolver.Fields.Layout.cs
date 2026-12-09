using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

public static partial class MetadataResolver
{
    internal static IReadOnlyList<FieldAnalysisContext>? FindFieldChain(TypeAnalysisContext owner,
        bool isStatic, long targetOffset, bool includeNested = true, int depth = 0)
    {
        if (FindExactField(owner, isStatic, targetOffset) is { } exact)
            return [exact];
        // A field chain is a handful of nested value types deep; anything longer is a cycle in a
        // generic instantiation's layout, and following it would recurse until the stack dies.
        if (!includeNested || depth >= 8 || (owner.Attributes & TypeAttributes.LayoutMask) == TypeAttributes.ExplicitLayout)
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

        return FindFieldChain(match.FieldType, false, innerOffset, depth: depth + 1) is { } children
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
            || !fieldType.IsValueType && fieldType is not GenericParameterTypeAnalysisContext && IsAssignableTo(fieldType, expectedType))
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
        // Keep the existing nearest declaring type's exact match, except for an
        // ambiguous field in an explicit-layout value type.
        for (var current = owner; current != null; current = isStatic ? null : DispatchBaseType(current))
        {
            if (!isStatic && IsGenericDefinition(current))
            {
                foreach (var (field, genericOffset) in EnumerateGenericFields(current))
                    if (genericOffset == offset)
                        return field;
                continue;
            }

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
        // Field offsets from metadata already have the object header removed for value types.
        for (var current = owner; current != null; current = isStatic ? null : DispatchBaseType(current))
        {
            if (!isStatic && IsGenericDefinition(current))
            {
                foreach (var entry in EnumerateGenericFields(current))
                    yield return entry;
                continue;
            }

            foreach (var field in DeclaredFields(current, isStatic))
                yield return (OnOwner(field, current), field.Offset);
        }
    }

    // Metadata carries no offsets for the fields of a generic type or its instances.
    private static bool IsGenericDefinition(TypeAnalysisContext type)
        => type is GenericInstanceTypeAnalysisContext || type.GenericParameters.Count > 0;

    /// <summary>
    /// The fields of a generic instance (or open definition) with the offsets il2cpp gives them.
    /// Metadata reports zero for every such field, and the instantiated layout starts at the
    /// base type's instance size: <c>ParameterOverride&lt;float&gt;.value</c> sits at 0x18, right
    /// after the 0x18 bytes of its non-generic base, not at 0x14 where laying it out from the
    /// object header would put it.
    /// </summary>
    private static IEnumerable<(FieldAnalysisContext Field, long Offset)> EnumerateGenericFields(TypeAnalysisContext owner)
    {
        var definition = (owner as GenericInstanceTypeAnalysisContext)?.GenericType ?? owner;
        var arguments = (owner as GenericInstanceTypeAnalysisContext)?.GenericArguments ?? [];
        var layout = new List<(FieldAnalysisContext Field, long Offset)>();
        if (LayoutInstanceFields(definition, arguments, layout) == null)
            yield break;

        foreach (var (field, offset) in layout)
            yield return (OnOwner(field, owner), offset);
    }

    // Lays out a generic definition's own instance fields on top of its instantiated base and
    // returns where the layout ends, or null when a field's size is unknown.
    private static long? LayoutInstanceFields(TypeAnalysisContext definition,
        IReadOnlyList<TypeAnalysisContext> typeArguments, List<(FieldAnalysisContext Field, long Offset)> layout)
    {
        if (InstanceSizeBelow(definition, typeArguments) is not { } offset)
            return null;

        var pointerSize = definition.AppContext.Binary.PointerSizeBytes;
        var alignment = 1L;
        foreach (var field in definition.Fields)
        {
            if (field.IsStatic || (field.Attributes & FieldAttributes.Literal) != 0)
                continue;

            var fieldType = typeArguments.Count == 0
                ? field.FieldType
                : GenericInstantiation.Instantiate(field.FieldType, typeArguments, []);
            var (size, fieldAlignment) = FieldSizeAndAlignment(fieldType, pointerSize);
            if (size <= 0)
                return null;

            offset = (offset + fieldAlignment - 1) & ~(fieldAlignment - 1);
            layout.Add((field, offset));
            offset += size;
            alignment = Math.Max(alignment, fieldAlignment);
        }

        // An allocated object is padded to pointer alignment; a struct only to its own.
        return definition.IsValueType ? (offset + alignment - 1) & ~(alignment - 1) : (offset + pointerSize - 1) & ~(pointerSize - 1);
    }

    private static long? InstanceSizeBelow(TypeAnalysisContext definition, IReadOnlyList<TypeAnalysisContext> typeArguments)
    {
        var pointerSize = definition.AppContext.Binary.PointerSizeBytes;
        // An unboxed value starts at zero; only a heap object sits behind the two-pointer header,
        // and its base type's instance size already includes it.
        if (definition.IsValueType || definition.BaseType is not { } baseType)
            return definition.IsValueType ? 0 : 2L * pointerSize;

        var inflated = typeArguments.Count == 0 ? baseType : GenericInstantiation.Instantiate(baseType, typeArguments, []);
        if (inflated.Definition?.RawSizes is { instance_size: > 0 } sizes)
            return sizes.instance_size;

        var baseDefinition = (inflated as GenericInstanceTypeAnalysisContext)?.GenericType ?? inflated;
        var baseArguments = (inflated as GenericInstanceTypeAnalysisContext)?.GenericArguments ?? [];
        return LayoutInstanceFields(baseDefinition, baseArguments, []);
    }

    private static (long Size, long Alignment) FieldSizeAndAlignment(TypeAnalysisContext fieldType, int pointerSize)
        => FieldSizeAndAlignment(fieldType, pointerSize, []);

    private static (long Size, long Alignment) FieldSizeAndAlignment(TypeAnalysisContext fieldType, int pointerSize,
        HashSet<TypeAnalysisContext> visiting)
    {
        if (fieldType is GenericParameterTypeAnalysisContext or PointerTypeAnalysisContext
                or SzArrayTypeAnalysisContext or ByRefTypeAnalysisContext
            || !fieldType.IsValueType)
            return (pointerSize, pointerSize);

        if (fieldType.IsEnumType
            && fieldType.Fields.FirstOrDefault(f => !f.IsStatic && (f.Attributes & FieldAttributes.Literal) == 0) is { } underlying)
            return FieldSizeAndAlignment(underlying.FieldType, pointerSize, visiting);

        switch (fieldType.FullName)
        {
            case "System.Boolean" or "System.Byte" or "System.SByte":
                return (1, 1);
            case "System.Int16" or "System.UInt16" or "System.Char":
                return (2, 2);
            case "System.Int32" or "System.UInt32" or "System.Single":
                return (4, 4);
            case "System.Int64" or "System.UInt64" or "System.Double":
                return (8, 8);
            case "System.IntPtr" or "System.UIntPtr":
                return (pointerSize, pointerSize);
        }

        var size = GenericInstanceFieldLayout.ValueTypeSize(fieldType, pointerSize);
        if (size <= 0)
            return (0, 0);

        return (size, StructAlignment(fieldType, pointerSize, visiting));
    }

    // A struct aligns to its most-aligned instance field - Vector3 to 4, not to its 12-byte size
    // rounded down - and an explicit packing size caps that. Laying fields out by their padded size
    // instead shifts everything after a Vector2, Color or Quaternion by four or eight bytes.
    private static long StructAlignment(TypeAnalysisContext type, int pointerSize, HashSet<TypeAnalysisContext> visiting)
    {
        var definition = (type as GenericInstanceTypeAnalysisContext)?.GenericType ?? type;
        var arguments = (type as GenericInstanceTypeAnalysisContext)?.GenericArguments ?? [];
        if (!visiting.Add(definition))
            return 1;

        try
        {
            var alignment = 1L;
            foreach (var field in definition.Fields)
            {
                if (field.IsStatic || (field.Attributes & FieldAttributes.Literal) != 0)
                    continue;

                var fieldType = arguments.Count == 0
                    ? field.FieldType
                    : GenericInstantiation.Instantiate(field.FieldType, arguments, []);
                alignment = Math.Max(alignment, FieldSizeAndAlignment(fieldType, pointerSize, visiting).Alignment);
            }

            return definition.Definition is { PackingSizeIsDefault: false, PackingSize: > 0 } packed
                ? Math.Min(alignment, packed.PackingSize)
                : alignment;
        }
        finally
        {
            visiting.Remove(definition);
        }
    }

    private static IEnumerable<FieldAnalysisContext> DeclaredFields(TypeAnalysisContext owner, bool isStatic)
        => ((owner as GenericInstanceTypeAnalysisContext)?.GenericType ?? owner).Fields
            .Where(field => field.IsStatic == isStatic && (field.Attributes & FieldAttributes.Literal) == 0);

    private static FieldAnalysisContext OnOwner(FieldAnalysisContext field, TypeAnalysisContext owner)
        => owner is GenericInstanceTypeAnalysisContext instance
            ? new ConcreteGenericFieldAnalysisContext(field, instance)
            : field;
}
