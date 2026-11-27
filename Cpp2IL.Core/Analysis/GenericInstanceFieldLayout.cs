using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using LibCpp2IL.BinaryStructures;

namespace Cpp2IL.Core.Analysis;

// Resolves field offsets on generic types, which are all 0 in the metadata.
public static class GenericInstanceFieldLayout
{
    public static FieldAnalysisContext? FindFieldAtOffset(TypeAnalysisContext definition, long targetOffset)
        => FindFieldAtOffset(definition, [], targetOffset);

    public static FieldAnalysisContext? FindFieldAtOffset(GenericInstanceTypeAnalysisContext instance, long targetOffset)
        => FindFieldAtOffset(instance.GenericType, instance.GenericArguments, targetOffset);

    private static FieldAnalysisContext? FindFieldAtOffset(
        TypeAnalysisContext definition,
        IReadOnlyList<TypeAnalysisContext> typeArguments,
        long targetOffset)
    {
        var pointerSize = definition.AppContext.Binary.PointerSizeBytes;

        // TODO Support anything outside single-class / empty-base hierarchies.
        for (var baseType = definition.BaseType; baseType != null; baseType = baseType.BaseType)
            if (baseType.Fields.Any(f => !f.IsStatic && (f.Attributes & FieldAttributes.Literal) == 0))
                return null;

        // Unboxed value-type structs start at offset 0; heap objects start after the 2-pointer Il2CppObject header.
        var offset = definition.IsValueType ? 0L : 2L * pointerSize;
        var visited = new HashSet<TypeAnalysisContext>();

        foreach (var field in definition.Fields)
        {
            if (field.IsStatic || (field.Attributes & FieldAttributes.Literal) != 0)
                continue;

            var fieldType = Substitute(field.FieldType, typeArguments);
            if (GetSizeAndAlignment(fieldType, pointerSize, visited) is not var (size, alignment))
                return null;

            offset = (offset + alignment - 1) & ~(alignment - 1);

            if (offset == targetOffset)
                return field;

            offset += size;
        }

        return null;
    }

    private static TypeAnalysisContext Substitute(TypeAnalysisContext type, IReadOnlyList<TypeAnalysisContext> typeArguments)
    {
        if (typeArguments.Count == 0)
            return type;

        return GenericInstantiation.Instantiate(type, typeArguments, []);
    }

    private static (long Size, long Alignment)? GetSizeAndAlignment(
        TypeAnalysisContext fieldType,
        int pointerSize,
        HashSet<TypeAnalysisContext> visited)
    {
        if (fieldType is GenericParameterTypeAnalysisContext or PointerTypeAnalysisContext or SzArrayTypeAnalysisContext || !fieldType.IsValueType)
            return (pointerSize, pointerSize);

        if (fieldType.IsEnumType && fieldType.Fields.FirstOrDefault(f => !f.IsStatic && (f.Attributes & FieldAttributes.Literal) == 0) is { } underlying)
            return GetSizeAndAlignment(underlying.FieldType, pointerSize, visited);

        var primitive = fieldType.FullName switch
        {
            "System.Boolean" or "System.Byte" or "System.SByte" => (1L, 1L),
            "System.Int16" or "System.UInt16" or "System.Char" => (2L, 2L),
            "System.Int32" or "System.UInt32" or "System.Single" => (4L, 4L),
            "System.Int64" or "System.UInt64" or "System.Double" => (8L, 8L),
            "System.IntPtr" or "System.UIntPtr" => ((long)pointerSize, (long)pointerSize),
            _ => ((long, long)?)null
        };
        if (primitive != null)
            return primitive;

        // Compute user-defined or generic value-type struct layout recursively.
        var (def, args) = fieldType is GenericInstanceTypeAnalysisContext g
            ? (g.GenericType, (IReadOnlyList<TypeAnalysisContext>)g.GenericArguments)
            : (fieldType, []);

        if (!visited.Add(def))
            return null;

        try
        {
            var offset = 0L;
            var maxAlign = 1L;
            var hasInstanceFields = false;

            foreach (var f in def.Fields)
            {
                if (f.IsStatic || (f.Attributes & FieldAttributes.Literal) != 0)
                    continue;

                hasInstanceFields = true;
                var ft = Substitute(f.FieldType, args);
                if (GetSizeAndAlignment(ft, pointerSize, visited) is not var (sz, al))
                    return null;

                offset = (offset + al - 1) & ~(al - 1);
                offset += sz;
                if (al > maxAlign) maxAlign = al;
            }

            if (!hasInstanceFields)
                return (1L, 1L);

            var totalSize = (offset + maxAlign - 1) & ~(maxAlign - 1);
            return (totalSize, maxAlign);
        }
        finally
        {
            visited.Remove(def);
        }
    }
}
