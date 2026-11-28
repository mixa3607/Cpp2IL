namespace Cpp2IL.Core.Model.Contexts;

/// <summary>An opaque Il2CppType* handle, distinct from an Il2CppClass*.</summary>
public sealed class RuntimeTypeAnalysisContext(TypeAnalysisContext representedType)
    : PointerTypeAnalysisContext(representedType.AppContext.SystemTypes.SystemVoidType)
{
    public TypeAnalysisContext RepresentedType { get; } = representedType;
}
