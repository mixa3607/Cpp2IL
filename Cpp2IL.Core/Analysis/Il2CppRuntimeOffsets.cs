using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// Metadata-version- and pointer-width-aware byte offsets for IL2CPP runtime structs
/// (<c>MethodInfo</c> and <c>Il2CppClass</c>) shared across recovery passes.
/// </summary>
internal static class Il2CppRuntimeOffsets
{
    internal static bool IsV29OrNewer(ApplicationAnalysisContext app) => app.MetadataVersion >= 29f;

    // -------------------------------------------------------------------------
    // MethodInfo
    // IL2CPP v29 inserted `virtualMethodPointer` at +pointerSize, shifting every
    // subsequent field by +pointerSize.
    // -------------------------------------------------------------------------

    internal static long MethodInfoCallPointer64(ApplicationAnalysisContext app) =>
        IsV29OrNewer(app) ? 0x08 : 0x00;

    internal static long MethodInfoKlass(ApplicationAnalysisContext app) =>
        app.Binary.is32Bit
            ? (IsV29OrNewer(app) ? 0x10 : 0x0C)
            : (IsV29OrNewer(app) ? 0x20 : 0x18);

    internal static long MethodInfoRgctxData(ApplicationAnalysisContext app) =>
        app.Binary.is32Bit
            ? (IsV29OrNewer(app) ? 0x1C : 0x18)
            : (IsV29OrNewer(app) ? 0x38 : 0x30);

    internal static long MethodInfoGenericMethod64(ApplicationAnalysisContext app) =>
        IsV29OrNewer(app) ? 0x40 : 0x38;

    internal static long MethodInfoFlags64(ApplicationAnalysisContext app) =>
        IsV29OrNewer(app) ? 0x4C : 0x44;

    internal static long MethodInfoSlot64(ApplicationAnalysisContext app) =>
        IsV29OrNewer(app) ? 0x50 : 0x48;

    internal static long MethodInfoParametersCount64(ApplicationAnalysisContext app) =>
        IsV29OrNewer(app) ? 0x52 : 0x4A;

    internal static long MethodInfoBitflags64(ApplicationAnalysisContext app) =>
        IsV29OrNewer(app) ? 0x53 : 0x4B;

    // -------------------------------------------------------------------------
    // Il2CppClass
    // IL2CPP v29 added a uint32 field in Il2CppClass_2, shifting typeHierarchyDepth
    // and bitflags1/bitflags2 on 64-bit.
    // -------------------------------------------------------------------------

    internal const long ClassStaticFields64 = 0xB8;
    internal const long ClassTypeHierarchy64 = 0xC8;
    internal const long ClassCctorFinished64 = 0xE0;
    internal const long ClassCctorFinished32 = 0x74;
    internal const long ClassVTable64 = 0x138;

    internal static long ClassRgctxData(ApplicationAnalysisContext app) =>
        app.Binary.is32Bit ? 0x60 : 0xC0;

    internal static long ClassCctorFinished(ApplicationAnalysisContext app) =>
        app.Binary.is32Bit ? ClassCctorFinished32 : ClassCctorFinished64;

    internal static long ClassTypeHierarchyDepth64(ApplicationAnalysisContext app) =>
        IsV29OrNewer(app) ? 0x130 : 0x12C;

    internal static long ClassInitialisedFlag(ApplicationAnalysisContext app) =>
        app.Binary.is32Bit
            ? 0xBD
            : (IsV29OrNewer(app) ? 0x135 : 0x132);

    internal static long ClassBitflags2_64(ApplicationAnalysisContext app) =>
        IsV29OrNewer(app) ? 0x136 : 0x133;

    internal static byte ClassComBitflags2Mask(ApplicationAnalysisContext app) =>
        IsV29OrNewer(app) ? (byte)0x10 : (byte)0x08;
}
