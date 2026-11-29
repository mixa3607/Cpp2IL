namespace Cpp2IL.Core;

/// <summary>
/// Bit reinterpretation helpers available on every target framework.
/// </summary>
internal static unsafe class NumericBits
{
    public static uint SingleToUInt32Bits(float value) => *(uint*)&value;

    public static ulong DoubleToUInt64Bits(double value) => *(ulong*)&value;
}
