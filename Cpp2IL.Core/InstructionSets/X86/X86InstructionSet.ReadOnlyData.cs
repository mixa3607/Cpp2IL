using System;
using System.Buffers.Binary;
using System.Runtime.CompilerServices;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.InstructionSets;

public partial class X86InstructionSet
{
    private static readonly ConditionalWeakTable<PE, ReadOnlySection> ReadOnlySections = new();

    private sealed record ReadOnlySection(int Start, int End)
    {
        public static ReadOnlySection Find(PE binary)
        {
            // PE does not expose its section table. Read the raw offset and size from
            // the .rdata entry without copying the executable or relying on virtual sizes.
            var raw = binary.GetRawBinaryContent();
            var header = BinaryPrimitives.ReadInt32LittleEndian(raw[0x3c..]);
            var count = BinaryPrimitives.ReadUInt16LittleEndian(raw[(header + 6)..]);
            var optionalSize = BinaryPrimitives.ReadUInt16LittleEndian(raw[(header + 20)..]);
            var sectionTable = header + 24 + optionalSize;

            for (var index = 0; index < count; index++)
            {
                var section = raw.Slice(sectionTable + index * 40, 40);
                if (!section[..8].SequenceEqual(".rdata\0\0"u8))
                    continue;

                const uint writable = 0x80000000;
                var characteristics = BinaryPrimitives.ReadUInt32LittleEndian(section[36..]);
                var size = BinaryPrimitives.ReadInt32LittleEndian(section[16..]);
                var start = BinaryPrimitives.ReadInt32LittleEndian(section[20..]);
                if ((characteristics & writable) == 0 && start >= 0 && size >= 0 && size <= raw.Length - start)
                    return new ReadOnlySection(start, start + size);
            }

            return new ReadOnlySection(0, 0);
        }
    }

    private sealed partial class InstructionLifter
    {
        private bool TryReadReadOnlyConstant(long address, out ReadOnlySpan<byte> bytes)
        {
            bytes = default;
            if (context?.AppContext?.Binary is not PE binary
                || !binary.TryMapVirtualAddressToRaw(unchecked((ulong)address), out var raw))
                return false;

            var section = ReadOnlySections.GetValue(binary, ReadOnlySection.Find);
            const int width = 16;
            if (raw < section.Start || raw > section.End - width)
                return false;

            bytes = binary.GetRawBinaryContent().Slice((int)raw, width);
            return true;
        }

        private bool IsZeroVector(ISIL.IOperand operand)
            => operand is ISIL.MemoryOperand { IsConstant: true } memory
               && TryReadReadOnlyConstant(memory.Addend, out var bytes)
               && BinaryPrimitives.ReadUInt64LittleEndian(bytes) == 0
               && BinaryPrimitives.ReadUInt64LittleEndian(bytes[8..]) == 0;
    }
}
