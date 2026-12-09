using System;
using System.Collections.Generic;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.Analysis;

public static partial class MetadataResolver
{
    private const string NativeAccessWidthsKey = "MetadataResolver.NativeAccessWidths";

    /// <summary>
    /// The width in bytes of the memory access the native instruction behind an ISIL instruction
    /// performs, or 0 when it cannot be established. The lifter records a 4-, 8- and 16-byte load
    /// from one address as the same plain <see cref="OpCode.Move"/>, so only the native instruction
    /// says how much of a struct was actually read or written.
    /// </summary>
    internal static int NativeAccessWidth(MethodAnalysisContext method, Instruction instruction)
    {
        // A synthesised scalar lane store: the 8-byte native store it was split from covers the
        // whole pair, but this instruction only writes four bytes of it.
        if (instruction.ResultTypeHint?.FullName == "System.Single"
            || instruction is { OpCode: OpCode.Move, Operands: [_, var stored] } && IsPackedPairLane(stored))
            return 4;

        if (method.GetExtraData<Dictionary<int, int>>(NativeAccessWidthsKey) is not { } widths)
        {
            widths = BuildNativeAccessWidths(method);
            method.PutExtraData(NativeAccessWidthsKey, widths);
        }

        return widths.TryGetValue(instruction.Index, out var width) ? width : 0;
    }

    // One half of a pair of float lanes the lifter split an 8-byte store into. The value is named
    // after the store and lane it came from, so the split survives SSA renaming the register.
    private static bool IsPackedPairLane(IOperand operand) => (operand switch
    {
        Register register => register.Name,
        LocalVariable local => local.Register.Name,
        _ => null,
    }) is { } name && name.StartsWith("PAIR_", StringComparison.Ordinal);

    // `[reg + reg]` names the same location whichever register an access pattern reads as the base,
    // and the array analysis rewrites the operand that way, so a unit-stride pair compares both ways.
    private readonly record struct MemoryAccess(string? Base, string? Index, int Scale, long Addend)
    {
        public bool SameLocation(MemoryAccess other) =>
            Addend == other.Addend
            && (Scale == other.Scale && Base == other.Base && Index == other.Index
                || Scale <= 1 && other.Scale <= 1 && Base == other.Index && Index == other.Base);
    }

    private static Dictionary<int, int> BuildNativeAccessWidths(MethodAnalysisContext method)
    {
        var widths = new Dictionary<int, int>();
        if (method.AppContext.Binary is not PE { is32Bit: false } || method.UnderlyingPointer == 0
            || method.RawBytes.Length == 0)
            return widths;

        // The stack analyzer rewrites the lifted frame slots into named locals before any analysis
        // pass runs, so the native displacements only survive in a fresh lift of the same body.
        var isil = method.AppContext.InstructionSet.GetIsilFromMethod(method);

        var native = new List<(MemoryAccess Access, int Width)>();
        foreach (var instruction in X86Utils.Iterate(method))
        {
            if (instruction.Mnemonic == Iced.Intel.Mnemonic.Lea || instruction.IsIPRelativeMemoryOperand)
                continue;

            if (DescribeNativeAccess(instruction) is not { } access)
                continue;

            var width = Iced.Intel.MemorySizeExtensions.GetSize(instruction.MemorySize);
            if (width > 0)
                native.Add((access, width));
        }

        // Both lists are in instruction order, so the access an ISIL instruction was lifted from is
        // at or after the one the previous access came from. A miss leaves the cursor alone: the
        // lifter synthesises accesses (switch captures, packed slices) the native code lacks.
        var next = 0;
        foreach (var instruction in isil)
        {
            if (IsSynthesizedPackedInstruction(instruction) || DescribeIsilAccess(instruction) is not { } access)
                continue;

            for (var candidate = next; candidate < native.Count && candidate < next + 8; candidate++)
            {
                if (!native[candidate].Access.SameLocation(access))
                    continue;

                widths[instruction.Index] = native[candidate].Width;
                next = candidate + 1;
                break;
            }
        }

        return widths;
    }

    private static bool IsSynthesizedPackedInstruction(Instruction instruction)
    {
        if (instruction.Destination is Register dest && IsSynthesizedPackedName(dest.Name))
            return true;

        // A split 8-byte pair store emits two moves for one native movsd/movq: the low lane
        // corresponds to the native instruction, while the high lane (+4) has no native twin.
        if (instruction is { OpCode: OpCode.Move, Operands: [_, Register src] }
            && src.Name.StartsWith("PAIR_HI_", StringComparison.Ordinal))
            return true;

        return false;
    }

    private static bool IsSynthesizedPackedName(string name) =>
        name.StartsWith("PACKED_SLICE_", StringComparison.Ordinal)
        || name.StartsWith("PAIR_LO_", StringComparison.Ordinal)
        || name.StartsWith("PAIR_HI_", StringComparison.Ordinal);

    private static MemoryAccess? DescribeNativeAccess(Iced.Intel.Instruction instruction)
    {
        if (instruction.MemoryBase == Iced.Intel.Register.None
            && instruction.MemoryIndex == Iced.Intel.Register.None)
            return null;

        var baseName = instruction.MemoryBase == Iced.Intel.Register.None
            ? null
            : X86Utils.GetRegisterName(instruction.MemoryBase);
        var indexName = instruction.MemoryIndex == Iced.Intel.Register.None
            ? null
            : X86Utils.GetRegisterName(instruction.MemoryIndex);

        // Mirrors the lifter's operand conversion, which keeps an absolute address intact but reads
        // a base+displacement access as a signed 32-bit displacement.
        var addend = baseName == null && indexName == null
            ? unchecked((long)instruction.MemoryDisplacement64)
            : unchecked((int)instruction.MemoryDisplacement32);
        return new MemoryAccess(baseName, indexName, indexName == null ? 0 : instruction.MemoryIndexScale, addend);
    }

    private static MemoryAccess? DescribeIsilAccess(Instruction instruction)
    {
        foreach (var operand in instruction.Operands)
        {
            switch (operand)
            {
                case StackOffset slot:
                    return new MemoryAccess("rsp", null, 0, slot.Offset);
                case MemoryOperand { Base: { } baseOperand } memory:
                    var baseName = RegisterNameOf(baseOperand);
                    var indexName = memory.Index == null ? null : RegisterNameOf(memory.Index);
                    if (baseName == null || memory.Index != null && indexName == null)
                        return null;
                    return new MemoryAccess(baseName, indexName, memory.Scale, memory.Addend);
                case MemoryOperand:
                    return null;
            }
        }

        return null;
    }

    private static string? RegisterNameOf(IOperand operand) => operand switch
    {
        Register register => register.Name,
        LocalVariable local => local.Register.Name,
        _ => null
    };
}
