using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using LibCpp2IL.BinaryStructures;

namespace Cpp2IL.Core.Analysis;

public static partial class MetadataResolver
{
    private enum CoalescedStoreOutcome
    {
        NotCoalesced,
        Split,
        Deferred,
    }

    private readonly record struct FieldSlice(IReadOnlyList<FieldAnalysisContext> Chain, long Offset, long Size);

    /// <summary>
    /// Detects native stores whose access width spans multiple adjacent managed fields (e.g., MSVC
    /// coalescing <c>a = true; b = true; c = true; d = true;</c> into a 4-byte <c>mov dword</c>, or
    /// zeroing several fields with an 8/16-byte store). Constant coalesced stores are split back
    /// into individual typed field assignments; non-constant ones are deferred until after SSA
    /// constant folding and, if still unresolvable, recorded as an explicit recovery issue instead
    /// of silently dropping the trailing fields.
    /// </summary>
    private static CoalescedStoreOutcome TryHandleCoalescedMultiFieldStore(
        MethodAnalysisContext method,
        Instruction instruction,
        LocalVariable local,
        TypeAnalysisContext owner,
        bool isStatic,
        long startOffset,
        IReadOnlyList<FieldAnalysisContext> chain,
        bool includeNested,
        ref List<(Block Block, Instruction After, List<Instruction> Extra)>? coalescedExtras)
    {
        if (instruction.OpCode != OpCode.Move || instruction.Operands.Count != 2
            || (owner.Attributes & TypeAttributes.LayoutMask) == TypeAttributes.ExplicitLayout)
            return CoalescedStoreOutcome.NotCoalesced;

        var pointerSize = method.AppContext.Binary.PointerSizeBytes;
        var width = NativeAccessWidth(method, instruction);
        var leafSize = FieldSizeAndAlignment(chain[^1].FieldType, pointerSize).Size;
        if (width <= 0 || leafSize <= 0 || width <= leafSize)
            return CoalescedStoreOutcome.NotCoalesced;

        var endOffset = startOffset + width;
        var fields = new List<FieldSlice>();
        var hasPartialOverlap = false;
        CollectScalarFieldsInRange(owner, isStatic, 0, startOffset, endOffset, [], pointerSize, fields, ref hasPartialOverlap, depth: 0);

        fields.Sort((a, b) => a.Offset.CompareTo(b.Offset));
        for (var k = 1; k < fields.Count; k++)
        {
            if (fields[k - 1].Offset + fields[k - 1].Size > fields[k].Offset)
            {
                hasPartialOverlap = true;
                break;
            }
        }

        // Single field followed only by object/struct alignment padding is not a multi-field store.
        if (fields.Count <= 1 && !hasPartialOverlap)
            return CoalescedStoreOutcome.NotCoalesced;

        var cfg = method.ControlFlowGraph!;
        if (!hasPartialOverlap && fields.Count >= 2
            && TryResolveStoreConstant(cfg, instruction.Operands[1], out var rawBits, out var isZero)
            && (width <= 8 || isZero)
            && cfg.FindBlockByInstruction(instruction) is { } block)
        {
            var materialized = new List<(FieldSlice Field, IOperand Value)>(fields.Count);
            var allOk = true;
            foreach (var field in fields)
            {
                var bitShift = (int)(field.Offset - startOffset) * 8;
                var slice = isZero
                    ? 0UL
                    : bitShift >= 64 ? 0UL : (rawBits >> bitShift) & BitMask(field.Size);

                if (MaterializeFieldConstant(field.Chain[^1].FieldType, slice) is not { } value)
                {
                    allOk = false;
                    break;
                }

                materialized.Add((field, value));
            }

            if (allOk)
            {
                var first = materialized[0];
                instruction.SetOperand(0, new FieldReference(first.Field.Chain, local, (int)first.Field.Offset));
                instruction.SetOperand(1, first.Value);

                var extras = new List<Instruction>(materialized.Count - 1);
                for (var k = 1; k < materialized.Count; k++)
                {
                    var item = materialized[k];
                    extras.Add(new Instruction(-1, OpCode.Move,
                        new FieldReference(item.Field.Chain, local, (int)item.Field.Offset),
                        item.Value));
                }

                (coalescedExtras ??= []).Add((block, instruction, extras));
                return CoalescedStoreOutcome.Split;
            }
        }

        // Before SSA simplification/constant folding runs, defer non-constant coalesced stores so
        // folded constants (like `xorps xmm0, xmm0` -> 0) can still split cleanly on the later pass.
        if (!includeNested)
            return CoalescedStoreOutcome.Deferred;

        var summary = fields.Count > 0
            ? string.Join(", ", fields.Select(f => string.Join(".", f.Chain.Select(c => c.Name))))
            : chain[^1].Name;
        method.RecordRecoveryIssue(
            "CoalescedMultiFieldStore",
            $"Coalesced multi-field store ({width} bytes at +0x{startOffset:X} on {owner.Name}: {summary})");

        return CoalescedStoreOutcome.NotCoalesced;
    }

    private static void CollectScalarFieldsInRange(
        TypeAnalysisContext owner,
        bool isStatic,
        long baseOffset,
        long startOffset,
        long endOffset,
        IReadOnlyList<FieldAnalysisContext> prefix,
        int pointerSize,
        List<FieldSlice> results,
        ref bool hasPartialOverlap,
        int depth)
    {
        if (depth >= 8 || (owner.Attributes & TypeAttributes.LayoutMask) == TypeAttributes.ExplicitLayout)
        {
            hasPartialOverlap = true;
            return;
        }

        foreach (var (field, offset) in EnumerateFields(owner, isStatic))
        {
            if (offset < 0)
                continue;

            var absOffset = baseOffset + offset;
            var size = FieldSizeAndAlignment(field.FieldType, pointerSize).Size;
            if (size <= 0)
                continue;

            if (absOffset + size <= startOffset || absOffset >= endOffset)
                continue;

            var chain = prefix.Count == 0 ? (IReadOnlyList<FieldAnalysisContext>)[field] : [.. prefix, field];
            var isNestedStruct = field.FieldType.IsValueType
                && !field.FieldType.IsEnumType
                && !field.FieldType.Type.IsIl2CppPrimitive()
                && field.FieldType is not (GenericParameterTypeAnalysisContext or PointerTypeAnalysisContext
                    or SzArrayTypeAnalysisContext or ByRefTypeAnalysisContext);

            if (isNestedStruct)
            {
                CollectScalarFieldsInRange(field.FieldType, false, absOffset, startOffset, endOffset,
                    chain, pointerSize, results, ref hasPartialOverlap, depth + 1);
                continue;
            }

            if (absOffset >= startOffset && absOffset + size <= endOffset)
                results.Add(new FieldSlice(chain, absOffset, size));
            else
                hasPartialOverlap = true;
        }
    }

    private static bool TryResolveStoreConstant(ISILControlFlowGraph cfg, IOperand operand,
        out ulong rawBits, out bool isZero)
    {
        rawBits = 0;
        isZero = false;

        var current = operand;
        for (var hop = 0; hop < 4; hop++)
        {
            switch (current)
            {
                case Immediate imm:
                    rawBits = unchecked((ulong)imm.Value);
                    isZero = imm.Value == 0;
                    return true;
                case FloatLiteral fl:
                    rawBits = unchecked((uint)BitConverter.ToInt32(BitConverter.GetBytes(fl.Value), 0));
                    isZero = fl.Value == 0f;
                    return true;
                case DoubleLiteral dl:
                    rawBits = unchecked((ulong)BitConverter.DoubleToInt64Bits(dl.Value));
                    isZero = dl.Value == 0d;
                    return true;
                case LocalVariable local:
                {
                    Instruction? singleDef = null;
                    var multiple = false;
                    foreach (var insn in cfg.Instructions)
                    {
                        if (!ReferenceEquals(insn.Destination, local))
                            continue;
                        if (singleDef != null)
                        {
                            multiple = true;
                            break;
                        }
                        singleDef = insn;
                    }

                    if (multiple || singleDef == null)
                        return false;

                    if (singleDef is { OpCode: OpCode.Move, Operands: [_, var next] })
                    {
                        current = next;
                        continue;
                    }

                    if (singleDef is { OpCode: OpCode.Xor or OpCode.Subtract, Operands: [_, var left, var right] }
                        && Equals(left, right))
                    {
                        rawBits = 0;
                        isZero = true;
                        return true;
                    }

                    return false;
                }
                default:
                    return false;
            }
        }

        return false;
    }

    private static IOperand? MaterializeFieldConstant(TypeAnalysisContext fieldType, ulong slice)
    {
        if (fieldType is GenericParameterTypeAnalysisContext or PointerTypeAnalysisContext
                or SzArrayTypeAnalysisContext or ByRefTypeAnalysisContext
            || !fieldType.IsValueType)
            return slice == 0 ? new Immediate(0) : null;

        if (fieldType.IsEnumType)
        {
            var underlying = fieldType.Fields.FirstOrDefault(f => !f.IsStatic && (f.Attributes & FieldAttributes.Literal) == 0)?.FieldType;
            return underlying != null ? MaterializeFieldConstant(underlying, slice) : null;
        }

        return fieldType.FullName switch
        {
            "System.Boolean" => new Immediate(slice != 0 ? 1L : 0L),
            "System.SByte" => new Immediate((sbyte)(byte)slice),
            "System.Byte" => new Immediate((byte)slice),
            "System.Int16" => new Immediate((short)(ushort)slice),
            "System.UInt16" or "System.Char" => new Immediate((ushort)slice),
            "System.Int32" => new Immediate(unchecked((int)(uint)slice)),
            "System.UInt32" => new Immediate((uint)slice),
            "System.Int64" or "System.IntPtr" => new Immediate(unchecked((long)slice)),
            "System.UInt64" or "System.UIntPtr" => new Immediate(unchecked((long)slice)),
            "System.Single" => new FloatLiteral(BitConverter.ToSingle(BitConverter.GetBytes(unchecked((uint)slice)), 0)),
            "System.Double" => new DoubleLiteral(BitConverter.Int64BitsToDouble(unchecked((long)slice))),
            _ => null
        };
    }

    private static ulong BitMask(long byteSize) => byteSize >= 8 ? ulong.MaxValue : (1UL << (int)(byteSize * 8)) - 1UL;
}
