using System;
using Cpp2IL.Core.Extensions;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Iced.Intel;

namespace Cpp2IL.Core.InstructionSets;

public partial class X86InstructionSet
{
    private static ISIL.IOperand ConvertScalarFloatOperand(Instruction instruction, int operand, bool single, MethodAnalysisContext? context)
    {
        if (context?.AppContext is not { } app || instruction.GetOpKind(operand) != OpKind.Memory)
            return ConvertOperand(instruction, operand);

        if (!instruction.IsIPRelativeMemoryOperand && instruction is not { MemoryBase: Register.None, MemoryIndex: Register.None })
            return ConvertOperand(instruction, operand);

        var address = instruction.IsIPRelativeMemoryOperand ? instruction.IPRelativeMemoryAddress : instruction.MemoryDisplacement64;

        return ReadFloatConstant(app.Binary, address, single) ?? ConvertOperand(instruction, operand);
    }

    private static ISIL.IOperand? ReadFloatConstant(LibCpp2IL.Il2CppBinary binary, ulong addr, bool single)
    {
        if (!binary.TryMapVirtualAddressToRaw(addr, out var raw))
            return null;

        var content = binary.GetRawBinaryContent();
        var size = single ? 4 : 8;

        if (raw < 0 || raw + size > content.Length)
            return null;

        var bytes = content.Slice((int)raw, size).ToArray();

        return single
            ? new ISIL.FloatLiteral(BitConverter.ToSingle(bytes, 0))
            : new ISIL.DoubleLiteral(BitConverter.ToDouble(bytes, 0));
    }

    private static ISIL.IOperand ConvertOperand(Instruction instruction, int operand, bool isLeaAddress = false)
    {
        var kind = instruction.GetOpKind(operand);

        if (kind == OpKind.Register)
            return new ISIL.Register(null, X86Utils.GetRegisterName(instruction.GetOpRegister(operand)));
        if (kind.IsImmediate())
            return new ISIL.Immediate((long)instruction.GetImmediate(operand));
        if (kind == OpKind.Memory && instruction is { MemoryBase: Register.RSP, MemoryIndex: Register.None })
        {
            var slot = new ISIL.StackOffset((int)instruction.MemoryDisplacement32);
            return isLeaAddress ? new ISIL.AddressOf(slot) : slot;
        }

        if (instruction.IsIPRelativeMemoryOperand)
            return new ISIL.MemoryOperand(addend: (long)instruction.IPRelativeMemoryAddress);

        var baseRegister = instruction.MemoryBase == Register.None
            ? (ISIL.IOperand?)null
            : new ISIL.Register(null, X86Utils.GetRegisterName(instruction.MemoryBase));
        var index = instruction.MemoryIndex == Register.None
            ? (ISIL.IOperand?)null
            : new ISIL.Register(null, X86Utils.GetRegisterName(instruction.MemoryIndex));
        // Iced exposes an unsigned address-sized displacement. With a base or index,
        // interpret its low 32 bits as signed; leave absolute addresses intact.
        var addend = baseRegister == null && index == null
            ? unchecked((long)instruction.MemoryDisplacement64)
            : unchecked((int)instruction.MemoryDisplacement32);
        return new ISIL.MemoryOperand(baseRegister, index, addend, index == null ? 0 : instruction.MemoryIndexScale);
    }
}
