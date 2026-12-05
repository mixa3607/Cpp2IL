using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Linq;
using System.Text.RegularExpressions;
using Cpp2IL.Core.Extensions;
using Cpp2IL.Core.Logging;
using Cpp2IL.Core.Model.Contexts;
using Iced.Intel;
using LibCpp2IL;

namespace Cpp2IL.Core.Utils;

public static class X86Utils
{
    private static readonly Regex UpscaleRegex = new Regex("(?:^|([^a-zA-Z]))e([a-z]{2})", RegexOptions.Compiled);
    private static readonly ConcurrentDictionary<string, string> CachedUpscaledRegisters = new();
    private static readonly ConcurrentDictionary<Register, string> CachedX86RegNamesNew = new();

    public static unsafe InstructionList Disassemble(ReadOnlySpan<byte> bytes, ulong methodBase, bool is32Bit)
    {
        fixed (byte* ptr = bytes)
        {
            var codeReader = new MemoryCodeReader(ptr, bytes.Length);
            var decoder = Decoder.Create(is32Bit ? 32 : 64, codeReader);
            decoder.IP = methodBase;
            var endRip = decoder.IP + (uint)bytes.Length;

            InstructionList instructions = [];
            while (decoder.IP < endRip)
                instructions.Add(decoder.Decode());

            return instructions;
        }
    }

    public static unsafe InstructionList Iterate(ReadOnlySpan<byte> bytes, ulong methodBase, bool is32Bit)
    {
        fixed (byte* ptr = bytes)
        {
            var codeReader = new MemoryCodeReader(ptr, bytes.Length);
            var decoder = Decoder.Create(is32Bit ? 32 : 64, codeReader);
            decoder.IP = methodBase;

            InstructionList instructions = [];

            decoder.Decode(out var instruction);
            while (!instruction.IsInvalid)
            {
                instructions.Add(instruction);
                decoder.Decode(out instruction);
            }

            return instructions;
        }
    }

    public static IEnumerable<Instruction> Iterate(MethodAnalysisContext context)
    {
        return Iterate(context.RawBytes.AsSpan(), context.UnderlyingPointer, context.AppContext.Binary.is32Bit);
    }

    public static BinarySlice GetRawManagedOrCaCacheGenMethodBody(ulong ptr, bool isCaGen, ApplicationAnalysisContext appContext)
    {
        var binary = appContext.Binary;
        var rawAddr = binary.MapVirtualAddressToRaw(ptr, false);

        if (rawAddr <= 0)
            return BinarySlice.Empty;

        var virtStartNextFunc = appContext.GetAddressOfNextFunctionStart(ptr);
        if (appContext.IdaHints?.Functions.TryGetValue(ptr, out var idaEnd) == true && idaEnd > ptr)
        {
            var rawBinaryForHint = binary.GetRawBinaryContent();
            var resolvedEnd = ResolveIdaFunctionEnd(rawBinaryForHint, rawAddr, ptr, idaEnd, virtStartNextFunc, appContext);
            if (resolvedEnd > ptr)
                virtStartNextFunc = resolvedEnd;
        }

        if (virtStartNextFunc == 0 || (isCaGen && virtStartNextFunc - ptr > 50000))
        {
            GetMethodBodyAtVirtAddressNew(ptr, false, appContext, out var ret);
            return ret;
        }

        var raLastNext = binary.MapVirtualAddressToRaw(virtStartNextFunc - 1, false);
        var ra2 = raLastNext >= rawAddr ? raLastNext + 1 : binary.MapVirtualAddressToRaw(virtStartNextFunc, false);

        if (ra2 <= 0)
        {
            //Don't have a known end point => fall back
            GetMethodBodyAtVirtAddressNew(ptr, false, appContext, out var ret);
            return ret;
        }

        var startOfNextFunc = (int)ra2;

        if (startOfNextFunc < rawAddr)
        {
            Logger.WarnNewline($"StartOfNextFunc returned va 0x{virtStartNextFunc:X}, raw address 0x{startOfNextFunc:X}, for raw address 0x{rawAddr:X}. It should be more than raw address. Falling back to manual, slow, decompiler-based approach.");
            GetMethodBodyAtVirtAddressNew(ptr, false, appContext, out var ret);
            return ret;
        }

        var rawBinary = binary.GetRawBinaryContent();

        var lastPos = startOfNextFunc - 1;

        if (lastPos >= rawBinary.Length)
        {
            Logger.WarnNewline($"StartOfNextFunc returned va 0x{virtStartNextFunc:X}, raw address 0x{startOfNextFunc:X}, for raw address 0x{rawAddr:X}. LastPos should be less than the raw array length. Falling back to manual, slow, decompiler-based approach.");
            GetMethodBodyAtVirtAddressNew(ptr, false, appContext, out var ret);
            return ret;
        }

        while (rawBinary[lastPos] == 0xCC && lastPos > rawAddr)
            lastPos--;

        var span = rawBinary.Slice((int)rawAddr, (int)(lastPos - rawAddr + 1));

        var textVa = binary.GetVirtualAddressOfPrimaryExecutableSection();
        var imageBase = textVa - binary.GetRva(textVa);
        if (TryFindJumpTableStart(span, ptr, virtStartNextFunc, imageBase, out var startIndex, out var jumpTableElements))
        {
            return new BinarySlice(binary, (int)rawAddr, startIndex);
        }

        return new BinarySlice(binary, (int)rawAddr, span.Length);
    }

    // IDA FLIRT can split a managed getter that starts with a 2-byte hotpatch NOP (`66 90`)
    // from its contiguous body (e.g., `mov rax, [rcx+28h]; ret` matched as a CRT helper), leaving
    // a fall-through function chunk. Follow contiguous non-managed IDA functions while control flow
    // falls through, and refuse to clamp a managed function to a non-terminating IDA boundary.
    internal static ulong ResolveIdaFunctionEnd(ReadOnlySpan<byte> rawBinary, long rawAddr, ulong ptr,
        ulong idaEnd, ulong virtStartNextFunc, ApplicationAnalysisContext appContext)
    {
        var binary = appContext.Binary;
        var hints = appContext.IdaHints!;
        var candidateEnd = virtStartNextFunc > ptr ? Math.Min(virtStartNextFunc, idaEnd) : idaEnd;

        for (var hops = 0; hops < 4; hops++)
        {
            var raLast = binary.MapVirtualAddressToRaw(candidateEnd - 1, false);
            if (raLast < rawAddr || (ulong)(raLast + 1 - rawAddr) != candidateEnd - ptr)
                return 0;

            if (SliceTerminatesControlFlow(rawBinary.Slice((int)rawAddr, (int)(candidateEnd - ptr)), ptr, binary.is32Bit, hints))
                return candidateEnd;

            // Control flow falls through past candidateEnd. Follow a contiguous non-managed IDA
            // function if one starts right there, stopping before the next known managed method.
            if ((virtStartNextFunc == 0 || candidateEnd < virtStartNextFunc)
                && hints.Functions.TryGetValue(candidateEnd, out var nextEnd)
                && nextEnd > candidateEnd)
            {
                candidateEnd = virtStartNextFunc > ptr ? Math.Min(virtStartNextFunc, nextEnd) : nextEnd;
                continue;
            }

            // Still falls through with no continuation in IDA hints: let the managed boundary win.
            return virtStartNextFunc > ptr ? 0 : candidateEnd;
        }

        return virtStartNextFunc > ptr ? 0 : candidateEnd;
    }

    internal static bool SliceTerminatesControlFlow(ReadOnlySpan<byte> slice, ulong startVa, bool is32Bit, IdaHints hints)
    {
        if (slice.Length == 0)
            return false;

        var decoded = Disassemble(slice, startVa, is32Bit);
        if (decoded.Count == 0)
            return false;

        var branchTargets = new HashSet<ulong>();
        foreach (var insn in decoded)
        {
            if (insn.OpCount > 0 && insn.Op0Kind is OpKind.NearBranch16 or OpKind.NearBranch32 or OpKind.NearBranch64)
                branchTargets.Add(insn.NearBranchTarget);
        }

        var idx = decoded.Count - 1;
        while (idx > 0
               && (decoded[idx].Mnemonic == Mnemonic.Nop || decoded[idx].Code == Code.Int3)
               && !branchTargets.Contains(decoded[idx].IP))
            idx--;

        var last = decoded[idx];
        return last.FlowControl switch
        {
            FlowControl.Return or FlowControl.UnconditionalBranch or FlowControl.IndirectBranch or FlowControl.Exception => true,
            FlowControl.Interrupt => last.Code != Code.Int3 || idx > 0,
            FlowControl.Call => last.Op0Kind is OpKind.NearBranch16 or OpKind.NearBranch32 or OpKind.NearBranch64
                                && hints.Noreturn.Contains(last.NearBranchTarget),
            _ => false,
        };
    }

    private static bool TryFindJumpTableStart(ReadOnlySpan<byte> methodBytes, ulong methodPtr, ulong nextMethodPtr, ulong imageBase, out int startIndex, out List<ulong> jumpTableElements)
    {
        startIndex = 0;
        jumpTableElements = [];

        var align = (int)(methodPtr % 4);
        for (var i = align; i + 4 <= methodBytes.Length; i += 4)
        {
            var runStart = i;
            var run = new List<ulong>();
            var pos = i;
            while (pos + 4 <= methodBytes.Length)
            {
                var rva = (ulong)methodBytes.ReadUInt(pos);
                var possibleJumpAddress = rva + imageBase;
                if (possibleJumpAddress > methodPtr && possibleJumpAddress < nextMethodPtr)
                {
                    run.Add(rva);
                    pos += 4;
                }
                else
                {
                    break;
                }
            }

            // Require >= 3 consecutive in-method RVAs, or >= 2 right at the end of the function slice,
            // so a single RIP-relative displacement or constant inside code never truncates the body.
            if (run.Count >= 3 || (run.Count >= 2 && pos >= methodBytes.Length - 3))
            {
                startIndex = runStart;
                jumpTableElements = run;
                return true;
            }

            if (run.Count > 0)
                i = pos - 4;
        }

        return false;
    }

    public static InstructionList GetMethodBodyAtVirtAddressNew(ulong addr, bool peek, ApplicationAnalysisContext appContext, int peekLength = DefaultPeekLength) => GetMethodBodyAtVirtAddressNew(addr, peek, appContext, out _, peekLength);

    public const int DefaultPeekLength = 50;

    public static InstructionList GetMethodBodyAtVirtAddressNew(ulong addr, bool peek, ApplicationAnalysisContext appContext, out BinarySlice rawBytes, int peekLength = DefaultPeekLength)
    {
        var binary = appContext.Binary;
        var ret = new InstructionList();
        var rawAddr = binary.MapVirtualAddressToRaw(addr);

        if (rawAddr < 0 || rawAddr >= binary.RawLength)
        {
            Logger.ErrorNewline($"Invalid call to GetMethodBodyAtVirtAddressNew, virt addr {addr} resolves to raw {rawAddr} which is out of bounds");
            rawBytes = BinarySlice.Empty;
            return ret;
        }

        var functionStart = addr;
        var functionLength = 0;
        var rawBinary = binary.GetRawBinaryContent();
        var startOfNextFunc = appContext.GetAddressOfNextFunctionStart(addr);
        var startOffset = (int)rawAddr;
        var con = true;

        while (con)
        {
            if (addr >= startOfNextFunc)
                break;

            functionLength++;

            ret = Disassemble(rawBinary.Slice(startOffset, functionLength), functionStart, binary.is32Bit);

            if (ret.All(i => i.Mnemonic != Mnemonic.INVALID) && ret.Any(i => i.Code == Code.Int3))
                con = false;

            if (peek && functionLength > peekLength)
                con = false;
            else if (functionLength > 50000)
                con = false; // Sanity breakout.

            addr++;
            if (startOffset + functionLength >= rawBinary.Length)
                con = false;
        }

        rawBytes = new BinarySlice(binary, startOffset, functionLength);

        return ret;
    }

    public static string UpscaleRegisters(string replaceIn)
    {
        if (CachedUpscaledRegisters.TryGetValue(replaceIn, out var reg))
            return reg;

        if (replaceIn.Length < 2) return replaceIn;

        //Special case the few 8-bit register: "al" => "rax" etc
        if (replaceIn == "al")
            return "rax";
        if (replaceIn == "bl")
            return "rbx";
        if (replaceIn == "dl")
            return "rdx";
        if (replaceIn == "ax")
            return "rax";
        if (replaceIn == "cx" || replaceIn == "cl")
            return "rcx";

        //R9d, etc.
        if (replaceIn[0] == 'r' && replaceIn[^1] == 'd')
            return replaceIn.Substring(0, replaceIn.Length - 1);

        var ret = UpscaleRegex.Replace(replaceIn, "$1r$2");
        CachedUpscaledRegisters.TryAdd(replaceIn, ret);

        return ret;
    }

    public static string GetFloatingRegister(string original)
    {
        switch (original)
        {
            case "rcx":
                return "xmm0";
            case "rdx":
                return "xmm1";
            case "r8":
                return "xmm2";
            case "r9":
                return "xmm3";
            default:
                return original;
        }
    }

    public static string GetRegisterName(Register register)
    {
        if (register == Register.None) return "";

        if (!CachedX86RegNamesNew.TryGetValue(register, out var ret))
        {
            if (!register.IsVectorRegister())
                ret = register.GetFullRegister().ToString().ToLowerInvariant();
            else
                ret = UpscaleRegisters(register.ToString().ToLower());

            CachedX86RegNamesNew[register] = ret;
        }

        return ret;
    }

    private sealed unsafe class MemoryCodeReader(byte* ptr, int length) : CodeReader
    {
        private int _position;

        public override int ReadByte()
        {
            if (_position >= length)
                return -1;

            return ptr[_position++];
        }
    }
}
