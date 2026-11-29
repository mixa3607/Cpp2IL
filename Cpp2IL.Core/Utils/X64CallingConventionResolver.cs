using System;
using System.Collections.Generic;
using System.Linq;
using System.Runtime.CompilerServices;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.Utils;

#pragma warning disable IDE0305, IDE0300

public class X64CallingConventionResolver : BaseCallingConventionResolver
{
    // TODO: GCC(Linux) ABI

    // This class must be used in good faith.
    // If that's not possible, uncomment the binary type checks.
    // This *will* break everything on x32.

    const int ptrSize = 8;
    internal const int ReturnAddressSize = ptrSize;
    internal const int Win64HomeSize = 4 * ptrSize;

    private static bool IsXMM(ParameterAnalysisContext par) => IsFloatingPoint(par.ParameterType);

    public override Register ReturnRegister(MethodAnalysisContext ctx)
        => new(null, IsFloatingPoint(ctx.ReturnType) ? "xmm0" : "rax");

    public override Register? HiddenReturnBufferRegister(MethodAnalysisContext ctx)
        => ReturnsViaHiddenBuffer(ctx) ? new Register(null, ctx.AppContext.Binary is PE ? "rcx" : "rdi") : null;

    public override bool ReturnsViaHiddenBuffer(MethodAnalysisContext ctx)
    {
        if (ctx.IsVoid)
            return false;

        var returnType = ctx.ReturnType;
        if (!returnType.IsValueType || IsFloatingPoint(returnType))
            return false;

        var size = TypeSizes.UnboxedSize(returnType, ptrSize);
        if (size == 0 && returnType is GenericInstanceTypeAnalysisContext && !returnType.HasAnyGenericParameters())
            size = GenericInstanceFieldLayout.ValueTypeSize(returnType, ptrSize);
        if (size == 0)
            return false; // unknown size (e.g. generic): assume a register return

        return ctx.AppContext.Binary is PE ? size is not (1 or 2 or 4 or 8) : size > 16;
    }

    private static readonly string[] PeIntegerRegisters = ["rcx", "rdx", "r8", "r9"];
    private static readonly string[] PeFloatRegisters = ["xmm0", "xmm1", "xmm2", "xmm3"];
    private static readonly string[] SysVIntegerRegisters = ["rdi", "rsi", "rdx", "rcx", "r8", "r9"];
    private static readonly string[] SysVFloatRegisters = ["xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5", "xmm6", "xmm7"];

    protected override (string[] Integer, string[] Float) RawRegisters(ApplicationAnalysisContext app)
        => app.Binary is PE ? (PeIntegerRegisters, PeFloatRegisters) : (SysVIntegerRegisters, SysVFloatRegisters);

    protected override bool UsesShadowedArgumentSlots(ApplicationAnalysisContext app) => app.Binary is PE;

    public override IOperand[] ResolveForManaged(MethodAnalysisContext ctx)
        => ResolveForManaged(ctx, includeMethodInfo: true);

    private static readonly ConditionalWeakTable<MethodAnalysisContext, StrongBox<bool>> SharedGenericReturnBuffers = new();

    /// <summary>
    /// IL2CPP emits a shared body per generic method, and a definition's method pointer does not
    /// always name the same kind: a body that can be shared by reference returns a pointer, while a
    /// body that has to size its result takes a caller-provided buffer. Which body a definition was
    /// given therefore has to be read off that body. A body that sizes its result reads
    /// MethodInfo::rgctx_data, so an rgctx null test through an argument slot the signature does not
    /// account for means the MethodInfo - and with it the return buffer - sits one slot later than
    /// the signature alone implies.
    /// </summary>
    public override bool TakesSharedGenericReturnBuffer(MethodAnalysisContext method)
        => SharedGenericReturnBuffers.GetValue(method, target => new StrongBox<bool>(DetectSharedGenericReturnBuffer(target))).Value;

    private bool DetectSharedGenericReturnBuffer(MethodAnalysisContext method)
    {
        if (!HasVariableSizeReturn(method))
            return false;

        if (method.RawBytes.Length == 0 && method.UnderlyingPointer != 0)
            method.EnsureRawBytes(); // a call site may ask before the body has been analyzed

        var instructions = method.ConvertedIsil ?? method.AppContext.InstructionSet.GetIsilFromMethod(method);
        if (instructions.Count == 0)
            return false; // nothing to read the layout off

        var assumedOperands = ResolveManagedArguments(method, includeMethodInfo: true, hasReturnBuffer: false, out _);
        var assumedArguments = assumedOperands.OfType<Register>().Select(register => register.Name).ToHashSet();
        // With four or more argument slots the MethodInfo is already a stack argument, so an rgctx
        // read through memory cannot by itself tell the two layouts apart. Only a body that sizes
        // its result copies it out, which is the memcpy this narrows to.
        var methodInfoIsStackArgument = assumedOperands is [.., not Register];
        if (methodInfoIsStackArgument && !CallsMemcpy(method, instructions))
            return false;

        var rgctxOffset = method.AppContext.Binary.is32Bit ? 0x1C : 0x38;
        for (var index = 0; index < instructions.Count; index++)
        {
            var instruction = instructions[index];
            if (instruction.OpCode is < OpCode.CheckEqual or > OpCode.CheckLessOrEqual
                || !instruction.Operands.Any(operand => operand is Immediate { Value: 0 }))
                continue;

            foreach (var operand in instruction.Operands)
                if (operand is MemoryOperand { Index: null, Scale: 0, Addend: var offset, Base: Register register }
                    && offset == rgctxOffset
                    && ClassifyRgctxBase(instructions, index, register.Name, assumedArguments) == RgctxBase.UnlistedArgument)
                    return true;
        }

        return false;
    }

    private static bool CallsMemcpy(MethodAnalysisContext method, List<Instruction> instructions) =>
        instructions.Any(instruction => instruction.IsCall && instruction.Operands[0] is Immediate target
            && IdaHintMethodResolver.GetNormalizedSymbol(method.AppContext, target.UnsignedValue) == "memcpy");

    private enum RgctxBase
    {
        /// <summary>The read goes through a slot the signature accounts for.</summary>
        ListedArgument,
        /// <summary>The read goes through an argument slot the signature does not list.</summary>
        UnlistedArgument,
        /// <summary>The pointer came from somewhere other than the incoming arguments.</summary>
        Managed,
    }

    // Follow the register back to the value this read observes. Registers are reused throughout a
    // body, and a shared-generic body also null-tests the rgctx of the methods it calls, so only a
    // value that still is (or was loaded as) an incoming argument counts.
    private static RgctxBase ClassifyRgctxBase(List<Instruction> instructions, int index, string register, HashSet<string> assumedArguments)
    {
        for (var hop = 0; hop < 4; hop++)
        {
            if (assumedArguments.Contains(register))
                return RgctxBase.ListedArgument;

            var definition = -1;
            for (var earlier = index - 1; earlier >= 0 && definition < 0; earlier--)
                if (instructions[earlier].Destination is Register written && written.Name == register)
                    definition = earlier;

            if (definition < 0)
                return RgctxBase.UnlistedArgument; // an argument register nothing has overwritten

            switch (instructions[definition])
            {
                case { OpCode: OpCode.Move, Operands: [_, Register source] }:
                    register = source.Name;
                    index = definition;
                    continue;
                // Arguments past the register file arrive as loads from the incoming stack area.
                case { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Index: null, Scale: 0, Base: Register frame }] }
                    when frame.Name is "rbp" or "rsp":
                    return RgctxBase.UnlistedArgument;
                default:
                    return RgctxBase.Managed;
            }
        }

        return RgctxBase.Managed;
    }

    public override Register? SharedGenericReturnBufferRegister(MethodAnalysisContext ctx)
    {
        ResolveManagedArguments(ctx, includeMethodInfo: true, TakesSharedGenericReturnBuffer(ctx), out var returnBuffer);
        return returnBuffer is Register register ? register : null;
    }

    // Stack operands are relative to the callee's entry RSP. StackAnalyzer translates call
    // arguments to the caller's pre-call RSP before matching them to the outgoing stores.
    public override IOperand[] ResolveForManaged(MethodAnalysisContext ctx, bool includeMethodInfo)
        => ResolveManagedArguments(ctx, includeMethodInfo, TakesSharedGenericReturnBuffer(ctx), out _).ToArray();

    private List<IOperand> ResolveManagedArguments(MethodAnalysisContext ctx, bool includeMethodInfo, bool hasReturnBuffer, out IOperand? returnBuffer)
    {
        // if (ctx.AppContext.Binary.is32Bit)
        //    throw new NotSupportedException("Resolution of 64-bit calling conventions in 32-bit binaries is not supported.");

        List<IOperand> args = new();
        returnBuffer = null;
        hasReturnBuffer &= includeMethodInfo;

        var addThis = !ctx.IsStatic;
        // a return buffer takes an argument slot but deliberately isn't in the list, as everything
        // downstream reads that as [this?, params..., MethodInfo]
        var isReturningAnOversizedStructure = ReturnsViaHiddenBuffer(ctx);

        /*
        GCC:
        Small structures - packed into N registers:
        {
            int x;
            int y;
        }
        will be packed as a single normal register

        Big structures - packed into N registers:
        {
            int x;
            int y;
            int z;
            int w;
        }
        will be packed as two normal registers

        Large structures - always in the stack:
        {
            int x;
            int y;
            int z;
            int w;
            int kk;
            int mm;
        }
        will be packed into the stack

        Small XMM structures - packed into NX registers:
        {
            int x;
            double y;
        }
        x will be packed into normal register, y will be packed into fp register, they do overlap (xmm0 and rdi are used)

        Fit XMM structures - packed into X registers:
        {
            double x;
            double y;
        }
        will be packed as 2 xmm registers

        Big XMM structures - always in the stack:
        {
            double x;
            double y;
            int z;
        }
        will be packed into the stack, even though technically you could pack it into 1 normal and 2 xmm registers (same goes for if the int is a double)

        Small float structures - packed into N registers:
        {
            float x;
            int y;
        }
        x and y will be packed into a single normal register

        Fit float structures - packed into XN registers:
        {
            float x;
            float y;
            int z;
        }
        x and y will be packed into a single fp register(doesn't match int behavior!!!), z will be packed into a normal register

        Complete float structures - packed into X registers:
        {
            float x;
            float y;
            float z;
            float w;
        }
        x,y and z,w will be packed into 2 fp registers

        Everything else is always in the stack.
        Multiple structures in args also follow this rule.
        16-byte structures will be put into the stack after the 8th structure. The others stay in registers according to spec.
        32-byte structures will be put into the stack after the 4th structure. The others stay in registers according to spec.
        Structure sizes above are determined by their register size(16-byte fits into one R*X, 32-byte fits into two R*X, no matter the actual size).
        The structures don't get cross-packed in the registers, which means they can't overlap, even if possible on a bit level.
        Check .IsRef and pray it's true (don't need to handle struct fields individually, it's a pointer)
        */

        /*
        MSVC doesn't need any special code to be implemented.
        */

        if (ctx.AppContext.Binary is PE)
        {
            /*
            MSVC cconv:
                RCX = XMM0
                RDX = XMM1
                R8 = XMM2
                R9 = XMM3
                [stack, every field is 8 incl. f & d, uses mov]
            */

            var i = 0;

            // i is the argument slot, which is not the parameter index once 'this' has taken slot zero.
            IOperand AddParameter(ParameterAnalysisContext? par, bool emit = true)
            {
                IOperand operand = i < 4
                    ? (par != null && IsXMM(par)) ? ToOperand(LinuxFloatingRegister.xmm0 + i) : ToOperand(MicrosoftNormalRegister.rcx + i)
                    : new StackOffset(ReturnAddressSize + Win64HomeSize + (i - 4) * ptrSize);

                if (emit)
                    args.Add(operand);

                i++;
                return operand;
            }

            if (isReturningAnOversizedStructure)
            {
                i++; // rcx holds the return buffer pointer, not an argument operand
            }

            if (addThis)
            {
                AddParameter(null);
            }

            foreach (var par in ctx.Parameters)
            {
                AddParameter(par);
            }

            if (hasReturnBuffer)
                returnBuffer = AddParameter(null, emit: false); // The shared-generic return buffer

            if (includeMethodInfo)
                AddParameter(null); // The MethodInfo argument
        }
        else // if (ctx.AppContext.Binary is ElfFile)
        {
            /*
				GCC cconv (-O2):
					Integers & Longs:
						rdi
						rsi
						rdx
						rcx
						r8
						r9
						[stack, uses push]
					Doubles:
						xmm0
						xmm1
						xmm2
						xmm3
						xmm4
						xmm5
						xmm6
						xmm7
						[stack, uses push]
			*/

            LinuxNormalRegister nreg = 0;
            LinuxFloatingRegister freg = 0;
            var stack = ReturnAddressSize;

            IOperand AddParameter(ParameterAnalysisContext? par, bool emit = true)
            {
                IOperand operand;
                if (par != null && IsXMM(par))
                {
                    if (freg == LinuxFloatingRegister.Stack)
                    {
                        operand = new StackOffset(stack);
                        stack += ptrSize;
                    }
                    else operand = ToOperand(freg++);
                }
                else
                {
                    if (nreg == LinuxNormalRegister.Stack)
                    {
                        operand = new StackOffset(stack);
                        stack += ptrSize;
                    }
                    else operand = ToOperand(nreg++);
                }

                if (emit)
                    args.Add(operand);
                return operand;
            }

            if (isReturningAnOversizedStructure)
            {
                nreg++; // rdi holds the return buffer pointer, not an argument operand
            }

            if (addThis)
            {
                args.Add(ToOperand(nreg++));
            }

            foreach (var par in ctx.Parameters)
            {
                AddParameter(par);
            }

            if (hasReturnBuffer)
                returnBuffer = AddParameter(null, emit: false); // The shared-generic return buffer

            if (includeMethodInfo)
                AddParameter(null); // The MethodInfo argument
        }
        // else throw new NotSupportedException($"Resolution of 64-bit calling conventions is not supported for this binary type.");

        return args;
    }

    private static IOperand ToOperand(MicrosoftNormalRegister Reg) => Reg switch
    {
        MicrosoftNormalRegister.rcx => new Register(null, "rcx"),
        MicrosoftNormalRegister.rdx => new Register(null, "rdx"),
        MicrosoftNormalRegister.r8 => new Register(null, "r8"),
        MicrosoftNormalRegister.r9 => new Register(null, "r9"),
        _ => throw new InvalidOperationException("Went past the register limit during resolution.")
    };

    private static IOperand ToOperand(LinuxNormalRegister Reg) => Reg switch
    {
        LinuxNormalRegister.rdi => new Register(null, "rdi"),
        LinuxNormalRegister.rsi => new Register(null, "rsi"),
        LinuxNormalRegister.rdx => new Register(null, "rdx"),
        LinuxNormalRegister.rcx => new Register(null, "rcx"),
        LinuxNormalRegister.r8 => new Register(null, "r8"),
        LinuxNormalRegister.r9 => new Register(null, "r9"),
        _ => throw new InvalidOperationException("Went past the register limit during resolution.")
    };

    private static IOperand ToOperand(LinuxFloatingRegister Reg) => Reg switch
    {
        LinuxFloatingRegister.xmm0 => new Register(null, "xmm0"),
        LinuxFloatingRegister.xmm1 => new Register(null, "xmm1"),
        LinuxFloatingRegister.xmm2 => new Register(null, "xmm2"),
        LinuxFloatingRegister.xmm3 => new Register(null, "xmm3"),
        LinuxFloatingRegister.xmm4 => new Register(null, "xmm4"),
        LinuxFloatingRegister.xmm5 => new Register(null, "xmm5"),
        LinuxFloatingRegister.xmm6 => new Register(null, "xmm6"),
        LinuxFloatingRegister.xmm7 => new Register(null, "xmm7"),
        _ => throw new InvalidOperationException("Went past the register limit during resolution.")
    };

    private enum MicrosoftNormalRegister
    {
        rcx, rdx, r8, r9
    }

    private enum LinuxNormalRegister
    {
        rdi, rsi, rdx, rcx, r8, r9, Stack
    }

    private enum LinuxFloatingRegister
    {
        xmm0, xmm1, xmm2, xmm3, xmm4, xmm5, xmm6, xmm7, Stack
    }
}
