using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Api;
using Cpp2IL.Core.Il2CppApiFunctions;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Iced.Intel;
using LibCpp2IL.BinaryStructures;

namespace Cpp2IL.Core.InstructionSets;

// This is honestly an X64InstructionSet by all means. Everything here screams "I AM X64".
public partial class X86InstructionSet : Cpp2IlInstructionSet
{
    private static readonly MasmFormatter Formatter = new();
    private static readonly StringOutput Output = new();
    private static readonly X64CallingConventionResolver CallingConventions = new();

    public override BaseCallingConventionResolver CallingConventionResolver => CallingConventions;

    private static ISIL.Immediate Imm(long value) => new(value);
    private static ISIL.Immediate Imm(ulong value) => new(unchecked((long)value));

    private static string FormatInstructionInternal(Instruction instruction)
    {
        Formatter.Format(instruction, Output);
        return Output.ToStringAndReset();
    }

    public static string FormatInstruction(Instruction instruction)
    {
        lock (Formatter)
        {
            return FormatInstructionInternal(instruction);
        }
    }

    public override BinarySlice GetRawBytesForMethod(MethodAnalysisContext context, bool isAttributeGenerator) => X86Utils.GetRawManagedOrCaCacheGenMethodBody(context.UnderlyingPointer, isAttributeGenerator, context.AppContext);

    public override BaseKeyFunctionAddresses CreateKeyFunctionAddressesInstance() => new X86KeyFunctionAddresses();

    public override string PrintAssembly(MethodAnalysisContext context)
    {
        lock (Formatter)
        {
            var insns = X86Utils.Iterate(context);

            return string.Join("\n", insns.Select(FormatInstructionInternal));
        }
    }

    public override List<ISIL.Instruction> GetIsilFromMethod(MethodAnalysisContext context)
    {
        var instructions = new List<ISIL.Instruction>();
        var addresses = new List<ulong>();

        var x86Insns = X86Utils.Iterate(context).ToList();
        var switchPlan = (!context.AppContext.Binary.is32Bit && x86Insns.Count > 4)
            ? DetectRvaSwitches(x86Insns, context)
            : null;

        var lifter = new InstructionLifter(context, instructions, addresses, x86Insns.Any(instruction =>
            instruction.Mnemonic is Mnemonic.Jp or Mnemonic.Jnp or Mnemonic.Setp or Mnemonic.Setnp));
        var branchTargets = x86Insns
            .Where(instruction => instruction.OpCount > 0
                                  && instruction.Op0Kind is OpKind.NearBranch16 or OpKind.NearBranch32 or OpKind.NearBranch64)
            .Select(instruction => instruction.NearBranchTarget)
            .ToHashSet();
        if (switchPlan != null)
        {
            foreach (var cascade in switchPlan.JmpCascades.Values)
            {
                branchTargets.Add(cascade.DefaultTarget);
                foreach (var (_, target) in cascade.Cases)
                    branchTargets.Add(target);
            }
        }
        lifter.PlanPackedExtractions(x86Insns, branchTargets);
        lifter.FindFloatCompareZeroes(x86Insns, switchPlan);
        for (var idx = 0; idx < x86Insns.Count; idx++)
        {
            var instruction = x86Insns[idx];
            if (switchPlan != null)
            {
                if (switchPlan.PreCaptures.TryGetValue(idx, out var preCaptures))
                {
                    foreach (var pre in preCaptures)
                    {
                        addresses.Add(instruction.IP);
                        instructions.Add(new ISIL.Instruction(instructions.Count, ISIL.OpCode.Move,
                            new ISIL.Register(null, pre.SwitchReg), pre.Source));
                    }
                }

                if (switchPlan.JaCaptures.TryGetValue(idx, out var capture))
                {
                    addresses.Add(instruction.IP);
                    instructions.Add(new ISIL.Instruction(instructions.Count, ISIL.OpCode.Move,
                        new ISIL.Register(null, capture.SwitchReg), capture.IndexOperand));
                    continue;
                }

                if (switchPlan.NopIndices.Contains(idx))
                {
                    addresses.Add(instruction.IP);
                    instructions.Add(new ISIL.Instruction(instructions.Count, ISIL.OpCode.Nop));
                    continue;
                }

                if (switchPlan.JmpCascades.TryGetValue(idx, out var cascade))
                {
                    var swReg = new ISIL.Register(null, cascade.SwitchReg);
                    foreach (var (caseVal, target) in cascade.Cases)
                    {
                        if (target == cascade.DefaultTarget)
                            continue;

                        var tmp = new ISIL.Register(null, "TEMP");
                        addresses.Add(instruction.IP);
                        instructions.Add(new ISIL.Instruction(instructions.Count, ISIL.OpCode.CheckEqual, tmp, swReg, Imm(caseVal)));
                        addresses.Add(instruction.IP);
                        instructions.Add(new ISIL.Instruction(instructions.Count, ISIL.OpCode.ConditionalJump, Imm(target), tmp));
                    }

                    addresses.Add(instruction.IP);
                    instructions.Add(new ISIL.Instruction(instructions.Count, ISIL.OpCode.Jump, Imm(cascade.DefaultTarget)));
                    continue;
                }
            }

            lifter.LiftMethodInstruction(x86Insns, idx, branchTargets);
        }

        // Add return if the function doesn't end with one (or a terminal call) already
        if (instructions.Count > 0 && instructions[^1].OpCode != ISIL.OpCode.Return && !instructions[^1].IsTerminalCall)
        {
            var index = instructions[^1].Index + 1;

            if (context.IsVoid)
                instructions.Add(new ISIL.Instruction(index, ISIL.OpCode.Return));
            else if (context.Definition?.RawReturnType?.Type is Il2CppTypeEnum.IL2CPP_TYPE_R4 or Il2CppTypeEnum.IL2CPP_TYPE_R8)
                instructions.Add(new ISIL.Instruction(index, ISIL.OpCode.Return, new ISIL.Register(null, "xmm0")));
            else
                instructions.Add(new ISIL.Instruction(index, ISIL.OpCode.Return, new ISIL.Register(null, "rax")));
        }

        // fix branches
        for (var i = 0; i < instructions.Count; i++)
        {
            var instruction = instructions[i];

            if (instruction.OpCode != ISIL.OpCode.Jump && instruction.OpCode != ISIL.OpCode.ConditionalJump)
                continue;

            var targetAddress = ((ISIL.Immediate)instruction.Operands[0]).UnsignedValue;
            var targetIndex = addresses.FindIndex(addr => addr == targetAddress);

            if (targetIndex == -1)
            {
                instruction.OpCode = ISIL.OpCode.Invalid;
                instruction.SetOperands(new ISIL.StringLiteral($"Jump target not found in method: 0x{targetAddress:X4}"));
                continue;
            }

            var targetInstruction = instructions[targetIndex];

            instruction.SetOperand(0, targetInstruction);
        }

        return instructions;
    }

    internal List<ISIL.Instruction> GetIsilFromInstruction(Instruction instruction)
    {
        var instructions = new List<ISIL.Instruction>();
        new InstructionLifter(null, instructions, [], trackIntegerParity: true).Lift(instruction);
        return instructions;
    }

    private sealed partial class InstructionLifter(MethodAnalysisContext? context, List<ISIL.Instruction> instructions,
        List<ulong> addresses, bool trackIntegerParity)
    {
        public void LiftMethodInstruction(List<Instruction> native, int index, HashSet<ulong> branchTargets)
        {
            var instruction = native[index];
            if (!TryLiftPackedExtraction(instruction, index)
                && !TryLiftProbedStackAllocation(native, index, branchTargets)
                && !TryLiftFloatingEqualityBranch(native, index, branchTargets))
                Lift(instruction);
        }

        public void Lift(Instruction instruction)
        {
            if (TryLiftDataMovement(instruction) || TryLiftInteger(instruction) || TryLiftSimd(instruction)
                || TryLiftConditions(instruction) || TryLiftControlFlow(instruction))
                return;

            switch (instruction.Mnemonic)
            {
                case Mnemonic.Int:
                case Mnemonic.Int3:
                    Add(instruction.IP, ISIL.OpCode.Interrupt);
                    break;
                case Mnemonic.Prefetchw:
                case Mnemonic.Nop:
                    Add(instruction.IP, ISIL.OpCode.Nop);
                    break;
                default:
                    Add(instruction.IP, ISIL.OpCode.NotImplemented, new ISIL.StringLiteral(FormatInstruction(instruction)));
                    break;
            }
        }

        ISIL.Instruction Add(ulong address, ISIL.OpCode opCode, params List<ISIL.IOperand> operands)
        {
            addresses.Add(address);
            var newInstruction = new ISIL.Instruction(instructions.Count, opCode, operands)
            {
                NativeAddress = address
            };
            instructions.Add(newInstruction);
            return newInstruction;
        }
    }
}
