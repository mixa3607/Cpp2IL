using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils.AsmResolver;

namespace Cpp2IL.Core;

public static partial class IlGenerator
{
    private const string HelpersNamespace = "Cpp2ILInjected";
    private const string HelpersTypeName = "Cpp2ILHelpers";
    private const string NoteIssueMethodName = "NoteDecompilerIssue";

    public static void InjectHelpersType(ApplicationAnalysisContext appContext)
    {
        var helpersType = appContext.InjectTypeIntoAllAssemblies(
            HelpersNamespace,
            HelpersTypeName,
            null,
            TypeAttributes.Public | TypeAttributes.Class | TypeAttributes.Abstract | TypeAttributes.Sealed);

        helpersType.InjectMethodToAllAssemblies(
            NoteIssueMethodName,
            appContext.SystemTypes.SystemVoidType,
            MethodAttributes.Public | MethodAttributes.Static,
            [appContext.SystemTypes.SystemStringType]);
    }

    public static void GenerateIl(MethodAnalysisContext context, MethodDefinition definition)
    {
        var assembly = context.DeclaringType!.DeclaringAssembly;
        var module = definition.DeclaringModule!;
        var factory = module.CorLibTypeFactory;

        var noteIssueContext = assembly
            .GetTypeByFullName($"{HelpersNamespace}.{HelpersTypeName}")?.Methods.FirstOrDefault(m => m.Name == NoteIssueMethodName);

        var writeLine = noteIssueContext != null
            ? noteIssueContext.ToMethodDescriptor()
            : factory.CorLibScope
                .CreateTypeReference("System", "Console")
                .CreateMemberReference("WriteLine", MethodSignature.CreateStatic(factory.Void, [factory.String]));

        var body = new CilMethodBody()
        {
            InitializeLocals = true, // Without this ILSpy does: CompilerServices.Unsafe.SkipInit(out object obj);
            ComputeMaxStackOnBuild = false // Compute after all branch operands are fixed up.
        };

        definition.CilMethodBody = body;

        var locals = MapLocals(context, body, module.CorLibTypeFactory);
        EmitBlocks(context, definition, locals, writeLine);

        try
        {
            body.MaxStack = Math.Max(1, body.ComputeMaxStack());
        }
        catch (StackImbalanceException)
        {
            // Keep partially recovered methods exportable for inspection.
            body.MaxStack = 64;
        }
    }

    private static Dictionary<LocalVariable, CilLocalVariable> MapLocals(MethodAnalysisContext context,
        CilMethodBody body, CorLibTypeFactory factory)
    {
        // Make sure context.Locals actually has all locals (idk why it doesn't sometimes)
        foreach (var operand in context.ControlFlowGraph!.Instructions.SelectMany(i => i.Operands))
        {
            LocalVariable? local = null;

            if (operand is FieldReference field)
                local = field.Local;

            if (operand is LocalVariable local2)
                local = local2;

            if (operand is MemoryOperand memory && memory.Base is LocalVariable local3)
                local = local3;

            var elementOperand = operand is AddressOf { Target: ArrayAccess elementAddress } ? elementAddress : operand;

            if (elementOperand is ArrayAccess arrayAccess)
            {
                local = arrayAccess.Array;

                if (arrayAccess.Index is LocalVariable index && !context.Locals.Contains(index))
                    context.Locals.Add(index);
            }

            if (operand is ArrayLength arrayLength)
                local = arrayLength.Array;

            if (operand is AddressOf { Target: LocalVariable addressed })
                local = addressed;

            if (local != null && !context.Locals.Contains(local))
                context.Locals.Add(local);
        }

        // Map ISIL locals to IL
        Dictionary<LocalVariable, CilLocalVariable> locals = [];
        foreach (var local in context.Locals)
        {
            TypeSignature ilType;

            // Use object if type couldn't be determined, or if it's void, which no locals sig can hold
            if (local.Type != null && local.Type != context.AppContext.SystemTypes.SystemVoidType)
                ilType = local.Type.ToTypeSignature();
            else
                ilType = factory.Object;

            var ilLocal = new CilLocalVariable(ilType);
            body.LocalVariables.Add(ilLocal);
            locals.Add(local, ilLocal);
        }

        return locals;
    }

    private static void EmitBlocks(MethodAnalysisContext context, MethodDefinition definition,
        Dictionary<LocalVariable, CilLocalVariable> locals, IMethodDescriptor writeLine)
    {
        var cfg = context.ControlFlowGraph!;
        var body = definition.CilMethodBody!;
        var instructions = body.Instructions;
        var instructionEntries = new Dictionary<Instruction, int>();
        var blockEntries = new Dictionary<Block, int>();
        var branches = new List<(CilInstruction Branch, IOperand? Target)>();
        var blocks = cfg.Blocks.Where(block => block != cfg.ExitBlock && block != cfg.EntryBlock).ToList();

        if (cfg.EntryBlock.Instructions.Count > 0)
            blocks.Insert(0, cfg.EntryBlock);
        else if (cfg.EntryBlock.Successors.FirstOrDefault() is { } entry && blocks.Remove(entry))
            blocks.Insert(0, entry);
        else
            branches.Add((instructions.Add(CilOpCodes.Br, new CilInstructionLabel()), cfg.ExitBlock));

        foreach (var block in blocks)
        {
            var start = instructions.Count;
            blockEntries.Add(block, start);

            foreach (var instruction in block.Instructions)
            {
                instructionEntries.Add(instruction, instructions.Count);
                GenerateInstructions(instruction, context, definition, locals, writeLine);

                if (instruction.OpCode is OpCode.Jump or OpCode.ConditionalJump)
                    branches.Add((instructions[^1], instruction.Operands[0]));
            }

            if (instructions.Count > start && instructions[^1].OpCode.FlowControl is
                    CilFlowControl.Branch or CilFlowControl.Return or CilFlowControl.Throw)
                continue;

            var successor = block.Successors.FirstOrDefault();
            if (block.Instructions.LastOrDefault() is { OpCode: OpCode.ConditionalJump } conditional)
            {
                var taken = conditional.Operands[0] switch
                {
                    Block target => target,
                    Instruction target => cfg.FindBlockByInstruction(target),
                    _ => null
                };
                // If both arms reach the same successor, it can appear only once in the CFG.
                // A distinct ExitBlock is a real false edge, however.
                successor = block.Successors.FirstOrDefault(candidate => candidate != taken) ?? successor;
            }

            branches.Add((instructions.Add(CilOpCodes.Br, new CilInstructionLabel()), successor ?? cfg.ExitBlock));
        }

        var exitBranches = new List<CilInstruction>();
        foreach (var (branch, target) in branches)
        {
            int index;
            if ((target is Block block && blockEntries.TryGetValue(block, out index))
                || (target is Instruction instruction && instructionEntries.TryGetValue(instruction, out index)))
            {
                branch.Operand = new CilInstructionLabel(instructions[index]);
            }
            else
            {
                if (target != cfg.ExitBlock)
                    context.AddWarning($"Unable to resolve branch target: {target}");
                exitBranches.Add(branch);
            }
        }

        if (exitBranches.Count == 0 && context.AnalysisWarnings.Count == 0)
            return;

        foreach (var warning in context.AnalysisWarnings)
        {
            instructions.Add(CilOpCodes.Ldstr, Diagnostic("Warning: " + warning));
            instructions.Add(CilOpCodes.Call, writeLine);
        }

        // Analysis warnings were traditionally appended to the method. Branches to the synthetic
        // exit can skip those diagnostics, but the diagnostics themselves also need a terminator.
        var returnEntry = instructions.Count;
        EmitDefaultReturn(context, definition);

        foreach (var branch in exitBranches)
        {
            branch.Operand = new CilInstructionLabel(instructions[returnEntry]);
        }
    }

    // Limit so we don't run into the 16mb limit (see AsmResolver issue #775)
    private static string Diagnostic(string message)
        => message.Length <= 250 ? message : message[..250] + "…";
}
