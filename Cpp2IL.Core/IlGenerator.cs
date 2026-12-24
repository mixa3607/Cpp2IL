using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils.AsmResolver;
using LibCpp2IL.BinaryStructures;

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

        var blocks = OrderedBlocks(context.ControlFlowGraph!);
        FinallyPlan? finallyPlan = null;
        if (context.HasNativeEhHandler
            && context.AppContext.NativeHints?.Eh.TryGetValue(context.UnderlyingPointer, out var methodEhHint) == true
            && methodEhHint.IsFinallyOnly
            && methodEhHint.CatchCount == 0
            && methodEhHint.IsNoOpFinally)
        {
            // Provably empty finally (e.g. List<T>.Enumerator.Dispose): catching and immediately
            // rethrowing with zero side effects is semantically identical to the normal CFG.
            context.HasNativeEhHandler = false;
        }
        else if (TryPlanFinallyRegion(context, ref blocks, out finallyPlan) && finallyPlan != null)
        {
            blocks = finallyPlan.OrderedBlocks;
            context.HasNativeEhHandler = false;
        }

        var locals = MapLocals(context, body, module.CorLibTypeFactory, blocks);

        if (context.HasNativeEhHandler
            && !context.RecoveryIssues.Any(i => i.Code is "NativeExceptionHandler" or "NativeFinallyOnly" or "NativeCatchHandler"))
        {
            if (context.AppContext.NativeHints?.Eh.TryGetValue(context.UnderlyingPointer, out var ehHint) == true)
            {
                if (ehHint.IsFinallyOnly)
                    context.RecordRecoveryIssue("NativeFinallyOnly", "Native finally handler (try/finally wrapper not recovered)");
                else
                    context.RecordRecoveryIssue("NativeCatchHandler", "Native catch handler (try/catch not recovered)");
            }
            else
            {
                context.RecordRecoveryIssue("NativeExceptionHandler", "Native exception handler (try/catch/finally not recovered)");
            }
        }

        DetectUninitializedLocalReads(context, blocks);

        var preambleCount = EmitBlocks(context, definition, locals, writeLine, blocks, finallyPlan);

        try
        {
            body.MaxStack = Math.Max(1, body.ComputeMaxStack());
        }
        catch (StackImbalanceException)
        {
            // Keep partially recovered methods exportable for inspection.
            context.HasStackImbalance = true;
            context.RecordRecoveryIssue("StackImbalance", "CIL stack imbalance detected; MaxStack defaulted to 64");
            body.MaxStack = 64;
        }

        HarvestEmittedIssues(context, body, writeLine, preambleCount);
        VerifyEmittedCil(context, definition, body, writeLine);
    }

    private static void DetectUninitializedLocalReads(MethodAnalysisContext context, List<Block> blocks)
    {
        var initialized = new HashSet<LocalVariable>(context.ParameterLocals);

        foreach (var block in blocks)
        {
            foreach (var instruction in block.Instructions)
            {
                if (instruction.OpCode == OpCode.Nop)
                    continue;

                switch (instruction.Destination)
                {
                    case LocalVariable dest:
                        initialized.Add(dest);
                        break;
                    case FieldReference { Field.IsStatic: false, Local: var recv }:
                        initialized.Add(recv);
                        break;
                    case MemoryOperand { Base: LocalVariable memBase }:
                        initialized.Add(memBase);
                        break;
                }

                for (var k = 0; k < instruction.Operands.Count; k++)
                {
                    if (instruction.Operands[k] is not AddressOf { Target: LocalVariable addressed })
                        continue;

                    // Passing `&local` as `this` to a non-constructor instance method (e.g.,
                    // `Enumerator.MoveNext()` or `Int32.ToString()`) reads the receiver rather than
                    // initializing it. Any other address-take (`.ctor`, `ref`/`out`, unresolved
                    // call, or pointer escape) may initialize the storage.
                    var isNonCtorInstanceThis = instruction.IsCall
                        && instruction.Operands.Count > 0
                        && instruction.Operands[0] is MethodAnalysisContext target
                        && !target.IsStatic
                        && target.Name != ".ctor"
                        && k == (instruction.OpCode == OpCode.Call ? 2 : 1);

                    if (!isNonCtorInstanceThis)
                        initialized.Add(addressed);
                }
            }
        }

        var reported = new HashSet<LocalVariable>();
        foreach (var block in blocks)
        {
            foreach (var instruction in block.Instructions)
            {
                if (instruction.OpCode == OpCode.Nop)
                    continue;

                foreach (var local in DeadCodeEliminator.UsedLocals(instruction))
                {
                    if (initialized.Contains(local) || !reported.Add(local))
                        continue;

                    if (IsEmptyValueType(local.Type))
                        continue;

                    var typeName = local.Type?.Name ?? "unknown";
                    context.RecordRecoveryIssue("UninitializedLocalRead",
                        $"Uninitialized local read: {local.Name} ({typeName})");
                }

                if (instruction.OpCode is OpCode.Throw or OpCode.Return)
                    break;
            }
        }
    }

    private static bool IsEmptyValueType(TypeAnalysisContext? type)
    {
        if (type is not { IsValueType: true }
            || type.IsEnumType
            || type.Type.IsIl2CppPrimitive()
            || type is GenericParameterTypeAnalysisContext or PointerTypeAnalysisContext
                or SzArrayTypeAnalysisContext or ByRefTypeAnalysisContext)
            return false;

        for (var current = type; current != null; current = current.BaseType)
        {
            if (current.FullName is "System.ValueType" or "System.Object")
                break;

            var def = (current as GenericInstanceTypeAnalysisContext)?.GenericType ?? current;
            if (def.Fields.Any(f => !f.IsStatic && (f.Attributes & FieldAttributes.Literal) == 0))
                return false;
        }

        return true;
    }

    private static void HarvestEmittedIssues(MethodAnalysisContext context, CilMethodBody body,
        IMethodDescriptor writeLine, int startIndex)
    {
        var instructions = body.Instructions;
        for (var i = startIndex; i + 1 < instructions.Count; i++)
        {
            if (instructions[i].OpCode == CilOpCodes.Ldstr
                && instructions[i].Operand is string message
                && instructions[i + 1].OpCode == CilOpCodes.Call
                && ReferenceEquals(instructions[i + 1].Operand, writeLine))
            {
                context.RecordRecoveryIssue(RecoveryDiagnostics.CategorizeMessage(message), message);
                i++;
            }
        }
    }

    private static List<Block> OrderedBlocks(ISILControlFlowGraph cfg)
    {
        var reachable = new HashSet<Block>();
        var queue = new Queue<Block>();
        if (reachable.Add(cfg.EntryBlock))
            queue.Enqueue(cfg.EntryBlock);

        while (queue.Count > 0)
        {
            var current = queue.Dequeue();
            foreach (var successor in current.Successors)
                if (reachable.Add(successor))
                    queue.Enqueue(successor);
        }

        var blocks = cfg.Blocks
            .Where(block => block != cfg.ExitBlock && block != cfg.EntryBlock && reachable.Contains(block))
            .ToList();

        if (cfg.EntryBlock.Instructions.Count > 0)
            blocks.Insert(0, cfg.EntryBlock);
        else if (cfg.EntryBlock.Successors.FirstOrDefault() is { } entry && blocks.Remove(entry))
            blocks.Insert(0, entry);

        return blocks;
    }

    private static Dictionary<LocalVariable, CilLocalVariable> MapLocals(MethodAnalysisContext context,
        CilMethodBody body, CorLibTypeFactory factory, List<Block> blocks)
    {
        var knownLocals = new HashSet<LocalVariable>(context.Locals);
        // Make sure context.Locals actually has all locals referenced by emitted blocks
        foreach (var operand in blocks.SelectMany(b => b.Instructions).SelectMany(i => i.Operands))
        {
            foreach (var local in Instruction.EnumerateLocals(operand, includeStaticFieldReceivers: true))
            {
                if (knownLocals.Add(local))
                    context.Locals.Add(local);
            }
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

    private static int EmitBlocks(MethodAnalysisContext context, MethodDefinition definition,
        Dictionary<LocalVariable, CilLocalVariable> locals, IMethodDescriptor writeLine, List<Block> blocks,
        FinallyPlan? finallyPlan = null)
    {
        var cfg = context.ControlFlowGraph!;
        var body = definition.CilMethodBody!;
        var instructions = body.Instructions;
        var instructionEntries = new Dictionary<Instruction, int>();
        var blockEntries = new Dictionary<Block, int>();
        var branches = new List<(Block Owner, CilInstruction Branch, IOperand? Target)>();

        if (context.RecoveryIssues.Count > 0)
        {
            var seen = new HashSet<string>(StringComparer.Ordinal);
            foreach (var issue in context.RecoveryIssues)
            {
                var diagnostic = Diagnostic(issue.Message);
                if (!seen.Add(diagnostic))
                    continue;
                instructions.Add(CilOpCodes.Ldstr, diagnostic);
                instructions.Add(CilOpCodes.Call, writeLine);
            }
        }

        var preambleEnd = instructions.Count;

        if (blocks.Count == 0)
            branches.Add((cfg.EntryBlock, instructions.Add(CilOpCodes.Br, new CilInstructionLabel()), cfg.ExitBlock));

        CilInstruction? tryLeaveTrampoline = null;
        CilInstruction? endFinallyTrampoline = null;
        var lastTryBlock = finallyPlan != null ? blocks.Last(b => finallyPlan.TryBlocks.Contains(b)) : null;
        var lastFinallyBlock = finallyPlan != null ? blocks.Last(b => finallyPlan.FinallyBlocks.Contains(b)) : null;

        foreach (var block in blocks)
        {
            var start = instructions.Count;
            blockEntries.Add(block, start);

            foreach (var instruction in block.Instructions)
            {
                instructionEntries.Add(instruction, instructions.Count);
                GenerateInstructions(instruction, context, definition, locals, writeLine, blocks);

                if (instruction.OpCode is OpCode.Jump or OpCode.ConditionalJump)
                    branches.Add((block, instructions[^1], instruction.Operands[0]));
            }

            if (instructions.Count == start || instructions[^1].OpCode.FlowControl is not (
                    CilFlowControl.Branch or CilFlowControl.Return or CilFlowControl.Throw))
            {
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

                branches.Add((block, instructions.Add(CilOpCodes.Br, new CilInstructionLabel()), successor ?? cfg.ExitBlock));
            }

            if (finallyPlan != null && ReferenceEquals(block, lastTryBlock))
            {
                // Keep a single `leave afterFinally` trampoline at the end of the try region for
                // conditional branches that exit the try block to the inlined finally.
                tryLeaveTrampoline = instructions.Add(CilOpCodes.Leave, new CilInstructionLabel());
                branches.Add((block, tryLeaveTrampoline, finallyPlan.AfterFinally));
            }
            else if (finallyPlan != null && ReferenceEquals(block, lastFinallyBlock))
            {
                endFinallyTrampoline = instructions.Add(CilOpCodes.Endfinally);
            }
        }

        var exitBranches = new List<CilInstruction>();
        foreach (var (owner, branch, target) in branches)
        {
            if (finallyPlan != null && !ReferenceEquals(branch, tryLeaveTrampoline))
            {
                var targetBlock = target as Block ?? (target is Instruction ti ? cfg.FindBlockByInstruction(ti) : null);
                if (finallyPlan.TryBlocks.Contains(owner) && ReferenceEquals(targetBlock, finallyPlan.FinallyEntry))
                {
                    if (branch.OpCode.Code is CilCode.Br or CilCode.Br_S)
                    {
                        branch.OpCode = CilOpCodes.Leave;
                        branch.Operand = new CilInstructionLabel(instructions[blockEntries[finallyPlan.AfterFinally]]);
                    }
                    else
                    {
                        branch.Operand = new CilInstructionLabel(tryLeaveTrampoline!);
                    }
                    continue;
                }

                if (finallyPlan.FinallyBlocks.Contains(owner) && ReferenceEquals(targetBlock, finallyPlan.AfterFinally))
                {
                    if (branch.OpCode.Code is CilCode.Br or CilCode.Br_S)
                    {
                        branch.OpCode = CilOpCodes.Endfinally;
                        branch.Operand = null;
                    }
                    else
                    {
                        branch.Operand = new CilInstructionLabel(endFinallyTrampoline!);
                    }
                    continue;
                }
            }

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

        if (finallyPlan != null)
        {
            body.ExceptionHandlers.Add(new CilExceptionHandler
            {
                HandlerType = CilExceptionHandlerType.Finally,
                TryStart = new CilInstructionLabel(instructions[blockEntries[finallyPlan.TryEntry]]),
                TryEnd = new CilInstructionLabel(instructions[blockEntries[finallyPlan.FinallyEntry]]),
                HandlerStart = new CilInstructionLabel(instructions[blockEntries[finallyPlan.FinallyEntry]]),
                HandlerEnd = new CilInstructionLabel(instructions[blockEntries[finallyPlan.AfterFinally]]),
            });
        }

        if (exitBranches.Count == 0 && context.AnalysisWarnings.Count == 0)
            return preambleEnd;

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

        return preambleEnd;
    }

    // Limit so we don't run into the 16mb limit (see AsmResolver issue #775)
    private static string Diagnostic(string message)
        => message.Length <= 250 ? message : message[..250] + "…";
}
