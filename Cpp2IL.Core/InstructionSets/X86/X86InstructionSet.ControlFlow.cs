using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Extensions;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Iced.Intel;

namespace Cpp2IL.Core.InstructionSets;

public partial class X86InstructionSet
{
    private sealed partial class InstructionLifter
    {
        private bool TryLiftControlFlow(Instruction instruction)
        {
            var callNoReturn = false;
            switch (instruction.Mnemonic)
            {
                case Mnemonic.Call:
                    // We don't try and resolve which method is being called, but we do need to know how many parameters it has
                    // I would hope that all of these methods have the same number of arguments, else how can they be inlined?

                    var target = instruction.NearBranchTarget;
                    var appContext = context?.AppContext;
                    var isTerminalTarget = appContext?.IdaHints?.Noreturn.Contains(target) == true;

                    if (instruction.Op0Kind is OpKind.Register or OpKind.Memory)
                    {
                        AddIndirectCall(instruction);
                    }
                    else if (!callNoReturn && IsStackProbe(instruction))
                    {
                        // Windows x64 stack probing preserves RAX (the frame size) and the argument registers.
                        Add(instruction.IP, ISIL.OpCode.Nop);
                    }
                    else if (appContext != null && appContext.MethodsByAddress.TryGetValue(target, out var possibleMethods))
                    {
                        if (possibleMethods.Count == 1)
                        {
                            ISIL.Instruction call;

                            if (possibleMethods[0].IsVoid)
                                call = Add(instruction.IP, ISIL.OpCode.CallVoid, Imm(target));
                            else
                                call = Add(instruction.IP, ISIL.OpCode.Call, Imm(target), CallingConventions.ReturnRegister(possibleMethods[0]));

                            call.AddOperands(CallingConventions.ResolveForManaged(possibleMethods[0]));
                            call.ImplicitDefinition = ReturnRegisterClobberedBy(possibleMethods[0]);
                            call.IsTerminalCall = isTerminalTarget;
                        }
                        else if (instruction.CodeSize == CodeSize.Code64
                                 && possibleMethods.Any(m => BaseCallingConventionResolver.IsFloatingPoint(m.ReturnType))
                                 && possibleMethods.Any(m => !BaseCallingConventionResolver.IsFloatingPoint(m.ReturnType)))
                        {
                            // A shared address with mixed return ABIs cannot pick a representative
                            // signature before MethodInfo/receiver recovery.
                            AddUnknownCall(instruction, appContext, isTerminalTarget);
                        }
                        else
                        {
                            MethodAnalysisContext ctx = null!;
                            var lpars = -1;

                            // Very naive approach, folds with structs in parameters if GCC is used:
                            foreach (var method in possibleMethods)
                            {
                                var pars = method.Parameters.Count;
                                if (method.IsStatic) pars++;
                                if (pars > lpars)
                                {
                                    lpars = pars;
                                    ctx = method;
                                }
                            }

                            // On post-analysis, you can discard methods according to the registers used, see CallingConventions.
                            // This is less effective on GCC because MSVC doesn't overlap registers.

                            ISIL.Instruction call;

                            if (ctx.IsVoid)
                                call = Add(instruction.IP, ISIL.OpCode.CallVoid, Imm(target));
                            else
                                call = Add(instruction.IP, ISIL.OpCode.Call, Imm(target), CallingConventions.ReturnRegister(ctx));

                            call.AddOperands(CallingConventions.ResolveForManaged(ctx));
                            call.ImplicitDefinition = ReturnRegisterClobberedBy(ctx);
                            call.IsTerminalCall = isTerminalTarget;
                        }
                    }
                    else if (appContext != null && Analysis.IdaHintMethodResolver.IsFloatingModuloSymbol(appContext, target, out var isDoubleMod))
                    {
                        var mod = Add(instruction.IP, ISIL.OpCode.Modulo,
                            new ISIL.Register(null, "xmm0"),
                            new ISIL.Register(null, "xmm0"),
                            new ISIL.Register(null, "xmm1"));
                        mod.ResultTypeHint = isDoubleMod ? appContext.SystemTypes.SystemDoubleType : appContext.SystemTypes.SystemSingleType;
                        if (callNoReturn)
                        {
                            Add(instruction.IP, ISIL.OpCode.Return, new ISIL.Register(null, "xmm0"));
                            break;
                        }
                    }
                    else if (appContext != null && Analysis.IdaHintMethodResolver.ResolveHintedNativeCall(appContext, target) is { } hintedMethod)
                    {
                        ISIL.Instruction call;
                        if (hintedMethod.IsVoid)
                            call = Add(instruction.IP, ISIL.OpCode.CallVoid, Imm(target));
                        else
                            call = Add(instruction.IP, ISIL.OpCode.Call, Imm(target), CallingConventions.ReturnRegister(hintedMethod));

                        call.AddOperands(CallingConventions.ResolveForManaged(hintedMethod, includeMethodInfo: false));
                        call.ImplicitDefinition = ReturnRegisterClobberedBy(hintedMethod);
                        call.IsTerminalCall = isTerminalTarget;
                    }
                    else
                    {
                        // This isn't a managed method, so for now we don't know its parameter count.
                        // This will need to be rewritten if we ever stumble upon an unmanaged method that accepts more than 4 parameters.
                        // These can be converted to dedicated ISIL instructions for specific API functions at a later stage. (by a post-processing step)

                        AddUnknownCall(instruction, appContext, isTerminalTarget);
                    }

                    if (callNoReturn && !isTerminalTarget)
                    {
                        // Our function decided to jump into a thunk or do a funny return.
                        // We will insert a return after the call.
                        // According to common sense, such callee must have the same return value as the caller, unless it's __noreturn.
                        // I hope someone else will catch up on this and figure out non-returning functions.

                        // TODO: Determine whether a function is an actual thunk and it's *technically better* to duplicate code for it, or if it's a regular retcall.
                        // Basic implementation may use context.AppContext.MethodsByAddress, but this doesn't catch thunks only.
                        // For example, SWDT often calls gc::GarbageCollector::SetWriteBarrier through a long jmp chain. That's a whole function, not just a thunk.

                        goto case Mnemonic.Ret;
                    }

                    break;
                case Mnemonic.Ret:
                    // TODO: Verify correctness of operation with Vectors.

                    // On x32, this will require better engineering since ulongs are handled somehow differently (return in 2 registers, I think?)
                    // The x64 prototype should work.
                    // Are st* registers even used in il2cpp games?

                    if (context?.IsVoid != false)
                        Add(instruction.IP, ISIL.OpCode.Return);
                    else if (BaseCallingConventionResolver.IsFloatingPoint(context.ReturnType))
                        Add(instruction.IP, ISIL.OpCode.Return, new ISIL.Register(null, "xmm0"));
                    else
                        Add(instruction.IP, ISIL.OpCode.Return, new ISIL.Register(null, "rax"));
                    break;
                case Mnemonic.Jmp:
                    if (instruction.Op0Kind is OpKind.Register or OpKind.Memory)
                    {
                        AddIndirectJmp(instruction);
                        break;
                    }
                    if (instruction.Op0Kind is OpKind.NearBranch16 or OpKind.NearBranch32 or OpKind.NearBranch64)
                    {
                        var jumpTarget = instruction.NearBranchTarget;

                        if (context != null && IsOutsideMethod(jumpTarget, context))
                        {
                            callNoReturn = true;
                            goto case Mnemonic.Call;
                        }
                        else
                        {
                            Add(instruction.IP, ISIL.OpCode.Jump, Imm(jumpTarget));
                            break;
                        }
                    }
                    return false;
                default:
                    return false;
            }

            return true;
        }


        private static bool IsOutsideMethod(ulong target, MethodAnalysisContext method)
            => target < method.UnderlyingPointer || target >= method.UnderlyingPointer + (ulong)method.RawBytes.Length
               || (target != method.UnderlyingPointer && method.AppContext.MethodsByAddress.ContainsKey(target));

        private bool IsStackProbe(Instruction instruction)
            => instruction.Mnemonic == Mnemonic.Call
               && instruction.Op0Kind == OpKind.NearBranch64
               && context?.AppContext is { } app
               && Analysis.IdaHintMethodResolver.GetNormalizedSymbol(app, instruction.NearBranchTarget)
                    is "__alloca_probe" or "__chkstk" or "___chkstk_ms";

        private bool TryLiftProbedStackAllocation(List<Instruction> native, int index, HashSet<ulong> branchTargets)
        {
            var subtract = native[index];
            if (index == 0 || subtract is not { Mnemonic: Mnemonic.Sub, Op0Register: Register.RSP, Op1Kind: OpKind.Register }
                || branchTargets.Contains(subtract.IP))
                return false;

            var probe = index - 1;
            // The compiler can schedule an independent move between the probe and subtraction.
            if (native[probe] is { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Register } between
                && between.Op0Register.GetFullRegister() != subtract.Op1Register
                && between.Op0Register.GetFullRegister() != Register.RSP
                && !branchTargets.Contains(between.IP))
                probe--;
            if (probe < 0 || !IsStackProbe(native[probe]) || branchTargets.Contains(native[probe].IP))
                return false;

            if (probe >= 1 && subtract.Op1Register == Register.RAX && native[probe - 1] is
                { Mnemonic: Mnemonic.Mov, Op0Register: Register.EAX or Register.RAX } size
                && size.Op1Kind.IsImmediate() && size.GetImmediate(1) <= int.MaxValue)
                Add(subtract.IP, ISIL.OpCode.ShiftStack, Imm(-(long)size.GetImmediate(1)));
            else
                Add(subtract.IP, ISIL.OpCode.ShiftStack, ConvertOperand(subtract, 1));

            return true;
        }

        private void AddIndirectCall(Instruction source) => AddIndirectTransfer(source, ISIL.OpCode.IndirectCall);

        private void AddIndirectJmp(Instruction source) => AddIndirectTransfer(source, ISIL.OpCode.IndirectJump);

        private void AddUnknownCall(Instruction source, ApplicationAnalysisContext? app, bool terminal)
        {
            var call = Add(source.IP, ISIL.OpCode.Call, Imm(source.NearBranchTarget), new ISIL.Register(null, "rax"));
            if (source.CodeSize == CodeSize.Code64)
                call.ImplicitDefinition = new ISIL.Register(null, "xmm0");
            if (app != null)
                call.AddOperands(CallingConventions.ResolveForUnmanaged(app, source.NearBranchTarget));
            call.IsTerminalCall = terminal;
        }

        private void AddIndirectTransfer(Instruction source, ISIL.OpCode opcode)
        {
            var transfer = Add(source.IP, opcode, ConvertOperand(source, 0), new ISIL.Register(null, "rax"));
            if (opcode == ISIL.OpCode.IndirectCall && source.CodeSize == CodeSize.Code64)
                transfer.ImplicitDefinition = new ISIL.Register(null, "xmm0");
            // Preserve all potential argument registers: the target is unknown.
            if (context?.AppContext is { } app)
                transfer.AddOperands(CallingConventions.ResolveForUnmanaged(app, source.IP));
        }

        private static ISIL.Register? ReturnRegisterClobberedBy(MethodAnalysisContext callee)
            => callee.IsVoid ? CallingConventions.ReturnRegister(callee) : null;
    }
}
