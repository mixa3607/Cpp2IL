using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Runtime.CompilerServices;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Utils;

public abstract class BaseCallingConventionResolver
{
    private sealed record RawArgumentLayout(int ArgumentCount);
    private readonly ConditionalWeakTable<Instruction, RawArgumentLayout> _rawLayouts = new();

    public static bool IsFloatingPoint(TypeAnalysisContext type)
        => type == type.AppContext.SystemTypes.SystemSingleType || type == type.AppContext.SystemTypes.SystemDoubleType;

    protected static bool IsFloatingPoint(ParameterAnalysisContext par) => IsFloatingPoint(par.ParameterType);

    public abstract Register ReturnRegister(MethodAnalysisContext ctx);

    public abstract bool ReturnsViaHiddenBuffer(MethodAnalysisContext ctx);

    public abstract Register? HiddenReturnBufferRegister(MethodAnalysisContext ctx);

    /// <summary>
    /// The register carrying the return buffer of a shared-generic body, when that buffer did not
    /// spill to the stack. See <see cref="TakesSharedGenericReturnBuffer"/>.
    /// </summary>
    public virtual Register? SharedGenericReturnBufferRegister(MethodAnalysisContext ctx) => null;

    /// <summary>
    /// Whether the method's body receives the caller's return buffer in a pointer slot appended
    /// after its declared parameters and immediately before the MethodInfo.
    /// </summary>
    public virtual bool TakesSharedGenericReturnBuffer(MethodAnalysisContext method) => false;

    /// <summary>
    /// IL2CPP compiles every instantiation of a generic method into one shared body when the return
    /// value has no fixed runtime size. Such a body cannot hand the value back in a register, so it
    /// copies the result into a caller-provided buffer instead.
    /// </summary>
    protected static bool HasVariableSizeReturn(MethodAnalysisContext method)
    {
        if (method.IsVoid)
            return false;

        return method.ReturnType switch
        {
            // A parameter that is known to be a reference is a plain pointer at runtime.
            GenericParameterTypeAnalysisContext parameter => !IsReferenceTypeParameter(parameter),
            // An open value type is sized by its substitution; anything that is not a value type
            // is a pointer no matter what it is instantiated with.
            var type => type.IsValueType && type.HasAnyGenericParameters(),
        };
    }

    // Either the class constraint flag or a non-interface constraint type pins the parameter to a
    // reference, which is what lets IL2CPP share the body by reference instead.
    private static bool IsReferenceTypeParameter(GenericParameterTypeAnalysisContext parameter) =>
        (parameter.Attributes & GenericParameterAttributes.ReferenceTypeConstraint) != 0
        || parameter.ConstraintTypes.Any(constraint => !constraint.IsInterface && !constraint.IsValueType);

    public abstract IOperand[] ResolveForManaged(MethodAnalysisContext ctx);

    public virtual IOperand[] ResolveForManaged(MethodAnalysisContext ctx, bool includeMethodInfo)
        => ResolveForManaged(ctx);

    protected abstract (string[] Integer, string[] Float) RawRegisters(ApplicationAnalysisContext app);

    // MSVC style: argument slot n is integer register n or float register n, not both
    protected virtual bool UsesShadowedArgumentSlots(ApplicationAnalysisContext app) => false;

    // false when the return buffer pointer lives outside the argument registers (e.g. arm64 uses x8)
    protected virtual bool HiddenBufferConsumesArgumentSlot => true;

    public IOperand[] ResolveForUnmanaged(ApplicationAnalysisContext app, ulong target)
    {
        // We don't know the callee's signature, so preserve every argument register.

        var (integerRegisters, floatRegisters) = RawRegisters(app);
        return integerRegisters.Concat(floatRegisters).Select(name => (IOperand)new Register(null, name)).ToArray();
    }

    public bool HasRawArgumentLayout(Instruction call, ApplicationAnalysisContext app)
    {
        if (call.OpCode is not (OpCode.Call or OpCode.CallVoid or OpCode.IndirectCall or OpCode.IndirectJump))
            return false;

        var (integerRegisters, floatRegisters) = RawRegisters(app);
        var argBase = ArgBase(call);
        // SSA copy propagation may replace physical register operands with their original values.
        if (_rawLayouts.TryGetValue(call, out var layout))
            return call.Operands.Count == argBase + layout.ArgumentCount;

        var registerEnd = argBase + integerRegisters.Length + floatRegisters.Length;
        if (call.Operands.Count < registerEnd)
            return false;
        if (UsesShadowedArgumentSlots(app))
        {
            for (var i = registerEnd; i < call.Operands.Count; i++)
                if (RegisterName(call.Operands[i])?.StartsWith("stack_", System.StringComparison.Ordinal) != true)
                    return false;
        }
        else if (call.Operands.Count != registerEnd)
            return false;

        for (var i = 0; i < integerRegisters.Length; i++)
            if (RegisterName(call.Operands[argBase + i]) != integerRegisters[i])
                return false;

        for (var i = 0; i < floatRegisters.Length; i++)
            if (RegisterName(call.Operands[argBase + integerRegisters.Length + i]) != floatRegisters[i])
                return false;

        return true;
    }

    internal void TrackRawArgumentLayout(Instruction call)
        => _rawLayouts.Add(call, new(call.Operands.Count - ArgBase(call)));

    public void RemapRawArguments(Instruction call, MethodAnalysisContext resolved)
        => RemapArguments(call, resolved, prefixSlots: 0, wrapper: false);

    // Same as RemapRawArguments, but skips `prefixSlots` wrapper prefix registers (e.g., MethodInfo* or (slot, iface))
    // before the managed receiver/parameters, and drops the trailing MethodInfo* slot (not passed in managed IL).
    public bool RemapWrapperArguments(Instruction call, MethodAnalysisContext resolved, int prefixSlots)
        => RemapArguments(call, resolved, prefixSlots, wrapper: true);

    private bool RemapArguments(Instruction call, MethodAnalysisContext resolved, int prefixSlots, bool wrapper)
    {
        var app = resolved.AppContext;

        if (!HasRawArgumentLayout(call, app))
            return false;

        var (integerRegisters, floatRegisters) = RawRegisters(app);
        var argBase = ArgBase(call);

        var slots = new List<(bool IsFloat, bool Emit)>();
        for (var p = 0; p < prefixSlots; p++)
            slots.Add((false, false));
        if (ReturnsViaHiddenBuffer(resolved) && HiddenBufferConsumesArgumentSlot)
            slots.Add((false, false));
        if (!resolved.IsStatic)
            slots.Add((false, true));
        foreach (var parameter in resolved.Parameters)
            slots.Add((IsFloatingPoint(parameter), true));
        // The shared-generic return buffer sits between the declared parameters and the MethodInfo.
        if (!wrapper && TakesSharedGenericReturnBuffer(resolved))
            slots.Add((false, false));
        if (!wrapper)
            slots.Add((false, true)); // the MethodInfo argument

        var operands = call.Operands.Take(resolved.IsVoid && call.OpCode == OpCode.Call ? 1 : argBase).ToList();

        if (UsesShadowedArgumentSlots(app))
        {
            for (var slot = 0; slot < slots.Count; slot++)
            {
                var index = ShadowedArgumentIndex(argBase, slot, slots[slot].IsFloat, integerRegisters.Length, floatRegisters.Length);
                if (index >= call.Operands.Count)
                {
                    if (wrapper)
                        return false;
                    break;
                }
                if (slots[slot].Emit)
                    operands.Add(call.Operands[index]);
            }
        }
        else
        {
            if (wrapper && slots.Count > integerRegisters.Length)
                return false;

            // Independent integer/float counters.
            var (integer, floating) = (0, 0);
            foreach (var (isFloat, emit) in slots)
            {
                if (isFloat ? floating >= floatRegisters.Length : integer >= integerRegisters.Length)
                {
                    if (wrapper)
                        return false;
                    break;
                }

                var operand = call.Operands[argBase + (isFloat ? integerRegisters.Length + floating++ : integer++)];
                if (emit)
                    operands.Add(operand);
            }
        }

        SetRemappedOperands(call, resolved, operands);
        return true;
    }

    private static int ShadowedArgumentIndex(int argBase, int slot, bool isFloat, int integerCount, int floatCount)
        => argBase + slot + (slot >= integerCount ? floatCount : isFloat ? integerCount : 0);

    private void SetRemappedOperands(Instruction call, MethodAnalysisContext resolved, List<IOperand> operands)
    {
        _rawLayouts.Remove(call);
        if (resolved.IsVoid && call.IsCall)
        {
            call.OpCode = OpCode.CallVoid;
            call.ImplicitDefinition = null;
            call.ImplicitResultLocal = null;
        }
        call.SetOperands(operands);
    }

    protected static int ArgBase(Instruction call) => call.OpCode is OpCode.CallVoid ? 1 : 2;

    private static string? RegisterName(IOperand operand) => operand switch
    {
        Register register => register.Name,
        LocalVariable { Register.Name: var name } => name,
        _ => null
    };
}
