using System.Collections.Generic;
using System.Linq;
using System.Runtime.CompilerServices;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using LibCpp2IL.BinaryStructures;
using NativeCode = Iced.Intel.Code;
using NativeInstruction = Iced.Intel.Instruction;
using NativeMnemonic = Iced.Intel.Mnemonic;
using NativeOperandKind = Iced.Intel.OpKind;
using NativeRegister = Iced.Intel.Register;

namespace Cpp2IL.Core.Analysis;

public static partial class MetadataResolver
{
    /// <summary>
    /// Resolves hidden MethodInfo arguments and revisits canonical calls as exact operand types become known.
    /// </summary>
    public static bool ResolveCallsViaMethodInfo(MethodAnalysisContext method)
    {
        var changed = false;
        Dictionary<LocalVariable, Instruction>? definitions = null;

        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (!instruction.IsCall)
                continue;

            if (instruction.Operands[0] is Immediate target)
            {
                method.AppContext.MethodsByAddress.TryGetValue(target.UnsignedValue, out var candidates);
                if (candidates == null && DelegateConstructorRecovery.IsOutlinedHelper(method.AppContext, target.UnsignedValue))
                    continue;

                definitions ??= GetSsaDefinitions(method.ControlFlowGraph);
                var resolved = FindMethodInfoTarget(method, instruction, candidates, definitions)
                    ?? (candidates == null ? MatchClonedArrayMethod(method, instruction, target.UnsignedValue, definitions) : null);
                if (resolved == null || !instruction.TrySelectFloatingCallResult(resolved))
                    continue;

                instruction.SetOperand(0, resolved);
                resolved.AppContext.InstructionSet.CallingConventionResolver?.RemapRawArguments(instruction, resolved);
                changed = true;
            }

            if (instruction.Operands[0] is not ConcreteGenericMethodAnalysisContext original
                || (!original.TypeGenericParameters.Any(IsCanonical) && !original.MethodGenericParameters.Any(IsCanonical)))
                continue;

            definitions ??= GetSsaDefinitions(method.ControlFlowGraph);
            var refined = RefineCanonicalCall(instruction, original, definitions);
            if (ReferenceEquals(original, refined))
                continue;

            ApplyRefinedCall(instruction, original, refined, definitions);
            changed = true;
        }

        return changed;
    }

    private static MethodAnalysisContext? FindMethodInfoTarget(MethodAnalysisContext caller, Instruction call,
        List<MethodAnalysisContext>? candidates, Dictionary<LocalVariable, Instruction> definitions)
    {
        MethodAnalysisContext? match = null;
        for (var i = FirstArgument(call); i < call.Operands.Count; i++)
        {
            var operand = call.Operands[i];
            if ((AsMethodInfo(operand) ?? (ChaseCallCopies(definitions, operand) is { } copy ? AsMethodInfo(copy) : null))
                is not { RepresentedMethod: var represented })
                continue;

            if (candidates != null)
            {
                if (!candidates.Any(candidate => ReferenceEquals(BaseMethodOf(candidate), BaseMethodOf(represented))))
                    continue;
            }
            else
            {
                // An unmapped helper is only identified by a MethodInfo in the expected ABI slot.
                // Never interpret the caller's own hidden argument as the target of every helper.
                var position = (represented.IsStatic ? 0 : 1) + represented.Parameters.Count;
                var arguments = ManagedCallArguments(call, represented);
                if (ReferenceEquals(caller, represented) || position >= arguments.Count || !ReferenceEquals(operand, arguments[position]))
                    continue;
            }

            if (match != null && !IsSameMethod(match, represented))
                return null;
            match = represented;
        }

        return match;
    }

    private static RuntimeMethodInfoAnalysisContext? AsMethodInfo(IOperand operand) =>
        operand switch
        {
            RuntimeMethodInfoAnalysisContext methodInfo => methodInfo,
            LocalVariable { Type: RuntimeMethodInfoAnalysisContext methodInfoLocal } => methodInfoLocal,
            _ => null,
        };

    private static readonly ConditionalWeakTable<ApplicationAnalysisContext, List<(MethodAnalysisContext Method, NativeInstruction[] Body)>> ArrayMethodBodies = new();

    private static MethodAnalysisContext? MatchClonedArrayMethod(MethodAnalysisContext caller, Instruction call, ulong address,
        Dictionary<LocalVariable, Instruction> definitions)
    {
        var app = caller.AppContext;
        if (!NativeHelperRecovery.IsWin64(app) || call.Operands.Count <= FirstArgument(call)
            || OperandType(call.Operands[FirstArgument(call)], definitions) is not SzArrayTypeAnalysisContext { ElementType: var element }
            || element != app.SystemTypes.SystemObjectType && !CanRefine(app.SystemTypes.SystemObjectType, element)
            || ReadArrayMethodBody(app, address) is not { } body)
            return null;

        var templates = ArrayMethodBodies.GetValue(app, application => application.Assemblies.SelectMany(a => a.Types)
            .Where(t => t.GenericParameters.Count == 0)
            .SelectMany(t => t.Methods)
            .Where(m => m.IsStatic && m.GenericParameters.Count == 1 && m.UnderlyingPointer != 0
                && ReferenceEquals(m.ReturnType, m.GenericParameters[0])
                && m.Parameters is [{ ParameterType: SzArrayTypeAnalysisContext array }]
                && ReferenceEquals(m.ReturnType, array.ElementType))
            .Select(m => (Method: m, Body: ReadArrayMethodBody(application, m.UnderlyingPointer)))
            .Where(entry => entry.Body != null)
            .Select(entry => (entry.Method, entry.Body!))
            .ToList());

        MethodAnalysisContext? match = null;
        foreach (var (definition, template) in templates)
        {
            if (!body.SequenceEqual(template))
                continue;
            if (match != null)
                return null;
            match = definition;
        }

        return match == null ? null : new ConcreteGenericMethodAnalysisContext(match, [], [element]);
    }

    // MSVC may move the spill of a nonvolatile register into or out of a branch
    // while outlining a specialized reference-array method. Match the entire
    // bounded body, including external call targets and metadata addresses.
    private static NativeInstruction[]? ReadArrayMethodBody(ApplicationAnalysisContext app, ulong start)
    {
        if (app.IdaHints?.Functions.TryGetValue(start, out var end) != true || end <= start || end - start > 0x180)
            return null;

        var code = NativeHelperRecovery.ReadInstructions(app, start, (int)(end - start));
        var body = code.Where(i => i.Mnemonic is not (NativeMnemonic.Nop or NativeMnemonic.Int3)
            && !IsSavedRegisterMove(i)).ToArray();
        if (body.Length == 0 || body.Any(i => i.Mnemonic == NativeMnemonic.INVALID))
            return null;

        var positions = new Dictionary<ulong, int>();
        var nextKept = body.Length;
        for (var index = code.Count - 1; index >= 0; index--)
        {
            if (nextKept > 0 && body[nextKept - 1].IP == code[index].IP)
                nextKept--;
            if (nextKept < body.Length && code[index].Mnemonic != NativeMnemonic.Int3)
                positions[code[index].IP] = nextKept;
        }
        for (var index = 0; index < body.Length; index++)
        {
            var instruction = body[index];
            if (instruction.Op0Kind == NativeOperandKind.NearBranch64 && instruction.NearBranch64 >= start && instruction.NearBranch64 < end)
            {
                if (!positions.TryGetValue(instruction.NearBranch64, out var branchIndex))
                    return null;
                instruction.NearBranch64 = (ulong)branchIndex;
            }
            instruction.NextIP = 0;
            body[index] = instruction;
        }
        return body;

        static bool IsSavedRegisterMove(NativeInstruction i) =>
            i.MemoryBase == NativeRegister.RSP && i.MemoryIndex == NativeRegister.None && i.MemoryDisplacement64 == 0x30
            && (i.Code == NativeCode.Mov_rm64_r64 && i.Op0Kind == NativeOperandKind.Memory && i.Op1Register == NativeRegister.RDI
                || i.Code == NativeCode.Mov_r64_rm64 && i.Op1Kind == NativeOperandKind.Memory && i.Op0Register == NativeRegister.RDI);
    }

    private static MethodAnalysisContext BaseMethodOf(MethodAnalysisContext method) =>
        method is ConcreteGenericMethodAnalysisContext { BaseMethodContext: { } baseMethod } ? baseMethod : method;

    private static bool IsSameMethod(MethodAnalysisContext a, MethodAnalysisContext b) =>
        ReferenceEquals(a, b)
        || a is ConcreteGenericMethodAnalysisContext left && b is ConcreteGenericMethodAnalysisContext right
            && ReferenceEquals(left.BaseMethodContext, right.BaseMethodContext)
            && SameTypes(left.TypeGenericParameters, right.TypeGenericParameters)
            && SameTypes(left.MethodGenericParameters, right.MethodGenericParameters);

    private static bool SameTypes(IReadOnlyList<TypeAnalysisContext> left, IReadOnlyList<TypeAnalysisContext> right) =>
        left.Count == right.Count && left.Zip(right, IsSameType).All(equal => equal);

    private static bool IsSameType(TypeAnalysisContext? a, TypeAnalysisContext? b) =>
        ReferenceEquals(a, b) || (a, b) switch
        {
            (GenericInstanceTypeAnalysisContext left, GenericInstanceTypeAnalysisContext right) =>
                ReferenceEquals(left.GenericType, right.GenericType) && SameTypes(left.GenericArguments, right.GenericArguments),
            (ArrayTypeAnalysisContext left, ArrayTypeAnalysisContext right) =>
                left.Rank == right.Rank && IsSameType(left.ElementType, right.ElementType),
            (SzArrayTypeAnalysisContext left, SzArrayTypeAnalysisContext right) => IsSameType(left.ElementType, right.ElementType),
            (ByRefTypeAnalysisContext left, ByRefTypeAnalysisContext right) => IsSameType(left.ElementType, right.ElementType),
            _ => false,
        };

    private static bool IsCanonical(TypeAnalysisContext type) =>
        type == type.AppContext.SystemTypes.SystemObjectType || type.DefaultFullName == "System.Int32Enum";

    private static bool CanRefine(TypeAnalysisContext canonical, TypeAnalysisContext actual)
    {
        if (IsCanonical(actual) || actual is GenericParameterTypeAnalysisContext)
            return false;

        if (canonical == canonical.AppContext.SystemTypes.SystemObjectType)
            return !actual.IsValueType && actual is not (ByRefTypeAnalysisContext or PointerTypeAnalysisContext
                or RuntimeClassTypeAnalysisContext or RuntimeTypeAnalysisContext or RuntimeMethodInfoAnalysisContext);

        return canonical.DefaultFullName == "System.Int32Enum"
            && actual.IsEnumType && actual.EnumUnderlyingType?.Type is Il2CppTypeEnum.IL2CPP_TYPE_I4 or Il2CppTypeEnum.IL2CPP_TYPE_U4;
    }

    private static ConcreteGenericMethodAnalysisContext RefineCanonicalCall(Instruction call, ConcreteGenericMethodAnalysisContext original,
        Dictionary<LocalVariable, Instruction> definitions)
    {
        if (!original.TypeGenericParameters.Any(IsCanonical) && !original.MethodGenericParameters.Any(IsCanonical))
            return original;

        var arguments = ManagedCallArguments(call, original);
        var bindings = InferGenericArguments(original.BaseMethodContext, arguments, definitions);
        var typeArguments = Refine(original.BaseMethodContext.DeclaringType!.GenericParameters, original.TypeGenericParameters);
        var methodArguments = Refine(original.BaseMethodContext.GenericParameters, original.MethodGenericParameters);
        return SameTypes(typeArguments, original.TypeGenericParameters) && SameTypes(methodArguments, original.MethodGenericParameters)
            ? original
            : new ConcreteGenericMethodAnalysisContext(original.BaseMethodContext, typeArguments, methodArguments);

        TypeAnalysisContext[] Refine(IReadOnlyList<TypeAnalysisContext> parameters, IReadOnlyList<TypeAnalysisContext> oldArguments) =>
            oldArguments.Select((old, i) => bindings.TryGetValue((GenericParameterTypeAnalysisContext)parameters[i], out var exact)
                && exact != null && CanRefine(old, exact) ? exact : old).ToArray();
    }

    private static void ApplyRefinedCall(Instruction call, ConcreteGenericMethodAnalysisContext original, ConcreteGenericMethodAnalysisContext refined,
        Dictionary<LocalVariable, Instruction> definitions)
    {
        if (call.Destination is LocalVariable destination && IsSameType(destination.Type, original.ReturnType)
            && !IsSameType(original.ReturnType, refined.ReturnType))
            RefineLocalAndCopies(destination, original.ReturnType, refined.ReturnType);

        if (!refined.IsStatic && original.DeclaringType is { } oldOwner
            && GetReceiver(call) is { } receiver && IsSameType(receiver.Type, oldOwner)
            && OperandType(receiver, definitions) is { } exactOwner && !IsSameType(oldOwner, exactOwner))
        {
            // A register copy can already carry the exact type while the original field
            // load was typed from the canonical signature (or the reverse).
            var source = receiver;
            while (definitions.TryGetValue(source, out var definition)
                && definition is { OpCode: OpCode.Move, Operands: [_, LocalVariable previous] }
                && !ReferenceEquals(source, previous) && IsSameType(previous.Type, oldOwner))
            {
                previous.Type = exactOwner;
                source = previous;
            }
            RefineLocalAndCopies(receiver, oldOwner, exactOwner);
        }

        var first = FirstArgument(call) + (refined.IsStatic ? 0 : 1);
        for (var i = 0; i < refined.Parameters.Count && first + i < call.Operands.Count; i++)
        {
            if (ChaseCallCopies(definitions, call.Operands[first + i]) is AddressOf { Target: LocalVariable addressed }
                && original.Parameters[i].ParameterType is ByRefTypeAnalysisContext oldType
                && refined.Parameters[i].ParameterType is ByRefTypeAnalysisContext newType
                && IsSameType(addressed.Type, oldType.ElementType) && !IsSameType(oldType, newType))
                RefineLocalAndCopies(addressed, oldType.ElementType, newType.ElementType);
        }

        call.SetOperand(0, refined);

        void RefineLocalAndCopies(LocalVariable local, TypeAnalysisContext before, TypeAnalysisContext after)
        {
            local.Type = after;
            bool changed;
            do
            {
                changed = false;
                foreach (var (copy, definition) in definitions)
                {
                    if (!IsSameType(copy.Type, before))
                        continue;

                    var exact = definition.OpCode switch
                    {
                        OpCode.Move => IsSameType(OperandType(definition.Operands[1], definitions), after),
                        OpCode.Phi => definition.Operands.Count > 1
                            && definition.Operands.Skip(1).All(arm => IsSameType(OperandType(arm, definitions), after)),
                        _ => false,
                    };
                    if (!exact)
                        continue;

                    copy.Type = after;
                    changed = true;
                }
            } while (changed);
        }
    }

    private static Dictionary<GenericParameterTypeAnalysisContext, TypeAnalysisContext?> InferGenericArguments(MethodAnalysisContext definition,
        List<IOperand> arguments, Dictionary<LocalVariable, Instruction>? definitions)
    {
        var bindings = new Dictionary<GenericParameterTypeAnalysisContext, TypeAnalysisContext?>();
        var receiverBindings = new HashSet<GenericParameterTypeAnalysisContext>();
        var first = definition.IsStatic ? 0 : 1;
        if (first != 0 && arguments.Count != 0 && definition.DeclaringType is { GenericParameters.Count: > 0 } owner
            && OperandType(arguments[0], definitions, unwrapAddress: true) is { } receiver
            && FindTypeShape(receiver, owner) is GenericInstanceTypeAnalysisContext instance)
        {
            for (var i = 0; i < instance.GenericArguments.Count && i < owner.GenericParameters.Count; i++)
            {
                var parameter = (GenericParameterTypeAnalysisContext)owner.GenericParameters[i];
                bindings[parameter] = instance.GenericArguments[i];
                receiverBindings.Add(parameter);
            }
        }

        for (var i = 0; i < definition.Parameters.Count && first + i < arguments.Count; i++)
        {
            var pattern = definition.Parameters[i].ParameterType;
            var byRef = pattern as ByRefTypeAnalysisContext;
            if (OperandType(arguments[first + i], definitions, unwrapAddress: byRef != null) is not { } actual)
                continue;

            UnifyType(byRef?.ElementType ?? pattern, byRef != null && actual is ByRefTypeAnalysisContext addressed
                ? addressed.ElementType : actual, Bind);
        }

        return bindings;

        void Bind(GenericParameterTypeAnalysisContext parameter, TypeAnalysisContext type)
        {
            if (receiverBindings.Contains(parameter) || IsCanonical(type))
                return;

            if (!bindings.TryGetValue(parameter, out var previous))
                bindings.Add(parameter, type);
            else if (!IsSameType(previous, type))
                bindings[parameter] = null;
        }
    }

    private static void UnifyType(TypeAnalysisContext pattern, TypeAnalysisContext actual,
        System.Action<GenericParameterTypeAnalysisContext, TypeAnalysisContext> bind)
    {
        if (pattern is GenericParameterTypeAnalysisContext parameter)
            bind(parameter, actual);
        else if (pattern is GenericInstanceTypeAnalysisContext expected
                 && FindTypeShape(actual, expected.GenericType) is GenericInstanceTypeAnalysisContext instance)
        {
            for (var i = 0; i < expected.GenericArguments.Count && i < instance.GenericArguments.Count; i++)
                UnifyType(expected.GenericArguments[i], instance.GenericArguments[i], bind);
        }
        else if (pattern is SzArrayTypeAnalysisContext vector && actual is SzArrayTypeAnalysisContext actualVector)
            UnifyType(vector.ElementType, actualVector.ElementType, bind);
        else if (pattern is ArrayTypeAnalysisContext array && actual is ArrayTypeAnalysisContext actualArray && array.Rank == actualArray.Rank)
            UnifyType(array.ElementType, actualArray.ElementType, bind);
    }

    private static TypeAnalysisContext? FindTypeShape(TypeAnalysisContext actual, TypeAnalysisContext definition)
    {
        var visited = new HashSet<TypeAnalysisContext>();
        TypeAnalysisContext? interfaceMatch = null;
        for (TypeAnalysisContext? type = actual; type != null; type = DispatchBaseType(type))
        {
            var instance = type as GenericInstanceTypeAnalysisContext;
            var owner = instance?.GenericType ?? type;
            if (!visited.Add(owner))
                break;
            if (ReferenceEquals(owner, definition))
                return type;
            if (!definition.IsInterface)
                continue;

            foreach (var declared in owner.InterfaceContexts)
            {
                var implemented = instance == null ? declared : GenericInstantiation.Instantiate(declared, instance.GenericArguments, []);
                if (!ReferenceEquals((implemented as GenericInstanceTypeAnalysisContext)?.GenericType ?? implemented, definition))
                    continue;
                if (interfaceMatch != null && !IsSameType(interfaceMatch, implemented))
                    return null;
                interfaceMatch = implemented;
            }
        }

        if (interfaceMatch == null && actual is SzArrayTypeAnalysisContext array && definition.GenericParameters.Count == 1
            && definition.DefaultFullName is "System.Collections.Generic.IEnumerable`1" or "System.Collections.Generic.ICollection`1"
                or "System.Collections.Generic.IList`1" or "System.Collections.Generic.IReadOnlyCollection`1" or "System.Collections.Generic.IReadOnlyList`1")
            return definition.MakeGenericInstanceType([array.ElementType]);

        return interfaceMatch;
    }

    private static List<IOperand> ManagedCallArguments(Instruction call, MethodAnalysisContext candidate)
    {
        var convention = candidate.AppContext.InstructionSet.CallingConventionResolver;
        if (convention?.HasRawArgumentLayout(call, candidate.AppContext) != true)
            return call.Operands.Skip(FirstArgument(call)).ToList();

        var preview = new Instruction(call.Index, call.OpCode, call.Operands.ToList());
        convention.RemapRawArguments(preview, candidate);
        return preview.Operands.Skip(FirstArgument(preview)).ToList();
    }

    private static int FirstArgument(Instruction call) => call.OpCode == OpCode.CallVoid ? 1 : 2;

    private static MethodAnalysisContext? MatchSharedGenericCall(MethodAnalysisContext caller, Instruction call,
        List<MethodAnalysisContext> candidates, Dictionary<LocalVariable, Instruction> definitions)
    {
        if (!candidates.Any(c => c is ConcreteGenericMethodAnalysisContext))
            return null;

        var compatible = candidates
            .Where(c => CompatibleCall(call, c, ManagedCallArguments(call, c), definitions))
            .ToList();
        if (compatible.Count == 0)
            return null;

        var definition = BaseMethodOf(compatible[0]);
        if ((definition.GenericParameters.Count == 0 && definition.DeclaringType?.GenericParameters.Count is not > 0)
            || compatible.Any(c => !ReferenceEquals(BaseMethodOf(c), definition)))
            return null;

        var returnConstraint = GetReturnConstraint(caller, call, definitions);
        MethodAnalysisContext? match = null;
        foreach (var candidate in compatible.OfType<ConcreteGenericMethodAnalysisContext>())
        {
            if (candidate.IsPartialInstantiation || candidate.TypeGenericParameters.Any(t => t.HasAnyGenericParameters())
                || candidate.MethodGenericParameters.Any(t => t.HasAnyGenericParameters()))
                continue;

            var arguments = ManagedCallArguments(call, candidate);
            var bindings = InferGenericArguments(definition, arguments, definitions);
            if (!Matches(candidate.TypeGenericParameters, definition.DeclaringType!.GenericParameters)
                || !Matches(candidate.MethodGenericParameters, definition.GenericParameters))
                continue;

            var exact = RefineCanonicalCall(call, candidate, definitions);
            if (returnConstraint != null && !IsSameType(returnConstraint, exact.ReturnType))
                continue;
            if (match != null && !IsSameMethod(match, exact))
                return null;
            match = exact;

            bool Matches(IReadOnlyList<TypeAnalysisContext> actual, IReadOnlyList<TypeAnalysisContext> parameters) =>
                actual.Count == parameters.Count && actual.Select((arg, index) =>
                    bindings.TryGetValue((GenericParameterTypeAnalysisContext)parameters[index], out var known)
                        ? known != null && (IsSameType(known, arg) || CanRefine(arg, known))
                        : !IsCanonical(arg) || returnConstraint != null).All(matches => matches);
        }

        return match;
    }

    private static TypeAnalysisContext? GetReturnConstraint(MethodAnalysisContext caller, Instruction call,
        Dictionary<LocalVariable, Instruction> definitions)
    {
        if (call.Destination is not LocalVariable result)
            return null;
        if (result.Type is { } known && !IsCanonical(known))
            return known;

        TypeAnalysisContext? constraint = null;
        foreach (var instruction in caller.ControlFlowGraph!.Instructions)
        {
            var (value, type) = instruction switch
            {
                { OpCode: OpCode.IsInst or OpCode.Box, Operands: [_, TypeAnalysisContext operandType, var input] } => (input, operandType),
                { OpCode: OpCode.Move, Operands: [FieldReference field, var stored] } => (stored, field.Field.FieldType),
                { OpCode: OpCode.Return, Operands: [var returned] } => (returned, caller.ReturnType),
                _ => ((IOperand?)null, (TypeAnalysisContext?)null),
            };

            if (value == null || type == null || IsCanonical(type))
                continue;

            var origin = ChaseCallCopies(definitions, value);
            if (instruction.OpCode == OpCode.Box && origin is AddressOf { Target: LocalVariable addressed })
                origin = addressed;
            if (!ReferenceEquals(origin, result))
                continue;
            if (constraint != null && !IsSameType(constraint, type))
                return null;
            constraint = type;
        }

        return constraint;
    }

    private static bool CompatibleCall(Instruction call, MethodAnalysisContext candidate, List<IOperand> arguments,
        Dictionary<LocalVariable, Instruction>? definitions)
    {
        var first = candidate.IsStatic ? 0 : 1;
        if (arguments.Count < first + candidate.Parameters.Count || !call.TrySelectFloatingCallResult(candidate, validateOnly: true))
            return false;

        if (!candidate.IsStatic && OperandType(arguments[0], definitions, unwrapAddress: true) is { } receiver
            && candidate.DeclaringType is { } declarer)
        {
            var owner = (declarer as GenericInstanceTypeAnalysisContext)?.GenericType ?? declarer;
            if (FindTypeShape(receiver, owner) is not { } shape || !CompatibleType(declarer, shape))
                return false;
        }

        for (var i = 0; i < candidate.Parameters.Count; i++)
        {
            var expected = candidate.Parameters[i].ParameterType;
            var byRef = expected as ByRefTypeAnalysisContext;
            if (OperandType(arguments[first + i], definitions, unwrapAddress: byRef != null) is not { } actual)
                continue;
            if (byRef != null && actual is ByRefTypeAnalysisContext addressed)
                actual = addressed.ElementType;
            if (!CompatibleType(byRef?.ElementType ?? expected, actual))
                return false;
        }

        return true;
    }

    private static bool CompatibleType(TypeAnalysisContext expected, TypeAnalysisContext actual)
    {
        if (IsSameType(expected, actual) || expected is GenericParameterTypeAnalysisContext || IsCanonical(actual))
            return true;

        if (IsCanonical(expected))
            return CanRefine(expected, actual);

        if (expected is GenericInstanceTypeAnalysisContext generic)
            return FindTypeShape(actual, generic.GenericType) is GenericInstanceTypeAnalysisContext shape
                && generic.GenericArguments.Count == shape.GenericArguments.Count
                && generic.GenericArguments.Zip(shape.GenericArguments, CompatibleType).All(matches => matches);

        return FindTypeShape(actual, expected) != null;
    }

    private static TypeAnalysisContext? OperandType(IOperand operand, Dictionary<LocalVariable, Instruction>? definitions, bool unwrapAddress = false)
    {
        if (definitions != null && operand is LocalVariable
            && ChaseCallCopies(definitions, operand) is { } source)
        {
            // Parameter propagation may have typed the copy using the canonical callee before
            // field recovery resolved its defining load. The definition is stronger evidence.
            if (source is FieldReference field)
                return field.Field.FieldType;

            if (source is LocalVariable { Type: { } exact } && !IsCanonical(exact))
                return exact;

            if (unwrapAddress && source is AddressOf)
                operand = source;
        }

        if (unwrapAddress && operand is AddressOf { Target: LocalVariable addressed })
            operand = addressed;

        return operand switch
        {
            LocalVariable { Type: { } known } => known,
            FieldReference field => field.Field.FieldType,
            _ => null,
        };
    }

    // Follow assignments to an argument's SSA name, including stores into outgoing stack slots.
    private static IOperand? ChaseCallCopies(Dictionary<LocalVariable, Instruction> definitions, IOperand operand)
    {
        HashSet<LocalVariable>? visited = null;
        while (operand is LocalVariable local && definitions.TryGetValue(local, out var definition)
               && definition is { OpCode: OpCode.Move, Operands: [_, var source] })
        {
            if (!(visited ??= []).Add(local))
                return null;
            operand = source;
        }

        return operand;
    }
}
