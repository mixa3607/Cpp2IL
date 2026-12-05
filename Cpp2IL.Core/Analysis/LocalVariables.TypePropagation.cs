using System.Collections.Generic;
using System.Linq;
using System.Runtime.CompilerServices;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using LibCpp2IL.BinaryStructures;
using LibCpp2IL.PE;
using NativeCode = Iced.Intel.Code;
using NativeOperandKind = Iced.Intel.OpKind;

namespace Cpp2IL.Core.Analysis;

// Infers the remaining types from how values flow, to a fixpoint, while the method is still in SSA.
public static partial class LocalVariables
{
    // Each static UnityEngine.Color property is a 16-byte literal in a read-only section, and the
    // image reuses those literals wherever a method names that colour. The addresses are not fixed
    // constants of the game build: they are discovered from the getters' own bodies.
    private static readonly ConditionalWeakTable<ApplicationAnalysisContext, IReadOnlyDictionary<long, MethodAnalysisContext>> ColorGetters = new();

    /// <summary>
    /// Resolves field accesses and propagates types together, to a fixpoint, while the method is
    /// still in SSA form (every local has a single, version-stable definition).
    ///
    /// The two are mutually enabling and so cannot be ordered as separate passes: a typed base lets
    /// <see cref="MetadataResolver.ResolveFieldOffsets"/> turn <c>[base + offset]</c> into a
    /// <see cref="FieldReference"/>, a resolved field load types its result with the field's type,
    /// and that result is in turn the base of the next access (directly, or after flowing through
    /// moves/phis). Both steps are monotonic - each only ever resolves an operand or fills a
    /// previously-unknown type - so the loop converges.
    /// </summary>
    public static void ResolveTypesAndFields(MethodAnalysisContext method)
    {
        // Seed types from fixed ground truth - the method's own signature, and type-metadata global
        // loads. Applied once up front and, being applied first, they win over anything inferred later.
        PropagateFromReturn(method);
        PropagateFromParameters(method);
        SeedRuntimeClassTypes(method);
        SeedNewobjResults(method);
        SeedMethodInfoTypes(method);
        SeedComparisonResults(method);
        SeedNumericConversions(method);
        SeedFloatLiterals(method);
        SeedResultTypeHints(method);

        // Everywhere there's a CallVoid after a Newobj, we can resolve the constructor call.
        MetadataResolver.ResolveConstructorCalls(method);

        // Everything else is mutually enabling and so runs to a fixpoint: a typed receiver lets an
        // ambiguous call resolve, a resolved call types its return value and arguments, a typed base
        // lets a field offset resolve, a field load types its result, and any of those can be the
        // receiver/base of the next step. Every pass is monotonic: it resolves an operand, fills an
        // unknown type, or moves an inferred reference type strictly down its base-class hierarchy.
        var changed = true;
        var loopCount = 0;

        while (changed)
        {
            if (MaxTypePropagationLoopCount != -1 && ++loopCount > MaxTypePropagationLoopCount)
                throw new DecompilerException($"Type and field resolution not settling! (looped {MaxTypePropagationLoopCount} times)");

            changed = false;
            changed |= MetadataResolver.ResolveCallsViaMethodInfo(method);
            changed |= InvokerRecovery.Run(method);
            changed |= MetadataResolver.ResolveAmbiguousCalls(method);
            changed |= MetadataResolver.ResolveVirtualCalls(method);
            changed |= PropagateFromCallParameters(method);
            changed |= MetadataResolver.ResolveFieldOffsets(method);
            changed |= MetadataResolver.ResolveConditionalFieldLoads(method, inSsa: true);
            changed |= RgctxResolver.Run(method);
            changed |= PropagateStaticFieldStorage(method);
            changed |= TypeAddressedLocals(method);
            changed |= PropagateTypesOnce(method);
            changed |= DefaultIntegerResults(method);
        }
    }

    private static bool RefineToMoreSpecificClass(MethodAnalysisContext method, LocalVariable local, TypeAnalysisContext? candidate)
    {
        if (local.IsThis || method.ParameterLocals.Contains(local))
            return false;
        if (local.Type is not { } current)
            return SetTypeIfUnknown(local, candidate);
        if (candidate == null || !IsReferenceClass(candidate)
            || !(current.IsInterface ? ImplementsInterface(candidate, current)
                : IsReferenceClass(current) && IsStrictSubclassOf(candidate, current)))
            return false;

        local.Type = candidate;
        return true;
    }

    private static bool IsStrictSubclassOf(TypeAnalysisContext candidate, TypeAnalysisContext current) =>
        !AreEquivalentTypes(candidate, current)
        && ClassHierarchy(candidate).Skip(1).Any(ancestor => AreEquivalentTypes(ancestor, current))
        && !ClassHierarchy(current).Skip(1).Any(ancestor => AreEquivalentTypes(ancestor, candidate));

    private static bool ImplementsInterface(TypeAnalysisContext candidate, TypeAnalysisContext target)
    {
        var pending = new Queue<TypeAnalysisContext>(ClassHierarchy(candidate));
        var visited = new List<TypeAnalysisContext>();
        while (pending.TryDequeue(out var type) && visited.Count < 32)
        {
            if (AreEquivalentTypes(type, target))
                return true;
            if (visited.Any(previous => AreEquivalentTypes(type, previous)))
                continue;

            visited.Add(type);
            var instance = type as GenericInstanceTypeAnalysisContext;
            foreach (var implemented in (instance?.GenericType ?? type).InterfaceContexts)
                pending.Enqueue(instance == null ? implemented
                    : GenericInstantiation.Instantiate(implemented, instance.GenericArguments, []));
        }
        return false;
    }

    private static IEnumerable<TypeAnalysisContext> ClassHierarchy(TypeAnalysisContext type)
    {
        var visited = new HashSet<TypeAnalysisContext>();
        for (TypeAnalysisContext? current = type; current != null && visited.Count < 32 && visited.Add(current);)
        {
            yield return current;
            current = current is GenericInstanceTypeAnalysisContext generic
                && (generic.BaseType ?? generic.GenericType.BaseType) is { } baseType
                    ? GenericInstantiation.Instantiate(baseType, generic.GenericArguments, [])
                    : current.BaseType;
        }
    }

    // A single forward propagation sweep. After SSA destruction a coalesced local can have
    // definitions of different types, so a single definition cannot refine the merged local.
    public static bool PropagateTypesSweep(MethodAnalysisContext method) => PropagateTypesOnce(method);

    private static bool PropagateTypesOnce(MethodAnalysisContext method)
    {
        var changed = false;

        var instructions = method.ControlFlowGraph!.Instructions;
        var definitions = new HashSet<LocalVariable>();
        var shared = new HashSet<LocalVariable>();
        Dictionary<LocalVariable, Instruction>? defs = null;
        HashSet<LocalVariable>? escapedLocals = null;
        foreach (var instruction in instructions)
            if (instruction.Destination is LocalVariable local && !definitions.Add(local))
                shared.Add(local);

        foreach (var instruction in instructions)
        {
            var destination = instruction.Destination as LocalVariable;
            var canRefine = destination != null && !shared.Contains(destination);
            switch (instruction.OpCode)
            {
                case OpCode.Move:
                    changed |= PropagateMove(method, instruction, canRefine);
                    break;
                case OpCode.Phi when canRefine:
                    changed |= PropagatePhi(method, instruction)
                               || PropagateIntegerStepper(method, instruction, Definitions(), EscapedLocals());
                    break;
                case OpCode.Newobj when destination != null:
                    changed |= TypeResult(InstantiatedType(instruction.Operands[1]));
                    break;
                case OpCode.IsInst when destination != null && instruction.Operands[1] is TypeAnalysisContext target:
                    changed |= TypeResult(target);
                    break;
                case OpCode.NumericConvert when destination != null && instruction.Operands[1] is TypeAnalysisContext converted:
                    changed |= TypeResult(converted);
                    break;
                case OpCode.Call when destination != null && instruction.Operands[0] is MethodAnalysisContext calledMethod:
                    var producedType = calledMethod.Name is ".ctor" or ".cctor" ? calledMethod.DeclaringType : calledMethod.ReturnType;
                    if (producedType != method.AppContext.SystemTypes.SystemVoidType)
                        changed |= TypeResult(producedType);
                    break;
                case OpCode.Add or OpCode.Subtract or OpCode.Multiply:
                    changed |= PropagateArithmetic(instruction, method) || PropagateBinaryIntegerArithmetic(instruction, method)
                               || PropagateBooleanMask(instruction, method);
                    break;
                case OpCode.Divide or OpCode.DivideUnsigned or OpCode.Modulo or OpCode.ModuloUnsigned:
                    changed |= PropagateArithmetic(instruction, method) || PropagateIntegerResult(instruction, method);
                    break;
                case OpCode.Not:
                    changed |= PropagateBooleanResult(instruction, method);
                    break;
                case OpCode.Negate:
                    changed |= PropagateUnaryFloat(instruction, method) || PropagateIntegerResult(instruction, method);
                    break;
                case OpCode.And or OpCode.Or or OpCode.Xor or OpCode.BitwiseNot
                    or OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.ShiftRightUnsigned:
                    changed |= PropagateIntegerResult(instruction, method) || PropagateBooleanResult(instruction, method)
                               || PropagateBooleanMask(instruction, method);
                    break;
                case OpCode.CheckLess or OpCode.CheckLessOrEqual or OpCode.CheckGreater or OpCode.CheckGreaterOrEqual
                    or OpCode.CheckLessUnsigned or OpCode.CheckLessOrEqualUnsigned or OpCode.CheckGreaterUnsigned or OpCode.CheckGreaterOrEqualUnsigned:
                    changed |= PropagateComparisonOperands(method, instruction, ordered: true, Definitions(), EscapedLocals());
                    break;
                case OpCode.CheckEqual or OpCode.CheckNotEqual:
                    changed |= PropagateComparisonOperands(method, instruction, ordered: false, Definitions(), EscapedLocals());
                    break;
            }

            changed |= PropagateArrayIndex(instruction, method);

            Dictionary<LocalVariable, Instruction> Definitions() =>
                defs ??= MetadataResolver.GetSsaDefinitions(method.ControlFlowGraph!);

            HashSet<LocalVariable> EscapedLocals() =>
                escapedLocals ??= CollectEscapedLocals(method.ControlFlowGraph!);

            bool TypeResult(TypeAnalysisContext? type) => canRefine
                ? RefineToMoreSpecificClass(method, destination!, type)
                : SetTypeIfUnknown(destination!, type);
        }

        return changed;
    }

    private static bool PropagateMove(MethodAnalysisContext method, Instruction move, bool canRefine)
    {
        var destination = move.Operands[0];
        var source = move.Operands[1];

        // Move local, local: forward flow can refine; backward flow can only fill an unknown.
        if (destination is LocalVariable destLocal && source is LocalVariable sourceLocal)
        {
            return TypeResult(destLocal, sourceLocal.Type)
                || SetTypeIfUnknown(sourceLocal, destLocal.Type);
        }

        // Move local, field: a field load types its result with the field's type. This is the edge
        // that lets the loaded value go on to be the base of a further field access.
        if (destination is LocalVariable loadDest && source is FieldReference loadField)
            return TypeResult(loadDest, loadField.Field.FieldType);

        if (destination is LocalVariable lengthDest && source is ArrayLength)
            return SetTypeIfUnknown(lengthDest, method.AppContext.SystemTypes.SystemInt32Type);

        if (destination is LocalVariable { Type: { FullName: "UnityEngine.Color" } } colorResult
            && source is MemoryOperand { IsConstant: true } literal
            && ColorGetters.GetValue(method.AppContext, DiscoverColorGetters).TryGetValue(literal.Addend, out var getter)
            && RecoverColorLiteral(method, colorResult, getter, literal.Addend, move))
            return true;

        // Move field, local: a field store types the stored value with the field's type.
        if (destination is FieldReference storeField && source is LocalVariable storeSource)
            return SetTypeIfUnknown(storeSource, storeField.Field.FieldType);

        // Indexed native reads of a struct array may read an interior field. Leave
        // those to ArrayRecovery, which proves the element stride and field offset.
        if (destination is LocalVariable elementDest
            && source is MemoryOperand { Base: LocalVariable { Type: SzArrayTypeAnalysisContext { ElementType: { } elementType } } } elementAccess
            && ArrayRecovery.HasScalarElements(elementType, method.AppContext.Binary.PointerSizeBytes)
            && (elementAccess.Index != null || elementAccess.Addend >= 4L * method.AppContext.Binary.PointerSizeBytes))
            return TypeResult(elementDest, elementType);

        // Move local, [byref]: dereferencing a managed pointer to a reference type yields that referent
        // (a struct byref accesses fields directly with no deref, so this only fires for class referents).
        if (destination is LocalVariable { Type: null } derefDest
            && source is MemoryOperand { Index: null, Scale: 0, Addend: 0, Base: LocalVariable { Type: ByRefTypeAnalysisContext { ElementType: { IsValueType: false } referent } } })
            return SetTypeIfUnknown(derefDest, referent);

        // Move local, [storage]: a read that covers the whole value yields that value, whether the
        // address came from a managed pointer or from a local that already holds a struct.
        if (destination is LocalVariable { Type: null } wholeDest
            && source is MemoryOperand { Index: null, Scale: 0, Addend: 0, Base: LocalVariable { Type: { } stored } }
            && WholeValueRead(method, move, stored)
            && SetTypeIfUnknown(wholeDest, WholeValueType(stored)))
            return true;

        // Move local, [obj]: offset 0 of a reference-typed value is its klass pointer.
        if (destination is LocalVariable { Type: null } klassDest
            && source is MemoryOperand { Index: null, Scale: 0, Addend: 0, Base: LocalVariable { Type: { } baseType } }
            && baseType is not (RuntimeClassTypeAnalysisContext or StaticFieldStorageTypeAnalysisContext or RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext or ByRefTypeAnalysisContext)
            && !baseType.IsValueType)
            return SetTypeIfUnknown(klassDest, new RuntimeClassTypeAnalysisContext(baseType, baseType.DeclaringAssembly));

        return false;

        bool TypeResult(LocalVariable local, TypeAnalysisContext? type) => canRefine
            ? RefineToMoreSpecificClass(method, local, type)
            : SetTypeIfUnknown(local, type);
    }

    // The value a whole-struct native access yields: the referent of a managed pointer, or the
    // struct a value-typed local holds.
    private static TypeAnalysisContext WholeValueType(TypeAnalysisContext stored) =>
        stored is ByRefTypeAnalysisContext { ElementType: { } referent } ? referent : stored;

    private static bool WholeValueRead(MethodAnalysisContext method, Instruction move, TypeAnalysisContext stored)
    {
        var value = WholeValueType(stored);
        if (!value.IsValueType)
            return false;

        if (value.Type.IsIl2CppPrimitive() || value.IsEnumType)
            return true;

        // A 16-byte SIMD load of a 16-byte struct is the whole value; a 4-byte scalar load of the
        // same address is only its leading field.
        var size = GenericInstanceFieldLayout.ValueTypeSize(value, method.AppContext.Binary.PointerSizeBytes);
        return size > 0 && MetadataResolver.NativeAccessWidth(method, move) == size;
    }

    private static bool RecoverColorLiteral(MethodAnalysisContext method, LocalVariable result,
        MethodAnalysisContext getter, long address, Instruction move)
    {
        if (!NativeHelperRecovery.IsWin64(method.AppContext))
            return false;

        // The image shares these 16-byte read-only literals with the managed Color getters.
        // Do not interpret a scalar read or a SIMD mask as a Color.
        var reads = X86Utils.Iterate(method)
            .Where(i => i.IsIPRelativeMemoryOperand && i.IPRelativeMemoryAddress == (ulong)address)
            .ToArray();
        if (reads.Length == 0 || reads.Any(i => i.Op1Kind != NativeOperandKind.Memory
            || i.Code is not (NativeCode.Movdqa_xmm_xmmm128 or NativeCode.Movaps_xmm_xmmm128)))
            return false;

        move.OpCode = OpCode.Call;
        move.SetOperands(getter, result);
        return true;
    }

    // UnityEngine.Color's static properties are the authority on which read-only literal holds which
    // colour: each getter loads its 16 bytes and returns them. Reading the getters instead of hard
    // coding addresses keeps the mapping exact for any build of the image.
    private static IReadOnlyDictionary<long, MethodAnalysisContext> DiscoverColorGetters(ApplicationAnalysisContext app)
    {
        var getters = new Dictionary<long, MethodAnalysisContext>();
        var colorType = app.Assemblies.Select(assembly => assembly.GetTypeByFullName("UnityEngine.Color"))
            .FirstOrDefault(type => type != null);
        if (colorType == null || !NativeHelperRecovery.IsWin64(app))
            return getters;

        foreach (var getter in colorType.Methods)
        {
            if (!getter.IsStatic || getter.Parameters.Count != 0
                || !getter.Name.StartsWith("get_", System.StringComparison.Ordinal)
                || getter.ReturnType.FullName != "UnityEngine.Color" || getter.UnderlyingPointer == 0)
                continue;

            foreach (var instruction in NativeHelperRecovery.ReadInstructions(app, getter.UnderlyingPointer, 0x30))
            {
                if (instruction.Mnemonic == Iced.Intel.Mnemonic.Ret)
                    break;

                if (instruction.IsIPRelativeMemoryOperand && instruction.Op1Kind == NativeOperandKind.Memory
                    && instruction.Code is NativeCode.Movdqa_xmm_xmmm128 or NativeCode.Movaps_xmm_xmmm128)
                {
                    getters[(long)instruction.IPRelativeMemoryAddress] = getter;
                    break;
                }
            }
        }

        return getters;
    }

    // A phi can refine only to a class that covers every incoming non-null value.
    private static bool PropagatePhi(MethodAnalysisContext method, Instruction phi)
    {
        if (phi.Operands[0] is not LocalVariable destination)
            return false;

        TypeAnalysisContext? agreedType = null;
        var hasUntypedLocal = false;
        var allAgree = true;
        var integerConstants = false;
        var wideIntegerConstants = false;

        for (var i = 1; i < phi.Operands.Count; i++)
        {
            switch (phi.Operands[i])
            {
                case Immediate { Value: 0 }:
                    break;
                // Iced reports a 32-bit immediate zero-extended, so a `-1` literal arrives as
                // 4294967295. Both widths are the same 32-bit integer arm of the join.
                case Immediate { Value: >= int.MinValue and <= uint.MaxValue }:
                    integerConstants = true;
                    break;
                case Immediate:
                    wideIntegerConstants = true;
                    break;
                case FloatLiteral or DoubleLiteral:
                    var literalType = phi.Operands[i] is FloatLiteral
                        ? method.AppContext.SystemTypes.SystemSingleType
                        : method.AppContext.SystemTypes.SystemDoubleType;

                    if (agreedType == null)
                        agreedType = literalType;
                    else if (agreedType.FullName != literalType.FullName)
                        return false; // a join of Single and Double has no common type

                    break;
                case LocalVariable { Type: { } inputType }:
                    if (agreedType == null)
                        agreedType = inputType;
                    else if (!AreEquivalentTypes(agreedType, inputType))
                    {
                        allAgree = false;
                        if (!IsReferenceClass(agreedType) || !IsReferenceClass(inputType))
                            return false;
                        var incomingAncestors = ClassHierarchy(inputType).ToArray();
                        agreedType = ClassHierarchy(agreedType)
                            .FirstOrDefault(ancestor => incomingAncestors.Any(other => AreEquivalentTypes(ancestor, other)));
                        if (agreedType == null)
                            return false;
                    }
                    break;
                case LocalVariable:
                    hasUntypedLocal = true;
                    break;
                default:
                    return false;
            }
        }

        // A join of integer constants that no arm types is still an integer - the value a ternary picked
        // between two literals. Allowing the default keeps it out of the object-typed local fallback.
        if (agreedType == null)
        {
            if (hasUntypedLocal || !integerConstants && !wideIntegerConstants)
                return false;

            return SetTypeIfUnknown(destination, wideIntegerConstants
                ? method.AppContext.SystemTypes.SystemInt64Type
                : method.AppContext.SystemTypes.SystemInt32Type);
        }

        if (hasUntypedLocal && (!allAgree || IsRuntimeHandleType(agreedType)
                               || agreedType is ByRefTypeAnalysisContext or PointerTypeAnalysisContext))
            return false;

        return hasUntypedLocal
            ? SetTypeIfUnknown(destination, agreedType)
            : RefineToMoreSpecificClass(method, destination, agreedType);
    }

    // Locals whose storage is also used as an address, a storage location or a call argument. Those
    // slots hold pointers and references as well as the integers this pass can prove, so a type
    // inferred from integer arithmetic alone must not be pinned onto them.
    private static HashSet<LocalVariable> CollectEscapedLocals(Cpp2IL.Core.Graphs.ISILControlFlowGraph cfg)
    {
        var escaped = new HashSet<LocalVariable>();
        foreach (var instruction in cfg.Instructions)
        {
            // Every argument slot crosses a boundary this pass cannot see through.
            if (instruction.IsCall)
                foreach (var operand in instruction.Operands.Skip(1))
                    if (operand is LocalVariable argument)
                        escaped.Add(argument);

            foreach (var operand in instruction.Operands)
                switch (operand)
                {
                    case MemoryOperand memory:
                        if (memory.Base is LocalVariable baseLocal)
                            escaped.Add(baseLocal);
                        if (memory.Index is LocalVariable indexLocal)
                            escaped.Add(indexLocal);
                        break;
                    case AddressOf { Target: LocalVariable addressed }:
                        escaped.Add(addressed);
                        break;
                    case AddressOf { Target: ArrayAccess elementAddress }:
                        escaped.Add(elementAddress.Array);
                        break;
                    case FieldReference { Local: { } fieldLocal }:
                        escaped.Add(fieldLocal);
                        break;
                    case ArrayAccess access:
                        escaped.Add(access.Array);
                        break;
                    case ArrayLength length:
                        escaped.Add(length.Array);
                        break;
                }
        }

        return escaped;
    }

    private static bool AreEquivalentTypes(TypeAnalysisContext a, TypeAnalysisContext b)
    {
        if (ReferenceEquals(a, b))
            return true;

        if (a is RuntimeClassTypeAnalysisContext ra && b is RuntimeClassTypeAnalysisContext rb)
            return AreEquivalentTypes(ra.RepresentedType, rb.RepresentedType);
        if (a is RuntimeTypeAnalysisContext || b is RuntimeTypeAnalysisContext)
            return a is RuntimeTypeAnalysisContext ta && b is RuntimeTypeAnalysisContext tb
                   && AreEquivalentTypes(ta.RepresentedType, tb.RepresentedType);
        if (a is StaticFieldStorageTypeAnalysisContext sa && b is StaticFieldStorageTypeAnalysisContext sb)
            return AreEquivalentTypes(sa.OwnerType, sb.OwnerType);
        if (a is RuntimeMethodInfoAnalysisContext ma && b is RuntimeMethodInfoAnalysisContext mb)
            return ReferenceEquals(ma.RepresentedMethod, mb.RepresentedMethod);
        if (a is RuntimeFieldInfoAnalysisContext fa && b is RuntimeFieldInfoAnalysisContext fb)
            return ReferenceEquals(fa.RepresentedField, fb.RepresentedField);
        if (a is ByRefTypeAnalysisContext raRef && b is ByRefTypeAnalysisContext rbRef)
            return AreEquivalentTypes(raRef.ElementType, rbRef.ElementType);
        if (a is PointerTypeAnalysisContext { ElementType: { } pa }
            && b is PointerTypeAnalysisContext { ElementType: { } pb })
            return AreEquivalentTypes(pa, pb);

        if (a is GenericInstanceTypeAnalysisContext ga && b is GenericInstanceTypeAnalysisContext gb
            && ReferenceEquals(ga.GenericType, gb.GenericType)
            && ga.GenericArguments.Count == gb.GenericArguments.Count)
        {
            for (var i = 0; i < ga.GenericArguments.Count; i++)
                if (!AreEquivalentTypes(ga.GenericArguments[i], gb.GenericArguments[i]))
                    return false;
            return true;
        }

        return false;
    }

    private static bool PropagateFromCallParameters(MethodAnalysisContext method)
    {
        var changed = false;

        // A lea and the call it's passed to are still separate here. The address only gets folded into the
        // call later, so an argument's address-of has to be found through the local carrying it.
        var addressesOf = new Dictionary<LocalVariable, LocalVariable>();
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (instruction.OpCode == OpCode.Move
                && instruction.Operands[0] is LocalVariable pointer
                && instruction.Operands[1] is AddressOf { Target: LocalVariable pointee })
                addressesOf[pointer] = pointee;
        }

        LocalVariable? Addressed(IOperand operand) => operand switch
        {
            AddressOf { Target: LocalVariable direct } => direct,
            LocalVariable local when addressesOf.TryGetValue(local, out var indirect) => indirect,
            _ => null
        };

        foreach (var instruction in method.ControlFlowGraph.Instructions)
        {
            if (!instruction.IsCall)
                continue;

            if (instruction.Operands[0] is not MethodAnalysisContext calledMethod)
                continue;

            // Call operands
            // 0. Target
            // 1. ReturnValue
            // 2. thisParam
            // ... parameters

            // CallVoid operands
            // 0. Target
            // 1. thisParam
            // ... parameters
            var thisParamIndex = instruction.OpCode == OpCode.CallVoid ? 1 : 2;

            // 'this' param
            if (!calledMethod.IsStatic
                && instruction.Operands[thisParamIndex] is LocalVariable thisParam)
            {
                changed |= SetTypeIfUnknown(thisParam, calledMethod.DeclaringType);
            }

            // Value type instance method, first arg is address of value, but we need to type the value
            if (!calledMethod.IsStatic
                && Addressed(instruction.Operands[thisParamIndex]) is { } addressedReceiver
                && calledMethod.DeclaringType is { IsValueType: true } valueType)
            {
                changed |= SetTypeIfUnknown(addressedReceiver, valueType);
            }

            // Remaining arguments map positionally onto the callee's declared parameters.
            var paramOffset = calledMethod.IsStatic ? 1 : 2;
            if (instruction.OpCode == OpCode.Call) // Skip the return value operand
                paramOffset += 1;

            for (var i = paramOffset; i < instruction.Operands.Count; i++)
            {
                var parameterIndex = i - paramOffset;
                if (parameterIndex > calledMethod.Parameters.Count - 1) // Probably MethodInfo*
                    continue;

                var parameterType = calledMethod.Parameters[parameterIndex].ParameterType;

                if (parameterType is ByRefTypeAnalysisContext { ElementType: { } referencedType }
                    && Addressed(instruction.Operands[i]) is { } referenced)
                {
                    changed |= SetTypeIfUnknown(referenced, referencedType);
                    continue;
                }

                // A value type too large for one argument slot is passed as a pointer to a
                // caller-owned copy, so the operand names storage rather than the value. Typing it as
                // the value itself would make the generator load the pointer where the callee's
                // signature expects the struct.
                if (IsPassedThroughHiddenPointer(parameterType, method.AppContext))
                {
                    if (instruction.Operands[i] is LocalVariable hiddenPointer)
                        changed |= TypeHiddenPointer(hiddenPointer, parameterType);

                    // The addressed slot is the caller's copy of the argument, so it holds the
                    // parameter's value type - not the type of whichever field the copy started with.
                    if (Addressed(instruction.Operands[i]) is { } copiedInto)
                        changed |= TypeStructCopySlot(copiedInto, parameterType);

                    continue;
                }

                if (instruction.Operands[i] is LocalVariable local)
                    changed |= SetTypeIfUnknown(local, parameterType);
            }
        }

        return changed;
    }
}
