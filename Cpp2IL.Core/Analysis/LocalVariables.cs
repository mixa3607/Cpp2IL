using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using LibCpp2IL.PE;
using NativeCode = Iced.Intel.Code;
using NativeOperandKind = Iced.Intel.OpKind;

namespace Cpp2IL.Core.Analysis;

public static class LocalVariables
{
    public static int MaxTypePropagationLoopCount = 5000;

    private const long StaticFieldsOffset64 = 0xB8;
    private const long StaticFieldsOffset32 = 0x5C;
    private const long WhiteColorLiteralAddress = 0x182A95030;
    private const long BlackColorLiteralAddress = 0x182A94E60;

    public static void CreateAll(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        var instructions = cfg.Instructions;

        // Get all registers
        var registers = new List<Register>();
        foreach (var instruction in instructions)
            registers.AddRange(GetRegisters(instruction));

        // Remove duplicates
        registers = registers.Distinct().ToList();

        // Map those to locals
        var locals = new Dictionary<Register, LocalVariable>();
        for (var i = 0; i < registers.Count; i++)
        {
            var register = registers[i];
            locals.Add(register, new LocalVariable($"v{i}", register));
        }

        // Replace registers with locals
        foreach (var instruction in instructions)
        {
            if (instruction.ImplicitDefinition is { } clobbered)
                instruction.ImplicitResultLocal = locals[clobbered];

            for (var i = 0; i < instruction.Operands.Count; i++)
            {
                var operand = instruction.Operands[i];

                if (operand is Register register)
                    instruction.SetOperand(i, locals[register]);

                if (operand is AddressOf { Target: Register addressed })
                    instruction.SetOperand(i, new AddressOf(locals[addressed]));

                if (operand is MemoryOperand memory)
                {
                    if (memory.Base != null)
                    {
                        var baseRegister = (Register)memory.Base;
                        memory.Base = locals[baseRegister];
                    }

                    if (memory.Index != null)
                    {
                        var index = (Register)memory.Index;
                        memory.Index = locals[index];
                    }

                    instruction.SetOperand(i, memory);
                }
            }
        }

        method.Locals = locals.Select(kv => kv.Value).ToList();
        StackStructRecovery.CaptureStackCopies(method);
        StackStructRecovery.CaptureHiddenReturnBuffers(method);
        ArrayRecovery.CaptureStructCopies(method);

        // Return local names
        var retValIndex = 0;
        foreach (var instruction in instructions)
        {
            if (instruction.OpCode != OpCode.Return || instruction.Operands.Count != 1) continue;

            var returnLocal = (LocalVariable)instruction.Sources[0];

            returnLocal.Name = $"returnVal{retValIndex + 1}";
            returnLocal.IsReturn = true;
            retValIndex++;
        }

        // Add parameter names
        var paramLocals = new List<LocalVariable>();

        var operandOffset = method.IsStatic ? 0 : 1; // 'this'

        // 'this' param
        if (!method.IsStatic && method.Locals.Count > 0 && method.ParameterOperands.Count > 0)
        {
            var thisOperand = (Register)method.ParameterOperands[0];
            var thisLocal = method.Locals.FirstOrDefault(l => l.Register.Number == thisOperand.Number && l.Register.Version == -1);

            if (thisLocal != null)
            {
                thisLocal.Name = "this";
                thisLocal.IsThis = true;
                paramLocals.Add(thisLocal);
            }
            else
            {
                method.AddWarning($"'this' local not found (operand: {thisOperand})");
            }
        }

        // Check if method has MethodInfo*
        var hasMethodInfo = (method.ParameterOperands.Count - operandOffset) > method.Parameters.Count;
        var methodInfoIndex = method.ParameterOperands.Count - 1;

        // Add normal parameter names
        for (var i = 0; i < method.Parameters.Count; i++)
        {
            var operandIndex = i + operandOffset;
            if (hasMethodInfo && operandIndex == methodInfoIndex)
                break; // Skip MethodInfo*

            if (operandIndex >= method.ParameterOperands.Count)
                break;

            if (method.ParameterOperands[operandIndex] is not Register reg)
                continue;

            var local = method.Locals.FirstOrDefault(l => l.Register.Number == reg.Number && l.Register.Version == -1);
            if (local == null)
                continue;

            local.Name = method.Parameters[i].ParameterName;
            paramLocals.Add(local);
        }

        // Add MethodInfo*
        if (hasMethodInfo)
        {
            var methodInfoOperand = (Register)method.ParameterOperands[methodInfoIndex];
            var methodInfoLocal = method.Locals.FirstOrDefault(l => l.Register.Number == methodInfoOperand.Number && l.Register.Version == -1);

            if (methodInfoLocal != null)
            {
                methodInfoLocal.Name = "methodInfo";
                methodInfoLocal.IsMethodInfo = true;
                paramLocals.Add(methodInfoLocal);
            }
        }

        method.ParameterLocals = paramLocals;
        PreserveAddressedThisSpill(method);

        // the hidden return buffer takes the first argument register. we type it as the return
        // type so stores into it resolve to fields
        if (method.AppContext.Binary.PointerSizeBytes == 8
            && method.AppContext.InstructionSet.CallingConventionResolver?.HiddenReturnBufferRegister(method) is { } bufferRegister)
            NameReturnBuffer(method, bufferRegister, typeAsReturnValue: true);

        // A shared-generic body takes the caller's return buffer in a pointer slot appended after
        // the declared parameters and only ever copies the result into it. Naming it keeps the
        // generated code readable; it is left untyped because an open value type has no field
        // layout to resolve its contents against.
        if (method.AppContext.InstructionSet.CallingConventionResolver?.SharedGenericReturnBufferRegister(method) is { } sharedBufferRegister)
            NameReturnBuffer(method, sharedBufferRegister, typeAsReturnValue: false);
    }

    private static void NameReturnBuffer(MethodAnalysisContext method, Register register, bool typeAsReturnValue)
    {
        if (method.Locals.FirstOrDefault(l => l.Register.Number == register.Number && l.Register.Version == -1) is not { } bufferLocal)
            return;

        bufferLocal.Name = "returnBuffer";
        if (typeAsReturnValue)
            bufferLocal.Type = method.ReturnType;
    }

    // A stack address alone does not overwrite a saved receiver. SSA splits the
    // spill because the address may be used for a later write; initialize the new
    // storage from the old version when the receiver is its sole reaching write.
    private static void PreserveAddressedThisSpill(MethodAnalysisContext method)
    {
        if (method.IsStatic || method.ParameterLocals.FirstOrDefault(local => local.IsThis) is not { } receiver)
            return;

        var cfg = method.ControlFlowGraph!;
        foreach (var spill in cfg.Instructions.Where(instruction => instruction is
                     { OpCode: OpCode.Move, Operands: [LocalVariable, var source] } && source == receiver).ToArray())
        {
            var original = (LocalVariable)spill.Operands[0];
            if (StackStructRecovery.StackOffsetOf(original) == null
                || cfg.Instructions.Any(instruction => instruction != spill && instruction.Destination is LocalVariable written
                    && written.Register.Number == original.Register.Number))
                continue;

            var addresses = cfg.Instructions.SelectMany(instruction => instruction.Operands.OfType<AddressOf>()
                .Where(address => address.Target is LocalVariable local && local.Register.Number == original.Register.Number)
                .Select(address => (Instruction: instruction, Slot: (LocalVariable)address.Target))).Take(2).ToArray();
            if (addresses is not [(var takeAddress, var slot)] || slot == original
                || takeAddress.OpCode != OpCode.Move || cfg.FindBlockByInstruction(takeAddress) is not { } block
                || cfg.FindBlockByInstruction(spill) is not { } producer
                || (producer == block ? block.Instructions.IndexOf(spill) >= block.Instructions.IndexOf(takeAddress)
                    : method.DominatorInfo?.Dominates(producer, block) != true))
                continue;

            block.Instructions.Insert(block.Instructions.IndexOf(takeAddress), new Instruction(-1, OpCode.Move, slot, original));
        }
    }

    public static void RemoveUnused(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        var usedLocals = new HashSet<LocalVariable>();

        foreach (var instruction in cfg.Instructions)
        {
            usedLocals.UnionWith(DeadCodeEliminator.UsedLocals(instruction));
            if (instruction.Destination is LocalVariable destination)
                usedLocals.Add(destination);
            if (instruction.ImplicitResultLocal is { } implicitResult)
                usedLocals.Add(implicitResult);
        }

        method.Locals.RemoveAll(x => !usedLocals.Contains(x));
    }

    private static List<Register> GetRegisters(Instruction instruction)
    {
        var registers = new List<Register>();

        if (instruction.ImplicitDefinition is { } clobbered)
            registers.Add(clobbered);

        foreach (var operand in instruction.Operands)
        {
            if (operand is AddressOf { Target: Register addressed })
            {
                if (!registers.Contains(addressed))
                    registers.Add(addressed);
            }

            if (operand is Register register)
            {
                if (!registers.Contains(register))
                    registers.Add(register);
            }

            if (operand is MemoryOperand memory)
            {
                if (memory.Base != null)
                {
                    var baseRegister = (Register)memory.Base;
                    if (!registers.Contains(baseRegister))
                        registers.Add(baseRegister);
                }

                if (memory.Index != null)
                {
                    var index = (Register)memory.Index;
                    if (!registers.Contains(index))
                        registers.Add(index);
                }
            }
        }

        return registers;
    }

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
        }
    }

    // A type-metadata global load (Move local, typeof(T)) puts the runtime class pointer for T into
    // the local - an Il2CppClass*, not an instance of T. That is known exactly from the instruction,
    // so it is seeded as ground truth (overriding any prior guess) before the inference fixpoint,
    // rather than letting a monotonic pass first mistype the local as T itself.
    private static void SeedRuntimeClassTypes(MethodAnalysisContext method)
    {
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (instruction.OpCode != OpCode.Move || instruction.Operands.Count < 2)
                continue;

            if (instruction.Operands[0] is LocalVariable destination
                && destination.Type?.FullName != "System.Type"
                && instruction.Operands[1] is TypeAnalysisContext type && !IsRuntimeHandleType(type)
                && destination.Type != method.AppContext.SystemTypes.SystemTypeType)
                destination.Type = new RuntimeClassTypeAnalysisContext(type, type.DeclaringAssembly);
        }
    }

    private static void SeedNewobjResults(MethodAnalysisContext method)
    {
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (instruction.OpCode != OpCode.Newobj || instruction.Operands.Count < 2)
                continue;

            if (instruction.Operands[0] is LocalVariable destination && InstantiatedType(instruction.Operands[1]) is { } type)
                destination.Type = type;
        }
    }

    private static TypeAnalysisContext? InstantiatedType(IOperand classOperand) =>
        classOperand switch
        {
            LocalVariable { Type: RuntimeClassTypeAnalysisContext { RepresentedType: var t } } => t,
            RuntimeClassTypeAnalysisContext { RepresentedType: var t } => t,
            MethodAnalysisContext ctor => ctor.DeclaringType,
            TypeAnalysisContext type => type, //not sure this is actually valid but for completeness
            _ => null,
        };

    // A method/field-metadata global load (Move local, methodof(M) / fieldof(F)) puts a MethodInfo*
    // or FieldInfo* into the local. MetadataResolver already resolved the address to a context naming
    // the member; that same context is the local's type (a runtime handle, recoverable via its
    // RepresentedMethod/RepresentedField).
    private static void SeedMethodInfoTypes(MethodAnalysisContext method)
    {
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (instruction.OpCode != OpCode.Move || instruction.Operands.Count < 2)
                continue;

            if (instruction.Operands[0] is LocalVariable destination
                && instruction.Operands[1] is RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext)
                destination.Type = (TypeAnalysisContext)instruction.Operands[1];
        }
    }

    // A comparison (CheckEqual, CheckLess, ...) writes a 0/1 result into its destination, so that local
    // is a System.Boolean regardless of what the compared operands are.
    private static void SeedComparisonResults(MethodAnalysisContext method)
    {
        var booleanType = method.AppContext.SystemTypes.SystemBooleanType;

        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (instruction.OpCode is < OpCode.CheckEqual or > OpCode.CheckLessOrEqual)
                continue;

            if (instruction.Destination is LocalVariable destination)
                destination.Type = booleanType;
        }
    }
    
    //Handles typing of locals for ref/out params. Returns whether anything new was typed
    public static bool TypeAddressedLocals(MethodAnalysisContext method)
    {
        var changed = false;

        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (!instruction.IsCall)
                continue;

            var firstArg = instruction.OpCode == OpCode.CallVoid ? 1 : 2;
            for (var i = firstArg; i < instruction.Operands.Count; i++)
                if (instruction.Operands[i] is AddressOf { Target: LocalVariable referenced }
                    && ManagedAddressedType(instruction, i) is { } type)
                    changed |= SetTypeIfUnknown(referenced, type);
        }

        return changed;
    }

    internal static TypeAnalysisContext? ManagedAddressedType(Instruction instruction, int operandIndex)
    {
        if (!instruction.IsCall || instruction.Operands[0] is not MethodAnalysisContext calledMethod)
            return null;

        var firstArg = instruction.OpCode == OpCode.CallVoid ? 1 : 2;
        if (!calledMethod.IsStatic && operandIndex == firstArg)
            return calledMethod.DeclaringType is { IsValueType: true } declaringType ? declaringType : null;

        var index = operandIndex - firstArg - (calledMethod.IsStatic ? 0 : 1);
        var parameterType = index >= 0 && index < calledMethod.Parameters.Count
            ? calledMethod.Parameters[index].ParameterType
            : null;

        if (parameterType is ByRefTypeAnalysisContext byRef)
            return byRef.ElementType;

        // On Win64 a value type that does not fit one of the integer/pointer slots is passed as a
        // pointer to a caller-owned copy even though the managed parameter is by value, so the
        // addressed local holds that value type and not a referent.
        return IsPassedThroughHiddenPointer(parameterType, calledMethod.AppContext) ? parameterType : null;
    }

    private static bool IsPassedThroughHiddenPointer(TypeAnalysisContext? parameterType, ApplicationAnalysisContext app)
    {
        if (parameterType is not { IsValueType: true } || parameterType is ByRefTypeAnalysisContext)
            return false;

        if (app.Binary is not PE { PointerSizeBytes: 8 })
            return false;

        var size = TypeSizes.UnboxedSize(parameterType, 8);
        return size > 0 && size is not (1 or 2 or 4 or 8);
    }

    // Backward constraints are upper bounds, so they can seed an unknown but cannot refine it.
    private static bool SetTypeIfUnknown(LocalVariable local, TypeAnalysisContext? type)
    {
        if (type == null || local.Type != null)
            return false;

        local.Type = type;
        return true;
    }

    // The local carrying a hidden-pointer argument holds the address of the caller's copy. Its type
    // has to say so - it is a pointer, not the value - but a previous pass may already have typed it
    // as the value type, which reads as a value being passed where a reference is expected.
    private static bool TypeHiddenPointer(LocalVariable pointer, TypeAnalysisContext valueType)
    {
        if (pointer.Type is ByRefTypeAnalysisContext)
            return false;

        if (pointer.Type != null && pointer.Type.FullName != valueType.FullName)
            return false;

        pointer.Type = new ByRefTypeAnalysisContext(valueType);
        return true;
    }

    // The caller builds the copy field by field, so the slot is first typed from the one field the
    // copy started with. The argument's own type is the authority here: the callee reads the whole
    // value out of it.
    private static bool TypeStructCopySlot(LocalVariable slot, TypeAnalysisContext valueType)
    {
        if (slot.Type != null && (slot.Type.FullName == valueType.FullName || slot.Type is ByRefTypeAnalysisContext
                or PointerTypeAnalysisContext))
            return false;

        slot.Type = valueType;
        return true;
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

    internal static bool IsReferenceClass(TypeAnalysisContext type) =>
        !type.IsValueType && !type.IsInterface && !IsRuntimeHandleType(type)
        && type is not (SzArrayTypeAnalysisContext or ArrayTypeAnalysisContext or ByRefTypeAnalysisContext
            or PointerTypeAnalysisContext or GenericParameterTypeAnalysisContext);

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

    private static bool PropagateStaticFieldStorage(MethodAnalysisContext method)
    {
        var staticFieldsOffset = method.AppContext.Binary.is32Bit ? StaticFieldsOffset32 : StaticFieldsOffset64;
        var changed = false;

        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (instruction.OpCode != OpCode.Move || instruction.Operands.Count < 2)
                continue;

            if (instruction.Operands[0] is not LocalVariable destination || destination.Type != null)
                continue;

            if (instruction.Operands[1] is not MemoryOperand { Index: null, Scale: 0 } memory || memory.Addend != staticFieldsOffset)
                continue;

            if (memory.Base is not LocalVariable { Type: RuntimeClassTypeAnalysisContext { RepresentedType: var owner } })
                continue;

            destination.Type = new StaticFieldStorageTypeAnalysisContext(owner, owner.DeclaringAssembly);
            changed = true;
        }

        return changed;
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
                    changed |= PropagatePhi(method, instruction);
                    break;
                case OpCode.Newobj when destination != null:
                    changed |= TypeResult(InstantiatedType(instruction.Operands[1]));
                    break;
                case OpCode.IsInst when destination != null && instruction.Operands[1] is TypeAnalysisContext target:
                    changed |= TypeResult(target);
                    break;
                case OpCode.Call when destination != null && instruction.Operands[0] is MethodAnalysisContext calledMethod:
                    var producedType = calledMethod.Name is ".ctor" or ".cctor" ? calledMethod.DeclaringType : calledMethod.ReturnType;
                    if (producedType != method.AppContext.SystemTypes.SystemVoidType)
                        changed |= TypeResult(producedType);
                    break;
                case OpCode.Add or OpCode.Subtract or OpCode.Multiply:
                    changed |= PropagateArithmetic(instruction, method) || PropagateBinaryIntegerArithmetic(instruction, method);
                    break;
                case OpCode.Divide or OpCode.Modulo:
                    changed |= PropagateArithmetic(instruction, method) || PropagateIntegerResult(instruction, method);
                    break;
                case OpCode.And or OpCode.Or or OpCode.Xor or OpCode.Not or OpCode.Negate
                    or OpCode.ShiftLeft or OpCode.ShiftRight:
                    changed |= PropagateIntegerResult(instruction, method) || PropagateBooleanResult(instruction, method);
                    break;
            }

            bool TypeResult(TypeAnalysisContext? type) => canRefine
                ? RefineToMoreSpecificClass(method, destination!, type)
                : SetTypeIfUnknown(destination!, type);
        }

        return changed;
    }

    // A local assigned a float/double literal (a lifted rodata constant load) is that float type
    private static void SeedFloatLiterals(MethodAnalysisContext method)
    {
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (instruction.OpCode != OpCode.Move || instruction.Operands[0] is not LocalVariable destination)
                continue;

            destination.Type = instruction.Operands[1] switch
            {
                FloatLiteral => method.AppContext.SystemTypes.SystemSingleType,
                DoubleLiteral => method.AppContext.SystemTypes.SystemDoubleType,
                StringLiteral => method.AppContext.SystemTypes.SystemStringType,
                _ => destination.Type,
            };
        }
    }

    private static void SeedResultTypeHints(MethodAnalysisContext method)
    {
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (instruction.ResultTypeHint is { } hintType && instruction.Destination is LocalVariable destination && destination.Type == null)
                destination.Type = hintType;
        }
    }

    // Arithmetic on a float operand is float arithmetic, so the result is that float type.
    private static bool PropagateArithmetic(Instruction instruction, MethodAnalysisContext method)
    {
        if (instruction.Operands is not [LocalVariable { Type: null } destination, var left, var right])
            return false;

        if ((FloatOperandType(left, method) ?? FloatOperandType(right, method)) is not { } floatType)
            return false;

        return SetTypeIfUnknown(destination, floatType);
    }

    private static bool PropagateBinaryIntegerArithmetic(Instruction instruction, MethodAnalysisContext method)
    {
        if (instruction.Operands is not [LocalVariable { Type: null } destination, var left, var right])
            return false;

        var leftType = IntegerResultType(left, method);
        var rightType = IntegerResultType(right, method);
        if (leftType == null && rightType == null
            || leftType == null && left is not Immediate
            || rightType == null && right is not Immediate)
            return false;

        var wide = method.AppContext.SystemTypes.SystemInt64Type;
        return SetTypeIfUnknown(destination, leftType == wide || rightType == wide ? wide : leftType ?? rightType);
    }

    // An integer operand makes the result an integer. Excludes bool operands so flag logic stays boolean.
    private static bool PropagateIntegerResult(Instruction instruction, MethodAnalysisContext method)
    {
        if (instruction.Operands[0] is not LocalVariable { Type: null } destination)
            return false;

        for (var i = 1; i < instruction.Operands.Count; i++)
            if (IntegerResultType(instruction.Operands[i], method) is { } integerType)
                return SetTypeIfUnknown(destination, integerType);

        return false;
    }

    // Boolean operand logic stays on System.Boolean, which PropagateIntegerResult deliberately
    // ignores: `flag & flag2`, `flag | flag2`, `flag ^ flag2` and `!flag` produce a bool in C#, and
    // the CIL has no separate boolean stack type, so leaving the result untyped would make every
    // consumer of it look like it takes a System.Object.
    private static bool PropagateBooleanResult(Instruction instruction, MethodAnalysisContext method)
    {
        var boolean = method.AppContext.SystemTypes.SystemBooleanType;

        switch (instruction)
        {
            case { OpCode: OpCode.Not, Operands: [LocalVariable { Type: null } negated, var operand] }
                when IsBooleanValue(operand, boolean):
                return SetTypeIfUnknown(negated, boolean);

            case { OpCode: OpCode.And or OpCode.Or or OpCode.Xor, Operands: [LocalVariable { Type: null } destination, var left, var right] }:
                var leftIsBoolean = IsBooleanValue(left, boolean);
                var rightIsBoolean = IsBooleanValue(right, boolean);
                return (leftIsBoolean || IsBooleanConstant(left)) && (rightIsBoolean || IsBooleanConstant(right))
                       && (leftIsBoolean || rightIsBoolean)
                    ? SetTypeIfUnknown(destination, boolean)
                    : false;

            default:
                return false;
        }
    }

    private static bool IsBooleanValue(IOperand operand, TypeAnalysisContext boolean) =>
        operand is LocalVariable { Type: { } type } && (type == boolean || type.FullName == "System.Boolean");

    private static bool IsBooleanConstant(IOperand operand) => operand is Immediate { Value: 0 or 1 };

    private static TypeAnalysisContext? IntegerResultType(IOperand operand, MethodAnalysisContext method)
    {
        var type = operand switch
        {
            LocalVariable { Type: { } localType } => localType,
            FieldReference field => field.Field.FieldType,
            ArrayLength => method.AppContext.SystemTypes.SystemInt32Type,
            _ => null,
        };

        if (type?.IsEnumType == true)
            type = type.EnumUnderlyingType ?? method.AppContext.SystemTypes.SystemInt32Type;

        return type?.FullName switch
        {
            "System.Byte" or "System.SByte" or "System.Int16" or "System.UInt16"
                or "System.Int32" or "System.UInt32" or "System.Char" => method.AppContext.SystemTypes.SystemInt32Type,
            "System.Int64" or "System.UInt64" => method.AppContext.SystemTypes.SystemInt64Type,
            _ => null,
        };
    }

    private static TypeAnalysisContext? FloatOperandType(IOperand operand, MethodAnalysisContext method) =>
        operand switch
        {
            FloatLiteral => method.AppContext.SystemTypes.SystemSingleType,
            DoubleLiteral => method.AppContext.SystemTypes.SystemDoubleType,
            LocalVariable { Type: { FullName: "System.Single" } single } => single,
            LocalVariable { Type: { FullName: "System.Double" } @double } => @double,
            _ => null,
        };

    private static bool PropagateMove(MethodAnalysisContext method, Instruction move, bool canRefine)
    {
        var destination = move.Operands[0];
        var source = move.Operands[1];

        // Move local, local: forward flow can refine; backward flow can only fill an unknown.
        if (destination is LocalVariable destLocal && source is LocalVariable sourceLocal)
            return TypeResult(destLocal, sourceLocal.Type) || SetTypeIfUnknown(sourceLocal, destLocal.Type);

        // Move local, field: a field load types its result with the field's type. This is the edge
        // that lets the loaded value go on to be the base of a further field access.
        if (destination is LocalVariable loadDest && source is FieldReference loadField)
            return TypeResult(loadDest, loadField.Field.FieldType);

        if (destination is LocalVariable lengthDest && source is ArrayLength)
            return SetTypeIfUnknown(lengthDest, method.AppContext.SystemTypes.SystemInt32Type);

        if (destination is LocalVariable { Type: { FullName: "UnityEngine.Color" } color } colorResult
            && source is MemoryOperand { IsConstant: true, Addend: WhiteColorLiteralAddress or BlackColorLiteralAddress } literal
            && RecoverColorLiteral(method, color, colorResult, literal.Addend, move))
            return true;

        // Move field, local: a field store types the stored value with the field's type.
        if (destination is FieldReference storeField && source is LocalVariable storeSource)
            return SetTypeIfUnknown(storeSource, storeField.Field.FieldType);

        // Indexed native reads of a struct array may read an interior field. Leave
        // those to ArrayRecovery, which proves the element stride and field offset.
        if (destination is LocalVariable { Type: null } elementDest
            && source is MemoryOperand { Base: LocalVariable { Type: SzArrayTypeAnalysisContext { ElementType: { } elementType } } } elementAccess
            && ArrayRecovery.HasScalarElements(elementType, method.AppContext.Binary.PointerSizeBytes)
            && (elementAccess.Index != null || elementAccess.Addend >= 4L * method.AppContext.Binary.PointerSizeBytes))
            return SetTypeIfUnknown(elementDest, elementType);

        // Move local, [byref]: dereferencing a managed pointer to a reference type yields that referent
        // (a struct byref accesses fields directly with no deref, so this only fires for class referents).
        if (destination is LocalVariable { Type: null } derefDest
            && source is MemoryOperand { Index: null, Scale: 0, Addend: 0, Base: LocalVariable { Type: ByRefTypeAnalysisContext { ElementType: { IsValueType: false } referent } } })
            return SetTypeIfUnknown(derefDest, referent);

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

    private static bool RecoverColorLiteral(MethodAnalysisContext method, TypeAnalysisContext color, LocalVariable result,
        long address, Instruction move)
    {
        if (!NativeHelperRecovery.IsWin64(method.AppContext))
            return false;

        // The image shares these 16-byte read-only literals with the managed Color getters.
        // Do not interpret a scalar read or a SIMD mask as a Color.
        var getterName = address == WhiteColorLiteralAddress ? "get_white" : "get_black";
        var getter = color.Methods.FirstOrDefault(candidate =>
            candidate.Name == getterName && candidate.IsStatic && candidate.Parameters.Count == 0);
        if (getter == null || !NativeHelperRecovery.ReadInstructions(method.AppContext, getter.UnderlyingPointer, 0x20)
                .Any(i => i.IsIPRelativeMemoryOperand && i.IPRelativeMemoryAddress == (ulong)address))
            return false;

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

    // A phi can refine only to a class that covers every incoming non-null value.
    private static bool PropagatePhi(MethodAnalysisContext method, Instruction phi)
    {
        if (phi.Operands[0] is not LocalVariable destination)
            return false;

        TypeAnalysisContext? agreedType = null;
        var hasUntypedLocal = false;
        var allAgree = true;
        var integerConstants = false;

        for (var i = 1; i < phi.Operands.Count; i++)
        {
            switch (phi.Operands[i])
            {
                case Immediate { Value: 0 }:
                    break;
                case Immediate { Value: >= int.MinValue and <= int.MaxValue }:
                    integerConstants = true;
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
            return integerConstants && !hasUntypedLocal
                && SetTypeIfUnknown(destination, method.AppContext.SystemTypes.SystemInt32Type);

        if (hasUntypedLocal && (!allAgree || IsRuntimeHandleType(agreedType)
                               || agreedType is ByRefTypeAnalysisContext or PointerTypeAnalysisContext))
            return false;

        return hasUntypedLocal
            ? SetTypeIfUnknown(destination, agreedType)
            : RefineToMoreSpecificClass(method, destination, agreedType);
    }

    private static bool IsRuntimeHandleType(TypeAnalysisContext type) =>
        type is RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext
            or RuntimeClassTypeAnalysisContext or RuntimeTypeAnalysisContext or StaticFieldStorageTypeAnalysisContext
            or RgctxTableTypeAnalysisContext or MethodRgctxTableTypeAnalysisContext;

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

    private static void PropagateFromParameters(MethodAnalysisContext method)
    {
        // 'this'
        if (!method.IsStatic)
        {
            var thisLocal = method.ParameterLocals.FirstOrDefault(p => p.IsThis);
            if (thisLocal != null)
                thisLocal.Type = method.DeclaringType is { GenericParameters.Count: > 0 } generic
                    ? new GenericInstanceTypeAnalysisContext(generic, generic.GenericParameters)
                    : method.DeclaringType;
        }

        if (method.ParameterLocals.FirstOrDefault(p => p.IsMethodInfo) is { } methodInfoLocal && method.DeclaringType is { } owner)
            methodInfoLocal.Type = new RuntimeMethodInfoAnalysisContext(method, owner.DeclaringAssembly);

        if (method.Parameters.Count == 0)
            return;

        // Normal params
        var paramIndex = 0;
        foreach (var local in method.ParameterLocals)
        {
            if (local.IsThis || local.IsMethodInfo)
                continue;

            if (paramIndex >= method.Parameters.Count)
                break;

            local.Type = method.Parameters[paramIndex].ParameterType;
            paramIndex++;
        }
    }

    private static void PropagateFromReturn(MethodAnalysisContext method)
    {
        var returns = method.ControlFlowGraph!.Instructions.Where(i => i.OpCode == OpCode.Return);

        foreach (var instruction in returns)
        {
            if (instruction.Operands.Count == 1 && instruction.Operands[0] is LocalVariable local)
                local.Type = method.ReturnType;
        }
    }
}
