using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.Analysis;

// Creates the locals from the native registers, names them, and gives them every type that is known
// outright: the method signature, the metadata a value came from, and the storage it lives in.
public static partial class LocalVariables
{
    public static int MaxTypePropagationLoopCount = 5000;

    private const long StaticFieldsOffset64 = 0xB8;
    private const long StaticFieldsOffset32 = 0x5C;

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
        PreserveAddressedParameterSpills(method);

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

    // A stack address alone does not overwrite a spilled parameter (including `this` and Win64
    // shadow-space spills of value-type/primitive parameters passed to `ToString()` etc.). SSA
    // splits the spill because the address may be used for a later write; initialize the new
    // storage from the old version when the parameter spill is its sole reaching write.
    private static void PreserveAddressedParameterSpills(MethodAnalysisContext method)
    {
        if (method.ParameterLocals.Count == 0)
            return;

        var parameters = new HashSet<LocalVariable>(method.ParameterLocals);
        var cfg = method.ControlFlowGraph!;
        var usedLocals = new HashSet<LocalVariable>();
        foreach (var insn in cfg.Instructions)
            usedLocals.UnionWith(DeadCodeEliminator.UsedLocals(insn));

        foreach (var spill in cfg.Instructions.Where(instruction => instruction is
                     { OpCode: OpCode.Move, Operands: [LocalVariable, LocalVariable source] } && parameters.Contains(source)).ToArray())
        {
            var original = (LocalVariable)spill.Operands[0];
            if (StackStructRecovery.StackOffsetOf(original) == null
                || cfg.Instructions.Any(instruction => instruction != spill && instruction.Destination is LocalVariable written
                    && written.Register.Number == original.Register.Number))
                continue;

            var addresses = cfg.Instructions.SelectMany(instruction => instruction.Operands.OfType<AddressOf>()
                .Where(address => address.Target is LocalVariable local && local.Register.Number == original.Register.Number)
                .Select(address => (Instruction: instruction, Slot: (LocalVariable)address.Target)))
                .Where(entry => entry.Instruction.Destination is not LocalVariable dst || usedLocals.Contains(dst))
                .Take(2).ToArray();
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
            if (!instruction.OpCode.IsComparison())
                continue;

            if (instruction.Destination is LocalVariable destination)
                destination.Type = booleanType;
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

    // A local assigned a float/double literal (a lifted rodata constant load) is that float type
    // A conversion's result type is a property of the instruction alone, so it is exact ground truth
    // and wins over anything inferred from the operands.
    private static void SeedNumericConversions(MethodAnalysisContext method)
    {
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (instruction.OpCode == OpCode.NumericConvert
                && instruction.Operands is [LocalVariable destination, TypeAnalysisContext target, _])
                destination.Type = target;
        }
    }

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
        if (slot.Type != null)
        {
            if (slot.Type.FullName == valueType.FullName
                || slot.Type is ByRefTypeAnalysisContext or PointerTypeAnalysisContext)
                return false;

            // Only widen from a scalar or strictly smaller leading-field type to the struct copy;
            // never oscillate between two equal-or-larger structs sharing one reused stack slot.
            var pointerSize = valueType.AppContext.Binary.PointerSizeBytes;
            var currentSize = slot.Type.IsValueType
                ? GenericInstanceFieldLayout.ValueTypeSize(slot.Type, pointerSize)
                : pointerSize;
            var candidateSize = GenericInstanceFieldLayout.ValueTypeSize(valueType, pointerSize);
            if (currentSize >= candidateSize)
                return false;
        }

        slot.Type = valueType;
        return true;
    }

    internal static bool IsReferenceClass(TypeAnalysisContext type) =>
        !type.IsValueType && !type.IsInterface && !IsRuntimeHandleType(type)
        && type is not (SzArrayTypeAnalysisContext or ArrayTypeAnalysisContext or ByRefTypeAnalysisContext
            or PointerTypeAnalysisContext or GenericParameterTypeAnalysisContext);

    private static bool IsRuntimeHandleType(TypeAnalysisContext type) =>
        type is RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext
            or RuntimeClassTypeAnalysisContext or RuntimeTypeAnalysisContext or StaticFieldStorageTypeAnalysisContext
            or RgctxTableTypeAnalysisContext or MethodRgctxTableTypeAnalysisContext;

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
}
