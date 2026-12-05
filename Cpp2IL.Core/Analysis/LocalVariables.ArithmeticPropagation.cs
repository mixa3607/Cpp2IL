using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// The arithmetic, bitwise, boolean-mask and comparison halves of type propagation: what an
// operation's result or operands must be, given the types already known about them.
public static partial class LocalVariables
{
    // Unary negation preserves the float width of its operand (`-x` on Single/Double is Single/Double).
    private static bool PropagateUnaryFloat(Instruction instruction, MethodAnalysisContext method)
    {
        if (instruction.Operands is not [LocalVariable { Type: null } destination, var operand])
            return false;

        return FloatOperandType(operand, method) is { } floatType && SetTypeIfUnknown(destination, floatType);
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

        // A multiply of a native int is 64-bit integer arithmetic; an add or subtract of one may
        // still be pointer arithmetic, which the address rules own.
        var nativeInteger = instruction.OpCode == OpCode.Multiply;
        var leftType = IntegerResultType(left, method, nativeInteger);
        var rightType = IntegerResultType(right, method, nativeInteger);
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

        // Shifts, bitwise operations, divides and multiplies of a native int are 64-bit integer
        // arithmetic: neither the language nor IL2CPP applies them to a reference or a pointer.
        for (var i = 1; i < instruction.Operands.Count; i++)
            if (IntegerResultType(instruction.Operands[i], method, nativeInteger: true) is { } integerType)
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
            case { OpCode: OpCode.Not, Operands: [LocalVariable { Type: null } negated, _] }:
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

    // MSVC materialises a bool as an all-ones mask (`sbb eax, eax` is `0 - flag`, the borrow form
    // of a negated bool) and folds it with `and`/`or`. The mask is an integer, not a bool: typing
    // the result Int32 keeps both the subtraction and the fold from being read as System.Object
    // operands, which loses the operand width and the result type in the generator.
    private static bool PropagateBooleanMask(Instruction instruction, MethodAnalysisContext method)
    {
        if (instruction.Operands is not [LocalVariable { Type: null } destination, var left, var right])
            return false;

        var boolean = method.AppContext.SystemTypes.SystemBooleanType;
        var leftIsBoolean = IsBooleanValue(left, boolean);
        var rightIsBoolean = IsBooleanValue(right, boolean);
        if (!leftIsBoolean && !rightIsBoolean)
            return false;

        var other = leftIsBoolean ? right : left;
        var isMaskOperand = other switch
        {
            // An immediate that is not a boolean constant can only be a mask.
            Immediate { Value: >= int.MinValue and <= uint.MaxValue } immediate
                => (instruction.OpCode is OpCode.Add or OpCode.Subtract) || immediate.Value is not (0 or 1),
            // Arithmetic with a bool on either side is bool-to-int, and a mask combined with an
            // integer stays one; only the pure bool-against-bool logic keeps System.Boolean.
            _ => IntegerResultType(other, method)?.FullName is "System.Int32"
                 || ((instruction.OpCode is OpCode.Add or OpCode.Subtract) && IsBooleanValue(other, boolean)),
        };

        return isMaskOperand && SetTypeIfUnknown(destination, method.AppContext.SystemTypes.SystemInt32Type);
    }

    // `shl`/`shr`/`sar` and a general-purpose `imul` never produce a System.Object: nothing in C#
    // or IL2CPP shifts or multiplies a reference or a managed pointer. When no type reached the
    // destination through the fixpoint, the result is a 32-bit integer - or a 64-bit one when a
    // multiply's constant operand does not fit in 32 bits. A local whose storage also carries an
    // address is left alone, since its arithmetic may well be pointer arithmetic.
    private static bool DefaultIntegerResults(MethodAnalysisContext method)
    {
        var changed = false;
        HashSet<LocalVariable>? escapedLocals = null;

        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (instruction.OpCode is not (OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.ShiftRightUnsigned or OpCode.Multiply))
                continue;

            if (instruction.Operands is not [LocalVariable { Type: null } destination, var left, var right]
                || IsVectorLocal(destination)
                || FloatOperandType(left, method) != null || FloatOperandType(right, method) != null)
                continue;

            if ((escapedLocals ??= CollectEscapedLocals(method.ControlFlowGraph)).Contains(destination))
                continue;

            // A shift is bounded by its count's low five (or six) bits, so an unknown 32-bit source
            // stays 32-bit: the C# shift of an int discards the high count bits. Only a multiply
            // whose constant operand does not fit in 32 bits has to widen.
            var wide = instruction.OpCode == OpCode.Multiply && (IsWideConstant(left) || IsWideConstant(right));

            changed |= SetTypeIfUnknown(destination, wide
                ? method.AppContext.SystemTypes.SystemInt64Type
                : method.AppContext.SystemTypes.SystemInt32Type);
        }

        return changed;
    }

    private static bool IsWideConstant(IOperand operand) =>
        operand is Immediate { Value: < int.MinValue or > uint.MaxValue };

    private static TypeAnalysisContext? IntegerResultType(IOperand operand, MethodAnalysisContext method,
        bool nativeInteger = false)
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
            // A native int is a 64-bit integer to every operation that cannot apply to a pointer.
            "System.IntPtr" or "System.UIntPtr" when nativeInteger => method.AppContext.SystemTypes.SystemInt64Type,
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

    // A loop counter written as `object i = 0; ... i++` never types on its own: the phi waits for the
    // increment and the increment waits for the phi. When the whole component is a two-armed join whose
    // arms are constants or steps by a constant, and none of it is used as anything but a value, the
    // counter can only be an integer.
    private static bool PropagateIntegerStepper(MethodAnalysisContext method, Instruction phi,
        Dictionary<LocalVariable, Instruction> defs, HashSet<LocalVariable> escapedLocals)
    {
        // A loop-carried counter is a two-armed join (entry value and the back edge). A wider phi is
        // the merge of many paths, where the register may well have held several different things.
        if (phi.OpCode != OpCode.Phi || phi.Operands.Count != 3
            || phi.Operands[0] is not LocalVariable { Type: null } destination
            || IsVectorLocal(destination))
            return false;

        var component = new HashSet<LocalVariable>();
        var pending = new Stack<LocalVariable>();
        var wide = false;
        var sawConstant = false;
        pending.Push(destination);

        while (pending.TryPop(out var local))
        {
            if (!component.Add(local))
                continue;
            if (IsVectorLocal(local) || escapedLocals.Contains(local) || !defs.TryGetValue(local, out var definition))
                return false;

            switch (definition)
            {
                case { OpCode: OpCode.Phi } when definition.Operands.Count > 1:
                    for (var i = 1; i < definition.Operands.Count; i++)
                        if (!TryVisitStep(definition.Operands[i], pending, ref sawConstant, ref wide))
                            return false;
                    break;

                // Every step is by a constant. Adding two unknown values could just as well be
                // pointer arithmetic, which must not become managed integer arithmetic.
                case { OpCode: OpCode.Add or OpCode.Subtract, Operands: [_, var left, var right] }
                    when left is Immediate || right is Immediate:
                    if (!TryVisitStep(left, pending, ref sawConstant, ref wide)
                        || !TryVisitStep(right, pending, ref sawConstant, ref wide))
                        return false;
                    break;

                default:
                    return false;
            }
        }

        if (!sawConstant)
            return false;

        var type = wide
            ? method.AppContext.SystemTypes.SystemInt64Type
            : method.AppContext.SystemTypes.SystemInt32Type;

        // Only the join itself is typed; the arms reach it through the normal copy and arithmetic rules.
        return SetTypeIfUnknown(destination, type);
    }

    // One arm of a stepper: a constant, or another local whose own definition has to be a step too.
    private static bool TryVisitStep(IOperand operand, Stack<LocalVariable> pending, ref bool sawConstant, ref bool wide)
    {
        switch (operand)
        {
            case Immediate { Value: >= int.MinValue and <= uint.MaxValue }:
                sawConstant = true;
                return true;
            case Immediate:
                sawConstant = true;
                wide = true;
                return true;
            case LocalVariable { Type: null } local when !IsVectorLocal(local):
                pending.Push(local);
                return true;
            default:
                return false;
        }
    }

    // An ordered comparison has no meaning for a reference, so an integer sibling proves the untyped
    // operand is the other integer side. `==`/`!=` also test against zero for a null reference, so
    // there only a typed integer or a non-zero constant is evidence.
    private static bool PropagateComparisonOperands(MethodAnalysisContext method, Instruction instruction, bool ordered,
        Dictionary<LocalVariable, Instruction> defs, HashSet<LocalVariable> escapedLocals)
    {
        if (instruction.Operands is not [_, var left, var right])
            return false;

        var changed = TypeOperandFromComparison(left, right, ordered, method, defs, escapedLocals);
        return TypeOperandFromComparison(right, left, ordered, method, defs, escapedLocals) | changed;
    }

    private static bool TypeOperandFromComparison(IOperand candidate, IOperand sibling, bool ordered,
        MethodAnalysisContext method, Dictionary<LocalVariable, Instruction> defs, HashSet<LocalVariable> escapedLocals)
    {
        if (candidate is not LocalVariable { Type: null } local || IsVectorLocal(local)
            || escapedLocals.Contains(local) || IsAddressDerived(local, defs))
            return false;

        if (IntegerResultType(sibling, method) is { } integerType)
            return SetTypeIfUnknown(local, integerType);

        if (sibling is not Immediate immediate || !ordered && immediate.Value is 0 or < int.MinValue or > uint.MaxValue)
            return false;

        return SetTypeIfUnknown(local, immediate.Value is >= int.MinValue and <= uint.MaxValue
            ? method.AppContext.SystemTypes.SystemInt32Type
            : method.AppContext.SystemTypes.SystemInt64Type);
    }

    // A local that only exists as an address (`array + 48`, `base + index * 8`) is a pointer even while
    // its type is unknown; typing it as an integer would turn its arithmetic into managed arithmetic.
    private static bool IsAddressDerived(LocalVariable local, Dictionary<LocalVariable, Instruction> defs)
    {
        var visited = new HashSet<LocalVariable>();
        var pending = new Stack<LocalVariable>();
        pending.Push(local);

        while (pending.TryPop(out var current) && visited.Add(current))
        {
            if (!defs.TryGetValue(current, out var definition))
                continue;

            switch (definition)
            {
                case { OpCode: OpCode.Phi }:
                    foreach (var input in definition.Operands.Skip(1))
                        if (input is LocalVariable incoming)
                            pending.Push(incoming);
                    break;

                case { OpCode: OpCode.Move, Operands: [_, var source] }:
                    if (source is LocalVariable moved)
                        pending.Push(moved);
                    break;

                case { OpCode: OpCode.Add or OpCode.Subtract or OpCode.And or OpCode.Or, Operands: [_, var operand, ..] }:
                    if (IsAddressTyped(operand))
                        return true;
                    break;
            }
        }

        return false;
    }

    private static bool IsAddressTyped(IOperand operand) => operand switch
    {
        AddressOf => true,
        LocalVariable { Type: { } type } => !type.IsValueType || type is ByRefTypeAnalysisContext or PointerTypeAnalysisContext,
        _ => false,
    };

    // An indexed array access multiplies the index by the element stride, so the index is an Int32.
    private static bool PropagateArrayIndex(Instruction instruction, MethodAnalysisContext method)
    {
        var changed = false;
        foreach (var operand in instruction.Operands)
            if (operand is MemoryOperand { Scale: > 0, Base: LocalVariable { Type: SzArrayTypeAnalysisContext }, Index: LocalVariable { Type: null } index }
                && !IsVectorLocal(index))
                changed |= SetTypeIfUnknown(index, method.AppContext.SystemTypes.SystemInt32Type);

        return changed;
    }

    private static bool IsVectorLocal(IOperand? operand) => operand is LocalVariable local
        && (local.Register.Name.StartsWith("xmm", System.StringComparison.Ordinal)
            || local.Register.Name.StartsWith("ymm", System.StringComparison.Ordinal)
            || local.Register.Name.StartsWith("zmm", System.StringComparison.Ordinal));
}
