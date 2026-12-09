using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using LibCpp2IL.BinaryStructures;

namespace Cpp2IL.Core.Analysis;

public static partial class MetadataResolver
{
    internal static bool ResolveConditionalFieldLoads(MethodAnalysisContext method, bool inSsa)
    {
        var cfg = method.ControlFlowGraph!;
        var changed = false;
        HashSet<LocalVariable>? addressed = null;
        Dictionary<LocalVariable, Instruction>? definitions = null;
        foreach (var join in cfg.Blocks)
        {
            if (join.Predecessors.Count < 2
                || join.Predecessors.Any(predecessor => predecessor == join || !inSsa && predecessor.Successors.Count != 1)
                || inSsa && join.Instructions.FirstOrDefault()?.OpCode != OpCode.Phi)
                continue;

            // SSA lowering splits critical edges. Walk the straight-line,
            // side-effect-free prefix at the join, including unconditional jumps.
            var rewrittenLocals = new HashSet<Register>();
            var block = join;
            while (true)
            {
                var transparent = true;
                foreach (var instruction in block.Instructions.ToArray())
                {
                    var firstRead = instruction.OpCode switch
                    {
                        OpCode.Move when instruction.Destination is LocalVariable => 1,
                        OpCode.Call or OpCode.CallVoid when instruction.Operands[0] is MethodAnalysisContext
                            => instruction.OpCode == OpCode.Call ? 2 : 1,
                        OpCode.Return => 0,
                        _ when instruction.OpCode.IsComparison() => 1,
                        _ => instruction.Operands.Count,
                    };
                    for (var i = firstRead; i < instruction.Operands.Count; i++)
                    {
                        if (instruction.Operands[i] is MemoryOperand { Base: LocalVariable left, Index: LocalVariable right,
                                Scale: 1, Addend: 0 })
                        {
                            if (right.Type is { } rightType && LocalVariables.IsReferenceClass(rightType))
                                (left, right) = (right, left);
                            var array = left.Type is SzArrayTypeAnalysisContext ? left
                                : right.Type is SzArrayTypeAnalysisContext ? right : null;
                            if (!rewrittenLocals.Contains(left.Register) && !rewrittenLocals.Contains(right.Register))
                            {
                                addressed ??= cfg.Instructions.SelectMany(insn => insn.Operands.OfType<AddressOf>())
                                    .Select(address => address.Target).OfType<LocalVariable>().ToHashSet();
                                if (left.Type is { } owner && LocalVariables.IsReferenceClass(owner)
                                    && (right.Type == null || right.Type.Type.IsIl2CppPrimitive()))
                                {
                                    var phi = inSsa ? join.Instructions.FirstOrDefault(i => i.OpCode == OpCode.Phi && i.Destination == right) : null;
                                    if (phi != null)
                                        definitions ??= GetSsaDefinitions(cfg);
                                    if (!addressed.Contains(right) && (!inSsa || phi != null)
                                        && TrySelectField(method, join, left, right, phi, definitions) is { } selected)
                                    {
                                        instruction.SetOperand(i, selected);
                                        changed = true;
                                    }
                                }
                                else if (array != null)
                                {
                                    var cursor = ReferenceEquals(array, left) ? right : left;
                                    var phi = inSsa ? join.Instructions.FirstOrDefault(i => i.OpCode == OpCode.Phi && i.Destination == cursor) : null;
                                    if (phi != null)
                                        definitions ??= GetSsaDefinitions(cfg);
                                    if (!addressed.Contains(cursor) && (!inSsa || phi != null)
                                        && TrySelectArrayElement(method, join, (SzArrayTypeAnalysisContext)array.Type!, array, cursor,
                                            phi, definitions) is { } element)
                                    {
                                        instruction.SetOperand(i, element);
                                        changed = true;
                                    }
                                }
                            }
                            break;
                        }
                        if (instruction.Operands[i] is AddressOf or MemoryOperand or ArrayAccess or ArrayLength)
                            break;
                    }

                    if (instruction is not ({ OpCode: OpCode.Nop or OpCode.Jump or OpCode.Phi }
                        or { OpCode: OpCode.Move, Operands: [LocalVariable, LocalVariable or Immediate
                            or FieldReference { Local.IsThis: true, RootField.IsStatic: false, Chain.Count: 1 }] }))
                    {
                        // In SSA the receiver and the offset being selected are immutable values,
                        // so an unrelated array or field load between the join and the use cannot
                        // change what the field read yields. Only a call or a store can.
                        if (!inSsa || instruction.IsCall || instruction.OpCode is OpCode.IndirectCall or OpCode.Return or OpCode.Throw
                            || instruction.Destination is FieldReference or MemoryOperand)
                        {
                            transparent = false;
                            break;
                        }
                    }

                    if (instruction.Destination is LocalVariable written && (instruction.OpCode != OpCode.Phi || block != join))
                        rewrittenLocals.Add(written.Register);
                    if (instruction.ImplicitDefinition is { } implicitDefinition)
                        rewrittenLocals.Add(implicitDefinition);
                }

                if (!transparent || block.Successors is not [var successor]
                    || successor.Predecessors.Count != 1 || successor == cfg.ExitBlock || successor == block)
                    break;
                block = successor;
            }
        }
        return changed;
    }

    private static LocalVariable? TrySelectField(MethodAnalysisContext method, Block join, LocalVariable receiver,
        LocalVariable offset, Instruction? phi, Dictionary<LocalVariable, Instruction>? definitions)
    {
        if (join.Instructions.Any(instruction => instruction.OpCode == OpCode.Phi && instruction.Destination == receiver)
            || !TryCollectArmConstants(join, offset, phi, definitions, out var arms))
            return null;

        var sources = new List<(Block Predecessor, FieldReference Field)>();
        TypeAnalysisContext? type = null;
        foreach (var (predecessor, constant) in arms)
        {
            if (FindFieldChain(receiver.Type!, false, constant) is not { } chain
                || type != null && !IsSameType(type, chain[^1].FieldType))
                return null;

            type = chain[^1].FieldType;
            sources.Add((predecessor, new FieldReference(chain, receiver, (int)constant)));
        }

        var name = $"selectedField{method.Locals.Count}";
        var selected = new LocalVariable(name, new Register(null, name), type);
        method.Locals.Add(selected);
        if (phi != null)
        {
            // SSA lowering evaluates each source on its incoming edge, including
            // edges that must be split to avoid reading on the other branch.
            join.Instructions.Insert(join.Instructions.IndexOf(phi), new Instruction(-1, OpCode.Phi,
                [selected, .. sources.Select(source => (IOperand)source.Field)]));
            return selected;
        }

        foreach (var (predecessor, field) in sources)
        {
            var index = predecessor.Instructions.Count;
            if (index > 0 && !predecessor.Instructions[index - 1].IsFallThrough)
                index--;
            predecessor.Instructions.Insert(index, new Instruction(-1, OpCode.Move, selected, field));
        }
        return selected;
    }

    // A switch commonly selects an element of one array by storing a byte offset into a
    // temporary in every arm. The array stride turns each arm's constant into an element index.
    private static LocalVariable? TrySelectArrayElement(MethodAnalysisContext method, Block join,
        SzArrayTypeAnalysisContext arrayType, LocalVariable array, LocalVariable cursor, Instruction? phi,
        Dictionary<LocalVariable, Instruction>? definitions)
    {
        if (join.Instructions.Any(instruction => instruction.OpCode == OpCode.Phi && instruction.Destination == array)
            || !TryCollectArmConstants(join, cursor, phi, definitions, out var arms))
            return null;

        var pointerSize = method.AppContext.Binary.PointerSizeBytes;
        var elementType = arrayType.ElementType;
        var stride = !elementType.IsValueType ? pointerSize : GenericInstanceFieldLayout.ValueTypeSize(elementType, pointerSize);
        var dataOffset = 4L * pointerSize;
        if (stride <= 0)
            return null;

        var sources = new List<(Block Predecessor, long Index)>();
        foreach (var (predecessor, constant) in arms)
        {
            if (constant < dataOffset || (constant - dataOffset) % stride != 0 || (constant - dataOffset) / stride > int.MaxValue)
                return null;
            sources.Add((predecessor, (constant - dataOffset) / stride));
        }

        var name = $"selectedElement{method.Locals.Count}";
        var selected = new LocalVariable(name, new Register(null, name), elementType);
        method.Locals.Add(selected);
        if (phi != null)
        {
            join.Instructions.Insert(join.Instructions.IndexOf(phi), new Instruction(-1, OpCode.Phi,
                [selected, .. sources.Select(source => (IOperand)new ArrayAccess(array, new Immediate(source.Index)))]));
            return selected;
        }

        foreach (var (predecessor, index) in sources)
        {
            var position = predecessor.Instructions.Count;
            if (position > 0 && !predecessor.Instructions[position - 1].IsFallThrough)
                position--;
            predecessor.Instructions.Insert(position, new Instruction(-1, OpCode.Move, selected,
                new ArrayAccess(array, new Immediate(index))));
        }
        return selected;
    }

    // Every incoming arm of the selected value must be a distinct, statically known constant,
    // so the whole selection can be rewritten without changing what any path computes.
    private static bool TryCollectArmConstants(Block join, LocalVariable offset, Instruction? phi,
        Dictionary<LocalVariable, Instruction>? definitions, out List<(Block Predecessor, long Constant)> arms)
    {
        arms = [];
        if (phi != null && phi.Operands.Count != join.Predecessors.Count + 1)
            return false;

        for (var i = 0; i < join.Predecessors.Count; i++)
        {
            var predecessor = join.Predecessors[i];
            var input = phi?.Operands[i + 1] ?? offset;
            for (var depth = 0; input is LocalVariable local && depth < 8; depth++)
            {
                var definition = phi == null
                    ? predecessor.Instructions.LastOrDefault(insn => insn.Destination == local || insn.ImplicitDefinition == local.Register)
                    : definitions!.GetValueOrDefault(local);
                if (definition is not { OpCode: OpCode.Move, Operands: [LocalVariable written, var value] } || written != local
                    || phi == null && value is not Immediate)
                    return false;
                input = value;
            }
            if (input is not Immediate { Value: >= 0 and <= int.MaxValue } constant)
                return false;
            arms.Add((predecessor, constant.Value));
        }
        return true;
    }
}
