using System;
using System.Collections.Generic;
using System.Linq;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Iced.Intel;
using Instruction = Cpp2IL.Core.ISIL.Instruction;
using Register = Cpp2IL.Core.ISIL.Register;
using ReflectionMethodAttributes = System.Reflection.MethodAttributes;

namespace Cpp2IL.Core.Tests;

/// <summary>
/// Integer NEG has to publish the carry flag, SSE min/max must not touch EFLAGS at all, a packed
/// sign flip is a negation rather than an integer xor, resolved metadata handles are never null,
/// and an allocation whose constructor was inlined still has to produce an instance.
/// </summary>
public class BugFixFlagsIcallsAndNewobjTests
{
    [TestCase(5, -5, 1, 0, 1)] // neg sets CF when the source is non-zero
    [TestCase(1, -1, 1, 0, 1)]
    [TestCase(0, 0, 0, 1, 0)] // ...and clears it only for zero
    public void NegationPublishesTheBorrowInTheCarryFlag(int input, int result, int carry, int zero, int sign)
    {
        var registers = new Dictionary<string, double> { ["rax"] = input };
        Evaluate(Lift("f7d8"), registers); // neg eax

        using (Assert.EnterMultipleScope())
        {
            Assert.That(registers["rax"], Is.EqualTo(result));
            Assert.That(registers["CF"], Is.EqualTo(carry), "CF is the borrow NEG produces");
            Assert.That(registers["ZF"], Is.EqualTo(zero));
            Assert.That(registers["SF"], Is.EqualTo(sign));
        }
    }

    [Test]
    public void CarryBranchAfterNegationReadsTheNegatedOperand()
    {
        // cmp ecx, 3; neg ecx; jb. The branch must test the negation's borrow, not the compare
        // that happened first - a stale CF is what turned `bool ? n : 0` into a pointer check.
        var graph = StraightLineGraph("83f903", "f7d9", "7200");
        var branch = graph.Instructions.Single(instruction => instruction.OpCode == OpCode.ConditionalJump);
        var definition = DefinitionOf(graph, (LocalVariable)branch.Operands[1])!;

        using (Assert.EnterMultipleScope())
        {
            Assert.That(definition.OpCode, Is.EqualTo(OpCode.CheckNotEqual));
            Assert.That(((LocalVariable)definition.Operands[1]).Register.Name, Is.EqualTo("NEG_SRC"));
            Assert.That(definition.Operands[2], Is.EqualTo(new Immediate(0)));
        }
    }

    [Test]
    public void AboveOrEqualAfterNegationIsTheZeroTest()
    {
        var graph = StraightLineGraph("83f903", "f7d9", "7300");
        var branch = graph.Instructions.Single(instruction => instruction.OpCode == OpCode.ConditionalJump);
        var definition = DefinitionOf(graph, (LocalVariable)branch.Operands[1])!;

        using (Assert.EnterMultipleScope())
        {
            Assert.That(definition.OpCode, Is.EqualTo(OpCode.CheckEqual));
            Assert.That(((LocalVariable)definition.Operands[1]).Register.Name, Is.EqualTo("NEG_SRC"));
            Assert.That(definition.Operands[2], Is.EqualTo(new Immediate(0)));
        }
    }

    [TestCase("f30f5fc1", 2d, 5d, 5d)] // maxss xmm0, xmm1
    [TestCase("f30f5fc1", 5d, 2d, 5d)]
    [TestCase("f30f5dc1", 2d, 5d, 2d)] // minss xmm0, xmm1
    [TestCase("f30f5dc1", 5d, 2d, 2d)]
    [TestCase("c5f25fc0", 2d, 5d, 5d)] // vmaxss xmm0, xmm1, xmm0
    [TestCase("c5f25fc0", 5d, 2d, 5d)]
    public void ScalarMinMaxChoosesTheWinningOperand(string bytes, double left, double right, double expected)
    {
        var registers = new Dictionary<string, double> { ["xmm0"] = left, ["xmm1"] = right };
        Assert.That(Interpret(Lift(bytes), registers), Is.EqualTo(expected));
    }

    [TestCase("f30f5fc1")] // maxss
    [TestCase("f30f5dc1")] // minss
    [TestCase("c5f25fc0")] // vmaxss with the destination as its second source
    public void ScalarMinMaxNeverTouchesTheIntegerFlags(string bytes)
    {
        var instructions = Lift(bytes);
        using (Assert.EnterMultipleScope())
        {
            Assert.That(MentionsFlag(instructions), Is.False, "min/max leave EFLAGS untouched");
            var comparison = instructions.Single(instruction => instruction.OpCode is OpCode.CheckGreater or OpCode.CheckLess);
            var branch = instructions.Single(instruction => instruction.OpCode == OpCode.ConditionalJump);
            Assert.That(branch.Operands[1], Is.TypeOf<Register>(), "the branch condition is the comparison result, not a flag");
            Assert.That(comparison.Operands[0], Is.EqualTo(branch.Operands[1]));
        }
    }

    [Test]
    public void AliasedVexMaxReadsBothSourcesBeforeWritingTheDestination()
    {
        // vmaxss xmm0, xmm1, xmm0: the destination is also the second source, so it is copied out
        // before the destination move can overwrite it.
        var instructions = Lift("c5f25fc0");
        var scratch = instructions.Single(instruction => instruction.OpCode == OpCode.Move
                                                         && instruction.Operands[0].ToString() == "SRC2");
        var comparison = instructions.Single(instruction => instruction.OpCode == OpCode.CheckGreater);
        var aliasedStore = instructions.First(instruction => instruction.OpCode == OpCode.Move
                                                              && instruction.Operands[0].ToString() == "xmm0");

        using (Assert.EnterMultipleScope())
        {
            Assert.That(scratch.Operands[1].ToString(), Is.EqualTo("xmm0"));
            Assert.That(comparison.Operands[1].ToString(), Is.EqualTo("xmm1"));
            Assert.That(comparison.Operands[2].ToString(), Is.EqualTo("SRC2"));
            Assert.That(instructions.IndexOf(scratch), Is.LessThan(instructions.IndexOf(aliasedStore)));
        }
    }

    [TestCase(-0f)]
    public void PackedSignFlipBecomesAFloatNegation(float negativeZero)
    {
        var method = NewMethod(out _, out var single);
        var destination = Local("negated", single);
        var source = Local("value", single);
        var xor = new Instruction(0, OpCode.Xor, destination, source, new FloatLiteral(negativeZero));
        method.ControlFlowGraph = new ISILControlFlowGraph([xor, new Instruction(1, OpCode.Return, destination)]);

        Assert.That(ConstantFolder.Run(method), Is.True);

        using (Assert.EnterMultipleScope())
        {
            Assert.That(xor.OpCode, Is.EqualTo(OpCode.Negate));
            Assert.That(xor.Operands, Is.EqualTo(new IOperand[] { destination, source }));
            Assert.That(xor.ResultTypeHint?.FullName, Is.EqualTo("System.Single"));
        }
    }

    [Test]
    public void PackedSignFlipOfADoubleIsANegationToo()
    {
        var method = NewMethod(out _, out _);
        var doubleType = method.AppContext.SystemTypes.SystemDoubleType;
        var destination = Local("negated", doubleType);
        var source = Local("value", doubleType);
        var xor = new Instruction(0, OpCode.Xor, destination, new DoubleLiteral(-0d), source);
        method.ControlFlowGraph = new ISILControlFlowGraph([xor, new Instruction(1, OpCode.Return, destination)]);

        Assert.That(ConstantFolder.Run(method), Is.True);

        using (Assert.EnterMultipleScope())
        {
            Assert.That(xor.OpCode, Is.EqualTo(OpCode.Negate));
            Assert.That(xor.Operands, Is.EqualTo(new IOperand[] { destination, source }));
            Assert.That(xor.ResultTypeHint?.FullName, Is.EqualTo("System.Double"));
        }
    }

    [Test]
    public void XorWithPositiveZeroIsACopy()
    {
        var method = NewMethod(out _, out var single);
        var destination = Local("copy", single);
        var source = Local("value", single);
        var xor = new Instruction(0, OpCode.Xor, destination, source, new FloatLiteral(0f));
        method.ControlFlowGraph = new ISILControlFlowGraph([xor, new Instruction(1, OpCode.Return, destination)]);

        Assert.That(ConstantFolder.Run(method), Is.True);

        using (Assert.EnterMultipleScope())
        {
            Assert.That(xor.OpCode, Is.EqualTo(OpCode.Move));
            Assert.That(xor.Operands, Is.EqualTo(new IOperand[] { destination, source }));
        }
    }

    [Test]
    public void ResolvedMethodHandleComparedWithZeroIsAlwaysNonNull()
    {
        var method = NewMethod(out var app, out var boolean);
        var handle = new RuntimeMethodInfoAnalysisContext(method, app.SystemTypes.SystemObjectType.DeclaringAssembly);
        var result = Local("isNull", boolean);

        var equal = new Instruction(0, OpCode.CheckEqual, result, handle, new Immediate(0));
        var notEqual = new Instruction(1, OpCode.CheckNotEqual, Local("notNull", boolean), new Immediate(0), handle);
        method.ControlFlowGraph = new ISILControlFlowGraph([equal, notEqual, new Instruction(2, OpCode.Return, result)]);

        Assert.That(ConstantFolder.Run(method), Is.True);

        using (Assert.EnterMultipleScope())
        {
            Assert.That(equal.OpCode, Is.EqualTo(OpCode.Move));
            Assert.That(equal.Operands[1], Is.EqualTo(new Immediate(0)));
            Assert.That(notEqual.OpCode, Is.EqualTo(OpCode.Move));
            Assert.That(notEqual.Operands[1], Is.EqualTo(new Immediate(1)));
        }
    }

    [Test]
    public void HandleCopiedIntoALocalStillComparesAsNonNull()
    {
        var method = NewMethod(out var app, out var boolean);
        var handle = new RuntimeMethodInfoAnalysisContext(method, app.SystemTypes.SystemObjectType.DeclaringAssembly);
        var copy = Local("handle");
        var result = Local("notNull", boolean);
        method.Locals = [copy];

        var move = new Instruction(0, OpCode.Move, copy, handle);
        var compare = new Instruction(1, OpCode.CheckNotEqual, result, copy, new Immediate(0));
        method.ControlFlowGraph = new ISILControlFlowGraph([move, compare, new Instruction(2, OpCode.Return, result)]);

        Assert.That(ConstantFolder.Run(method), Is.True);

        using (Assert.EnterMultipleScope())
        {
            Assert.That(compare.OpCode, Is.EqualTo(OpCode.Move));
            Assert.That(compare.Operands[1], Is.EqualTo(new Immediate(1)));
        }
    }

    [Test]
    public void AllocatingATypeWithAParameterlessConstructorEmitsNewobj()
    {
        var il = GenerateAllocation((app, module) =>
            new RuntimeClassTypeAnalysisContext(WithAsmResolverType(module, app.SystemTypes.SystemObjectType, "Object"),
                app.SystemTypes.SystemObjectType.DeclaringAssembly));

        Assert.That(il.Any(instruction => instruction.OpCode == CilOpCodes.Newobj), Is.True,
            "a runtime class handle still names a type that can be constructed");
    }

    [Test]
    public void AllocatingATypeWithoutAParameterlessConstructorEmitsAnUninitializedInstance()
    {
        var il = GenerateAllocation((app, module) =>
        {
            var type = app.SystemTypes.SystemObjectType.DeclaringAssembly.GetTypeByFullName("System.MulticastDelegate")!;
            return WithAsmResolverType(module, type, "MulticastDelegate");
        });

        using (Assert.EnterMultipleScope())
        {
            Assert.That(il.Any(instruction => instruction.OpCode == CilOpCodes.Ldtoken), Is.True);
            Assert.That(il.Any(instruction => instruction.OpCode == CilOpCodes.Call
                                              && instruction.Operand?.ToString()?.Contains("GetUninitializedObject") == true), Is.True);
            Assert.That(il.Any(instruction => instruction.OpCode == CilOpCodes.Castclass), Is.True);
            Assert.That(il.Any(instruction => instruction.OpCode == CilOpCodes.Ldnull), Is.False,
                "an allocation must not silently become null");
        }
    }

    [Test]
    public void UnresolvedAllocationIsReportedInsteadOfSilentlyBecomingNull()
    {
        var il = GenerateAllocation((_, _) => new Immediate(0));

        using (Assert.EnterMultipleScope())
        {
            Assert.That(il.Any(instruction => instruction.OpCode == CilOpCodes.Ldstr
                                              && instruction.Operand?.ToString()?.Contains("Unresolved Newobj") == true), Is.True);
            Assert.That(il.Any(instruction => instruction.OpCode == CilOpCodes.Ldnull), Is.True);
        }
    }

    // Give a type context the AsmResolver definition the IL writer needs, with its instance
    // constructors written out so the generator can name one.
    private static TypeAnalysisContext WithAsmResolverType(ModuleDefinition module, TypeAnalysisContext type, string name)
    {
        var typeDefinition = new TypeDefinition("System", name, TypeAttributes.Class | TypeAttributes.Public);
        module.TopLevelTypes.Add(typeDefinition);
        type.PutExtraData("AsmResolverType", typeDefinition);

        foreach (var constructor in type.Methods.Where(method => method is { Name: ".ctor", IsStatic: false }))
        {
            var definition = new MethodDefinition(constructor.Name,
                MethodAttributes.Public | MethodAttributes.HideBySig,
                MethodSignature.CreateInstance(module.CorLibTypeFactory.Void));
            typeDefinition.Methods.Add(definition);
            constructor.PutExtraData("AsmResolverMethod", definition);
        }

        return type;
    }

    private static CilInstructionCollection GenerateAllocation(Func<ApplicationAnalysisContext, ModuleDefinition, IOperand> typeOperand)
    {
        Cpp2IlApi.ResetInternalState();
        var app = TestGameLoader.LoadSimple2019Game();
        var systemObject = app.SystemTypes.SystemObjectType;
        var systemVoid = app.SystemTypes.SystemVoidType;

        var module = new ModuleDefinition("Test.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        var method = new InjectedMethodAnalysisContext(systemObject, "Allocate", systemVoid,
            ReflectionMethodAttributes.Public | ReflectionMethodAttributes.Static, []);
        var allocated = new LocalVariable("instance", new Register(null, "x"));
        var newobj = new Instruction(0, OpCode.Newobj, allocated, typeOperand(app, module));

        method.ControlFlowGraph = new ISILControlFlowGraph([newobj, new Instruction(1, OpCode.Return)]);
        method.Locals = [allocated];
        method.ParameterLocals = [];
        method.AnalysisWarnings = [];

        var typeDefinition = new TypeDefinition("Cpp2IL.Core.Tests", "AllocationTestType",
            TypeAttributes.Class | TypeAttributes.Public);
        module.TopLevelTypes.Add(typeDefinition);

        var definition = new MethodDefinition("Allocate", MethodAttributes.Public | MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Void));
        typeDefinition.Methods.Add(definition);

        IlGenerator.GenerateIl(method, definition);
        return definition.CilMethodBody!.Instructions;
    }

    private static Instruction? DefinitionOf(ISILControlFlowGraph graph, LocalVariable local)
    {
        foreach (var instruction in graph.Instructions)
            if (ReferenceEquals(instruction.Destination, local))
                return instruction;

        return null;
    }

    private static bool MentionsFlag(IEnumerable<Instruction> instructions) =>
        instructions.SelectMany(instruction => instruction.Operands)
            .Any(operand => operand is Register register && register.Name is "ZF" or "SF" or "CF" or "OF" or "PF");

    /// <summary>
    /// Lifts each machine-code fragment, joins them into one straight-line block whose branches all
    /// target a trailing return, and runs the passes a real method sees before recovery.
    /// </summary>
    private static ISILControlFlowGraph StraightLineGraph(params string[] fragments)
    {
        var instructions = new List<Instruction>();
        foreach (var fragment in fragments)
            instructions.AddRange(Lift(fragment));

        var exit = new Instruction(instructions.Count, OpCode.Return);
        instructions.Add(exit);
        foreach (var jump in instructions.Where(instruction => instruction.OpCode == OpCode.ConditionalJump))
            jump.SetOperand(0, exit);

        var graph = new ISILControlFlowGraph(instructions);
        SsaForm.Build(graph, new DominatorInfo(graph));

        // Mirror LocalVariables.CreateAll: one local per SSA register version.
        var locals = new Dictionary<Register, LocalVariable>();
        foreach (var instruction in graph.Instructions)
            for (var i = 0; i < instruction.Operands.Count; i++)
                if (instruction.Operands[i] is Register register)
                {
                    if (!locals.TryGetValue(register, out var local))
                        locals[register] = local = new LocalVariable(register.Name, register);
                    instruction.SetOperand(i, local);
                }

        FlagConditionRecovery.Run(graph);
        return graph;
    }

    private sealed class SyntheticMethod(ApplicationAnalysisContext app, TypeAnalysisContext returnType) : MethodAnalysisContext(app)
    {
        public override ulong UnderlyingPointer => 0x1000;
        public override TypeAnalysisContext DefaultReturnType => returnType;
    }

    private static SyntheticMethod NewMethod(out ApplicationAnalysisContext app, out TypeAnalysisContext boolean)
    {
        Cpp2IlApi.ResetInternalState();
        app = TestGameLoader.LoadSimple2019Game();
        boolean = app.SystemTypes.SystemBooleanType;
        return new SyntheticMethod(app, app.SystemTypes.SystemVoidType)
        {
            Locals = [],
            ParameterLocals = [],
        };
    }

    private static LocalVariable Local(string name, TypeAnalysisContext? type = null) =>
        new(name, new Register(null, name), type);

    private static List<Instruction> Lift(string bytes)
    {
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(Convert.FromHexString(bytes)));
        return new X86InstructionSet().GetIsilFromInstruction(decoder.Decode());
    }

    // The final value the lifted fragment leaves in xmm0, executing the "branch skips the next
    // instruction" shape the min/max lift produces.
    private static double Interpret(List<Instruction> instructions, Dictionary<string, double> registers)
    {
        double Read(IOperand operand) => operand switch
        {
            Register register => registers.TryGetValue(register.Name, out var value) ? value : 0,
            Immediate immediate => immediate.Value,
            _ => throw new ArgumentException($"Unexpected operand: {operand}"),
        };

        for (var i = 0; i < instructions.Count; i++)
        {
            var instruction = instructions[i];

            if (instruction.OpCode == OpCode.ConditionalJump)
            {
                if (Read(instruction.Operands[1]) != 0)
                    i++;
                continue;
            }

            if (instruction.OpCode is OpCode.Nop or OpCode.Return)
                continue;

            if (instruction.Operands[0] is not Register destination)
                throw new ArgumentException($"Unexpected instruction: {instruction}");

            var left = Read(instruction.Operands[1]);
            var right = instruction.Operands.Count > 2 ? Read(instruction.Operands[2]) : 0;
            registers[destination.Name] = instruction.OpCode switch
            {
                OpCode.Move => left,
                OpCode.Negate => -left,
                OpCode.CheckGreater => left > right ? 1 : 0,
                OpCode.CheckLess => left < right ? 1 : 0,
                _ => throw new ArgumentException($"Unexpected opcode: {instruction.OpCode}"),
            };
        }

        return registers["xmm0"];
    }

    private static void Evaluate(IEnumerable<Instruction> instructions, Dictionary<string, double> registers)
    {
        double Read(IOperand operand) => operand switch
        {
            Register register => registers.TryGetValue(register.Name, out var value) ? value : 0,
            Immediate immediate => immediate.Value,
            _ => throw new ArgumentException($"Unexpected operand: {operand}"),
        };

        foreach (var instruction in instructions)
        {
            if (instruction.OpCode == OpCode.ConditionalJump)
                return;

            if (instruction.Operands[0] is not Register destination)
                continue;

            var left = Read(instruction.Operands[1]);
            var right = instruction.Operands.Count > 2 ? Read(instruction.Operands[2]) : 0;
            registers[destination.Name] = instruction.OpCode switch
            {
                OpCode.Move => left,
                OpCode.Negate => -left,
                OpCode.CheckEqual => left == right ? 1 : 0,
                OpCode.CheckNotEqual => left != right ? 1 : 0,
                OpCode.CheckLess => left < right ? 1 : 0,
                OpCode.Subtract => left - right,
                OpCode.And => (long)left & (long)right,
                OpCode.Xor => (long)left ^ (long)right,
                _ => 0,
            };
        }
    }
}
