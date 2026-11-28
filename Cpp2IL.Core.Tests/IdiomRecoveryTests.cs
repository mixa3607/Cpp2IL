using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests;

public class IdiomRecoveryTests
{
    private ApplicationAnalysisContext _app = null!;

    [SetUp]
    public void SetUp()
    {
        Cpp2IlApi.ResetInternalState();
        _app = TestGameLoader.LoadSimple2022Game();
    }

    [TestCase(OpCode.CheckLess, OpCode.Not)]
    [TestCase(OpCode.CheckGreaterOrEqual, OpCode.Move)]
    [TestCase(OpCode.Xor, OpCode.Move)]
    [TestCase(OpCode.And, OpCode.Not)]
    [TestCase(OpCode.CheckEqual, OpCode.Move)]
    public void FindEntryRewritesOnlyWhenIndexDoesNotEscape(OpCode testOp, OpCode expected)
    {
        var types = _app.SystemTypes;
        var dictionary = _app.AllTypes.Single(t => t.FullName == "System.Collections.Generic.Dictionary`2");
        var findEntry = new ConcreteGenericMethodAnalysisContext(dictionary.Methods.Single(m => m.Name == "FindEntry"),
            [types.SystemStringType, types.SystemInt32Type], []);
        var index = Local("index", types.SystemInt32Type);
        var sign = Local("sign", types.SystemInt32Type);
        var result = Local("result", types.SystemBooleanType);
        var receiver = Local("dictionary", findEntry.DeclaringType);
        var call = new Instruction(0, OpCode.Call, findEntry, index, receiver, Str("key"), Imm(0));
        var shift = new Instruction(1, OpCode.ShiftRight, sign, index, Imm(31));
        var shifted = testOp is OpCode.Xor or OpCode.And or OpCode.CheckEqual;
        var check = new Instruction(2, testOp, result, shifted ? sign : index, Imm(testOp is OpCode.Xor or OpCode.And ? 1 : 0));
        var lookup = new Instruction(3, OpCode.Move, Local("value"), new MemoryOperand(receiver, index, scale: 8));
        var caller = Caller(types.SystemBooleanType, shifted
            ? [call, shift, check, lookup, new Instruction(4, OpCode.Return, result)]
            : [call, check, lookup, new Instruction(4, OpCode.Return, result)]);

        CollectionIdiomRecovery.Run(caller);
        Assert.That(call.Operands[0], Is.SameAs(findEntry));

        lookup.OpCode = OpCode.Nop;
        lookup.SetOperands();
        CollectionIdiomRecovery.Run(caller);

        var contains = (ConcreteGenericMethodAnalysisContext)call.Operands[0];
        Assert.That(contains.Name, Is.EqualTo("ContainsKey"));
        Assert.That(contains.TypeGenericParameters, Is.EqualTo(findEntry.TypeGenericParameters));
        Assert.That(call.Operands.Count, Is.EqualTo(4));
        Assert.That(index.Type, Is.SameAs(types.SystemBooleanType));
        Assert.That(check.OpCode, Is.EqualTo(expected));
        Assert.That(check.Operands[1], Is.SameAs(index));
        if (shifted)
            Assert.That(shift.OpCode, Is.EqualTo(OpCode.Nop));
    }

    [TestCase(2, false)]
    [TestCase(2, true)]
    [TestCase(1, false)]
    public void StringEqualityRequiresFullUtf16LengthAndPreservesPhiValues(int width, bool conflictingPhi)
    {
        var types = _app.SystemTypes;
        var spanHelpers = _app.AllTypes.Single(t => t.FullName == "System.SpanHelpers");
        var sequenceEqual = spanHelpers.Methods.First(m => m.Name == "SequenceEqual" && m.Parameters.Count == 3 && m.GenericParameters.Count == 0);
        var text = Local("text", types.SystemObjectType);
        var length = Local("length", types.SystemInt32Type);
        var bytes = Local("bytes", types.SystemInt64Type);
        var leftChars = Local("leftChars");
        var rightChars = Local("rightChars");
        var result = Local("matches", types.SystemBooleanType);
        var exitValue = Local("exitValue", types.SystemBooleanType);
        var literal = Str("case");
        var call = new Instruction(1, OpCode.Call, sequenceEqual, result, leftChars, rightChars, bytes, Imm(0));
        var success = MakeBlock(new Instruction(0, OpCode.Return, Imm(1)));
        var phi = new Instruction(0, OpCode.Phi, exitValue, Imm(0), Imm(0), Imm(conflictingPhi ? 1 : 0));
        var failure = MakeBlock(phi, new Instruction(1, OpCode.Return, exitValue));
        var contents = MakeBlock(
            new Instruction(0, OpCode.Multiply, bytes, length, Imm(width)),
            new Instruction(0, OpCode.Add, leftChars, text, Imm(20)),
            new Instruction(0, OpCode.Add, rightChars, literal, Imm(20)),
            call, new Instruction(2, OpCode.ConditionalJump, success, result));
        var lengthMatches = Local("lengthMatches", types.SystemBooleanType);
        var lengthGuard = MakeBlock(
            new Instruction(0, OpCode.Move, length, new MemoryOperand(text, addend: 16)),
            new Instruction(0, OpCode.CheckEqual, lengthMatches, length, Imm(4)),
            new Instruction(1, OpCode.ConditionalJump, contents, lengthMatches));
        var isNull = Local("isNull", types.SystemBooleanType);
        var nullGuard = MakeBlock(new Instruction(0, OpCode.CheckEqual, isNull, text, Imm(0)),
            new Instruction(1, OpCode.ConditionalJump, failure, isNull));
        var caller = Caller(types.SystemBooleanType, []);
        var cfg = caller.ControlFlowGraph!;
        cfg.Blocks.AddRange([nullGuard, lengthGuard, contents, success, failure]);
        Link(cfg.EntryBlock, nullGuard);
        Link(nullGuard, lengthGuard, failure);
        Link(lengthGuard, contents, failure);
        Link(contents, failure, success);
        Link(success, cfg.ExitBlock);
        Link(failure, cfg.ExitBlock);

        StringIdiomRecovery.Run(caller);

        if (width == 1)
        {
            Assert.That(call.Operands[0], Is.SameAs(sequenceEqual));
            Assert.That(phi.Operands.Count, Is.EqualTo(4));
        }
        else
        {
            var recovered = cfg.Instructions.Single(i => i.OpCode == OpCode.Call);
            Assert.That(((MethodAnalysisContext)recovered.Operands[0]).Name, Is.EqualTo("op_Equality"));
            Assert.That(cfg.Instructions.Single(i => i.OpCode == OpCode.IsInst).Operands[2], Is.SameAs(text));
            Assert.That(phi.Operands.Count, Is.EqualTo(conflictingPhi ? 4 : 2));
            Assert.That(cfg.Blocks.Contains(contents), Is.EqualTo(conflictingPhi));
            Assert.That(failure.Predecessors.Count, Is.EqualTo(phi.Operands.Count - 1));
            Assert.That(text.Type, Is.SameAs(types.SystemObjectType));
        }
    }

    [TestCase(false, 2)]
    [TestCase(true, 2)]
    [TestCase(false, 4)]
    public void HashLoopUsesAssemblyHelperAndHelperUsesManagedStringAccessors(bool insideHelper, int stride)
    {
        var types = _app.SystemTypes;
        var assembly = _app.InjectAssembly("StringHashFixture");
        var holder = assembly.InjectType("", "<PrivateImplementationDetails>", types.SystemObjectType, TypeAttributes.NotPublic);
        var helper = new InjectedMethodAnalysisContext(holder, "ComputeStringHash", types.SystemUInt32Type,
            MethodAttributes.Assembly | MethodAttributes.Static, [types.SystemStringType]);
        holder.Methods.Add(helper);
        var caller = insideHelper ? helper :
            new InjectedMethodAnalysisContext(holder, "Caller", types.SystemUInt32Type, MethodAttributes.Static, []);
        var cfg = new ISILControlFlowGraph([]);
        caller.ControlFlowGraph = cfg;

        var text = Local("text", types.SystemStringType);
        var count = Local("count", types.SystemInt32Type);
        var cursor = Local("cursor");
        var initialCursor = Local("initialCursor");
        var nextCursor = Local("nextCursor");
        var hash = Local("hash", types.SystemUInt32Type);
        var nextHash = Local("nextHash");
        var index = Local("index");
        var nextIndex = Local("nextIndex");
        var character = Local("character");
        var xor = Local("xor");
        var condition = Local("condition", types.SystemBooleanType);
        var boundsCondition = Local("boundsCondition", types.SystemBooleanType);
        var isNull = Local("isNull", types.SystemBooleanType);

        var throwHelper = _app.AllTypes.Single(t => t.FullName == "System.ThrowHelper").Methods
            .Single(m => m.Name == "ThrowIndexOutOfRangeException" && m.Parameters.Count == 0);
        var fastReturn = MakeBlock(new Instruction(0, OpCode.Return, Imm(0)));
        var done = MakeBlock(new Instruction(0, OpCode.Return, hash));
        var error = MakeBlock(new Instruction(0, OpCode.CallVoid, throwHelper, Imm(0)));
        var guard = MakeBlock(new Instruction(0, OpCode.CheckEqual, isNull, text, Imm(0)),
            new Instruction(1, OpCode.ConditionalJump, fastReturn, isNull));
        var preheader = MakeBlock(new Instruction(0, OpCode.Move, count, new MemoryOperand(text, addend: 16)),
            new Instruction(1, OpCode.Add, initialCursor, text, Imm(20)));
        var header = MakeBlock(
            new Instruction(-1, OpCode.Phi, index, Imm(0), nextIndex),
            new Instruction(-1, OpCode.Phi, cursor, initialCursor, nextCursor),
            new Instruction(-1, OpCode.Phi, hash, Imm(2166136261L), nextHash),
            new Instruction(0, OpCode.CheckGreaterOrEqual, condition, index, count),
            new Instruction(1, OpCode.ConditionalJump, done, condition));
        var bounds = MakeBlock(new Instruction(0, OpCode.CheckGreaterOrEqual, boundsCondition, index, count),
            new Instruction(1, OpCode.ConditionalJump, error, boundsCondition));
        var body = MakeBlock(new Instruction(0, OpCode.Move, character, new MemoryOperand(cursor)),
            new Instruction(1, OpCode.Xor, xor, character, hash),
            new Instruction(2, OpCode.Multiply, nextHash, xor, Imm(16777619)),
            new Instruction(3, OpCode.Add, nextIndex, index, Imm(1)),
            new Instruction(4, OpCode.Add, nextCursor, cursor, Imm(stride)),
            new Instruction(5, OpCode.Jump, header));

        cfg.Blocks.AddRange([guard, preheader, header, bounds, body, done, fastReturn, error]);
        Link(cfg.EntryBlock, guard);
        Link(guard, preheader, fastReturn);
        Link(preheader, header);
        Link(header, bounds, done);
        Link(bounds, body, error);
        Link(body, header);
        Link(done, cfg.ExitBlock);
        Link(fastReturn, cfg.ExitBlock);
        Link(error, cfg.ExitBlock);

        StringIdiomRecovery.Run(caller);

        if (stride != 2)
        {
            Assert.That(cfg.Blocks, Does.Contain(bounds));
            Assert.That(cfg.Instructions.Any(i => i.OpCode == OpCode.Call), Is.False);
        }
        else if (insideHelper)
        {
            Assert.That(cfg.Blocks, Does.Not.Contain(bounds));
            Assert.That(cfg.Instructions.Where(i => i.OpCode == OpCode.Call)
                .Select(i => ((MethodAnalysisContext)i.Operands[0]).Name), Is.EquivalentTo(new[] { "get_Length", "get_Chars" }));
            Assert.That(cfg.Instructions.Any(i => i.Operands.Any(o => o is MemoryOperand)), Is.False);
        }
        else
        {
            Assert.That(cfg.Blocks, Does.Not.Contain(body));
            var call = cfg.Instructions.Single(i => i.OpCode == OpCode.Call);
            Assert.That(call.Operands[0], Is.SameAs(helper));
            Assert.That(call.Destination, Is.SameAs(hash));
        }
    }

    private static Block MakeBlock(params Instruction[] instructions)
    {
        var block = new Block { Instructions = [.. instructions] };
        block.CalculateBlockType();
        return block;
    }

    private static void Link(Block from, params Block[] targets)
    {
        from.Successors.AddRange(targets);
        foreach (var target in targets)
            target.Predecessors.Add(from);
    }

    private MethodAnalysisContext Caller(TypeAnalysisContext returnType, List<Instruction> instructions) =>
        new InjectedMethodAnalysisContext(_app.SystemTypes.SystemObjectType, "Caller", returnType, MethodAttributes.Public | MethodAttributes.Static, [])
        {
            ControlFlowGraph = new ISILControlFlowGraph(instructions),
        };

    private static LocalVariable Local(string name, TypeAnalysisContext? type = null) => new(name, new Register(null, name), type);
}
