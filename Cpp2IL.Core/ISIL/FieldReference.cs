using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.ISIL;

public class FieldReference(IReadOnlyList<FieldAnalysisContext> chain, LocalVariable local, int offset) : IOperand
{
    public FieldReference(FieldAnalysisContext field, LocalVariable local, int offset)
        : this([field], local, offset) { }

    public IReadOnlyList<FieldAnalysisContext> Chain { get; } = chain;
    public FieldAnalysisContext RootField => Chain[0];
    public FieldAnalysisContext Field => Chain[^1];
    public LocalVariable Local = local;
    public int Offset = offset;

    public override string ToString() => $"{Local.Name}.{string.Join(".", Chain.Select(field => field.Name))} ({Field.FieldType.FullName})";
}
