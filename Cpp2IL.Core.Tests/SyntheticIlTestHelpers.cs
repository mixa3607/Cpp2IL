using System;
using System.Collections.Generic;
using System.Linq;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils.AsmResolver;
using LibCpp2IL.BinaryStructures;
using AsmMethodAttributes = AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes;
using AsmTypeAttributes = AsmResolver.PE.DotNet.Metadata.Tables.TypeAttributes;
using ReflectionMethodAttributes = System.Reflection.MethodAttributes;
using ReflectionParameterAttributes = System.Reflection.ParameterAttributes;
using ReflectionTypeAttributes = System.Reflection.TypeAttributes;

namespace Cpp2IL.Core.Tests;

internal static class SyntheticIlTestHelpers
{
    internal sealed class SyntheticMethod(ApplicationAnalysisContext app) : MethodAnalysisContext(app)
    {
        public override ulong UnderlyingPointer => 0x1000;
        public override TypeAnalysisContext DefaultReturnType => AppContext.SystemTypes.SystemVoidType;
    }

    internal static List<Instruction> LiftMethod(ApplicationAnalysisContext app, string hexBytes)
    {
        var method = new SyntheticMethod(app) { RawBytes = new BinarySlice(Convert.FromHexString(hexBytes + "c3")) };
        return new X86InstructionSet().GetIsilFromMethod(method);
    }

    internal static TypeAnalysisContext FindType(ApplicationAnalysisContext app, string name)
        => app.Assemblies.Select(a => a.GetTypeByFullName(name)).First(t => t != null)!;

    internal static LocalVariable Local(string name, TypeAnalysisContext? type = null) =>
        new(name, new Register(null, name), type);

    internal static LocalVariable Local(string name, Register register, TypeAnalysisContext? type = null) =>
        new(name, register, type);

    internal static InjectedMethodAnalysisContext Method(ApplicationAnalysisContext app, List<Instruction> instructions, params LocalVariable[] locals) =>
        new(app.SystemTypes.SystemObjectType, "Test", app.SystemTypes.SystemVoidType,
            ReflectionMethodAttributes.Public | ReflectionMethodAttributes.Static, [])
        {
            ControlFlowGraph = new ISILControlFlowGraph(instructions),
            Locals = [.. locals],
            ParameterLocals = [],
        };

    internal static InjectedMethodAnalysisContext CreateMethod(ApplicationAnalysisContext app, TypeAnalysisContext returnType, TypeAnalysisContext[] paramTypes,
        string[] paramNames, List<Instruction> instructions, LocalVariable[] paramLocals, LocalVariable[] locals) =>
        new(app.SystemTypes.SystemObjectType, "Test", returnType,
            ReflectionMethodAttributes.Public | ReflectionMethodAttributes.Static, paramTypes, paramNames)
        {
            ControlFlowGraph = new ISILControlFlowGraph(instructions),
            Locals = [.. locals],
            ParameterLocals = [.. paramLocals],
        };

    internal static InjectedMethodAnalysisContext ByRefCallee(ApplicationAnalysisContext app, TypeAnalysisContext valueType, ReflectionParameterAttributes attributes)
    {
        var owner = new InjectedTypeAnalysisContext(valueType.DeclaringAssembly, "Tests", "CalleeHost",
            app.SystemTypes.SystemObjectType, ReflectionTypeAttributes.Public | ReflectionTypeAttributes.Abstract | ReflectionTypeAttributes.Sealed);
        return new InjectedMethodAnalysisContext(owner, "Use", app.SystemTypes.SystemVoidType,
            ReflectionMethodAttributes.Public | ReflectionMethodAttributes.Static,
            [new ByRefTypeAnalysisContext(valueType)], ["v"], [attributes]);
    }

    internal static ModuleDefinition NewModule()
    {
        var assembly = new AssemblyDefinition("AuditTests", new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("AuditTests.dll", KnownCorLibs.SystemRuntime_v6_0_0_0);
        assembly.Modules.Add(module);
        return module;
    }

    internal static MethodDefinition Emit(MethodAnalysisContext context, ModuleDefinition module)
    {
        RegisterType(module, context.ReturnType);
        foreach (var p in context.Parameters)
            RegisterType(module, p.ParameterType);
        foreach (var l in context.Locals)
            if (l.Type != null)
                RegisterType(module, l.Type);

        var typeDef = new TypeDefinition("Tests", "Host_" + module.TopLevelTypes.Count, AsmTypeAttributes.Public);
        module.TopLevelTypes.Add(typeDef);
        var paramSigs = context.Parameters.Select(p => p.ParameterType.ToTypeSignature()).ToArray();
        var methodDef = new MethodDefinition(context.Name, AsmMethodAttributes.Public | AsmMethodAttributes.Static,
            MethodSignature.CreateStatic(context.ReturnType.ToTypeSignature(), paramSigs));
        for (var i = 0; i < context.Parameters.Count; i++)
            methodDef.ParameterDefinitions.Add(new ParameterDefinition((ushort)(i + 1), context.Parameters[i].Name, 0));
        methodDef.Parameters.PullUpdatesFromMethodSignature();
        typeDef.Methods.Add(methodDef);

        IlGenerator.GenerateIl(context, methodDef);
        return methodDef;
    }

    internal static TypeDefinition RegisterType(ModuleDefinition module, TypeAnalysisContext type)
    {
        switch (type)
        {
            case ByRefTypeAnalysisContext byRef:
                return RegisterType(module, byRef.ElementType);
            case SzArrayTypeAnalysisContext array:
                return RegisterType(module, array.ElementType);
            case PointerTypeAnalysisContext pointer:
                return RegisterType(module, pointer.ElementType);
        }

        if (type.GetExtraData<TypeDefinition>("AsmResolverType") is { } existing && existing.DeclaringModule == module)
            return existing;

        var definition = new TypeDefinition(type.Namespace, type.Name, AsmTypeAttributes.Public | AsmTypeAttributes.Sealed);
        module.TopLevelTypes.Add(definition);
        type.PutExtraData("AsmResolverType", definition);
        return definition;
    }

    internal static void RegisterField(TypeAnalysisContext owner, FieldAnalysisContext field)
    {
        var ownerDef = owner.GetExtraData<TypeDefinition>("AsmResolverType")!;
        var fieldDef = new FieldDefinition(field.Name, AsmResolver.PE.DotNet.Metadata.Tables.FieldAttributes.Public,
            new FieldSignature(field.FieldType.ToTypeSignature()));
        ownerDef.Fields.Add(fieldDef);
        field.PutExtraData("AsmResolverField", fieldDef);
    }

    internal static IEnumerable<CilOpCode> OpCodes(MethodDefinition definition) =>
        definition.CilMethodBody!.Instructions.Select(i => i.OpCode);
}
