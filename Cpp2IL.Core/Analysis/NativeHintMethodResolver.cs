using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

public static class NativeHintMethodResolver
{
    private static readonly ConcurrentDictionary<ApplicationAnalysisContext, ConcurrentDictionary<ulong, MethodAnalysisContext?>> CallCache = new();
    private static readonly ConcurrentDictionary<(ApplicationAnalysisContext App, string Symbol), MethodAnalysisContext?> MathCache = new();

    private static readonly Dictionary<string, (string[] TypeNames, string MethodName, int ParamCount, bool IsDouble)> CrtMathAllowlist = new(StringComparer.Ordinal)
    {
        ["powf"] = (["UnityEngine.Mathf", "System.MathF"], "Pow", 2, false),
        ["logf"] = (["UnityEngine.Mathf", "System.MathF"], "Log", 1, false),
        ["log10f"] = (["UnityEngine.Mathf", "System.MathF"], "Log10", 1, false),
        ["expf"] = (["UnityEngine.Mathf", "System.MathF"], "Exp", 1, false),
        ["atanf"] = (["UnityEngine.Mathf", "System.MathF"], "Atan", 1, false),
        ["atan2f"] = (["UnityEngine.Mathf", "System.MathF"], "Atan2", 2, false),
        ["tanf"] = (["UnityEngine.Mathf", "System.MathF"], "Tan", 1, false),
        ["acosf"] = (["UnityEngine.Mathf", "System.MathF"], "Acos", 1, false),
        ["asinf"] = (["UnityEngine.Mathf", "System.MathF"], "Asin", 1, false),
        ["floorf"] = (["UnityEngine.Mathf", "System.MathF"], "Floor", 1, false),
        ["ceilf"] = (["UnityEngine.Mathf", "System.MathF"], "Ceil", 1, false),
        ["sinf"] = (["UnityEngine.Mathf", "System.MathF"], "Sin", 1, false),
        ["cosf"] = (["UnityEngine.Mathf", "System.MathF"], "Cos", 1, false),
        ["sqrtf"] = (["UnityEngine.Mathf", "System.MathF"], "Sqrt", 1, false),
        ["fabsf"] = (["UnityEngine.Mathf", "System.MathF"], "Abs", 1, false),

        ["pow"] = (["System.Math"], "Pow", 2, true),
        ["log"] = (["System.Math"], "Log", 1, true),
        ["log10"] = (["System.Math"], "Log10", 1, true),
        ["exp"] = (["System.Math"], "Exp", 1, true),
        ["atan"] = (["System.Math"], "Atan", 1, true),
        ["atan2"] = (["System.Math"], "Atan2", 2, true),
        ["tan"] = (["System.Math"], "Tan", 1, true),
        ["acos"] = (["System.Math"], "Acos", 1, true),
        ["asin"] = (["System.Math"], "Asin", 1, true),
        ["floor"] = (["System.Math"], "Floor", 1, true),
        ["ceil"] = (["System.Math"], "Ceiling", 1, true),
        ["sin"] = (["System.Math"], "Sin", 1, true),
        ["cos"] = (["System.Math"], "Cos", 1, true),
        ["sqrt"] = (["System.Math"], "Sqrt", 1, true),
        ["fabs"] = (["System.Math"], "Abs", 1, true),
    };

    public static string? GetNormalizedSymbol(ApplicationAnalysisContext app, ulong target)
    {
        if (app.NativeHints?.Symbols.TryGetValue(target, out var sym) != true || string.IsNullOrWhiteSpace(sym))
            return null;

        return sym.StartsWith("j_", StringComparison.Ordinal) ? sym[2..] : sym;
    }

    public static bool IsMemcpySymbol(ApplicationAnalysisContext app, ulong target) =>
        GetNormalizedSymbol(app, target) is "memcpy" or "memmove";

    public static bool IsFloatingModuloSymbol(ApplicationAnalysisContext app, ulong target, out bool isDouble)
    {
        var sym = GetNormalizedSymbol(app, target);
        if (sym == "fmodf")
        {
            isDouble = false;
            return true;
        }
        if (sym == "fmod")
        {
            isDouble = true;
            return true;
        }
        isDouble = false;
        return false;
    }

    public static MethodAnalysisContext? ResolveHintedNativeCall(ApplicationAnalysisContext app, ulong target)
    {
        if (app.NativeHints == null || app.MethodsByAddress.ContainsKey(target))
            return null;

        var cache = CallCache.GetOrAdd(app, _ => new ConcurrentDictionary<ulong, MethodAnalysisContext?>());
        return cache.GetOrAdd(target, addr => ResolveUncached(app, addr));
    }

    private static MethodAnalysisContext? ResolveUncached(ApplicationAnalysisContext app, ulong target)
    {
        var hints = app.NativeHints!;

        if (hints.IcallThunks.TryGetValue(target, out var icallName))
        {
            var resolved = KeyFunctionRecovery.ResolveInternalCallName(app, icallName);
            if (resolved != null && VerifyIcallArity(icallName, resolved))
                return resolved;
        }

        return GetNormalizedSymbol(app, target) is { } symbol ? ResolveMathMethod(app, symbol) : null;
    }

    internal static MethodAnalysisContext? ResolveMathMethod(ApplicationAnalysisContext app, string symbol)
        => CrtMathAllowlist.ContainsKey(symbol)
            ? MathCache.GetOrAdd((app, symbol), key => ResolveMathMethodUncached(key.App, CrtMathAllowlist[key.Symbol]))
            : null;

    private static MethodAnalysisContext? ResolveMathMethodUncached(ApplicationAnalysisContext app,
        (string[] TypeNames, string MethodName, int ParamCount, bool IsDouble) spec)
    {
        var expectedType = spec.IsDouble ? "System.Double" : "System.Single";
        foreach (var typeName in spec.TypeNames)
        {
            if (app.LibCpp2IlContext.ReflectionCache.GetTypeByFullName(typeName) is not { } typeDef
                || app.ResolveContextForType(typeDef) is not { } typeCtx)
                continue;

            var methodName = typeName == "System.MathF" && spec.MethodName == "Ceil" ? "Ceiling" : spec.MethodName;
            var match = typeCtx.Methods.FirstOrDefault(m =>
                m.IsStatic
                && m.Name == methodName
                && m.ReturnType.FullName == expectedType
                && m.Parameters.Count == spec.ParamCount
                && m.Parameters.All(p => p.ParameterType.FullName == expectedType));

            if (match != null)
                return match;
        }

        return null;
    }

    private static bool VerifyIcallArity(string icallName, MethodAnalysisContext resolved)
    {
        var paren = icallName.IndexOf('(');
        if (paren < 0)
            return true;

        var close = icallName.LastIndexOf(')');
        if (close <= paren)
            return false;

        var inner = icallName[(paren + 1)..close].Trim();
        if (inner.Length == 0)
            return resolved.Parameters.Count == 0;

        var count = 1;
        var depth = 0;
        foreach (var c in inner)
        {
            if (c is '<' or '[' or '(') depth++;
            else if (c is '>' or ']' or ')') depth--;
            else if (c == ',' && depth == 0) count++;
        }

        return resolved.Parameters.Count == count;
    }
}
