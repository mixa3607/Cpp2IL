using System;
using System.Buffers.Binary;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Runtime.CompilerServices;
using System.Text;
using Cpp2IL.Core.Model.Contexts;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.Analysis;

public readonly record struct RecoveryIssue(string Code, string Message);

public sealed class MethodRecoveryRecord
{
    public string Assembly { get; init; } = string.Empty;
    public string Type { get; init; } = string.Empty;
    public string Method { get; init; } = string.Empty;
    public string Signature { get; init; } = string.Empty;
    public uint Token { get; init; }
    public ulong Rva { get; init; }
    public int NativeBytes { get; init; }
    public int IlInstructions { get; init; }
    public string Status { get; init; } = "ok";
    public string? Error { get; init; }
    public bool StackImbalance { get; init; }
    public bool HasNativeEhHandler { get; init; }
    public List<string> Warnings { get; init; } = [];
    public List<RecoveryIssue> Issues { get; init; } = [];

    public bool IsClean =>
        Status == "ok"
        && !StackImbalance
        && !HasNativeEhHandler
        && Warnings.Count == 0
        && Issues.Count == 0;
}

public static class RecoveryDiagnostics
{
    public static string CategorizeMessage(string message)
    {
        if (message.StartsWith("Method not found", StringComparison.Ordinal))
            return "MethodNotFound";
        if (message.StartsWith("Unmanaged memory load", StringComparison.Ordinal))
            return "UnmanagedMemoryLoad";
        if (message.StartsWith("Unmanaged memory store", StringComparison.Ordinal))
            return "UnmanagedMemoryStore";
        if (message.StartsWith("Not implemented instruction:", StringComparison.Ordinal))
        {
            var mnemonic = ExtractFirstToken(message["Not implemented instruction:".Length..]);
            return mnemonic.Length > 0 ? $"NotImplemented:{mnemonic}" : "NotImplemented";
        }
        if (message.StartsWith("Indirect call", StringComparison.Ordinal))
            return "IndirectCall";
        if (message.StartsWith("Indirect jump", StringComparison.Ordinal))
            return "IndirectJump";
        if (message.StartsWith("Missing call argument", StringComparison.Ordinal))
            return "MissingCallArgument";
        if (message.StartsWith("Missing return value", StringComparison.Ordinal))
            return "MissingReturnValue";
        if (message.StartsWith("Uninitialized local read", StringComparison.Ordinal))
            return "UninitializedLocalRead";
        if (message.StartsWith("Coalesced multi-field store", StringComparison.Ordinal))
            return "CoalescedMultiFieldStore";
        if (message.StartsWith("Native exception handler", StringComparison.Ordinal))
            return "NativeExceptionHandler";
        if (message.StartsWith("Native finally handler", StringComparison.Ordinal))
            return "NativeFinallyOnly";
        if (message.StartsWith("Native catch handler", StringComparison.Ordinal))
            return "NativeCatchHandler";
        if (message.StartsWith("Stack imbalance", StringComparison.Ordinal))
            return "StackImbalance";
        if (message.StartsWith("Shared generic", StringComparison.Ordinal))
            return "SharedGenericFallback";
        if (message.StartsWith("Unresolved Newobj", StringComparison.Ordinal))
            return "UnresolvedNewobj";
        if (message.StartsWith("Unresolved NewArr", StringComparison.Ordinal))
            return "UnresolvedNewArr";
        if (message.StartsWith("Unresolved Box", StringComparison.Ordinal))
            return "UnresolvedBox";
        if (message.StartsWith("Unknown call target", StringComparison.Ordinal))
            return "UnknownCallTarget";
        if (message.StartsWith("Invalid instruction", StringComparison.Ordinal))
            return "InvalidInstruction";
        if (message.StartsWith("Non static method called without 'this'", StringComparison.Ordinal))
            return "MissingThisParam";
        if (message.StartsWith("Warning:", StringComparison.Ordinal))
            return "AnalysisWarning";
        return "Other";
    }

    private static string ExtractFirstToken(string rest)
    {
        var trimmed = rest.Trim().Trim('"', '\'');
        var end = 0;
        while (end < trimmed.Length && !char.IsWhiteSpace(trimmed[end]) && trimmed[end] != '"' && trimmed[end] != '\'')
            end++;
        return trimmed[..end];
    }
}

/// <summary>
/// Reads the Windows x64 PE Exception Directory (<c>.pdata</c>) once per binary to identify
/// functions whose <c>UNWIND_INFO</c> carries <c>UNW_FLAG_EHANDLER</c> (native C++ <c>try/catch</c>
/// or <c>try/finally</c> funclets invisible to normal CFG lifting).
/// </summary>
public static class PeUnwindInfo
{
    private static readonly ConditionalWeakTable<PE, HashSet<uint>> ExceptionHandlerRvas = new();

    public static bool HasExceptionHandler(MethodAnalysisContext method)
    {
        if (method.AppContext.Binary is not PE { is32Bit: false } pe || method.UnderlyingPointer == 0)
            return false;

        var rva = method.Rva;
        if (rva == 0 || rva > uint.MaxValue)
            return false;

        var set = ExceptionHandlerRvas.GetValue(pe, BuildExceptionHandlerSet);
        return set.Contains((uint)rva);
    }

    private static HashSet<uint> BuildExceptionHandlerSet(PE pe)
    {
        var result = new HashSet<uint>();
        try
        {
            var raw = pe.GetRawBinaryContent();
            if (raw.Length < 0x40)
                return result;

            var eLfanew = BinaryPrimitives.ReadInt32LittleEndian(raw.Slice(0x3C, 4));
            if (eLfanew <= 0 || eLfanew + 24 + 144 > raw.Length)
                return result;

            // PE signature ("PE\0\0")
            if (BinaryPrimitives.ReadUInt32LittleEndian(raw.Slice(eLfanew, 4)) != 0x00004550)
                return result;

            var optOffset = eLfanew + 24;
            var magic = BinaryPrimitives.ReadUInt16LittleEndian(raw.Slice(optOffset, 2));
            if (magic != 0x020B) // PE32+
                return result;

            var numRvaAndSizes = BinaryPrimitives.ReadUInt32LittleEndian(raw.Slice(optOffset + 108, 4));
            if (numRvaAndSizes <= 3)
                return result;

            // DataDirectory[3] = Exception Table (.pdata)
            var excRva = BinaryPrimitives.ReadUInt32LittleEndian(raw.Slice(optOffset + 112 + 3 * 8, 4));
            var excSize = BinaryPrimitives.ReadUInt32LittleEndian(raw.Slice(optOffset + 112 + 3 * 8 + 4, 4));
            if (excRva == 0 || excSize < 12)
                return result;

            var imageBase = BinaryPrimitives.ReadUInt64LittleEndian(raw.Slice(optOffset + 24, 8));
            var excRaw = pe.MapVirtualAddressToRaw(imageBase + excRva, throwOnError: false);
            if (excRaw < 0 || excRaw + excSize > raw.Length)
                return result;

            var count = (int)(excSize / 12);
            for (var i = 0; i < count; i++)
            {
                var entryOff = (int)excRaw + i * 12;
                var beginRva = BinaryPrimitives.ReadUInt32LittleEndian(raw.Slice(entryOff, 4));
                var unwindRva = BinaryPrimitives.ReadUInt32LittleEndian(raw.Slice(entryOff + 8, 4));
                if (beginRva == 0 || unwindRva == 0)
                    continue;

                var unwindRaw = pe.MapVirtualAddressToRaw(imageBase + unwindRva, throwOnError: false);
                if (unwindRaw < 0 || unwindRaw >= raw.Length)
                    continue;

                var flags = raw[(int)unwindRaw] >> 3;
                // UNW_FLAG_EHANDLER = 0x01
                if ((flags & 0x01) != 0)
                    result.Add(beginRva);
            }
        }
        catch
        {
            // Best-effort telemetry: never fail DLL output on malformed PE tables.
        }

        return result;
    }
}

public static class RecoveryReportWriter
{
    public static void WriteJson(string path, IEnumerable<MethodRecoveryRecord> records)
    {
        var all = records
            .OrderBy(r => r.Assembly, StringComparer.Ordinal)
            .ThenBy(r => r.Type, StringComparer.Ordinal)
            .ThenBy(r => r.Method, StringComparer.Ordinal)
            .ThenBy(r => r.Token)
            .ToList();

        var sb = new StringBuilder(1024 * 64);
        sb.AppendLine("{");
        sb.AppendLine("  \"schemaVersion\": 1,");
        sb.Append("  \"summary\": ");
        WriteSummary(sb, all, "  ");
        sb.AppendLine(",");

        sb.AppendLine("  \"assemblies\": {");
        var byAssembly = all.GroupBy(r => r.Assembly, StringComparer.Ordinal)
            .OrderBy(g => g.Key, StringComparer.Ordinal)
            .ToList();
        for (var i = 0; i < byAssembly.Count; i++)
        {
            var group = byAssembly[i];
            sb.Append("    ");
            AppendJsonString(sb, group.Key);
            sb.Append(": ");
            WriteSummary(sb, group.ToList(), "    ");
            sb.AppendLine(i + 1 < byAssembly.Count ? "," : string.Empty);
        }
        sb.AppendLine("  },");

        var flagged = all.Where(r => !r.IsClean && r.Status != "empty").ToList();
        sb.AppendLine("  \"flaggedMethods\": [");
        for (var i = 0; i < flagged.Count; i++)
        {
            WriteMethodRecord(sb, flagged[i]);
            sb.AppendLine(i + 1 < flagged.Count ? "," : string.Empty);
        }
        sb.AppendLine("  ]");
        sb.AppendLine("}");

        File.WriteAllText(path, sb.ToString(), new UTF8Encoding(encoderShouldEmitUTF8Identifier: false));
    }

    private static void WriteSummary(StringBuilder sb, List<MethodRecoveryRecord> items, string indent)
    {
        var total = items.Count;
        var clean = items.Count(r => r.IsClean);
        var empty = items.Count(r => r.Status == "empty");
        var flagged = items.Count(r => !r.IsClean && r.Status != "empty");
        var decompEx = items.Count(r => r.Status == "decompiler_exception");
        var crashes = items.Count(r => r.Status == "crash");
        var stackImb = items.Count(r => r.StackImbalance);
        var ehHandlers = items.Count(r => r.HasNativeEhHandler);

        var byCode = new Dictionary<string, int>(StringComparer.Ordinal);
        foreach (var r in items)
        {
            foreach (var issue in r.Issues)
                byCode[issue.Code] = byCode.TryGetValue(issue.Code, out var c) ? c + 1 : 1;
        }

        sb.AppendLine("{");
        sb.Append(indent).Append("  \"totalMethods\": ").Append(total).AppendLine(",");
        sb.Append(indent).Append("  \"cleanMethods\": ").Append(clean).AppendLine(",");
        sb.Append(indent).Append("  \"flaggedMethods\": ").Append(flagged).AppendLine(",");
        sb.Append(indent).Append("  \"emptyMethods\": ").Append(empty).AppendLine(",");
        sb.Append(indent).Append("  \"decompilerExceptions\": ").Append(decompEx).AppendLine(",");
        sb.Append(indent).Append("  \"crashes\": ").Append(crashes).AppendLine(",");
        sb.Append(indent).Append("  \"stackImbalances\": ").Append(stackImb).AppendLine(",");
        sb.Append(indent).Append("  \"nativeEhHandlers\": ").Append(ehHandlers).AppendLine(",");
        sb.Append(indent).Append("  \"issueCountsByCode\": {");
        var ordered = byCode.OrderByDescending(kv => kv.Value).ThenBy(kv => kv.Key, StringComparer.Ordinal).ToList();
        if (ordered.Count > 0)
        {
            sb.AppendLine();
            for (var i = 0; i < ordered.Count; i++)
            {
                sb.Append(indent).Append("    ");
                AppendJsonString(sb, ordered[i].Key);
                sb.Append(": ").Append(ordered[i].Value);
                sb.AppendLine(i + 1 < ordered.Count ? "," : string.Empty);
            }
            sb.Append(indent).Append("  }");
        }
        else
        {
            sb.Append('}');
        }
        sb.AppendLine();
        sb.Append(indent).Append('}');
    }

    private static void WriteMethodRecord(StringBuilder sb, MethodRecoveryRecord r)
    {
        sb.Append("    {");
        sb.Append("\"assembly\":"); AppendJsonString(sb, r.Assembly);
        sb.Append(",\"type\":"); AppendJsonString(sb, r.Type);
        sb.Append(",\"method\":"); AppendJsonString(sb, r.Method);
        sb.Append(",\"signature\":"); AppendJsonString(sb, r.Signature);
        sb.Append(",\"token\":\"0x").Append(r.Token.ToString("X8")).Append('"');
        sb.Append(",\"rva\":\"0x").Append(r.Rva.ToString("X")).Append('"');
        sb.Append(",\"nativeBytes\":").Append(r.NativeBytes);
        sb.Append(",\"ilInstructions\":").Append(r.IlInstructions);
        sb.Append(",\"status\":"); AppendJsonString(sb, r.Status);
        if (r.Error != null)
        {
            sb.Append(",\"error\":"); AppendJsonString(sb, r.Error);
        }
        if (r.StackImbalance)
            sb.Append(",\"stackImbalance\":true");
        if (r.HasNativeEhHandler)
            sb.Append(",\"hasNativeEhHandler\":true");
        if (r.Warnings.Count > 0)
        {
            sb.Append(",\"warnings\":[");
            for (var i = 0; i < r.Warnings.Count; i++)
            {
                if (i > 0) sb.Append(',');
                AppendJsonString(sb, r.Warnings[i]);
            }
            sb.Append(']');
        }
        if (r.Issues.Count > 0)
        {
            sb.Append(",\"issues\":[");
            for (var i = 0; i < r.Issues.Count; i++)
            {
                if (i > 0) sb.Append(',');
                sb.Append("{\"code\":"); AppendJsonString(sb, r.Issues[i].Code);
                sb.Append(",\"message\":"); AppendJsonString(sb, r.Issues[i].Message);
                sb.Append('}');
            }
            sb.Append(']');
        }
        sb.Append('}');
    }

    private static void AppendJsonString(StringBuilder sb, string value)
    {
        sb.Append('"');
        foreach (var c in value)
        {
            switch (c)
            {
                case '"': sb.Append("\\\""); break;
                case '\\': sb.Append("\\\\"); break;
                case '\b': sb.Append("\\b"); break;
                case '\f': sb.Append("\\f"); break;
                case '\n': sb.Append("\\n"); break;
                case '\r': sb.Append("\\r"); break;
                case '\t': sb.Append("\\t"); break;
                default:
                    if (c < 0x20)
                        sb.Append("\\u").Append(((int)c).ToString("x4"));
                    else
                        sb.Append(c);
                    break;
            }
        }
        sb.Append('"');
    }
}
