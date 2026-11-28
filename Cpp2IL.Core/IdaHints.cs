using System;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.Text;
#if NET6_0_OR_GREATER
using System.Text.Json;
#endif

namespace Cpp2IL.Core;

public sealed record IdaSwitchCase(IReadOnlyList<long> Values, ulong Target);

public sealed record IdaSwitchHint(ulong Start, ulong? Default, string Reg, IReadOnlyList<IdaSwitchCase> Cases);

public sealed class IdaHints
{
    public IReadOnlyDictionary<ulong, ulong> Functions { get; }
    public IReadOnlySet<ulong> Noreturn { get; }
    public IReadOnlyDictionary<ulong, IdaSwitchHint> Switches { get; }
    public IReadOnlyDictionary<ulong, string> IcallThunks { get; }
    public IReadOnlyDictionary<ulong, string> Symbols { get; }

    public IdaHints(
        IReadOnlyDictionary<ulong, ulong> functions,
        IReadOnlySet<ulong> noreturn,
        IReadOnlyDictionary<ulong, IdaSwitchHint> switches,
        IReadOnlyDictionary<ulong, string> icallThunks,
        IReadOnlyDictionary<ulong, string> symbols)
    {
        Functions = functions;
        Noreturn = noreturn;
        Switches = switches;
        IcallThunks = icallThunks;
        Symbols = symbols;
    }

    public static IdaHints LoadFromFile(string path)
    {
        if (string.IsNullOrWhiteSpace(path))
            throw new ArgumentException("IDA hints path must not be empty.", nameof(path));

        return Parse(File.ReadAllBytes(path));
    }

    public static IdaHints Parse(string json) => Parse(Encoding.UTF8.GetBytes(json));

    public static IdaHints Parse(ReadOnlySpan<byte> utf8Json)
    {
#if NET6_0_OR_GREATER
        var functions = new Dictionary<ulong, ulong>();
        var noreturn = new HashSet<ulong>();
        var switches = new Dictionary<ulong, IdaSwitchHint>();
        var icallThunks = new Dictionary<ulong, string>();
        var symbols = new Dictionary<ulong, string>();

        var reader = new Utf8JsonReader(utf8Json, new JsonReaderOptions
        {
            CommentHandling = JsonCommentHandling.Disallow,
            AllowTrailingCommas = false,
        });

        using var doc = JsonDocument.ParseValue(ref reader);
        if (doc.RootElement.ValueKind != JsonValueKind.Object)
            throw new InvalidDataException("IDA hints root must be a JSON object.");

        foreach (var prop in doc.RootElement.EnumerateObject())
        {
            switch (prop.Name)
            {
                case "functions":
                    ParseAddressToAddressMap(prop.Value, functions, requireEndGreaterThanStart: true, "functions");
                    break;
                case "noreturn":
                    ParseAddressSet(prop.Value, noreturn, "noreturn");
                    break;
                case "switches":
                    ParseSwitches(prop.Value, switches);
                    break;
                case "icallThunks":
                    ParseAddressToStringMap(prop.Value, icallThunks, "icallThunks");
                    break;
                case "symbols":
                    ParseAddressToStringMap(prop.Value, symbols, "symbols");
                    break;
            }
        }

        return new IdaHints(functions, noreturn, switches, icallThunks, symbols);
#else
        throw new NotSupportedException("IDA hints parsing requires .NET 6.0 or greater.");
#endif
    }

#if NET6_0_OR_GREATER
    private static ulong ParseAddress(string? text, string context)
    {
        if (string.IsNullOrWhiteSpace(text))
            throw new InvalidDataException($"Empty VA in {context}.");

        var span = text.AsSpan().Trim();
        if (span.StartsWith("0x", StringComparison.OrdinalIgnoreCase))
        {
            if (ulong.TryParse(span[2..], NumberStyles.AllowHexSpecifier, CultureInfo.InvariantCulture, out var hexVal) && hexVal != 0)
                return hexVal;
        }
        else if (ulong.TryParse(span, NumberStyles.Integer, CultureInfo.InvariantCulture, out var decVal) && decVal != 0)
        {
            return decVal;
        }

        throw new InvalidDataException($"Invalid VA '{text}' in {context}.");
    }

    private static void ParseAddressToAddressMap(JsonElement obj, Dictionary<ulong, ulong> dest, bool requireEndGreaterThanStart, string section)
    {
        if (obj.ValueKind != JsonValueKind.Object)
            throw new InvalidDataException($"Section '{section}' must be a JSON object.");

        foreach (var prop in obj.EnumerateObject())
        {
            var key = ParseAddress(prop.Name, section);
            if (prop.Value.ValueKind != JsonValueKind.String)
                throw new InvalidDataException($"Value for 0x{key:X} in '{section}' must be a string.");

            var val = ParseAddress(prop.Value.GetString(), section);
            if (requireEndGreaterThanStart && val <= key)
                throw new InvalidDataException($"Function end 0x{val:X} must be > start 0x{key:X} in '{section}'.");

            if (dest.TryGetValue(key, out var existing))
            {
                if (existing != val)
                    throw new InvalidDataException($"Conflicting duplicate entry for 0x{key:X} in '{section}'.");
                continue;
            }

            dest.Add(key, val);
        }
    }

    private static void ParseAddressSet(JsonElement arr, HashSet<ulong> dest, string section)
    {
        if (arr.ValueKind != JsonValueKind.Array)
            throw new InvalidDataException($"Section '{section}' must be a JSON array.");

        foreach (var item in arr.EnumerateArray())
        {
            if (item.ValueKind != JsonValueKind.String)
                throw new InvalidDataException($"Entries in '{section}' must be strings.");
            dest.Add(ParseAddress(item.GetString(), section));
        }
    }

    private static void ParseAddressToStringMap(JsonElement obj, Dictionary<ulong, string> dest, string section)
    {
        if (obj.ValueKind != JsonValueKind.Object)
            throw new InvalidDataException($"Section '{section}' must be a JSON object.");

        foreach (var prop in obj.EnumerateObject())
        {
            var key = ParseAddress(prop.Name, section);
            if (prop.Value.ValueKind != JsonValueKind.String)
                throw new InvalidDataException($"Value for 0x{key:X} in '{section}' must be a string.");

            var val = prop.Value.GetString();
            if (string.IsNullOrWhiteSpace(val))
                throw new InvalidDataException($"Empty string value for 0x{key:X} in '{section}'.");

            if (dest.TryGetValue(key, out var existing))
            {
                if (!string.Equals(existing, val, StringComparison.Ordinal))
                    throw new InvalidDataException($"Conflicting duplicate entry for 0x{key:X} in '{section}'.");
                continue;
            }

            dest.Add(key, val);
        }
    }

    private static void ParseSwitches(JsonElement obj, Dictionary<ulong, IdaSwitchHint> dest)
    {
        if (obj.ValueKind != JsonValueKind.Object)
            throw new InvalidDataException("Section 'switches' must be a JSON object.");

        foreach (var prop in obj.EnumerateObject())
        {
            var jmpVa = ParseAddress(prop.Name, "switches");
            if (prop.Value.ValueKind != JsonValueKind.Object)
                throw new InvalidDataException($"Switch entry 0x{jmpVa:X} must be a JSON object.");

            if (!prop.Value.TryGetProperty("start", out var startEl) || startEl.ValueKind != JsonValueKind.String)
                throw new InvalidDataException($"Switch 0x{jmpVa:X} missing string 'start'.");
            var startVa = ParseAddress(startEl.GetString(), "switches.start");

            ulong? defaultVa = null;
            if (prop.Value.TryGetProperty("default", out var defEl) && defEl.ValueKind != JsonValueKind.Null)
            {
                if (defEl.ValueKind != JsonValueKind.String)
                    throw new InvalidDataException($"Switch 0x{jmpVa:X} 'default' must be string or null.");
                defaultVa = ParseAddress(defEl.GetString(), "switches.default");
            }

            if (!prop.Value.TryGetProperty("reg", out var regEl) || regEl.ValueKind != JsonValueKind.String)
                throw new InvalidDataException($"Switch 0x{jmpVa:X} missing string 'reg'.");
            var reg = regEl.GetString()!;
            if (string.IsNullOrWhiteSpace(reg))
                throw new InvalidDataException($"Switch 0x{jmpVa:X} has empty 'reg'.");

            if (!prop.Value.TryGetProperty("cases", out var casesEl) || casesEl.ValueKind != JsonValueKind.Array)
                throw new InvalidDataException($"Switch 0x{jmpVa:X} missing array 'cases'.");

            var cases = new List<IdaSwitchCase>();
            var seenCaseValues = new HashSet<long>();
            foreach (var cEl in casesEl.EnumerateArray())
            {
                if (cEl.ValueKind != JsonValueKind.Object)
                    throw new InvalidDataException($"Switch 0x{jmpVa:X} case must be object.");
                if (!cEl.TryGetProperty("target", out var targetEl) || targetEl.ValueKind != JsonValueKind.String)
                    throw new InvalidDataException($"Switch 0x{jmpVa:X} case missing 'target'.");
                var target = ParseAddress(targetEl.GetString(), "switches.cases.target");

                if (!cEl.TryGetProperty("values", out var valsEl) || valsEl.ValueKind != JsonValueKind.Array)
                    throw new InvalidDataException($"Switch 0x{jmpVa:X} case missing 'values'.");
                var values = new List<long>();
                foreach (var vEl in valsEl.EnumerateArray())
                {
                    if (vEl.ValueKind != JsonValueKind.Number || !vEl.TryGetInt64(out var val))
                        throw new InvalidDataException($"Switch 0x{jmpVa:X} case value must be integer.");
                    if (!seenCaseValues.Add(val))
                        throw new InvalidDataException($"Switch 0x{jmpVa:X} has duplicate case value {val}.");
                    values.Add(val);
                }

                if (values.Count == 0)
                    throw new InvalidDataException($"Switch 0x{jmpVa:X} has case with empty 'values'.");

                cases.Add(new IdaSwitchCase(values, target));
            }

            var hint = new IdaSwitchHint(startVa, defaultVa, reg, cases);
            if (dest.ContainsKey(jmpVa))
                throw new InvalidDataException($"Duplicate switch entry for 0x{jmpVa:X}.");
            dest.Add(jmpVa, hint);
        }
    }
#endif
}
