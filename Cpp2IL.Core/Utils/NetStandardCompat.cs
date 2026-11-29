#if !NET6_0_OR_GREATER
using System;
using System.Collections.Generic;
using System.Linq;

namespace Cpp2IL.Core;

/// <summary>
/// Collection and enumeration APIs that Cpp2IL uses freely on modern .NET but that
/// <c>netstandard2.0</c> does not ship. The extensions are only declared for that
/// target so modern targets keep binding the BCL implementations.
/// </summary>
internal static class NetStandardCompat
{
    public static HashSet<T> ToHashSet<T>(this IEnumerable<T> source) => new(source);

    public static bool TryAdd<TKey, TValue>(this IDictionary<TKey, TValue> dictionary, TKey key, TValue value)
    {
        if (dictionary.ContainsKey(key))
            return false;

        dictionary.Add(key, value);
        return true;
    }

    public static bool TryPop<T>(this Stack<T> stack, out T value)
    {
        if (stack.Count == 0)
        {
            value = default!;
            return false;
        }

        value = stack.Pop();
        return true;
    }

    public static bool TryDequeue<T>(this Queue<T> queue, out T value)
    {
        if (queue.Count == 0)
        {
            value = default!;
            return false;
        }

        value = queue.Dequeue();
        return true;
    }

    public static TValue? GetValueOrDefault<TKey, TValue>(this IReadOnlyDictionary<TKey, TValue> dictionary, TKey key) =>
        dictionary.TryGetValue(key, out var value) ? value : default;

    public static IEnumerable<T> SkipLast<T>(this IEnumerable<T> source, int count)
    {
        var items = source.ToList();
        return items.Take(Math.Max(0, items.Count - count));
    }

    public static void Deconstruct<TKey, TValue>(this KeyValuePair<TKey, TValue> pair, out TKey key, out TValue value)
    {
        key = pair.Key;
        value = pair.Value;
    }
}
#endif
