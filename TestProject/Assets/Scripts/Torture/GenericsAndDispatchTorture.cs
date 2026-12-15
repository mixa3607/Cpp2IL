using System;
using System.Collections.Generic;
using System.Runtime.CompilerServices;
using UnityEngine;

namespace Canary.Torture
{
    public interface IProducer<out T>
    {
        T Produce();
    }

    public interface IConsumer<in T>
    {
        void Consume(T value);
    }

    public interface IScoreable
    {
        float Score { get; }
        int CompareScore(float threshold);
    }

    /// <summary>
    /// Generic readonly struct implementing IEquatable, IComparable, and explicit interface dispatch
    /// (exercises IL2CPP value-type adjustor thunks, boxing, and gsharedvt).
    /// </summary>
    public readonly struct TaggedPair<TKey, TValue> : IEquatable<TaggedPair<TKey, TValue>>, IScoreable
        where TKey : IComparable<TKey>
    {
        public readonly TKey Key;
        public readonly TValue Value;
        public readonly float Weight;

        public TaggedPair(TKey key, TValue value, float weight)
        {
            Key = key;
            Value = value;
            Weight = weight;
        }

        float IScoreable.Score => Weight;

        [MethodImpl(MethodImplOptions.NoInlining)]
        int IScoreable.CompareScore(float threshold)
        {
            if (Weight < threshold) return -1;
            return Weight > threshold ? 1 : 0;
        }

        public bool Equals(TaggedPair<TKey, TValue> other)
        {
            return EqualityComparer<TKey>.Default.Equals(Key, other.Key)
                && EqualityComparer<TValue>.Default.Equals(Value, other.Value)
                && Mathf.Approximately(Weight, other.Weight);
        }

        public override bool Equals(object obj) => obj is TaggedPair<TKey, TValue> other && Equals(other);

        public override int GetHashCode()
        {
            unchecked
            {
                int h = EqualityComparer<TKey>.Default.GetHashCode(Key);
                h = (h * 397) ^ EqualityComparer<TValue>.Default.GetHashCode(Value);
                h = (h * 397) ^ Weight.GetHashCode();
                return h;
            }
        }

        public static bool operator ==(TaggedPair<TKey, TValue> a, TaggedPair<TKey, TValue> b) => a.Equals(b);
        public static bool operator !=(TaggedPair<TKey, TValue> a, TaggedPair<TKey, TValue> b) => !a.Equals(b);
    }

    /// <summary>
    /// Functional Result&lt;T, E&gt; and Option&lt;T&gt; structs with implicit conversion operators and generic Map&lt;R&gt;.
    /// </summary>
    public readonly struct Result<T, E> where E : class
    {
        public readonly T Value;
        public readonly E Error;

        public bool IsOk => Error == null;

        private Result(T value, E error)
        {
            Value = value;
            Error = error;
        }

        public static implicit operator Result<T, E>(T value) => new Result<T, E>(value, null);
        public static implicit operator Result<T, E>(E error) => new Result<T, E>(default, error);

        [MethodImpl(MethodImplOptions.NoInlining)]
        public bool TryUnwrap(out T value, out E error)
        {
            value = Value;
            error = Error;
            return IsOk;
        }

        [MethodImpl(MethodImplOptions.NoInlining)]
        public Result<R, E> Map<R>(Func<T, R> mapper)
        {
            if (!IsOk) return Error;
            return mapper(Value);
        }
    }

    public readonly struct Option<T>
    {
        public readonly bool HasValue;
        public readonly T Value;

        private Option(bool hasValue, T value)
        {
            HasValue = hasValue;
            Value = value;
        }

        public static Option<T> Some(T value) => new Option<T>(true, value);
        public static Option<T> None() => new Option<T>(false, default);
        public T Or(T fallback) => HasValue ? Value : fallback;
    }

    /// <summary>
    /// Deep generic inheritance chain (tests inherited field layouts through constructed generic bases).
    /// </summary>
    public abstract class BaseRepository<TKey, TVal>
    {
        protected readonly Dictionary<TKey, TVal> Store = new Dictionary<TKey, TVal>();
        protected int MutationCount;

        public virtual int Count => Store.Count;

        [MethodImpl(MethodImplOptions.NoInlining)]
        public virtual void Put(TKey key, TVal value)
        {
            Store[key] = value;
            MutationCount++;
        }

        [MethodImpl(MethodImplOptions.NoInlining)]
        public bool TryFetch(TKey key, out TVal value) => Store.TryGetValue(key, out value);
    }

    public class StringKeyedRepository<TVal> : BaseRepository<string, TVal>, IProducer<TVal>, IConsumer<TVal>
    {
        protected TVal LastInserted;
        protected string LastKey;

        [MethodImpl(MethodImplOptions.NoInlining)]
        public override void Put(string key, TVal value)
        {
            base.Put(key, value);
            LastKey = key;
            LastInserted = value;
        }

        public TVal Produce() => LastInserted;

        public void Consume(TVal value) => Put("auto_" + MutationCount, value);
    }

    public sealed class VectorRepository : StringKeyedRepository<Vector3>
    {
        public Vector3 Bias;

        [MethodImpl(MethodImplOptions.NoInlining)]
        public Vector3 GetBiased(string key)
        {
            if (TryFetch(key, out Vector3 v))
            {
                return v + Bias;
            }
            return Bias;
        }
    }

    /// <summary>
    /// Custom zero-allocation struct enumerator + multi-parameter indexer + generic LRU cache + binary heap.
    /// </summary>
    public class GridMatrix<T>
    {
        private readonly T[] _cells;
        public readonly int Width;
        public readonly int Height;

        public GridMatrix(int width, int height)
        {
            Width = width;
            Height = height;
            _cells = new T[width * height];
        }

        public T this[int x, int y]
        {
            [MethodImpl(MethodImplOptions.NoInlining)]
            get => _cells[y * Width + x];
            [MethodImpl(MethodImplOptions.NoInlining)]
            set => _cells[y * Width + x] = value;
        }

        public RowEnumerator GetRow(int y) => new RowEnumerator(_cells, y * Width, Width);

        public struct RowEnumerator
        {
            private readonly T[] _cells;
            private readonly int _start;
            private readonly int _count;
            private int _index;

            public RowEnumerator(T[] cells, int start, int count)
            {
                _cells = cells;
                _start = start;
                _count = count;
                _index = -1;
            }

            public T Current => _cells[_start + _index];

            public bool MoveNext()
            {
                _index++;
                return _index < _count;
            }

            public RowEnumerator GetEnumerator() => this;
        }
    }

    public class LruCache<TKey, TValue>
    {
        private struct Entry
        {
            public TKey Key;
            public TValue Value;
        }

        private readonly int _capacity;
        private readonly Action<TValue> _onEvict;
        private readonly Dictionary<TKey, LinkedListNode<Entry>> _map;
        private readonly LinkedList<Entry> _list;

        public LruCache(int capacity, Action<TValue> onEvict = null)
        {
            _capacity = capacity < 1 ? 1 : capacity;
            _onEvict = onEvict;
            _map = new Dictionary<TKey, LinkedListNode<Entry>>(_capacity);
            _list = new LinkedList<Entry>();
        }

        [MethodImpl(MethodImplOptions.NoInlining)]
        public void Set(TKey key, TValue value)
        {
            if (_map.TryGetValue(key, out var existing))
            {
                _list.Remove(existing);
                existing.Value = new Entry { Key = key, Value = value };
                _list.AddFirst(existing);
                return;
            }

            if (_map.Count >= _capacity && _list.Last != null)
            {
                var oldest = _list.Last;
                _list.RemoveLast();
                _map.Remove(oldest.Value.Key);
                _onEvict?.Invoke(oldest.Value.Value);
            }

            var node = new LinkedListNode<Entry>(new Entry { Key = key, Value = value });
            _list.AddFirst(node);
            _map[key] = node;
        }

        [MethodImpl(MethodImplOptions.NoInlining)]
        public bool TryGet(TKey key, out TValue value)
        {
            if (_map.TryGetValue(key, out var node))
            {
                _list.Remove(node);
                _list.AddFirst(node);
                value = node.Value.Value;
                return true;
            }
            value = default;
            return false;
        }
    }

    public class BinaryHeap<T>
    {
        private readonly List<T> _items = new List<T>();
        private readonly IComparer<T> _comparer;

        public BinaryHeap(IComparer<T> comparer = null)
        {
            _comparer = comparer ?? Comparer<T>.Default;
        }

        public int Count => _items.Count;

        [MethodImpl(MethodImplOptions.NoInlining)]
        public void Push(T item)
        {
            _items.Add(item);
            int i = _items.Count - 1;
            while (i > 0)
            {
                int parent = (i - 1) >> 1;
                if (_comparer.Compare(_items[i], _items[parent]) >= 0)
                {
                    break;
                }
                T tmp = _items[i];
                _items[i] = _items[parent];
                _items[parent] = tmp;
                i = parent;
            }
        }

        [MethodImpl(MethodImplOptions.NoInlining)]
        public T Pop()
        {
            T root = _items[0];
            int last = _items.Count - 1;
            _items[0] = _items[last];
            _items.RemoveAt(last);
            int i = 0;
            while (true)
            {
                int left = (i << 1) + 1;
                int right = left + 1;
                int smallest = i;
                if (left < _items.Count && _comparer.Compare(_items[left], _items[smallest]) < 0)
                {
                    smallest = left;
                }
                if (right < _items.Count && _comparer.Compare(_items[right], _items[smallest]) < 0)
                {
                    smallest = right;
                }
                if (smallest == i)
                {
                    break;
                }
                T tmp = _items[i];
                _items[i] = _items[smallest];
                _items[smallest] = tmp;
                i = smallest;
            }
            return root;
        }
    }

    public class EventAndClosureHost
    {
        public event Action<int, Vector3> OnPulse;
        private int _bias = 7;

        [MethodImpl(MethodImplOptions.NoInlining)]
        public float RunClosuresAndEvents(int count)
        {
            float accum = 0f;
            Action<int, Vector3> handler = (idx, pos) =>
            {
                accum += idx + _bias + pos.x + pos.y;
            };
            OnPulse += handler;
            for (int i = 0; i < count; i++)
            {
                int captured = i * 2;
                Func<float> inner = () => captured + _bias * 0.5f;
                OnPulse?.Invoke(i, new Vector3(inner(), i, 1f));
            }
            OnPulse -= handler;
            return accum;
        }
    }

    public static class GenericsAndDispatchTorture
    {
        [MethodImpl(MethodImplOptions.NoInlining)]
        public static float ScoreViaInterface<T>(T item, float threshold) where T : IScoreable
        {
            return item.Score + item.CompareScore(threshold);
        }

        [MethodImpl(MethodImplOptions.NoInlining)]
        public static int BisectLeft<T, R>(IList<T> list, R target, Func<T, R> keySelector) where R : IComparable<R>
        {
            int lo = 0;
            int hi = list.Count;
            while (lo < hi)
            {
                int mid = lo + ((hi - lo) >> 1);
                if (keySelector(list[mid]).CompareTo(target) < 0)
                {
                    lo = mid + 1;
                }
                else
                {
                    hi = mid;
                }
            }
            return lo;
        }
    }
}
