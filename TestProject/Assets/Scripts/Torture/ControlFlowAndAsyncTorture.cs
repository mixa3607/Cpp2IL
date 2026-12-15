using System;
using System.Collections;
using System.Collections.Generic;
using System.IO;
using System.Runtime.CompilerServices;
using System.Text;
using System.Threading.Tasks;
using UnityEngine;

namespace Canary.Torture
{
    public enum PacketKind : short
    {
        Invalid = short.MinValue,
        Ping = -2,
        Reset = -1,
        Hello = 0,
        StateSync = 1,
        InputFrame = 2,
        ChunkData = 16,
        Goodbye = 32,
    }

    /// <summary>
    /// Subclasses System.IO.Stream to test virtual/override property & method dispatch, SeekOrigin switch,
    /// and bit-level read/write loops.
    /// </summary>
    public sealed class BitPackingStream : Stream
    {
        private readonly List<byte> _buffer = new List<byte>();
        private long _position;

        public override bool CanRead => true;
        public override bool CanSeek => true;
        public override bool CanWrite => true;
        public override long Length => _buffer.Count;

        public override long Position
        {
            get => _position;
            set => _position = value;
        }

        public override void Flush() { }

        [MethodImpl(MethodImplOptions.NoInlining)]
        public override int Read(byte[] buffer, int offset, int count)
        {
            int available = (int)Math.Min(count, _buffer.Count - _position);
            if (available <= 0)
            {
                return 0;
            }
            for (int i = 0; i < available; i++)
            {
                buffer[offset + i] = _buffer[(int)_position + i];
            }
            _position += available;
            return available;
        }

        [MethodImpl(MethodImplOptions.NoInlining)]
        public override long Seek(long offset, SeekOrigin origin)
        {
            switch (origin)
            {
                case SeekOrigin.Begin:
                    _position = offset;
                    break;
                case SeekOrigin.Current:
                    _position += offset;
                    break;
                case SeekOrigin.End:
                    _position = _buffer.Count + offset;
                    break;
                default:
                    throw new ArgumentOutOfRangeException(nameof(origin));
            }
            if (_position < 0) _position = 0;
            if (_position > _buffer.Count) _position = _buffer.Count;
            return _position;
        }

        public override void SetLength(long value)
        {
            while (_buffer.Count < value) _buffer.Add(0);
            if (_buffer.Count > value) _buffer.RemoveRange((int)value, _buffer.Count - (int)value);
        }

        [MethodImpl(MethodImplOptions.NoInlining)]
        public override void Write(byte[] buffer, int offset, int count)
        {
            for (int i = 0; i < count; i++)
            {
                int idx = (int)_position + i;
                if (idx < _buffer.Count)
                {
                    _buffer[idx] = buffer[offset + i];
                }
                else
                {
                    _buffer.Add(buffer[offset + i]);
                }
            }
            _position += count;
        }
    }

    /// <summary>
    /// Framing parser with Queue&lt;(PacketKind, byte[])&gt;, ValueTuple deconstruction, BitConverter, and recursion.
    /// </summary>
    public class PacketFramer
    {
        private readonly Queue<(PacketKind Kind, byte[] Payload)> _queue = new Queue<(PacketKind, byte[])>();
        private byte[] _pending = Array.Empty<byte>();

        [MethodImpl(MethodImplOptions.NoInlining)]
        public byte[] Encode(PacketKind kind, byte[] payload)
        {
            byte[] packet = new byte[6 + payload.Length];
            byte[] kBytes = BitConverter.GetBytes((short)kind);
            byte[] lenBytes = BitConverter.GetBytes(payload.Length);
            Buffer.BlockCopy(kBytes, 0, packet, 0, 2);
            Buffer.BlockCopy(lenBytes, 0, packet, 2, 4);
            Buffer.BlockCopy(payload, 0, packet, 6, payload.Length);
            return packet;
        }

        [MethodImpl(MethodImplOptions.NoInlining)]
        public void Feed(byte[] chunk, int offset, int length)
        {
            byte[] combined = new byte[_pending.Length + length];
            Buffer.BlockCopy(_pending, 0, combined, 0, _pending.Length);
            Buffer.BlockCopy(chunk, offset, combined, _pending.Length, length);
            _pending = combined;
            DrainRecursive();
        }

        private void DrainRecursive()
        {
            if (_pending.Length < 6) return;
            PacketKind kind = (PacketKind)BitConverter.ToInt16(_pending, 0);
            int len = BitConverter.ToInt32(_pending, 2);
            if (len < 0 || _pending.Length < 6 + len) return;

            byte[] payload = new byte[len];
            Buffer.BlockCopy(_pending, 6, payload, 0, len);
            _queue.Enqueue((kind, payload));

            int remaining = _pending.Length - (6 + len);
            byte[] tail = new byte[remaining];
            if (remaining > 0)
            {
                Buffer.BlockCopy(_pending, 6 + len, tail, 0, remaining);
            }
            _pending = tail;
            DrainRecursive();
        }

        public bool TryDequeue(out PacketKind kind, out byte[] payload)
        {
            if (_queue.Count > 0)
            {
                (kind, payload) = _queue.Dequeue();
                return true;
            }
            kind = PacketKind.Invalid;
            payload = null;
            return false;
        }
    }

    /// <summary>
    /// Exercises nested try/catch/when/finally, dense/sparse/string/enum switches, yield+finally iterators,
    /// async Task&lt;int&gt; state machines, and signed/unsigned/sign-extension bitwise math.
    /// </summary>
    public static class ControlFlowAndAsyncTorture
    {
        private const string Base62Alphabet = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz";

        [MethodImpl(MethodImplOptions.NoInlining)]
        public static int NestedExceptionFilter(string input, int divisor)
        {
            int acc = 0;
            try
            {
                try
                {
                    if (string.IsNullOrEmpty(input))
                    {
                        throw new ArgumentException("empty", nameof(input));
                    }
                    int val = int.Parse(input);
                    acc = val / divisor;
                }
                catch (DivideByZeroException)
                {
                    acc = -10;
                }
                catch (FormatException) when (divisor > 0)
                {
                    acc = -20;
                }
            }
            catch (ArgumentException ex)
            {
                acc = -ex.Message.Length;
            }
            finally
            {
                acc ^= 0x55;
            }
            return acc;
        }

        [MethodImpl(MethodImplOptions.NoInlining)]
        public static int StringSwitchDispatch(string command)
        {
            switch (command)
            {
                case "start": return 1;
                case "stop": return 2;
                case "pause": return 3;
                case "resume": return 4;
                case "save": return 5;
                case "load": return 6;
                case "quit": return 7;
                case "reset": return 8;
                case "status": return 9;
                case "ping": return 10;
                default: return -1;
            }
        }

        [MethodImpl(MethodImplOptions.NoInlining)]
        public static int SparseIntSwitch(int code)
        {
            switch (code)
            {
                case -1000: return 1;
                case -50: return 2;
                case 0: return 3;
                case 42: return 4;
                case 404: return 5;
                case 500: return 6;
                case 1024: return 7;
                case 65535: return 8;
                default: return code & 0xFF;
            }
        }

        [MethodImpl(MethodImplOptions.NoInlining)]
        public static int BitwiseAndSignExtensions(sbyte sb, short s, ushort us, uint u, ulong ul)
        {
            int promoted = sb + s - us;
            uint rot = (u << 7) | (u >> 25);
            ulong mixed = (ul >> 13) ^ ((ulong)rot << 3);
            unchecked
            {
                return promoted + (int)(mixed & 0x7FFFFFFFu);
            }
        }

        [MethodImpl(MethodImplOptions.NoInlining)]
        public static string EncodeBase62(byte[] data)
        {
            var sb = new StringBuilder(data.Length * 2);
            int bitBuf = 0;
            int bitCount = 0;
            for (int i = 0; i < data.Length; i++)
            {
                bitBuf = (bitBuf << 8) | data[i];
                bitCount += 8;
                while (bitCount >= 6)
                {
                    bitCount -= 6;
                    int idx = (bitBuf >> bitCount) & 0x3F;
                    if (idx >= Base62Alphabet.Length) idx %= Base62Alphabet.Length;
                    sb.Append(Base62Alphabet[idx]);
                }
            }
            if (bitCount > 0)
            {
                int idx = (bitBuf << (6 - bitCount)) & 0x3F;
                if (idx >= Base62Alphabet.Length) idx %= Base62Alphabet.Length;
                sb.Append(Base62Alphabet[idx]);
            }
            return sb.ToString();
        }

        /// <summary>Iterator state machine with try/finally cleanup.</summary>
        public static IEnumerable<int> YieldWithFinally(int count, Action onDone)
        {
            try
            {
                for (int i = 0; i < count; i++)
                {
                    if ((i & 1) == 0)
                    {
                        yield return i * i;
                    }
                    else
                    {
                        yield return -i;
                    }
                }
            }
            finally
            {
                onDone?.Invoke();
            }
        }

        /// <summary>Async Task&lt;int&gt; state machine with await and try/catch.</summary>
        [MethodImpl(MethodImplOptions.NoInlining)]
        public static async Task<int> ComputeAsync(int seed)
        {
            int acc = seed;
            try
            {
                await Task.Yield();
                int next = await Task.FromResult(seed * 3 + 7);
                acc += next;
            }
            catch (InvalidOperationException)
            {
                acc = -1;
            }
            return acc;
        }
    }
}
