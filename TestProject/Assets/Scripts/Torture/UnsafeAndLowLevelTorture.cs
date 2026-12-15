using System;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
using System.Threading;
using Unity.Collections.LowLevel.Unsafe;
using UnityEngine;

namespace Canary.Torture
{
    /// <summary>
    /// Explicit-layout union for IEEE-754 float/int/byte bit punning (common in Unity.Mathematics / serializers).
    /// </summary>
    [StructLayout(LayoutKind.Explicit)]
    public struct FloatBitsUnion
    {
        [FieldOffset(0)] public float FloatValue;
        [FieldOffset(0)] public int IntValue;
        [FieldOffset(0)] public uint UIntValue;
        [FieldOffset(0)] public byte B0;
        [FieldOffset(1)] public byte B1;
        [FieldOffset(2)] public byte B2;
        [FieldOffset(3)] public byte B3;
    }

    /// <summary>
    /// Tightly packed sequential blittable struct with mixed widths (tests alignment, padding, and unsafe ptr strides).
    /// </summary>
    [StructLayout(LayoutKind.Sequential, Pack = 4)]
    public struct PackedEntity
    {
        public int Id;
        public byte Flags;
        public byte Layer;
        public short Health;
        public Vector3 Position;
        public float Speed;
    }

    /// <summary>
    /// Exercises raw IL / unsafe constructs supported natively across Unity 2020.3–6000.7:
    /// Unity's UnsafeUtility (raw IL intrinsics), fixed pointers, stackalloc, explicit unions,
    /// Interlocked atomics, Monitor locks, volatile reads, and static array initializers.
    /// </summary>
    public static unsafe class UnsafeAndLowLevelTorture
    {
        private static readonly int[] StaticLookup = new int[]
        {
            0x01, 0x03, 0x07, 0x0F, 0x1F, 0x3F, 0x7F, 0xFF,
            0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88,
            0x99, 0xAA, 0xBB, 0xCC, 0xDD, 0xEE, 0x1234, 0x5678,
        };

        private static readonly object SyncRoot = new object();
        private static volatile int _volatileCounter;
        private static int _atomicCounter;

        [MethodImpl(MethodImplOptions.NoInlining)]
        public static uint BitPunFloat(float value, out byte highByte)
        {
            FloatBitsUnion u = default;
            u.FloatValue = value;
            highByte = u.B3;
            u.UIntValue ^= 0x80000000u;
            return u.UIntValue + (uint)u.B0;
        }

        [MethodImpl(MethodImplOptions.NoInlining)]
        public static int StackAllocChecksum(int seed, int count)
        {
            int n = count > 32 ? 32 : (count < 1 ? 1 : count);
            int* buf = stackalloc int[32];
            for (int i = 0; i < n; i++)
            {
                buf[i] = (seed * 31 + i * 17) ^ StaticLookup[i % StaticLookup.Length];
            }

            int acc = 0;
            byte* bytes = (byte*)buf;
            int byteLen = n * sizeof(int);
            for (int i = 0; i < byteLen; i++)
            {
                acc = ((acc << 5) - acc) ^ bytes[i];
            }
            return acc;
        }

        [MethodImpl(MethodImplOptions.NoInlining)]
        public static Vector3 FixedPointerVectorSum(Vector3[] points)
        {
            if (points == null || points.Length == 0)
            {
                return Vector3.zero;
            }

            float sx = 0f;
            float sy = 0f;
            float sz = 0f;
            fixed (Vector3* ptr = points)
            {
                Vector3* cur = ptr;
                Vector3* end = ptr + points.Length;
                while (cur < end)
                {
                    sx += cur->x;
                    sy += cur->y;
                    sz += cur->z;
                    cur++;
                }
            }
            return new Vector3(sx, sy, sz);
        }

        [MethodImpl(MethodImplOptions.NoInlining)]
        public static float FixedPackedEntityStride(PackedEntity[] entities, float dt)
        {
            if (entities == null || entities.Length == 0)
            {
                return 0f;
            }

            float totalDist = 0f;
            fixed (PackedEntity* basePtr = entities)
            {
                for (int i = 0; i < entities.Length; i++)
                {
                    PackedEntity* e = basePtr + i;
                    if ((e->Flags & 1) != 0 && e->Health > 0)
                    {
                        float step = e->Speed * dt;
                        e->Position.x += step;
                        e->Position.z -= step * 0.5f;
                        totalDist += e->Position.magnitude;
                    }
                }
            }
            return totalDist;
        }

        /// <summary>
        /// Unity's UnsafeUtility methods compile to raw IL intrinsics (sizeof, cpblk, initblk, ldobj/stobj, byref reinterpretation).
        /// </summary>
        [MethodImpl(MethodImplOptions.NoInlining)]
        public static int ExerciseUnsafeUtility(ref PackedEntity src, out PackedEntity dst)
        {
            int size = UnsafeUtility.SizeOf<PackedEntity>();
            int align = UnsafeUtility.AlignOf<PackedEntity>();

            dst = default;
            void* srcPtr = UnsafeUtility.AddressOf(ref src);
            void* dstPtr = UnsafeUtility.AddressOf(ref dst);
            UnsafeUtility.MemCpy(dstPtr, srcPtr, size);

            Vector4 v = new Vector4(1.5f, 2.5f, 3.5f, 4.5f);
            Color asColor = UnsafeUtility.As<Vector4, Color>(ref v);

            int* scratch = stackalloc int[8];
            UnsafeUtility.MemSet(scratch, 0x2A, 8 * sizeof(int));
            UnsafeUtility.WriteArrayElement(scratch, 3, src.Id + align);
            int readBack = UnsafeUtility.ReadArrayElement<int>(scratch, 3);

            byte* rawStruct = stackalloc byte[64];
            UnsafeUtility.CopyStructureToPtr(ref src, rawStruct);
            UnsafeUtility.CopyPtrToStructure(rawStruct, out PackedEntity roundTrip);

            return size + align + readBack + roundTrip.Health + (int)(asColor.r * 10f);
        }

        [MethodImpl(MethodImplOptions.NoInlining)]
        public static int UnsafeArrayRoundTrip(float[] values)
        {
            if (values == null || values.Length < 4)
            {
                return -1;
            }

            byte[] raw = new byte[values.Length * sizeof(float)];
            Buffer.BlockCopy(values, 0, raw, 0, raw.Length);

            fixed (byte* pRaw = raw)
            {
                float* pFloat = (float*)pRaw;
                float sum = 0f;
                for (int i = 0; i < values.Length; i++)
                {
                    sum += pFloat[i];
                }
                int managedSize = Marshal.SizeOf(typeof(PackedEntity));
                return managedSize + (int)sum;
            }
        }

        [MethodImpl(MethodImplOptions.NoInlining)]
        public static int AtomicsAndLock(int delta)
        {
            int afterAdd = Interlocked.Add(ref _atomicCounter, delta);
            int prev = Interlocked.CompareExchange(ref _atomicCounter, 0, 1000);
            _volatileCounter = afterAdd ^ prev;

            int result;
            lock (SyncRoot)
            {
                result = _volatileCounter + StaticLookup[(afterAdd & 0x7FFFFFFF) % StaticLookup.Length];
                if (result < 0)
                {
                    result = -result;
                }
            }
            return result;
        }
    }
}
