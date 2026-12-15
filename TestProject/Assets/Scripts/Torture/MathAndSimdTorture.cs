using System;
using System.Collections.Generic;
using System.Runtime.CompilerServices;
using UnityEngine;

namespace Canary.Torture
{
    public struct Segment2D
    {
        public Vector2 Start;
        public Vector2 End;
        public Color Tint;
        public bool Active;
    }

    /// <summary>
    /// Clean MIT math, noise, easing, 2D geometry, quaternion/matrix, and instanced-batch torture suite.
    /// Stresses floating-point SIMD, Vector2/Vector3/Vector4/Color/Quaternion/Matrix4x4 layouts,
    /// static array initializers, and static dictionary-of-delegates .cctor recovery.
    /// </summary>
    public static class MathAndSimdTorture
    {
        private static readonly int[] Perm = new int[]
        {
            151,160,137,91,90,15,131,13,201,95,96,53,194,233,7,225,
            140,36,103,30,69,142,8,99,37,240,21,10,23,190,6,148,
            247,120,234,75,0,26,197,62,94,252,219,203,117,35,11,32,
            57,177,33,88,237,149,56,87,174,20,125,136,171,168,68,175,
            74,165,71,134,139,48,27,166,77,146,158,231,83,111,229,122,
            60,211,133,230,220,105,92,41,55,46,245,40,244,102,143,54,
            65,25,63,161,1,216,80,73,209,76,132,187,208,89,18,169,
            200,196,135,130,116,188,159,86,164,100,109,198,173,186,3,64,
            52,217,226,250,124,123,5,202,38,147,118,126,255,82,85,212,
            207,206,59,227,47,16,58,17,182,189,28,42,223,183,170,213,
            119,248,152,2,44,154,163,70,221,153,101,155,167,43,172,9,
            129,22,39,253,19,98,108,110,79,113,224,232,178,185,112,104,
            218,246,97,228,251,34,242,193,238,210,144,12,191,179,162,241,
            81,51,145,235,249,14,239,107,49,192,214,31,181,199,106,157,
            184,84,204,176,115,121,50,45,127,4,150,254,138,236,205,93,
            222,114,67,29,24,72,243,141,128,195,78,66,215,61,156,180,
            151
        };

        private static readonly Dictionary<string, Func<float, float, float, float>> Curves =
            new Dictionary<string, Func<float, float, float, float>>
            {
                { "linear", Linear },
                { "insine", InSine },
                { "outsine", OutSine },
                { "inoutsine", InOutSine },
                { "inquad", InQuad },
                { "outquad", OutQuad },
                { "inoutquad", InOutQuad },
                { "incubic", InCubic },
                { "outcubic", OutCubic },
                { "inoutcubic", InOutCubic },
                { "inexpo", InExpo },
                { "outexpo", OutExpo },
                { "inback", InBack },
                { "outbounce", OutBounce },
                { "inelastic", InElastic },
            };

        public static Func<float, float, float, float> GetCurve(string name)
        {
            if (!string.IsNullOrEmpty(name) && Curves.TryGetValue(name, out var fn))
            {
                return fn;
            }
            return Linear;
        }

        [MethodImpl(MethodImplOptions.NoInlining)]
        public static float Linear(float a, float b, float t) => a + (b - a) * t;

        [MethodImpl(MethodImplOptions.NoInlining)]
        public static float InSine(float a, float b, float t) => a + (b - a) * (1f - Mathf.Cos(t * Mathf.PI * 0.5f));

        [MethodImpl(MethodImplOptions.NoInlining)]
        public static float OutSine(float a, float b, float t) => a + (b - a) * Mathf.Sin(t * Mathf.PI * 0.5f);

        [MethodImpl(MethodImplOptions.NoInlining)]
        public static float InOutSine(float a, float b, float t) => a + (b - a) * (-(Mathf.Cos(Mathf.PI * t) - 1f) * 0.5f);

        [MethodImpl(MethodImplOptions.NoInlining)]
        public static float InQuad(float a, float b, float t) => a + (b - a) * t * t;

        [MethodImpl(MethodImplOptions.NoInlining)]
        public static float OutQuad(float a, float b, float t) => a + (b - a) * (1f - (1f - t) * (1f - t));

        [MethodImpl(MethodImplOptions.NoInlining)]
        public static float InOutQuad(float a, float b, float t) =>
            a + (b - a) * (t < 0.5f ? 2f * t * t : 1f - Mathf.Pow(-2f * t + 2f, 2f) * 0.5f);

        [MethodImpl(MethodImplOptions.NoInlining)]
        public static float InCubic(float a, float b, float t) => a + (b - a) * t * t * t;

        [MethodImpl(MethodImplOptions.NoInlining)]
        public static float OutCubic(float a, float b, float t) => a + (b - a) * (1f - Mathf.Pow(1f - t, 3f));

        [MethodImpl(MethodImplOptions.NoInlining)]
        public static float InOutCubic(float a, float b, float t) =>
            a + (b - a) * (t < 0.5f ? 4f * t * t * t : 1f - Mathf.Pow(-2f * t + 2f, 3f) * 0.5f);

        [MethodImpl(MethodImplOptions.NoInlining)]
        public static float InExpo(float a, float b, float t) =>
            t <= 0f ? a : a + (b - a) * Mathf.Pow(2f, 10f * t - 10f);

        [MethodImpl(MethodImplOptions.NoInlining)]
        public static float OutExpo(float a, float b, float t) =>
            t >= 1f ? b : a + (b - a) * (1f - Mathf.Pow(2f, -10f * t));

        [MethodImpl(MethodImplOptions.NoInlining)]
        public static float InBack(float a, float b, float t)
        {
            const float c1 = 1.70158f;
            const float c3 = c1 + 1f;
            return a + (b - a) * (c3 * t * t * t - c1 * t * t);
        }

        [MethodImpl(MethodImplOptions.NoInlining)]
        public static float OutBounce(float a, float b, float t)
        {
            const float n1 = 7.5625f;
            const float d1 = 2.75f;
            float k;
            if (t < 1f / d1)
            {
                k = n1 * t * t;
            }
            else if (t < 2f / d1)
            {
                t -= 1.5f / d1;
                k = n1 * t * t + 0.75f;
            }
            else if (t < 2.5f / d1)
            {
                t -= 2.25f / d1;
                k = n1 * t * t + 0.9375f;
            }
            else
            {
                t -= 2.625f / d1;
                k = n1 * t * t + 0.984375f;
            }
            return a + (b - a) * k;
        }

        [MethodImpl(MethodImplOptions.NoInlining)]
        public static float InElastic(float a, float b, float t)
        {
            if (t <= 0f) return a;
            if (t >= 1f) return b;
            float c4 = (2f * Mathf.PI) / 3f;
            return a + (b - a) * (-Mathf.Pow(2f, 10f * t - 10f) * Mathf.Sin((t * 10f - 10.75f) * c4));
        }

        [MethodImpl(MethodImplOptions.NoInlining)]
        public static float Noise3D(Vector3 p)
        {
            int xi = Mathf.FloorToInt(p.x) & 255;
            int yi = Mathf.FloorToInt(p.y) & 255;
            int zi = Mathf.FloorToInt(p.z) & 255;
            float xf = p.x - Mathf.Floor(p.x);
            float yf = p.y - Mathf.Floor(p.y);
            float zf = p.z - Mathf.Floor(p.z);
            float u = Fade(xf);
            float v = Fade(yf);
            float w = Fade(zf);

            int a = (Perm[xi] + yi) & 255;
            int aa = (Perm[a] + zi) & 255;
            int ab = (Perm[(a + 1) & 255] + zi) & 255;
            int b = (Perm[(xi + 1) & 255] + yi) & 255;
            int ba = (Perm[b] + zi) & 255;
            int bb = (Perm[(b + 1) & 255] + zi) & 255;

            return Mathf.Lerp(
                Mathf.Lerp(
                    Mathf.Lerp(Grad(Perm[aa], xf, yf, zf), Grad(Perm[ba], xf - 1f, yf, zf), u),
                    Mathf.Lerp(Grad(Perm[ab], xf, yf - 1f, zf), Grad(Perm[bb], xf - 1f, yf - 1f, zf), u),
                    v),
                Mathf.Lerp(
                    Mathf.Lerp(Grad(Perm[(aa + 1) & 255], xf, yf, zf - 1f), Grad(Perm[(ba + 1) & 255], xf - 1f, yf, zf - 1f), u),
                    Mathf.Lerp(Grad(Perm[(ab + 1) & 255], xf, yf - 1f, zf - 1f), Grad(Perm[(bb + 1) & 255], xf - 1f, yf - 1f, zf - 1f), u),
                    v),
                w);
        }

        [MethodImpl(MethodImplOptions.NoInlining)]
        public static float Fbm3D(Vector3 p, int octaves)
        {
            float sum = 0f;
            float amp = 0.5f;
            float freq = 1f;
            for (int i = 0; i < octaves; i++)
            {
                sum += Noise3D(p * freq) * amp;
                freq *= 2.02f;
                amp *= 0.5f;
            }
            return sum;
        }

        private static float Fade(float t) => t * t * t * (t * (t * 6f - 15f) + 10f);

        private static float Grad(int hash, float x, float y, float z)
        {
            int h = hash & 15;
            float u = h < 8 ? x : y;
            float v = h < 4 ? y : (h == 12 || h == 14 ? x : z);
            return ((h & 1) == 0 ? u : -u) + ((h & 2) == 0 ? v : -v);
        }

        [MethodImpl(MethodImplOptions.NoInlining)]
        public static bool TryIntersectSegments(Segment2D a, Segment2D b, out Vector2 hit)
        {
            Vector2 r = a.End - a.Start;
            Vector2 s = b.End - b.Start;
            float denom = r.x * s.y - r.y * s.x;
            if (Mathf.Abs(denom) < 1e-6f)
            {
                hit = Vector2.zero;
                return false;
            }

            Vector2 diff = b.Start - a.Start;
            float t = (diff.x * s.y - diff.y * s.x) / denom;
            float u = (diff.x * r.y - diff.y * r.x) / denom;
            if (t >= 0f && t <= 1f && u >= 0f && u <= 1f)
            {
                hit = a.Start + r * t;
                return true;
            }

            hit = Vector2.zero;
            return false;
        }

        [MethodImpl(MethodImplOptions.NoInlining)]
        public static Vector2 ClosestPointOnSegment(Segment2D seg, Vector2 p)
        {
            Vector2 ab = seg.End - seg.Start;
            float lenSq = ab.sqrMagnitude;
            if (lenSq < 1e-6f)
            {
                return seg.Start;
            }
            float t = Mathf.Clamp01(Vector2.Dot(p - seg.Start, ab) / lenSq);
            return seg.Start + ab * t;
        }

        [MethodImpl(MethodImplOptions.NoInlining)]
        public static Vector3 TransformMatrixAndQuaternion(Vector3 pos, Vector3 euler, Vector3 scale, Vector3 probe)
        {
            Quaternion rot = Quaternion.Euler(euler);
            Quaternion look = Quaternion.LookRotation((probe - pos).normalized, Vector3.up);
            Quaternion blended = Quaternion.Slerp(rot, look, 0.35f);
            Matrix4x4 trs = Matrix4x4.TRS(pos, blended, scale);
            Matrix4x4 inv = trs.inverse;
            Vector3 local = inv.MultiplyPoint3x4(probe);
            Vector3 dir = trs.MultiplyVector(local.normalized);
            return local + dir;
        }

        [MethodImpl(MethodImplOptions.NoInlining)]
        public static Color32 ColorHsvRoundTrip(Color input, float hueShift)
        {
            Color.RGBToHSV(input, out float h, out float s, out float v);
            h = (h + hueShift) % 1f;
            if (h < 0f) h += 1f;
            Color shifted = Color.HSVToRGB(h, Mathf.Clamp01(s * 1.1f), Mathf.Clamp01(v * 0.95f));
            shifted.a = input.a;
            return shifted;
        }

        [MethodImpl(MethodImplOptions.NoInlining)]
        public static float BoundsAndRayTest(Vector3 center, Vector3 size, Vector3 origin, Vector3 dir)
        {
            Bounds b = new Bounds(center, size);
            Ray ray = new Ray(origin, dir.normalized);
            Plane plane = new Plane(Vector3.up, center);
            float sum = 0f;
            if (b.IntersectRay(ray, out float bDist))
            {
                sum += bDist;
            }
            if (plane.Raycast(ray, out float pDist))
            {
                sum += pDist;
            }
            return sum + b.SqrDistance(origin);
        }
    }

    /// <summary>
    /// Exercises Matrix4x4[] / Vector4[] / Color->Vector4 / MaterialPropertyBlock / Shader.PropertyToID.
    /// </summary>
    public class InstancedBatchBuffer
    {
        private static readonly int ColorId = Shader.PropertyToID("_Color");
        private static readonly int ParamsId = Shader.PropertyToID("_Params");

        private readonly Matrix4x4[] _matrices;
        private readonly Vector4[] _colors;
        private readonly Vector4[] _params;
        private readonly MaterialPropertyBlock _mpb;
        private int _count;

        public InstancedBatchBuffer(int capacity)
        {
            _matrices = new Matrix4x4[capacity];
            _colors = new Vector4[capacity];
            _params = new Vector4[capacity];
            _mpb = new MaterialPropertyBlock();
        }

        [MethodImpl(MethodImplOptions.NoInlining)]
        public bool Push(Matrix4x4 trs, Color color, Vector4 extra)
        {
            if (_count >= _matrices.Length)
            {
                return false;
            }
            _matrices[_count] = trs;
            _colors[_count] = color;
            _params[_count] = extra;
            _count++;
            return true;
        }

        [MethodImpl(MethodImplOptions.NoInlining)]
        public int FlushProperties()
        {
            int flushed = _count;
            if (flushed > 0)
            {
                _mpb.SetVectorArray(ColorId, _colors);
                _mpb.SetVectorArray(ParamsId, _params);
                _count = 0;
            }
            return flushed;
        }
    }
}
