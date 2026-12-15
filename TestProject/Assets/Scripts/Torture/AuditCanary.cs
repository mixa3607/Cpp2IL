using System;
using System.Collections;
using System.Collections.Generic;
using System.Runtime.CompilerServices;
using System.Text;
using UnityEngine;

namespace Canary
{
    public enum CanaryMode
    {
        Idle = 0,
        Walk = 1,
        Run = 2,
        Sprint = 3,
        Crouch = 4,
        Jump = 5,
        Fall = 6,
        Climb = 7,
        Swim = 8,
        Attack = 9,
        Defend = 10,
        Dead = 11,
    }

    public interface ICanaryWorker
    {
        float Compute(int seed, Vector3 pos);
    }

    /// <summary>
    /// Exercises MSVC coalesced multi-field stores (adjacent bool/int/float/reference initializers
    /// and bulk resets) — Audit Bug #3.
    /// </summary>
    public class CoalescedOptions
    {
        public bool FlagA = true;
        public bool FlagB = true;
        public bool FlagC = true;
        public bool FlagD = true;
        public bool FlagE = false;
        public bool FlagF = true;
        public bool FlagG = true;
        public bool FlagH = true;

        public int MasterVolume = 50;
        public int SeVolume = 50;
        public int BgmVolume = 50;
        public int VoiceVolume = 100;

        public float SensitivityX = 1.5f;
        public float SensitivityY = 2.0f;
        public float Fov = 60.0f;
        public float Gamma = 1.0f;

        public Vector3 Anchor;
        public Vector2 Offset;

        [MethodImpl(MethodImplOptions.NoInlining)]
        public void ResetDefaults()
        {
            FlagA = false;
            FlagB = false;
            FlagC = false;
            FlagD = false;
            FlagE = false;
            FlagF = false;
            FlagG = false;
            FlagH = false;
            MasterVolume = 0;
            SeVolume = 0;
            BgmVolume = 0;
            VoiceVolume = 0;
            Anchor = Vector3.zero;
            Offset = Vector2.zero;
        }

        [MethodImpl(MethodImplOptions.NoInlining)]
        public void EnableAllAudio(bool flagA, bool flagB)
        {
            FlagA = flagA;
            FlagB = flagB;
            FlagC = true;
            FlagD = true;
            MasterVolume = 80;
            SeVolume = 80;
        }
    }

    public class GenericBox<T> : ICanaryWorker
    {
        public T Value;
        public int Count;

        [MethodImpl(MethodImplOptions.NoInlining)]
        public GenericBox(T initial)
        {
            Value = initial;
            Count = 1;
        }

        [MethodImpl(MethodImplOptions.NoInlining)]
        public T Replace(T next)
        {
            T prev = Value;
            Value = next;
            Count++;
            return prev;
        }

        [MethodImpl(MethodImplOptions.NoInlining)]
        public float Compute(int seed, Vector3 pos)
        {
            return Count + seed + pos.magnitude;
        }
    }

    public static class AuditCanary
    {
        /// <summary>Audit Bug #6: List&lt;T&gt;.Add inlined fast path (_size increment before items[oldSize] store).</summary>
        [MethodImpl(MethodImplOptions.NoInlining)]
        public static List<int> BuildIntList(int count)
        {
            var list = new List<int>(count);
            for (int i = 0; i < count; i++)
            {
                list.Add(i * 3 + 1);
            }
            return list;
        }

        [MethodImpl(MethodImplOptions.NoInlining)]
        public static List<string> BuildStringList(string prefix, int count)
        {
            var list = new List<string>(count);
            for (int i = 0; i < count; i++)
            {
                list.Add(prefix + i);
            }
            return list;
        }

        /// <summary>Audit Bug #1: foreach / GetEnumerator on List, Dictionary, HashSet.</summary>
        [MethodImpl(MethodImplOptions.NoInlining)]
        public static int SumCollections(List<int> list, Dictionary<string, int> map, HashSet<int> set)
        {
            int total = 0;
            foreach (int item in list)
            {
                total += item;
            }
            foreach (KeyValuePair<string, int> kv in map)
            {
                total += kv.Value + kv.Key.Length;
            }
            foreach (int s in set)
            {
                total ^= s;
            }
            return total;
        }

        /// <summary>Audit Bug #2c: Win64 shadow-space parameter spill passed by address to Int32.ToString().</summary>
        [MethodImpl(MethodImplOptions.NoInlining)]
        public static string AddAutoPlusString(int bonusValue)
        {
            string text = bonusValue.ToString();
            if (bonusValue > 0)
            {
                text = "+" + text;
            }
            return text;
        }

        [MethodImpl(MethodImplOptions.NoInlining)]
        public static string FormatStats(int level, float ratio, bool active)
        {
            string l = level.ToString();
            string r = ratio.ToString("F2");
            return active ? (l + ":" + r) : (l + "(off)");
        }

        /// <summary>Audit Bugs #4 & #5: partial Vector3 updates, Vector2 packing, and Color/Vector4 slot reuse.</summary>
        [MethodImpl(MethodImplOptions.NoInlining)]
        public static Vector3 UpdateOnlyX(Vector3 input, float newX)
        {
            Vector3 result = input;
            result.x = newX;
            return result;
        }

        [MethodImpl(MethodImplOptions.NoInlining)]
        public static Vector2 MakePackedVector2(Vector2 a, Vector2 b)
        {
            float dx = a.x - b.x;
            float dy = a.y - b.y;
            return new Vector2(dx * 0.5f, dy * 0.5f);
        }

        [MethodImpl(MethodImplOptions.NoInlining)]
        public static float ConsumeColorAndVector4(Color c, Vector4 v)
        {
            float a = SumColor(c);
            float b = SumVector4(v);
            return a + b;
        }

        [MethodImpl(MethodImplOptions.NoInlining)]
        private static float SumColor(Color c)
        {
            return c.r + c.g + c.b + c.a;
        }

        [MethodImpl(MethodImplOptions.NoInlining)]
        private static float SumVector4(Vector4 v)
        {
            return v.x + v.y + v.z + v.w;
        }

        /// <summary>Audit Bug #2b: tail call forwarding 5+ stack arguments.</summary>
        [MethodImpl(MethodImplOptions.NoInlining)]
        public static int TailCallEntry(int a, int b, int c, int d, bool flag, int extra)
        {
            return TailCallTarget(a + 1, b, c, d, flag, extra);
        }

        [MethodImpl(MethodImplOptions.NoInlining)]
        public static int TailCallTarget(int a, int b, int c, int d, bool flag, int extra)
        {
            int sum = a + b + c + d + extra;
            return flag ? sum : -sum;
        }

        /// <summary>Audit Bug #7: native try/catch/finally handlers.</summary>
        [MethodImpl(MethodImplOptions.NoInlining)]
        public static int SafeParseInt(string raw, int fallback)
        {
            int parsed = fallback;
            try
            {
                parsed = int.Parse(raw);
            }
            catch (FormatException)
            {
                parsed = fallback - 1;
            }
            catch (OverflowException)
            {
                parsed = fallback + 1;
            }
            finally
            {
                if (parsed < -100000)
                {
                    parsed = -100000;
                }
            }
            return parsed;
        }

        /// <summary>Switch table recovery across Unity versions.</summary>
        [MethodImpl(MethodImplOptions.NoInlining)]
        public static float ModeSpeedMultiplier(CanaryMode mode)
        {
            switch (mode)
            {
                case CanaryMode.Idle: return 0.0f;
                case CanaryMode.Walk: return 1.0f;
                case CanaryMode.Run: return 2.0f;
                case CanaryMode.Sprint: return 3.2f;
                case CanaryMode.Crouch: return 0.5f;
                case CanaryMode.Jump: return 1.4f;
                case CanaryMode.Fall: return 0.8f;
                case CanaryMode.Climb: return 0.6f;
                case CanaryMode.Swim: return 0.9f;
                case CanaryMode.Attack: return 0.3f;
                case CanaryMode.Defend: return 0.4f;
                case CanaryMode.Dead: return -1.0f;
                default: return 1.0f;
            }
        }

        /// <summary>Shared generics with reference vs value type instantiations (Audit Bug #8).</summary>
        [MethodImpl(MethodImplOptions.NoInlining)]
        public static string ExerciseGenerics()
        {
            var sb = new StringBuilder();
            var strBox = new GenericBox<string>("hello");
            string prevStr = strBox.Replace("world");
            var intBox = new GenericBox<int>(42);
            int prevInt = intBox.Replace(99);
            var vecBox = new GenericBox<Vector3>(new Vector3(1f, 2f, 3f));
            Vector3 prevVec = vecBox.Replace(new Vector3(4f, 5f, 6f));

            ICanaryWorker[] workers = new ICanaryWorker[] { strBox, intBox, vecBox };
            float score = 0f;
            for (int i = 0; i < workers.Length; i++)
            {
                score += workers[i].Compute(i, prevVec);
            }
            sb.Append(prevStr).Append(':').Append(prevInt).Append(':').Append(score.ToString("F1"));
            return sb.ToString();
        }

        /// <summary>Coroutine state machine.</summary>
        public static IEnumerator RunCountdown(int steps, Action<int> onTick)
        {
            for (int i = steps; i > 0; i--)
            {
                if (onTick != null)
                {
                    onTick(i);
                }
                yield return null;
            }
            yield return new WaitForSeconds(0.1f);
        }
    }
}
