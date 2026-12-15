using System;
using System.Collections.Generic;
using System.IO;
using Canary.Torture;
using UnityEngine;
using UnityEngine.Scripting;

namespace Canary
{
    [Preserve]
    public class CanaryBootstrap : MonoBehaviour
    {
        private readonly List<int> _ticks = new List<int>();

        private void Start()
        {
            // 1. AuditCanary (all 9 audit corruption classes)
            var opts = new CoalescedOptions();
            opts.EnableAllAudio(true, false);
            opts.ResetDefaults();

            var ints = AuditCanary.BuildIntList(16);
            var strs = AuditCanary.BuildStringList("item_", 8);
            var map = new Dictionary<string, int> { { "a", 1 }, { "b", 2 } };
            var set = new HashSet<int> { 10, 20, 30 };
            int sum = AuditCanary.SumCollections(ints, map, set);
            string plus = AuditCanary.AddAutoPlusString(sum);
            string stats = AuditCanary.FormatStats(strs.Count, 0.75f, true);
            Vector3 vx = AuditCanary.UpdateOnlyX(new Vector3(1f, 2f, 3f), 9f);
            Vector2 v2 = AuditCanary.MakePackedVector2(new Vector2(5f, 6f), new Vector2(1f, 2f));
            float cv = AuditCanary.ConsumeColorAndVector4(Color.red, new Vector4(1f, 2f, 3f, 4f));
            int tc = AuditCanary.TailCallEntry(1, 2, 3, 4, true, 5);
            int parsed = AuditCanary.SafeParseInt("123", -1);
            float spd = AuditCanary.ModeSpeedMultiplier(CanaryMode.Sprint);
            string gen = AuditCanary.ExerciseGenerics();
            StartCoroutine(AuditCanary.RunCountdown(3, t => _ticks.Add(t)));

            // 2. Unsafe, fixed, stackalloc, explicit unions, Unity UnsafeUtility, atomics
            uint pun = UnsafeAndLowLevelTorture.BitPunFloat(3.14159f, out byte hiByte);
            int chk = UnsafeAndLowLevelTorture.StackAllocChecksum(42, 12);
            Vector3 vSum = UnsafeAndLowLevelTorture.FixedPointerVectorSum(new[] { vx, Vector3.one, Vector3.up });
            var entities = new PackedEntity[]
            {
                new PackedEntity { Id = 1, Flags = 1, Layer = 2, Health = 100, Position = vx, Speed = 5f },
                new PackedEntity { Id = 2, Flags = 3, Layer = 4, Health = 50, Position = vSum, Speed = 2.5f },
            };
            float entDist = UnsafeAndLowLevelTorture.FixedPackedEntityStride(entities, 0.016f);
            int utilRes = UnsafeAndLowLevelTorture.ExerciseUnsafeUtility(ref entities[0], out PackedEntity copiedEnt);
            int arrRt = UnsafeAndLowLevelTorture.UnsafeArrayRoundTrip(new[] { 1f, 2f, 3f, 4f });
            int atomRes = UnsafeAndLowLevelTorture.AtomicsAndLock(7);

            // 3. Math, Perlin, Easing, 2D Geometry, Matrix4x4/Quaternion, Color, InstancedBatch
            float eased = MathAndSimdTorture.GetCurve("outbounce")(0f, 10f, 0.4f);
            float fbm = MathAndSimdTorture.Fbm3D(vx, 3);
            var segA = new Segment2D { Start = Vector2.zero, End = new Vector2(10f, 10f), Tint = Color.white, Active = true };
            var segB = new Segment2D { Start = new Vector2(0f, 10f), End = new Vector2(10f, 0f), Tint = Color.cyan, Active = true };
            MathAndSimdTorture.TryIntersectSegments(segA, segB, out Vector2 hit2d);
            Vector2 snap2d = MathAndSimdTorture.ClosestPointOnSegment(segA, v2);
            Vector3 matOut = MathAndSimdTorture.TransformMatrixAndQuaternion(vx, new Vector3(15f, 45f, 0f), Vector3.one, vSum);
            Color32 col32 = MathAndSimdTorture.ColorHsvRoundTrip(Color.green, 0.25f);
            float rayRes = MathAndSimdTorture.BoundsAndRayTest(Vector3.zero, Vector3.one * 4f, new Vector3(0f, 5f, -5f), new Vector3(0f, -1f, 1f));
            var batch = new InstancedBatchBuffer(4);
            batch.Push(Matrix4x4.identity, col32, new Vector4(1f, 2f, 3f, 4f));
            int flushed = batch.FlushProperties();

            // 4. Generics, gsharedvt structs, explicit interfaces, custom enumerator, LRU, BinaryHeap, closures
            var pairRef = new TaggedPair<string, object>("alpha", strs, 1.5f);
            var pairVal = new TaggedPair<int, Vector3>(7, vx, 2.5f);
            float s1 = GenericsAndDispatchTorture.ScoreViaInterface(pairRef, 1.0f);
            float s2 = GenericsAndDispatchTorture.ScoreViaInterface(pairVal, 3.0f);
            bool eqCheck = pairRef == new TaggedPair<string, object>("alpha", strs, 1.5f);

            Result<int, string> rOk = 42;
            Result<string, string> rMapped = rOk.Map(v => v.ToString());
            rMapped.TryUnwrap(out string _, out string _);
            Option<Vector3> optV = Option<Vector3>.Some(vx);

            var vecRepo = new VectorRepository { Bias = Vector3.one };
            vecRepo.Put("hero", vx);
            vecRepo.Consume(vSum);
            Vector3 repoOut = vecRepo.GetBiased("hero") + vecRepo.Produce();

            var grid = new GridMatrix<int>(4, 4);
            grid[2, 1] = 99;
            int rowSum = 0;
            foreach (int cell in grid.GetRow(1))
            {
                rowSum += cell;
            }

            var lru = new LruCache<string, int>(4, evicted => _ticks.Add(evicted));
            lru.Set("a", 10);
            lru.TryGet("a", out int lruVal);

            var heap = new BinaryHeap<int>();
            heap.Push(30);
            heap.Push(10);
            heap.Push(20);
            int minHeap = heap.Pop();
            int bisect = GenericsAndDispatchTorture.BisectLeft(ints, 10, x => x);
            float evScore = new EventAndClosureHost().RunClosuresAndEvents(4);

            // 5. Control flow, Stream, PacketFramer, Base62, yield+finally, async Task
            int excRes = ControlFlowAndAsyncTorture.NestedExceptionFilter("42", 2);
            int sw1 = ControlFlowAndAsyncTorture.StringSwitchDispatch("resume");
            int sw2 = ControlFlowAndAsyncTorture.SparseIntSwitch(404);
            int bits = ControlFlowAndAsyncTorture.BitwiseAndSignExtensions(-5, -120, 400, 0x12345678u, 0x1122334455667788ul);
            string b62 = ControlFlowAndAsyncTorture.EncodeBase62(new byte[] { 1, 2, 3, 4, 5, 6 });

            using (var bs = new BitPackingStream())
            {
                byte[] srcBytes = new byte[] { 9, 8, 7, 6 };
                bs.Write(srcBytes, 0, srcBytes.Length);
                bs.Seek(0, SeekOrigin.Begin);
                byte[] dstBytes = new byte[4];
                bs.Read(dstBytes, 0, dstBytes.Length);
            }

            var framer = new PacketFramer();
            byte[] pkt = framer.Encode(PacketKind.StateSync, new byte[] { 10, 20, 30 });
            framer.Feed(pkt, 0, pkt.Length);
            framer.TryDequeue(out PacketKind _, out byte[] _);

            int yieldSum = 0;
            foreach (int y in ControlFlowAndAsyncTorture.YieldWithFinally(5, () => _ticks.Add(999)))
            {
                yieldSum += y;
            }
            var asyncTask = ControlFlowAndAsyncTorture.ComputeAsync(11);

            // 6. ChopChop Apache-2.0 corpus
            FileManager.LoadFromFile("canary_missing.txt", out string _);

            Debug.Log($"{plus}|{stats}|{cv}|{tc}|{parsed}|{spd}|{gen}|{pun}|{hiByte}|{chk}|{entDist}|{utilRes}|{copiedEnt.Id}|{arrRt}|{atomRes}|{eased}|{fbm}|{hit2d}|{snap2d}|{matOut}|{rayRes}|{flushed}|{s1}|{s2}|{eqCheck}|{optV.Or(Vector3.zero)}|{repoOut}|{rowSum}|{lruVal}|{minHeap}|{bisect}|{evScore}|{excRes}|{sw1}|{sw2}|{bits}|{b62}|{yieldSum}|{asyncTask.Status}");
        }
    }
}
