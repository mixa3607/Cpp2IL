# Cross-Version IL2CPP Canary TestProject

Self-contained Unity project (MIT + Apache-2.0) used to detect IL recovery regressions and silent corruption across Unity IL2CPP generations (`2020.3` / `v27` through `6000.7` / `v112`).

## Layout

- `Assets/Scripts/Torture/`: MIT-licensed torture corpus exercising coalesced multi-field stores, `List<T>.Add` fast paths, `foreach`/enumerators, Win64 shadow-space `ToString()` spills, SIMD `Vector2`/`Vector3`/`Vector4`/`Color`/`Matrix4x4`/`Quaternion`, `unsafe`/`fixed`/`stackalloc`, explicit-layout unions, Unity `UnsafeUtility` raw IL intrinsics, deep generic inheritance, `gsharedvt` value types, explicit struct interfaces, `try/catch/when/finally`, dense/sparse/string switches, `yield+finally` iterators, `async Task<int>`, `Stream` subclassing, and `Queue<(Enum, byte[])>` framing.
- `Assets/Scripts/ChopChop/`: unmodified Apache-2.0 gameplay systems (`StateMachine`, `Pool`, `Factory`, `FileManager`, `DissolveHelper`) from `UnityTechnologies/open-project-1` (see `ATTRIBUTION.md`).
- `Assets/Editor/CanaryBuild.cs`: version-independent Win64 Release IL2CPP batch build entrypoint.
- `baselines/<unity-version>.json`: compact deterministic `recovery-report.json` baselines committed to Git.
- `blobs.sha256`: SHA-256 manifest of minimal (`GameAssembly.dll` + `global-metadata.dat`) archives published in the `canary-blobs-v1` GitHub Release.

## Running Baseline Regression Checks

No Unity Editor is required — prebuilt release blobs are downloaded on demand into `TestProject/blobs/` (gitignored) and verified against `blobs.sha256`:

```bash
python3 TestProject/scripts/run_canary_baselines.py
python3 TestProject/scripts/run_canary_baselines.py --strict
```

To regenerate baselines after an intentional recovery improvement:

```bash
python3 TestProject/scripts/run_canary_baselines.py --update-baselines
```
