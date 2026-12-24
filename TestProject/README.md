# Cross-Version IL2CPP Canary TestProject

Self-contained Unity project (MIT + Apache-2.0) used to detect IL recovery regressions and silent corruption across Unity IL2CPP generations (`2020.3` / `v27` through `6000.7` / `v112`).

## Layout

- `Assets/Scripts/Torture/`: MIT-licensed torture corpus exercising coalesced multi-field stores, `List<T>.Add` fast paths, `foreach`/enumerators, Win64 shadow-space `ToString()` spills, SIMD `Vector2`/`Vector3`/`Vector4`/`Color`/`Matrix4x4`/`Quaternion`, `unsafe`/`fixed`/`stackalloc`, explicit-layout unions, Unity `UnsafeUtility` raw IL intrinsics, deep generic inheritance, `gsharedvt` value types, explicit struct interfaces, `try/catch/when/finally`, dense/sparse/string switches, `yield+finally` iterators, `async Task<int>`, `Stream` subclassing, and `Queue<(Enum, byte[])>` framing.
- `Assets/Scripts/ChopChop/`: unmodified Apache-2.0 gameplay systems (`StateMachine`, `Pool`, `Factory`, `FileManager`, `DissolveHelper`) from `UnityTechnologies/open-project-1` (see `ATTRIBUTION.md`).
- `Assets/Editor/CanaryBuild.cs`: version-independent Win64 Release IL2CPP batch build entrypoint.
- `baselines/<unity-version>.json`: compact deterministic `recovery-report.json` baselines without native hints, committed to Git.
- `baselines-hints/<unity-version>.json`: compact deterministic `recovery-report.json` baselines with `--native-hints` (recording `hintsProvenance`), committed to Git.
- `blobs.sha256`: SHA-256 manifest of minimal (`GameAssembly.dll` + `global-metadata.dat`) per-version archives published in the `canary-blobs-v1` GitHub Release.
- `hints.sha256`: SHA-256 manifest of per-version (`native-hints.json` + `manifest.json`) archives exported by [`kuna-il2cpp`](https://github.com/mixa3607/kuna-il2cpp) and published in the `canary-hints-v1` GitHub Release.

## Running Baseline Regression Checks

No Unity Editor or Kuna installation is required — prebuilt binary blobs and matching native-hints archives are downloaded on demand into `TestProject/blobs/` (gitignored) and verified against `blobs.sha256` and `hints.sha256`:

```bash
# Run both standalone (no-hints) and --native-hints checks across all 6 Unity versions
python3 TestProject/scripts/run_canary_baselines.py --strict

# Run only one track
python3 TestProject/scripts/run_canary_baselines.py --mode no-hints --strict
python3 TestProject/scripts/run_canary_baselines.py --mode hints --strict
```

To regenerate baselines after an intentional recovery improvement:

```bash
python3 TestProject/scripts/run_canary_baselines.py --update-baselines
```

To regenerate per-version native-hints archives from a local [`kuna-il2cpp`](https://github.com/mixa3607/kuna-il2cpp) checkout:

```bash
./TestProject/scripts/package_hints.sh --kuna-repo /path/to/kuna-il2cpp --exporter-cmd "<exporter-cmd>"
```
