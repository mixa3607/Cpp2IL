# Recovery Progress

This document compares the recovery quality of this fork against upstream [`SamboyCoding/Cpp2IL`](https://github.com/SamboyCoding/Cpp2IL)
`development` at commit `b5ad444`. Every figure below was produced by [`utils/measure.py`](../utils/measure.py) with
identical inputs and scoring rules; the harness and its metric definitions are documented in
[`Utilities.md`](Utilities.md). Counts are occurrences in the decompiled C#; percentages are relative to the upstream
`b5ad444` baseline in the same scope.

## Benchmark Target

- **Engine and target**: Unity `2022.3.62f2` LTS, IL2CPP metadata `v31.1`, Windows `x86_64` PE (`GameAssembly.dll`).
- **Scope**: `Assembly-CSharp.dll`, `14,183` methods decompiled by `ilspycmd` into `1,108` `.cs` files.
- **Scopes measured**: the full assembly (`1,108` files) and the application scripts only (`684` files). The
  remaining `424` files are third-party plugin and middleware code, reported separately so that first-party recovery
  is not diluted by library code.

## Measured Progression

Three configurations are compared:

1. **Upstream** — `SamboyCoding/Cpp2IL` `development` at `b5ad444`.
2. **Fork, standalone** — this fork, no `--ida-hints`.
3. **Fork, hinted** — this fork with `--ida-hints ida-hints.json`.

### Full Assembly (1,108 files)

| Metric | Upstream `b5ad444` | Fork, standalone | Fork, `--ida-hints` |
|:--|--:|--:|--:|
| `NoteDecompilerIssue` | 20,036 | 2,543 (-87.3%) | **1,254 (-93.7%)** |
| `ilspy_error` | 12 | **0 (-100%)** | **0 (-100%)** |
| `il_expected_mismatch` | 25,740 | 5,239 (-79.6%) | **2,418 (-90.6%)** |
| `il_unknown_type` | 5,437 | 474 (-91.3%) | **352 (-93.5%)** |
| `il_invalid_comparison` | 983 | 68 (-93.1%) | **47 (-95.2%)** |
| `roslyn_semantic_errors` | 16,552 (+ 11 syntax-error files) | - (see note) | **1,479, 0 syntax errors (-91.1%)** |
| Clean `.cs` files (`0` Roslyn errors) | ~30% | - (see note) | **807 / 1,108 (72.8%)** |
| `empty_if` | 572 | 4 | **7 (-98.8%)** |
| `const_cond_branch` | 1,679 | 95 | **65 (-96.1%)** |
| `unsafe_as` | 467 | 26 | **8 (-98.3%)** |
| `ptr_deref_cast` | 308 | 19 | **10 (-96.8%)** |
| `null_init_deref` | 74 | 2 | **2 (-97.3%)** |
| `null_receiver_call` | 42 | 32 | **36** |
| `missing_method_throw` | 427 | 38 | **15 (-96.5%)** |
| `discarded_out` | 139 | 141 | **100 (-28.1%)** |
| `find_entry` | 102 | 22 | **21 (-79.4%)** |
| `dead_nullref` | 1,020 | 4,042 | **72 (-92.9%)** |
| `goto_IL` | 4,594 | 6,174 | **1,618 (-64.8%)** |

Within the hinted run, `CS0019` (invalid operator) fell from `5,352` to `318` (-94.1%) and `CS0165`/`CS0170`
(uninitialized variable/field) from `30` to `0` (-100%).

### Application Scripts (684 files)

| Metric | Upstream `b5ad444` | Fork, standalone | Fork, `--ida-hints` |
|:--|--:|--:|--:|
| `NoteDecompilerIssue` | 8,461 | 886 (-89.5%) | **173 (-98.0%)** |
| `ilspy_error` | 12 | **0 (-100%)** | **0 (-100%)** |
| `il_expected_mismatch` | 12,310 | 2,435 (-80.2%) | **571 (-95.4%)** |
| `il_unknown_type` | 2,185 | 116 (-94.7%) | **104 (-95.2%)** |
| `il_invalid_comparison` | 695 | 21 (-97.0%) | **15 (-97.8%)** |
| `roslyn_semantic_errors` | 8,190 | - (see note) | **407 (-95.0%)** |
| Clean `.cs` files (`0` Roslyn errors) | 179 / 684 (26.2%) | - (see note) | **559 / 684 (81.7%)** |
| `empty_if` | 348 | 4 | **4 (-98.9%)** |
| `const_cond_branch` | 765 | 35 | **15 (-98.0%)** |
| `unsafe_as` | 361 | 18 | **2 (-99.4%)** |
| `ptr_deref_cast` | 247 | 4 | **1 (-99.6%)** |
| `null_init_deref` | 28 | **0 (-100%)** | **0 (-100%)** |
| `null_receiver_call` | 29 | 15 | **17 (-41.4%)** |
| `missing_method_throw` | 0 | 7 | **0** |
| `discarded_out` | 105 | 104 | **61 (-41.9%)** |
| `find_entry` | 83 | 12 | **10 (-88.0%)** |
| `dead_nullref` | 588 | 2,477 | **27 (-95.4%)** |
| `goto_IL` | 2,161 | 4,168 | **1,000 (-53.7%)** |

**Note on `-` entries.** In the standalone configuration the `csc` body pass was blocked by `3` syntax-error files, so
no semantic or clean-file count exists for that run; those two rows are reported only for upstream and for the
`--ida-hints` run, where the parse is clean. All other rows are complete for all three configurations.

## Methodology Notes

1. **Unresolved stores now surface honestly.** Upstream `b5ad444` silently popped unresolved memory stores without
   emitting `NoteDecompilerIssue`. This fork emits `NoteDecompilerIssue("Unmanaged memory store: ...")` for every
   unresolved write, so its `NoteDecompilerIssue` counts include diagnostics upstream never produced — and the total
   still fell by `93.7%` overall and `98.0%` in application code.
2. **Why `--ida-hints` predominantly affects `dead_nullref` and `goto_IL`.** Without `FUNC_NORET` hints on stripped
   IL2CPP throw helpers (`NullReferenceException` / `IndexOutOfRangeException` stubs), the recovered CFG cannot prove
   that a null/bounds guard's throw stub never returns. That leaves fallthrough
   `throw new NullReferenceException()` blocks and unstructured `goto IL_xxxx` edges. Once `noreturn` is known,
   `InjectedCheckRemover` excises both cleanly.
3. **Why SIMD packed-lane slicing matters beyond issue counts.** Upstream's `X86InstructionSet` lifted `shufps`,
   `unpcklps` and `unpcklpd` through an undefined `XMM_TEMP` register that SSA simplified to `0f`, silently erasing
   `.y`/`.z`/`.w` vector and quaternion lanes without emitting any `NoteDecompilerIssue`. Replacing `XMM_TEMP` with
   concrete `PACKED_SLICE` lane extractions and 64-bit float-pair stores restored full 3D vector/quaternion math while
   cutting `discarded_out` (`out Vector3 _` / `out Quaternion _`) by `41.9%` in application code.

## Summary of Major Subsystem Improvements

1. **x86-64, SSE/SSE2/VEX and packed SIMD lifting** (`Cpp2IL.Core/InstructionSets/X86/`). Modularized lifter; scalar
   float/double arithmetic, conversions, `.rdata` literals and hoisted sign/abs masks (`xorps`/`andps`); IEEE-754
   `ucomiss`/`ucomisd` unordered `NaN` (`jp`/`jnp`) and `minss`/`maxss` flag semantics; packed lane extraction
   (`psrldq`, `shufps`, `pshufd`, `movhlps`, `unpckhps`) and `unpcklps` pair stores; RVA and IDA-hinted jump-table
   switches.
2. **Stack/frame provenance, Win64 PE and `gsharedvt` ABIs.** Flow-sensitive `rsp`/`rbp` tracking, Win64 stack
   argument offsets (`+0x28`), volatile `XMM0..XMM5` call clobbers, by-value >8-byte hidden-reference struct copies,
   and IL2CPP v31.1 full-generic-sharing (`gsharedvt`) trailing `il2cppRetVal` + `MethodInfo*` slots.
3. **Pruned edge-safe SSA, register-only early DCE and copy coalescing.** Critical-edge splitting and cycle-safe
   parallel phi lowering, type-safe phi propagation, register-only pre-struct DCE (`EliminateDeadRegisters`), and
   escaped-slot / GPR-vs-XMM interference guards in `CopyCoalescer`.
4. **IL2CPP runtime, virtual, interface, delegate and RGCTX dispatch.** Vtable/interface fast and slow paths,
   `VirtInvoker`/`InterfaceActionInvoker`/`GenericVirtFuncInvoker`, distinct `Il2CppType*` vs `Il2CppClass*` RGCTX
   handles, metadata init and icall guard excision, dominated `isinst`/exact-klass narrowing, concrete
   `Newobj`/`GetUninitializedObject`, and delegate constructor recovery.
5. **Aggregates, inlined enumerators, affine arrays and algebraic folding.** Multi-step value-type field chains,
   recursive struct alignment, caller-built stack struct lane writes, pre-SSA `List<T>`/`Dictionary<K,V>` enumerator
   recovery, negative-offset Euclidean floor division and byte-cursor loops in `ArrayRecovery`, `(a - b) == 0` ->
   `a == b` comparison folding, and sound AsmResolver CIL emission.
