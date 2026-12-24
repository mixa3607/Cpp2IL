# Utilities & Telemetry

This fork ships built-in `recovery-report.json` telemetry inside `dll_il_recovery`, a native static-analysis sidecar (`--native-hints`), and a cross-version regression runner in [`TestProject/`](../TestProject/README.md).

| Component | Role |
|:--|:--|
| `native-hints.json` (`--native-hints`) | Tool-agnostic static-analysis sidecar (schema v2) consumed by `Cpp2IL --native-hints` (produced by [`kuna-il2cpp`](https://github.com/mixa3607/kuna-il2cpp) `kuna il2cpp hints` or any compatible analyzer). |
| `recovery-report.json` | Structured per-assembly and per-method quality report emitted automatically by `Cpp2IL --output-as dll_il_recovery`. |
| [`TestProject/scripts/run_canary_baselines.py`](../TestProject/scripts/run_canary_baselines.py) | Downloads verified prebuilt IL2CPP canary blobs across Unity `2020.3`–`6000.7` and checks `recovery-report.json` against committed baselines. |

The hints sidecar is plain JSON, so any tool can produce or inspect it.

## The `--native-hints` Sidecar

`Cpp2IL --native-hints <path>` reads a JSON object (schema v2) with optional sections. Unknown sections are ignored,
missing sections are treated as empty, and all addresses are virtual addresses (VAs) in the analyzed binary.

```json
{
  "schemaVersion": 2,
  "functions": {
    "0x180001000": "0x1800012a7"
  },
  "noreturn": [
    "0x18000a040"
  ],
  "switches": {
    "0x180004512": {
      "start": "0x1800044f0",
      "default": "0x180004600",
      "reg": "rax",
      "cases": [
        { "values": [0, 1], "target": "0x180004520" }
      ]
    }
  },
  "icallThunks": {
    "0x180020100": "Namespace.Type::Method(System.Int32)"
  },
  "symbols": {
    "0x180030200": "powf"
  },
  "eh": {
    "0x180040000": {
      "format": "fh4",
      "isFinallyOnly": true,
      "isNoOpFinally": false,
      "catchCount": 0,
      "tryRanges": [["0x180040040", "0x1800400c0"]],
      "continuations": ["0x1800400d0"],
      "funclets": []
    }
  },
  "outlinedHelpers": {
    "0x1800288a0": { "kind": "gcBarrierIdentity" }
  },
  "globals": {
    "gcIncrementalFlag": "0x182eb5d50",
    "gcCardTable": "0x182f0c920"
  }
}
```

| Section | Shape | Meaning |
|:--|:--|:--|
| `schemaVersion` | `2` | Optional integer schema version. |
| `functions` | `{ "0xStartVA": "0xEndVA" }` | Exact function extents, including outlined cold/tail chunks and frameless leaf helpers. `EndVA` must be greater than `StartVA`. |
| `noreturn` | `[ "0xFuncVA", ... ]` | Non-returning native/IL2CPP throw helpers. |
| `switches` | `{ "0xJumpInsnVA": { "start", "default", "reg", "cases" } }` | Decoded jump-table switches. When `default` is `null`, Cpp2IL requires a single `ja`/`jae` bounds guard between `start` and the jump. |
| `icallThunks` | `{ "0xThunkVA": "Namespace.Type::Method(Signature)" }` | Compiler-outlined `il2cpp_resolve_icall` lazy-resolution wrappers mapped to managed internal calls. `NativeHintMethodResolver` validates parameter arity. |
| `symbols` | `{ "0xFuncVA": "powf" }` | Non-managed CRT math, memory (`memcpy`/`memmove`/`memset`), and runtime helper symbols. |
| `eh` | `{ "0xFuncVA": { "format", "isFinallyOnly", "isNoOpFinally", "catchCount", "tryRanges", "continuations", "funclets" } }` | Decoded MSVC x64 FH4/FH3 exception-handling metadata per managed function (enables ECMA-335 `try`/`finally` recovery and distinguishes `NativeFinallyOnly` vs `NativeCatchHandler`). |
| `outlinedHelpers` | `{ "0xHelperVA": { "kind": ... } }` | Structurally classified non-managed IL2CPP helpers (`gcBarrierIdentity`, `gcBarrierStores`, `interfaceInvoker`). |
| `globals` | `{ "name": "0xVA" }` | Structurally recovered IL2CPP runtime data globals (`gcIncrementalFlag`, `gcCardTable`). |

Addresses are hex strings with a `0x` prefix; plain decimal strings are also accepted. Zero is rejected as an address.

### Passing Hints to Cpp2IL

```bash
Cpp2IL --game-path /path/to/Game \
  --output-as dll_il_recovery \
  --native-hints native-hints.json \
  --output-to cpp2il_out
```

Hints are additive: every fact Cpp2IL can derive on its own is kept, and hints fill in what the binary alone cannot
prove. The sidecar is optional; the output format is identical with and without it.

## Recovery Telemetry: `recovery-report.json`

Every `Cpp2IL --output-as dll_il_recovery` run writes `recovery-report.json` into the `--output-to` directory alongside the recovered `.dll` files.

Top-level JSON structure:

- `schemaVersion`: integer schema version (currently `1`).
- `summary`: whole-run totals (`totalMethods`, `cleanMethods`, `flaggedMethods`, `emptyMethods`, `decompilerExceptions`, `crashes`, `stackImbalances`, `nativeEhHandlers`, `issueCountsByCode`).
- `assemblies`: per-assembly breakdown using the same counters.
- `flaggedMethods`: every method with at least one diagnostic issue, exception, stack imbalance, or PE `.pdata` native exception handler (`assembly`, `type`, `method`, `signature`, `status`, `stackImbalance`, `hasNativeEhHandler`, `error`, `issues[]`).

Notable issue codes surfaced instead of silent corruption:

- `UninitializedLocalRead`: an SSA local was read before any defining write on that path.
- `MissingCallArgument` / `MissingReturnValue`: a call argument or non-void return value fell back to a default placeholder.
- `CoalescedMultiFieldStore`: a non-constant wide store spanned multiple fields without exact recovery.
- `NativeExceptionHandler` / `NativeFinallyOnly` / `NativeCatchHandler`: PE `.pdata` `UNW_FLAG_EHANDLER` is present, indicating `try`/`catch`/`finally` handlers omitted from CIL (when `eh` hints are supplied, unrecovered handlers split into `NativeFinallyOnly` vs `NativeCatchHandler`, while recovered or no-op `finally` handlers clear the flag).
- `NotImplemented:<mnemonic>`: an unsupported native instruction (including unconsumed packed SIMD `unpcklps`/`unpcklpd`/`shufps`).
- `UnmanagedMemoryLoad` / `UnmanagedMemoryStore`, `IndirectCall` / `IndirectJump`, `MethodNotFound`, `UnknownCallTarget`, `UnresolvedNewobj`, `DecompilerException`.

For cross-version regression testing over `recovery-report.json`, see [`TestProject/README.md`](../TestProject/README.md).
