# Utilities & Telemetry

This fork ships one standalone Python 3.10+ utility in [`utils/`](../utils/) (standard library only, no third-party `pip` packages), built-in `recovery-report.json` telemetry inside `dll_il_recovery`, and a cross-version regression runner in [`TestProject/`](../TestProject/README.md).

| Component | Role |
|:--|:--|
| [`utils/export_ida_hints.py`](../utils/export_ida_hints.py) | Exports static analysis facts from an IDA Pro database into the `ida-hints.json` sidecar consumed by `Cpp2IL --ida-hints`. |
| `recovery-report.json` | Structured per-assembly and per-method quality report emitted automatically by `Cpp2IL --output-as dll_il_recovery`. |
| [`TestProject/scripts/run_canary_baselines.py`](../TestProject/scripts/run_canary_baselines.py) | Downloads verified prebuilt IL2CPP canary blobs across Unity `2020.3`–`6000.7` and checks `recovery-report.json` against committed baselines. |

The hints sidecar is plain JSON, so any tool can produce or inspect it.

## The `--ida-hints` Sidecar

`Cpp2IL --ida-hints <path>` reads a JSON object with five optional sections. Unknown sections are ignored, missing
sections are treated as empty, and all addresses are virtual addresses (VAs) in the analyzed binary.

```json
{
  "functions": {
    "0x180001000": "0x1800012a7",
    "0x1800012b0": "0x1800013ff"
  },
  "noreturn": [
    "0x18000a040",
    "0x18000a120"
  ],
  "switches": {
    "0x180004512": {
      "start": "0x180010000",
      "default": "0x180004600",
      "reg": "rax",
      "cases": [
        { "values": [0, 1], "target": "0x180004520" },
        { "values": [2], "target": "0x180004560" }
      ]
    }
  },
  "icallThunks": {
    "0x180020100": "Namespace.Type::Method(System.Int32)"
  },
  "symbols": {
    "0x180030200": "powf"
  }
}
```

| Section | Shape | Meaning |
|:--|:--|:--|
| `functions` | `{ "0xStartVA": "0xEndVA" }` | Exact function extents, including outlined cold/tail chunks. Prevents both truncation of multi-chunk methods and overrun into adjacent helpers. `EndVA` must be greater than `StartVA`. |
| `noreturn` | `[ "0xFuncVA", ... ]` | `FUNC_NORET` native/IL2CPP throw helpers. Conditional jumps to these stubs terminate the basic block instead of falling through into dead code. |
| `switches` | `{ "0xJumpInsnVA": { "start", "default", "reg", "cases" } }` | Per indirect-jump entry: `start` is the first instruction of the switch dispatch sequence (an instruction address at or before the jump, where the index register is captured), `default` is the default target or `null`, `reg` is the index register, and `cases` maps values to targets. Used when compiler optimizations obscure the RVA table pattern. When `default` is `null`, Cpp2IL requires exactly one `ja`/`jae` bounds guard between `start` and the jump to derive the default target. |
| `icallThunks` | `{ "0xThunkVA": "Namespace.Type::Method(Signature)" }` | Compiler-outlined `il2cpp_resolve_icall` lazy-resolution wrappers mapped back to the managed internal call they resolve. `IdaHintMethodResolver` validates the arity of the mapped signature before use. |
| `symbols` | `{ "0xFuncVA": "powf" }` | Non-managed CRT math and runtime helper symbols (`powf`, `atan2f`, `sinf`, `cosf`, `fmodf`, …). Mapped to `UnityEngine.Mathf`, `System.MathF`, `System.Math`, or the CIL `rem` instruction as appropriate. |

Addresses are hex strings with a `0x` prefix; plain decimal strings are also accepted. Zero is rejected as an address.
The schema is not IDA-specific — any disassembler that can emit this JSON (Ghidra, Binary Ninja, a custom exporter)
produces a valid sidecar.

### Exporting Hints From IDA Pro

#### 1. Inside IDA Pro or headless `idat64`

`utils/export_ida_hints.py` is an IDAPython script. Run it from the GUI with **File → Script file…**, or headlessly:

```bash
idat64 -A -S"utils/export_ida_hints.py /path/to/ida-hints.json" /path/to/GameAssembly.dll.i64
```

Without an output argument the script writes to the path in `CPP2IL_IDA_HINTS_OUT`; if that variable is unset it falls
back to `ida-hints.json` beside the IDB.

#### 2. Externally through an `ida-mcp` HTTP/SSE server

```bash
python3 utils/export_ida_hints.py \
  --idb /path/to/GameAssembly.dll.i64 \
  --out ida-hints.json \
  [--mcp-url http://127.0.0.1:8737/mcp] \
  [--in-place] \
  [--instance-id <id>]
```

| Flag | Meaning |
|:--|:--|
| `--idb <path>` | IDA database to export from. Required unless `--instance-id` is given. |
| `--out <path>` | Destination JSON file. |
| `--mcp-url <url>` | `ida-mcp` endpoint; defaults to `http://127.0.0.1:8737/mcp`. |
| `--in-place` | Open `--idb` directly instead of copying it. |
| `--instance-id <id>` | Query an already-open `ida-mcp` session instead of opening the database. |

By default the script copies `--idb` to a disposable temporary `.i64` file, opens the copy, and deletes it on exit, so
the baseline database is never mutated when IDA closes it. `--in-place` disables the copy and lets IDA write to the
original database; only use it when that mutation is acceptable. `--instance-id` queries an existing session and does
not copy or open anything.

### Passing Hints to Cpp2IL

```bash
Cpp2IL --game-path /path/to/Game \
  --output-as dll_il_recovery \
  --ida-hints ida-hints.json \
  --output-to cpp2il_out
```

Hints are additive: every fact Cpp2IL can derive on its own is kept, and hints fill in what the binary alone cannot
prove (for example that a stripped throw helper never returns). The sidecar is optional; the output format is
identical with and without it.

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
- `NativeExceptionHandler`: PE `.pdata` `UNW_FLAG_EHANDLER` is present, indicating `try`/`catch`/`finally` handlers omitted from CIL.
- `NotImplemented:<mnemonic>`: an unsupported native instruction (including unconsumed packed SIMD `unpcklps`/`unpcklpd`/`shufps`).
- `UnmanagedMemoryLoad` / `UnmanagedMemoryStore`, `IndirectCall` / `IndirectJump`, `MethodNotFound`, `UnknownCallTarget`, `UnresolvedNewobj`, `DecompilerException`.

For cross-version regression testing over `recovery-report.json`, see [`TestProject/README.md`](../TestProject/README.md).
