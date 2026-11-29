# Utilities

Two standalone Python 3.10+ utilities live in [`utils/`](../utils/). Both use the standard library only — no
third-party `pip` packages — so they run against a stock Python installation.

| Utility | Role |
|:--|:--|
| [`utils/export_ida_hints.py`](../utils/export_ida_hints.py) | Exports static analysis facts from an IDA Pro database into the `ida-hints.json` sidecar consumed by `Cpp2IL --ida-hints`. |
| [`utils/measure.py`](../utils/measure.py) | Builds and runs Cpp2IL, decompiles the recovered assembly with `ilspycmd`, scores structural/IL/semantic corruption, and runs a Roslyn semantic audit. |

The hints sidecar is plain JSON, so any tool can produce or inspect it, and `measure.py` scores any Cpp2IL build
without knowing how that build was produced.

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

## Measuring Fidelity: `utils/measure.py`

`utils/measure.py` is an end-to-end harness. In one run it:

1. builds Cpp2IL (`--configuration` / `--tfm`) unless `--skip-build` is given;
2. runs `Cpp2IL --output-as dll_il_recovery` against the target game, with or without hints;
3. decompiles the selected assembly (default `Assembly-CSharp.dll`) to a C# project with `ilspycmd`;
4. scores 16 structural, IL and semantic-corruption patterns over the produced `.cs` files;
5. runs a headless Roslyn audit (`csc.dll` from the installed .NET SDK) over those files.

### Prerequisites

- Python 3.10+;
- .NET 10 SDK (`dotnet` on `PATH`);
- [`ilspycmd`](https://www.nuget.org/packages/ilspycmd): `dotnet tool install -g ilspycmd`.

### Usage

```bash
python3 utils/measure.py --game-path /path/to/Game
python3 utils/measure.py --game-path /path/to/Game --ida-hints ida-hints.json --json summary.json
python3 utils/measure.py --report-only --cs-dir cpp2il_measure_out/cs --dll-dir cpp2il_measure_out/dll
```

### Flags

| Flag | Default | Meaning |
|:--|:--|:--|
| `--game-path <path>` | — | Game folder, `.apk`, `.xapk`, or `.ipa`. Required unless inputs are forced or `--report-only` is used. |
| `--exe-name <name>` | auto | Override the detected game executable name. |
| `--force-binary-path <path>` | — | Use this IL2CPP binary instead of detecting one. |
| `--force-metadata-path <path>` | — | Use this `global-metadata.dat` instead of detecting one. |
| `--force-unity-version <ver>` | — | Unity version to assume; must be combined with the forced binary and metadata paths. |
| `--assembly <filename>` | `Assembly-CSharp.dll` | Assembly to decompile and score. |
| `--ida-hints <path>` | — | Pass the sidecar to Cpp2IL. |
| `--no-ida-hints` | — | Run without hints, overriding sidecar auto-detection. |
| `--work-dir <path>` | `cpp2il_measure_out` | Root for Cpp2IL output, decompiled sources and reports. |
| `--cs-dir <path>` | work dir | Directory of decompiled `.cs` files to score. |
| `--dll-dir <path>` | work dir | Directory of recovered assemblies; used with `--report-only`. |
| `--cpp2il <path>` | built binary | Use a prebuilt Cpp2IL executable. |
| `--ilspycmd <path>` | `PATH` | Use a specific `ilspycmd` executable. |
| `--configuration <cfg>` | `Release` | Build configuration for Cpp2IL. |
| `--tfm <tfm>` | `net10.0` | Target framework for the Cpp2IL build. |
| `--skip-build` | off | Reuse the existing build output. |
| `--report-only` | off | Skip build, run and decompilation; score existing `--cs-dir` / `--dll-dir` outputs. |
| `--no-roslyn` | off | Skip the Roslyn audit and report pattern counts only. |
| `--focus-prefix <prefix>` | — | Add `(Focus: ...)` subset counts for files matching `<prefix>`; whole-assembly totals are always printed as well. Repeatable, e.g. `--focus-prefix MyGame/ --focus-prefix Common/` to isolate first-party namespaces from third-party plugins. |
| `--json <path>` | — | Write a machine-readable summary for regression diffing. |

`--force-binary-path` and `--force-metadata-path` select standalone binary + `global-metadata.dat` mode; `--game-path`
is then optional. `--report-only` is the only mode that does not need the game at all.

### Metric Reference

All pattern metrics count occurrences in the decompiled `.cs` files. `--focus-prefix` does not change how the files are
produced; it adds `(Focus: ...)` subset counts on top of the whole-assembly totals.

#### Explicit failure markers

| Metric | Detects |
|:--|:--|
| `NoteDecompilerIssue` | `NoteDecompilerIssue` comments emitted when Cpp2IL cannot translate an instruction or memory access. Every occurrence is a construct the decompiler knows it did not recover. |
| `ilspy_error` | Methods on which ILSpy itself failed, producing an error placeholder instead of a body. A crash means the emitted CIL was rejected outright, not merely mistyped. |

#### IL type-inference diagnostics

| Metric | Detects |
|:--|:--|
| `il_expected_mismatch` | `//IL_xxxx: Expected <type>, but got <type>` — the stack model in ILSpy disagrees with the emitted instruction's operand type. |
| `il_unknown_type` | `//IL_xxxx: Unknown result type` — ILSpy cannot infer a result type, usually from an unresolvable call or load. |
| `il_invalid_comparison` | `//IL_xxxx: Invalid comparison` — a compare/branch over operands whose types ILSpy cannot reconcile. |

These three are diagnostics, not failures: ILSpy still emits code. They are the earliest signal that the recovered CIL
is not type-correct.

#### Silent semantic corruption

| Metric | Detects |
|:--|:--|
| `discarded_out` | `out T _` at a call site, i.e. a struct-returning or lane-producing call whose result was thrown away. Usually a dropped vector/quaternion lane. |
| `empty_if` | An `if`/`else` whose body is empty or missing, meaning a conditional's body was lost during recovery. |
| `null_init_deref` | `T x = null; x.Member` — a broken `newobj` recovery where the constructed object was replaced by `null`. |
| `null_receiver_call` | `((T)null).Method(...)` — an instance call on a receiver recovered as a null constant, typically a lost `this` or lost interface dispatch. |
| `ptr_deref_cast` | `*(T*)(&...)` — raw stack/struct reinterpretation standing in for a field or lane access that was not recovered. |
| `unsafe_as` | `Unsafe.As<...>` — type punning emitted to bridge a type the decompiler could not reconcile. |
| `const_cond_branch` | `if (true)`, `if (0 == 0)` and similar constant-folded conditionals, meaning the real condition was lost. |
| `missing_method_throw` | `new MissingMethodException` — a call target that could not be resolved and was replaced by a throwing stub. |

#### Control-flow artifacts

| Metric | Detects |
|:--|:--|
| `goto_IL` | `goto IL_xxxx` edges, i.e. unstructured branches that survive because blocks could not be merged or reordered. |
| `dead_nullref` | `throw new NullReferenceException` blocks left behind by dropped null checks and guard stubs. |
| `find_entry` | `Dictionary.FindEntry` calls exposed instead of `ContainsKey`/indexer — a sign that collection access patterns were not folded back into their managed form. |

#### Roslyn audit

| Metric | Detects |
|:--|:--|
| `roslyn_syntax_errors` | Parse-stage compiler errors (e.g. `CS1002`, `CS1525`) across the decompiled files. Any parse error halts Roslyn before method-body semantic binding. |
| `roslyn_semantic_errors` | `csc` error diagnostics over the decompiled bodies — type mismatches, invalid operators (`CS0019`), invalid casts, and definite-assignment failures (`CS0165`, `CS0170`). |
| `roslyn_clean_files` | Files with zero syntax and zero semantic errors, reported as a count and as a share of the scored files. |

A clean file is the strongest available end-to-end signal: Cpp2IL emitted CIL that ILSpy turned into C#, and Roslyn
accepted that C# as well-typed code.

### Reports

Each run prints a per-metric summary for the whole assembly and, for every `--focus-prefix`, an additional
`(Focus: ...)` subset. `--report-only` prints the same report (and writes `--json` if requested) from existing
outputs; it only skips building/running Cpp2IL and `ilspycmd`. `--json <path>` writes the same data as JSON (run
configuration plus per-metric totals, focus subsets and per-file counts), which is intended to be diffed between runs
and between configurations.
