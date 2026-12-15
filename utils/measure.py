#!/usr/bin/env python3
"""Measure Cpp2IL + ilspycmd output quality on a managed Unity assembly.

The tool runs the recovery pipeline (optionally reusing an existing output
tree), scores the decompiled C# for structural decompiler artifacts, and
optionally compiles the tree with the Roslyn ``csc`` driver to count semantic
diagnostics per file.

Every metric is reported for the whole assembly and, when one or more
``--focus-prefix`` values are given, for the files below those relative path
prefixes as well.
"""

from __future__ import annotations

import argparse
import collections
import json
import re
import shutil
import subprocess
import sys
import tempfile
import time
import xml.etree.ElementTree as ElementTree
from dataclasses import dataclass
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]

ROSLYN_SEMANTIC_CODES = {
    "CS0019",
    "CS0023",
    "CS0029",
    "CS0030",
    "CS0037",
    "CS0103",
    "CS0144",
    "CS0149",
    "CS0165",
    "CS0170",
    "CS0221",
    "CS0246",
    "CS0266",
    "CS1510",
    "CS8117",
    "CS8174",
}

# Generated files that never carry recovered method bodies.
SKIPPED_SOURCES = ("AssemblyInfo.cs", "UnitySourceGeneratedAssemblyMonoScriptTypes_v1.cs")

# Parse-stage diagnostics. The CS1xxx range also contains binding errors such as
# CS1061 or CS1503, so only codes that mean "csc could not parse the file" count
# as syntax errors here; those abort semantic binding and must be reported apart
# from the ordinary method-body diagnostics.
ROSLYN_SYNTAX_CODES = {
    "CS0116",
    "CS0201",
    "CS1001",
    "CS1002",
    "CS1003",
    "CS1004",
    "CS1010",
    "CS1012",
    "CS1014",
    "CS1022",
    "CS1026",
    "CS1031",
    "CS1032",
    "CS1035",
    "CS1039",
    "CS1040",
    "CS1056",
    "CS1512",
    "CS1513",
    "CS1514",
    "CS1519",
    "CS1520",
    "CS1522",
    "CS1525",
    "CS1526",
    "CS1527",
    "CS1528",
    "CS1529",
    "CS1534",
    "CS1597",
    "CS1609",
    "CS1646",
    "CS1670",
    "CS1733",
    "CS7000",
    "CS8124",
    "CS8180",
    "CS8400",
    "CS8401",
    "CS8803",
    "CS8805",
}

# Assemblies referenced by the decompiled project that must resolve to the
# recovered output rather than to the running framework.
CORE_ASSEMBLY_NAMES = ("mscorlib.dll", "System.dll", "System.Core.dll", "System.Numerics.dll", "System.Xml.dll")

COMPILER_ERROR_LINE = re.compile(r"^(.+)\((\d+),(\d+)\): error (CS\d+): (.*)$")
NOTE_DECOMPILER_ISSUE = re.compile(r'NoteDecompilerIssue\("((?:[^"\\]|\\.)*)"\)')
NULL_LOCAL_DECLARATION = re.compile(r"^\s+([A-Za-z0-9_.<>`\[\]]+)\s+([A-Za-z0-9_]+)\s*=\s*null;$")


def run(cmd: list[str], cwd: Path | None = None) -> tuple[float, str]:
    started = time.perf_counter()
    process = subprocess.run(
        cmd, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True
    )
    elapsed = time.perf_counter() - started
    if process.returncode != 0:
        print(process.stdout)
        raise RuntimeError(f"Command failed ({process.returncode}): {' '.join(map(str, cmd))}")
    return elapsed, process.stdout


def count_null_init_deref(lines: list[str]) -> int:
    count = 0
    for index, line in enumerate(lines[:-1]):
        match = NULL_LOCAL_DECLARATION.match(line)
        if not match:
            continue
        name = match.group(2)
        for later in lines[index + 1 : index + 6]:
            if re.search(rf"\b{re.escape(name)}\s*=", later) and not re.search(
                rf"\b{re.escape(name)}\s*==", later
            ):
                break
            if re.search(rf"\b{re.escape(name)}\.", later):
                count += 1
                break
    return count


def normalize_prefix(raw: str) -> str:
    prefix = raw.strip().replace("\\", "/")
    while prefix.startswith("./"):
        prefix = prefix[2:]
    return prefix.lstrip("/")


def is_focused(relative_path: str, prefixes: list[str]) -> bool:
    return any(relative_path.startswith(prefix) for prefix in prefixes)


@dataclass
class Scores:
    files: int
    focus_files: int
    structural: collections.Counter
    structural_focus: collections.Counter
    categories: collections.Counter
    categories_focus: collections.Counter


def score_tree(cs_dir: Path, prefixes: list[str]) -> Scores:
    structural: collections.Counter = collections.Counter()
    structural_focus: collections.Counter = collections.Counter()
    categories: collections.Counter = collections.Counter()
    categories_focus: collections.Counter = collections.Counter()
    files = list(cs_dir.rglob("*.cs"))
    focus_files = 0

    for path in files:
        relative = path.relative_to(cs_dir).as_posix()
        focused = is_focused(relative, prefixes)
        focus_files += 1 if focused else 0

        text = path.read_text(encoding="utf-8", errors="ignore")
        lines = text.splitlines()
        metrics = {
            "goto_IL": len(re.findall(r"\bgoto\s+IL_", text)),
            "dead_nullref": len(re.findall(r"throw new NullReferenceException", text)),
            "find_entry": len(re.findall(r"\.FindEntry\(", text)),
            "ilspy_error": len(re.findall(r"Error decompiling|ILSpy could not", text)),
            "il_expected_mismatch": len(re.findall(r"//IL_[0-9a-fA-F]+: Expected ", text)),
            "il_unknown_type": len(re.findall(r"//IL_[0-9a-fA-F]+: Unknown result type", text)),
            "il_invalid_comparison": len(re.findall(r"//IL_[0-9a-fA-F]+: Invalid comparison", text)),
            "null_receiver_call": len(re.findall(r"\(\([^)\n]+\)null\)\.", text)),
            "null_init_deref": count_null_init_deref(lines),
            "missing_method_throw": len(re.findall(r"new MissingMethodException", text)),
            "decompilation_failed": len(re.findall(r'new (?:System\.)?Exception\("Decompilation failed:', text)),
            "const_cond_branch": len(
                re.findall(
                    r"\bif\s*\(\s*(?:true|false|\(nint\)0\s*[!=]=\s*0|0\s*[!=<>]=\s*0)\s*\)", text
                )
            ),
            "unsafe_as": len(re.findall(r"Unsafe\.As<", text)),
            "ptr_deref_cast": len(re.findall(r"\*\([^)\n]+\*\)\(&", text)),
            "discarded_out": len(re.findall(r"\bout\s+[A-Za-z0-9_.<>]+\s+_\b", text)),
            "empty_if": len(re.findall(r"\bif\s*\([^\n]+\)\s*\{\s*\}(?!\s*else\b)", text)),
        }
        for name, value in metrics.items():
            structural[name] += value
            if focused:
                structural_focus[name] += value

        for match in NOTE_DECOMPILER_ISSUE.finditer(text):
            message = match.group(1)
            category = categorize_note(message)
            categories[category] += 1
            if focused:
                categories_focus[category] += 1

    return Scores(len(files), focus_files, structural, structural_focus, categories, categories_focus)


def categorize_note(message: str) -> str:
    category = message.split(":")[0]
    if category.startswith("Method not found"):
        return "Method not found"
    if category.startswith("Invalid instruction"):
        if "Jump target not found" in message:
            return "Invalid instruction: Jump target not found"
        return "Invalid instruction: other"
    if category.startswith("Not implemented instruction"):
        return "Not implemented: " + extract_quoted_name(message)
    if category.startswith("Unknown call target"):
        return "Unknown call target: " + extract_quoted_name(message)
    return category


def extract_quoted_name(message: str) -> str:
    match = re.search(r'\\"([^\s\\"]+)', message)
    return match.group(1) if match else "unknown"


@dataclass
class RoslynResult:
    semantic: collections.Counter
    semantic_focus: collections.Counter
    syntax_errors: int
    syntax_errors_focus: int
    clean_files: int
    clean_files_focus: int


def find_csc() -> Path | None:
    try:
        output = subprocess.check_output(["dotnet", "--list-sdks"], text=True)
    except (OSError, subprocess.CalledProcessError):
        return None
    sdks = output.strip().splitlines()
    if not sdks:
        return None
    version, _, base_dir = sdks[-1].partition(" [")
    candidate = Path(base_dir.rstrip("]").strip()) / version / "Roslyn/bincore/csc.dll"
    return candidate if candidate.is_file() else None


def collect_references(csproj: Path, cs_dir: Path, dll_dir: Path) -> list[str]:
    references: list[str] = []

    for hint in ElementTree.parse(csproj).findall(".//HintPath"):
        if not hint.text:
            continue
        resolved = (cs_dir / hint.text).resolve()
        if resolved.is_file():
            references.append(f'-r:"{resolved}"')
    for name in CORE_ASSEMBLY_NAMES:
        candidate = (dll_dir / name).resolve()
        if candidate.is_file():
            flag = f'-r:"{candidate}"'
            if flag not in references:
                references.append(flag)
    return references


def run_roslyn_semantic_audit(
    cs_dir: Path, dll_dir: Path, prefixes: list[str], total_files: int, focus_files: int
) -> RoslynResult | None:
    csproj = next(cs_dir.glob("*.csproj"), None)
    csc = find_csc()
    if csproj is None or csc is None:
        return None

    references = collect_references(csproj, cs_dir, dll_dir)
    sources = [
        f'"{path}"'
        for path in sorted(cs_dir.rglob("*.cs"))
        if path.name not in SKIPPED_SOURCES
    ]

    with tempfile.TemporaryDirectory(prefix="cpp2il-measure-") as scratch:
        scratch_dir = Path(scratch)
        response_file = scratch_dir / "audit.rsp"
        output_assembly = scratch_dir / "audit.dll"
        response_file.write_text(
            "\n".join(
                [
                    "-nostdlib",
                    "-target:library",
                    "-unsafe",
                    "-langversion:latest",
                    f'-out:"{output_assembly}"',
                    *references,
                    *sources,
                ]
            ),
            encoding="utf-8",
        )
        process = subprocess.run(
            ["dotnet", str(csc), "-noconfig", f"@{response_file}"],
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
        )

    semantic: collections.Counter = collections.Counter()
    semantic_focus: collections.Counter = collections.Counter()
    syntax_errors = 0
    syntax_errors_focus = 0
    affected_files: set[str] = set()
    affected_focus_files: set[str] = set()

    for line in process.stdout.splitlines():
        match = COMPILER_ERROR_LINE.match(line)
        if not match:
            continue
        file_path, _, _, code, message = match.groups()
        try:
            relative = Path(file_path).resolve().relative_to(cs_dir).as_posix()
        except ValueError:
            relative = Path(file_path).name
        focused = is_focused(relative, prefixes)

        if code == "CS0103" and "_003CPrivateImplementationDetails_003E" in message:
            continue
        if code in ROSLYN_SEMANTIC_CODES:
            semantic[code] += 1
            if focused:
                semantic_focus[code] += 1
        elif code in ROSLYN_SYNTAX_CODES:
            syntax_errors += 1
            if focused:
                syntax_errors_focus += 1
        else:
            continue

        affected_files.add(relative)
        if focused:
            affected_focus_files.add(relative)

    return RoslynResult(
        semantic=semantic,
        semantic_focus=semantic_focus,
        syntax_errors=syntax_errors,
        syntax_errors_focus=syntax_errors_focus,
        clean_files=total_files - len(affected_files),
        clean_files_focus=focus_files - len(affected_focus_files),
    )


def cpp2il_command(args: argparse.Namespace, dll_dir: Path, hints: Path | None) -> list[str]:
    executable = args.cpp2il_path or REPO_ROOT / "Cpp2IL" / "bin" / args.configuration / args.tfm / "Cpp2IL.dll"
    command = ["dotnet", str(executable)] if executable.suffix.lower() == ".dll" else [str(executable)]

    if args.force_binary_path:
        command.extend(
            [
                "--force-binary-path",
                str(args.force_binary_path),
                "--force-metadata-path",
                str(args.force_metadata_path),
                "--force-unity-version",
                str(args.force_unity_version),
            ]
        )
    else:
        command.extend(["--game-path", str(args.game_path)])
        if args.exe_name:
            command.extend(["--exe-name", args.exe_name])

    command.extend(["--output-as", "dll_il_recovery", "--output-to", str(dll_dir)])
    if hints is not None:
        command.extend(["--ida-hints", str(hints)])
    return command


def resolve_hints(args: argparse.Namespace, work_dir: Path) -> Path | None:
    if args.ida_hints is not None:
        return args.ida_hints
    if args.no_ida_hints:
        return None
    candidate = work_dir / "ida-hints.json"
    return candidate if candidate.is_file() else None


def run_pipeline(
    args: argparse.Namespace, work_dir: Path, cs_dir: Path, dll_dir: Path
) -> None:
    work_dir.mkdir(parents=True, exist_ok=True)

    if not args.skip_build:
        print(f"Building Cpp2IL ({args.configuration}, {args.tfm})...")
        elapsed, _ = run(
            [
                "dotnet",
                "build",
                str(REPO_ROOT / "Cpp2IL" / "Cpp2IL.csproj"),
                "-c",
                args.configuration,
                "-f",
                args.tfm,
            ]
        )
        print(f"  Built in {elapsed:.1f}s")

    for directory in (dll_dir, cs_dir):
        if directory.exists():
            shutil.rmtree(directory)
        directory.mkdir(parents=True)

    hints = resolve_hints(args, work_dir)
    elapsed, log = run(cpp2il_command(args, dll_dir, hints))
    (work_dir / "cpp2il.log").write_text(log, encoding="utf-8")
    print(f"Cpp2IL finished in {elapsed:.1f}s")

    elapsed, log = run(
        [
            str(args.ilspycmd),
            "--disable-updatecheck",
            "--ignore-decompilation-errors",
            "--nested-directories",
            "-p",
            "-r",
            str(dll_dir),
            "-o",
            str(cs_dir),
            str(dll_dir / args.assembly),
        ]
    )
    (work_dir / "ilspy.log").write_text(log, encoding="utf-8")
    print(f"ILSpy finished in {elapsed:.1f}s")


def format_focus(value: int, focused_value: int, has_focus: bool) -> str:
    return f" (Focus: {focused_value})" if has_focus else ""


def format_ratio(clean: int, total: int) -> str:
    percent = 100.0 * clean / total if total else 0.0
    return f"{clean} / {total} ({percent:.1f}%)"


def print_report(
    args: argparse.Namespace, scores: Scores, roslyn: RoslynResult | None, has_focus: bool
) -> None:
    assembly = Path(args.assembly).stem
    print(f"\n=== {assembly} ({scores.files} files) ===")

    issue_total = sum(scores.categories.values())
    issue_focus = sum(scores.categories_focus.values())
    print(f"Total NoteDecompilerIssue: {issue_total}{format_focus(issue_total, issue_focus, has_focus)}")
    for name, value in sorted(scores.structural.items()):
        print(f"  {name}: {value}{format_focus(value, scores.structural_focus[name], has_focus)}")

    if roslyn is not None:
        semantic_total = sum(roslyn.semantic.values())
        semantic_focus = sum(roslyn.semantic_focus.values())
        print(
            f"roslyn_semantic_errors: {semantic_total}"
            f"{format_focus(semantic_total, semantic_focus, has_focus)}"
        )
        for code, count in roslyn.semantic.most_common():
            print(f"    {code}: {count}{format_focus(count, roslyn.semantic_focus[code], has_focus)}")
        print(
            f"roslyn_syntax_errors: {roslyn.syntax_errors}"
            f"{format_focus(roslyn.syntax_errors, roslyn.syntax_errors_focus, has_focus)}"
        )
        if roslyn.syntax_errors > 0 and semantic_total == 0:
            print(
                "  note: csc stopped at syntax errors before method-body semantic binding;"
                " the semantic counts are incomplete."
            )

        clean_line = f"roslyn_clean_files: {format_ratio(roslyn.clean_files, scores.files)}"
        if has_focus:
            clean_line += f" (Focus: {format_ratio(roslyn.clean_files_focus, scores.focus_files)})"
        print(clean_line)
    elif not args.no_roslyn:
        print("roslyn_semantic_errors: unavailable (no decompiled project, dotnet SDK or csc.dll)")

    print("\nTop NoteDecompilerIssue categories:")
    for category, count in scores.categories.most_common(25):
        focus = f" (Focus: {scores.categories_focus[category]:4d})" if has_focus else ""
        print(f"  {count:5d}{focus} | {category}")


def build_json_report(
    args: argparse.Namespace,
    scores: Scores,
    roslyn: RoslynResult | None,
    has_focus: bool,
    cs_dir: Path,
    dll_dir: Path,
) -> dict:
    def metric(name: str) -> dict:
        entry = {"total": scores.structural[name]}
        if has_focus:
            entry["focus"] = scores.structural_focus[name]
        return entry

    issue_total = sum(scores.categories.values())
    categories = {
        category: {"total": count, **({"focus": scores.categories_focus[category]} if has_focus else {})}
        for category, count in scores.categories.most_common()
    }

    report: dict = {
        "assembly": args.assembly,
        "cs_dir": str(cs_dir),
        "dll_dir": str(dll_dir),
        "files": {"total": scores.files},
        "structural": {name: metric(name) for name in sorted(scores.structural)},
        "note_decompiler_issue": {
            "total": issue_total,
            "categories": categories,
        },
        "roslyn": None,
    }
    if has_focus:
        report["files"]["focus"] = scores.focus_files
        report["note_decompiler_issue"]["focus"] = sum(scores.categories_focus.values())

    if roslyn is not None:
        roslyn_report: dict = {
            "semantic_errors": {
                code: {
                    "total": count,
                    **({"focus": roslyn.semantic_focus[code]} if has_focus else {}),
                }
                for code, count in roslyn.semantic.most_common()
            },
            "syntax_errors": {"total": roslyn.syntax_errors},
            "clean_files": {"total": roslyn.clean_files},
        }
        if has_focus:
            roslyn_report["syntax_errors"]["focus"] = roslyn.syntax_errors_focus
            roslyn_report["clean_files"]["focus"] = roslyn.clean_files_focus
        report["roslyn"] = roslyn_report

    return report


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Run Cpp2IL + ilspycmd on a Unity game and report decompilation metrics.",
        formatter_class=argparse.ArgumentDefaultsHelpFormatter,
    )
    parser.add_argument(
        "--game-path",
        type=Path,
        help="Unity game directory, .apk, .xapk or .ipa. Required unless --report-only or --force-binary-path is used.",
    )
    parser.add_argument("--exe-name", help="Executable name override passed to Cpp2IL as --exe-name.")
    parser.add_argument(
        "--force-binary-path",
        type=Path,
        help="Standalone GameAssembly binary for Cpp2IL --force-binary-path.",
    )
    parser.add_argument(
        "--force-metadata-path",
        type=Path,
        help="Standalone global-metadata.dat for Cpp2IL --force-metadata-path.",
    )
    parser.add_argument(
        "--force-unity-version",
        help="Unity version string for Cpp2IL --force-unity-version.",
    )
    parser.add_argument(
        "--assembly",
        default="Assembly-CSharp.dll",
        help="Managed assembly inside the recovered dll directory to decompile and score.",
    )
    parser.add_argument(
        "--ida-hints",
        type=Path,
        help="ida-hints.json to pass to Cpp2IL (defaults to <work-dir>/ida-hints.json if present).",
    )
    parser.add_argument(
        "--no-ida-hints",
        action="store_true",
        help="Never pass --ida-hints, even when <work-dir>/ida-hints.json exists.",
    )
    parser.add_argument(
        "--work-dir",
        type=Path,
        default=Path("cpp2il_measure_out"),
        help="Working directory holding dll/, cs/, cpp2il.log and ilspy.log.",
    )
    parser.add_argument(
        "--cs-dir",
        type=Path,
        help="Decompiled C# directory (defaults to <work-dir>/cs).",
    )
    parser.add_argument(
        "--dll-dir",
        type=Path,
        help="Recovered DLL directory used for Roslyn core references (defaults to <work-dir>/dll).",
    )
    parser.add_argument(
        "--cpp2il",
        type=Path,
        dest="cpp2il_path",
        help="Cpp2IL executable or Cpp2IL.dll (defaults to the built binary in this repository).",
    )
    parser.add_argument(
        "--ilspycmd",
        default=shutil.which("ilspycmd") or "ilspycmd",
        help="ilspycmd executable.",
    )
    parser.add_argument(
        "--configuration",
        default="Release",
        help="MSBuild configuration used when building Cpp2IL.",
    )
    parser.add_argument(
        "--tfm",
        default="net10.0",
        help="Target framework used when building and running Cpp2IL from source.",
    )
    parser.add_argument("--skip-build", action="store_true", help="Skip the dotnet build of Cpp2IL.")
    parser.add_argument(
        "--report-only",
        action="store_true",
        help="Skip Cpp2IL and ilspycmd and score the existing C# tree.",
    )
    parser.add_argument(
        "--no-roslyn",
        action="store_true",
        help="Skip the headless Roslyn csc semantic check.",
    )
    parser.add_argument(
        "--focus-prefix",
        action="append",
        default=[],
        metavar="PREFIX",
        help="Relative path prefix to report focused subset metrics for; repeatable.",
    )
    parser.add_argument("--json", type=Path, help="Write a structured JSON report to this path.")

    args = parser.parse_args(argv)

    forced = [args.force_binary_path, args.force_metadata_path, args.force_unity_version]
    if any(value is not None for value in forced) and not all(value is not None for value in forced):
        parser.error(
            "--force-binary-path, --force-metadata-path and --force-unity-version must be given together"
        )
    if not args.report_only and args.force_binary_path is None and args.game_path is None:
        parser.error("--game-path is required unless --report-only or --force-binary-path is used")
    if not args.report_only and args.game_path is not None and not args.game_path.exists():
        parser.error(f"--game-path does not exist: {args.game_path}")
    if args.ida_hints is not None and not args.ida_hints.is_file():
        parser.error(f"--ida-hints does not point at a file: {args.ida_hints}")
    return args


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)

    work_dir = args.work_dir.expanduser()
    cs_dir = (args.cs_dir or work_dir / "cs").expanduser()
    dll_dir = (args.dll_dir or work_dir / "dll").expanduser()
    prefixes = [normalize_prefix(prefix) for prefix in args.focus_prefix if normalize_prefix(prefix)]
    has_focus = bool(prefixes)

    if not args.report_only:
        run_pipeline(args, work_dir, cs_dir, dll_dir)

    if not cs_dir.is_dir():
        print(f"error: decompiled C# directory does not exist: {cs_dir}", file=sys.stderr)
        return 1

    scores = score_tree(cs_dir, prefixes)
    roslyn = None
    if not args.no_roslyn:
        roslyn = run_roslyn_semantic_audit(cs_dir, dll_dir, prefixes, scores.files, scores.focus_files)

    print_report(args, scores, roslyn, has_focus)

    if args.json is not None:
        path = args.json.expanduser()
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(
            json.dumps(
                build_json_report(args, scores, roslyn, has_focus, cs_dir, dll_dir), indent=2
            )
            + "\n",
            encoding="utf-8",
        )
        print(f"\nWrote {path}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
