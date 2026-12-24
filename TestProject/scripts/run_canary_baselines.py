#!/usr/bin/env python3
"""Cross-version IL2CPP canary regression runner for Cpp2IL.

Downloads minimal (GameAssembly.dll + global-metadata.dat) release blobs and
matching per-version native-hints archives into TestProject/blobs/ (verified by
TestProject/blobs.sha256 and TestProject/hints.sha256), runs Cpp2IL
`dll_il_recovery` against each Unity version in standalone (`no-hints`) and/or
hinted (`hints`) mode, builds compact deterministic baseline JSONs from
`recovery-report.json`, and checks for regressions against
TestProject/baselines/<version>.json and TestProject/baselines-hints/<version>.json.

Usage:
  python3 TestProject/scripts/run_canary_baselines.py
  python3 TestProject/scripts/run_canary_baselines.py --mode no-hints
  python3 TestProject/scripts/run_canary_baselines.py --mode hints --local-hints /path/to/hints
  python3 TestProject/scripts/run_canary_baselines.py --versions 2022.3.62f2 6000.7.0f1
  python3 TestProject/scripts/run_canary_baselines.py --update-baselines
  python3 TestProject/scripts/run_canary_baselines.py --local-builds /mnt/d/Temp/cpp2il-tp
"""

from __future__ import annotations

import argparse
import collections
import hashlib
import json
import os
import shutil
import struct
import subprocess
import sys
import tarfile
import tempfile
import urllib.request
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
TEST_PROJECT_DIR = SCRIPT_DIR.parent
REPO_ROOT = TEST_PROJECT_DIR.parent
BLOBS_DIR = TEST_PROJECT_DIR / "blobs"
BASELINES_DIR = TEST_PROJECT_DIR / "baselines"
BASELINES_HINTS_DIR = TEST_PROJECT_DIR / "baselines-hints"
SHA256_MANIFEST = TEST_PROJECT_DIR / "blobs.sha256"
HINTS_SHA256_MANIFEST = TEST_PROJECT_DIR / "hints.sha256"

DEFAULT_RELEASE_BASE_URL = (
    "https://github.com/mixa3607/Cpp2IL/releases/download/canary-blobs-v1"
)
DEFAULT_HINTS_RELEASE_BASE_URL = (
    "https://github.com/mixa3607/Cpp2IL/releases/download/canary-hints-v1"
)
DEFAULT_VERSIONS = [
    "2020.3.17f1",
    "2022.3.62f2",
    "2023.1.22f1",
    "2023.2.22f1",
    "6000.3.30f1",
    "6000.7.0f1",
]


def load_sha256_manifest(path: Path = SHA256_MANIFEST) -> dict[str, str]:
    hashes: dict[str, str] = {}
    if not path.exists():
        return hashes
    for line in path.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        parts = line.split()
        if len(parts) >= 2:
            hashes[parts[1].lstrip("*")] = parts[0].lower()
    return hashes


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest().lower()


def download_file(url: str, dest: Path) -> None:
    tmp_path = dest.with_suffix(dest.suffix + ".part")
    curl = shutil.which("curl")
    if curl:
        cmd = [
            curl, "-fSL", "--retry", "5", "--retry-delay", "2",
            "--connect-timeout", "20", "--speed-time", "30", "--speed-limit", "4096",
            "-C", "-", "-o", str(tmp_path), url,
        ]
        subprocess.run(cmd, check=True)
    else:
        with urllib.request.urlopen(url, timeout=120) as resp, tmp_path.open("wb") as out:
            shutil.copyfileobj(resp, out)
    tmp_path.replace(dest)


def ensure_blob(version: str, release_base_url: str, local_builds: Path | None, hashes: dict[str, str]) -> tuple[Path, Path]:
    if local_builds is not None:
        ga = local_builds / version / "build" / "GameAssembly.dll"
        md = local_builds / version / "build" / "Canary_Data" / "il2cpp_data" / "Metadata" / "global-metadata.dat"
        if ga.is_file() and md.is_file():
            return ga, md

    ver_dir = BLOBS_DIR / version
    ga = ver_dir / "GameAssembly.dll"
    md = ver_dir / "global-metadata.dat"
    if ga.is_file() and md.is_file():
        return ga, md

    archive_name = f"canary-{version}.tar.gz"
    archive_path = BLOBS_DIR / archive_name
    BLOBS_DIR.mkdir(parents=True, exist_ok=True)

    if not archive_path.is_file():
        url = f"{release_base_url.rstrip('/')}/{archive_name}"
        print(f"Downloading {url}...", flush=True)
        download_file(url, archive_path)

    expected = hashes.get(archive_name)
    if expected:
        actual = sha256_file(archive_path)
        if actual != expected:
            archive_path.unlink(missing_ok=True)
            raise RuntimeError(
                f"SHA-256 mismatch for {archive_name}: expected {expected}, got {actual}"
            )

    ver_dir.mkdir(parents=True, exist_ok=True)
    with tarfile.open(archive_path, "r:gz") as tf:
        for member in tf.getmembers():
            name = Path(member.name).name
            if name in ("GameAssembly.dll", "global-metadata.dat"):
                src = tf.extractfile(member)
                if src is None:
                    continue
                with src, (ver_dir / name).open("wb") as dst:
                    shutil.copyfileobj(src, dst)

    if not (ga.is_file() and md.is_file()):
        raise RuntimeError(f"Archive {archive_name} missing GameAssembly.dll or global-metadata.dat")
    return ga, md


def ensure_hints(
    version: str,
    hints_release_url: str,
    local_hints: Path | None,
    hashes: dict[str, str],
) -> tuple[Path, dict | None]:
    if local_hints is not None:
        for candidate in (
            local_hints / version / "native-hints.json",
            local_hints / f"canary-hints-{version}.json",
            local_hints / f"{version}.json",
        ):
            if candidate.is_file():
                manifest_path = candidate.parent / "manifest.json"
                manifest = (
                    json.loads(manifest_path.read_text(encoding="utf-8"))
                    if manifest_path.is_file()
                    else None
                )
                return candidate, manifest

    ver_dir = BLOBS_DIR / version
    hints_path = ver_dir / "native-hints.json"
    manifest_path = ver_dir / "manifest.json"
    if hints_path.is_file():
        manifest = (
            json.loads(manifest_path.read_text(encoding="utf-8"))
            if manifest_path.is_file()
            else None
        )
        return hints_path, manifest

    archive_name = f"canary-hints-{version}.tar.gz"
    archive_path = BLOBS_DIR / archive_name
    BLOBS_DIR.mkdir(parents=True, exist_ok=True)

    if not archive_path.is_file():
        url = f"{hints_release_url.rstrip('/')}/{archive_name}"
        print(f"Downloading {url}...", flush=True)
        download_file(url, archive_path)

    expected = hashes.get(archive_name)
    if expected:
        actual = sha256_file(archive_path)
        if actual != expected:
            archive_path.unlink(missing_ok=True)
            raise RuntimeError(
                f"SHA-256 mismatch for {archive_name}: expected {expected}, got {actual}"
            )

    ver_dir.mkdir(parents=True, exist_ok=True)
    with tarfile.open(archive_path, "r:gz") as tf:
        for member in tf.getmembers():
            name = Path(member.name).name
            if name in ("native-hints.json", "manifest.json"):
                src = tf.extractfile(member)
                if src is None:
                    continue
                with src, (ver_dir / name).open("wb") as dst:
                    shutil.copyfileobj(src, dst)

    if not hints_path.is_file():
        raise RuntimeError(f"Archive {archive_name} missing native-hints.json")
    manifest = (
        json.loads(manifest_path.read_text(encoding="utf-8"))
        if manifest_path.is_file()
        else None
    )
    return hints_path, manifest


def resolve_cpp2il_binary(explicit: Path | None) -> Path:
    if explicit is not None:
        return explicit
    candidates = [
        REPO_ROOT / "Cpp2IL" / "bin" / "Release" / "net10.0" / "Cpp2IL",
        REPO_ROOT / "Cpp2IL" / "bin" / "Release" / "net10.0" / "Cpp2IL.exe",
        REPO_ROOT / "Cpp2IL" / "bin" / "Debug" / "net10.0" / "Cpp2IL",
    ]
    for c in candidates:
        if c.is_file():
            return c
    print("Building Cpp2IL (Release, net10.0)...")
    subprocess.run(
        ["dotnet", "build", "-c", "Release", "Cpp2IL/Cpp2IL.csproj", "-f", "net10.0"],
        cwd=REPO_ROOT,
        check=True,
    )
    return candidates[0] if candidates[0].is_file() else candidates[1]


def _sort_issue_map(d: dict) -> dict:
    out = dict(d)
    if "issueCountsByCode" in out and isinstance(out["issueCountsByCode"], dict):
        out["issueCountsByCode"] = dict(sorted(out["issueCountsByCode"].items()))
    return out


def compact_baseline(
    version: str,
    metadata_version: int,
    report: dict,
    hints_manifest: dict | None = None,
) -> dict:
    """Distill full recovery-report.json into a compact, deterministic, git-diffable baseline."""
    ac_methods: dict[str, dict] = {}
    for rec in report.get("flaggedMethods", []):
        if rec.get("assembly") != "Assembly-CSharp.dll":
            continue
        key = rec.get("signature") or f"{rec.get('type')}::{rec.get('method')}"
        codes = collections.Counter(i["code"] for i in rec.get("issues", []))
        entry: dict = {"status": rec.get("status", "ok")}
        if rec.get("stackImbalance"):
            entry["stackImbalance"] = True
        if rec.get("hasNativeEhHandler"):
            entry["hasNativeEhHandler"] = True
        if rec.get("error"):
            entry["error"] = rec["error"]
        if codes:
            entry["issues"] = dict(sorted(codes.items()))
        ac_methods[key] = entry

    assemblies_sorted = {
        name: _sort_issue_map(stats)
        for name, stats in sorted(report.get("assemblies", {}).items())
    }

    out: dict = {
        "schemaVersion": 1,
        "unityVersion": version,
        "metadataVersion": metadata_version,
    }
    if hints_manifest is not None:
        producer = hints_manifest.get("producer", {})
        out["hintsProvenance"] = {
            "repo": producer.get("repo"),
            "commit": producer.get("commit"),
            "schemaVersion": hints_manifest.get("schemaVersion", 2),
            "blobsTag": hints_manifest.get("blobsTag"),
        }
    out["summary"] = _sort_issue_map(report["summary"])
    out["assemblies"] = assemblies_sorted
    out["assemblyCSharpFlagged"] = dict(sorted(ac_methods.items()))
    return out


def compare_baselines(version: str, expected: dict, actual: dict, strict: bool) -> list[str]:
    failures: list[str] = []
    exp_sum = expected["summary"]
    act_sum = actual["summary"]
    exp_ac = expected["assemblies"].get("Assembly-CSharp.dll", {})
    act_ac = actual["assemblies"].get("Assembly-CSharp.dll", {})

    if act_sum.get("crashes", 0) > 0:
        failures.append(f"{version}: crashes={act_sum['crashes']} (expected 0)")
    if act_sum.get("decompilerExceptions", 0) > exp_sum.get("decompilerExceptions", 0):
        failures.append(
            f"{version}: decompilerExceptions regressed {exp_sum.get('decompilerExceptions', 0)} -> {act_sum.get('decompilerExceptions', 0)}"
        )
    if act_ac.get("cleanMethods", 0) < exp_ac.get("cleanMethods", 0):
        failures.append(
            f"{version}: Assembly-CSharp cleanMethods regressed {exp_ac.get('cleanMethods', 0)} -> {act_ac.get('cleanMethods', 0)}"
        )

    exp_flagged = expected.get("assemblyCSharpFlagged", {})
    act_flagged = actual.get("assemblyCSharpFlagged", {})
    newly_flagged = sorted(set(act_flagged) - set(exp_flagged))
    newly_clean = sorted(set(exp_flagged) - set(act_flagged))

    worsened: list[tuple[str, dict, dict]] = []
    for k in sorted(set(act_flagged) & set(exp_flagged)):
        e_iss = exp_flagged[k].get("issues", {})
        a_iss = act_flagged[k].get("issues", {})
        if any(a_iss.get(code, 0) > e_iss.get(code, 0) for code in a_iss):
            worsened.append((k, e_iss, a_iss))

    if newly_clean:
        print(f"  [+{len(newly_clean)} newly clean in Assembly-CSharp]")
        for m in newly_clean[:5]:
            print(f"    + {m}")
    if newly_flagged:
        print(f"  [-{len(newly_flagged)} newly flagged in Assembly-CSharp]")
        for m in newly_flagged[:10]:
            print(f"    - {m}: {act_flagged[m].get('issues', act_flagged[m].get('status'))}")
        if strict:
            failures.append(f"{version}: {len(newly_flagged)} newly flagged methods in Assembly-CSharp")
    if worsened:
        print(f"  [~{len(worsened)} methods gained extra issues in Assembly-CSharp]")
        for m, e_iss, a_iss in worsened[:10]:
            print(f"    ~ {m}: {e_iss} -> {a_iss}")
        if strict:
            failures.append(f"{version}: {len(worsened)} methods gained extra issues in Assembly-CSharp")

    return failures


def run_track(
    track_name: str,
    use_hints: bool,
    cpp2il: Path,
    versions: list[str],
    release_url: str,
    local_builds: Path | None,
    blob_hashes: dict[str, str],
    hints_release_url: str,
    local_hints: Path | None,
    hint_hashes: dict[str, str],
    update_baselines: bool,
    strict: bool,
) -> tuple[list[tuple], list[str], str | None]:
    baselines_dir = BASELINES_HINTS_DIR if use_hints else BASELINES_DIR
    baselines_dir.mkdir(parents=True, exist_ok=True)
    failures: list[str] = []
    rows: list[tuple] = []
    provenance_label: str | None = None

    for ver in versions:
        ga, md = ensure_blob(ver, release_url, local_builds, blob_hashes)
        meta_ver = struct.unpack("<I", md.read_bytes()[4:8])[0]

        hints_path: Path | None = None
        hints_manifest: dict | None = None
        if use_hints:
            hints_path, hints_manifest = ensure_hints(ver, hints_release_url, local_hints, hint_hashes)
            if hints_manifest and provenance_label is None:
                prod = hints_manifest.get("producer", {})
                short = prod.get("shortCommit") or (prod.get("commit") or "")[:9]
                if short:
                    provenance_label = f"{prod.get('repo', 'kuna-il2cpp')}@{short}"

        tag = f"{ver} [{track_name}]"
        print(f"=== {ver} (metadata v{meta_ver}, {track_name}) ===")

        with tempfile.TemporaryDirectory(prefix=f"cpp2il-canary-{ver}-{track_name}-") as tmp:
            out_dir = Path(tmp) / "out"
            cmd = [
                str(cpp2il),
                "--force-binary-path", str(ga),
                "--force-metadata-path", str(md),
                "--force-unity-version", ver,
                "--use-processor", "attributeanalyzer",
                "--output-as", "dll_il_recovery",
                "--output-to", str(out_dir),
            ]
            if hints_path is not None:
                cmd.extend(["--native-hints", str(hints_path)])

            proc = subprocess.run(cmd, stdin=subprocess.DEVNULL, capture_output=True, text=True)
            if proc.returncode != 0:
                print(proc.stdout[-1500:])
                print(proc.stderr[-1500:])
                failures.append(f"{tag}: Cpp2IL exited with code {proc.returncode}")
                continue

            report_path = out_dir / "recovery-report.json"
            if not report_path.is_file():
                failures.append(f"{tag}: recovery-report.json not generated")
                continue

            report = json.loads(report_path.read_text(encoding="utf-8"))
            actual = compact_baseline(ver, meta_ver, report, hints_manifest if use_hints else None)
            ac = actual["assemblies"].get("Assembly-CSharp.dll", {})
            s = actual["summary"]
            rows.append((
                ver,
                f"v{meta_ver}",
                s.get("totalMethods", 0),
                s.get("cleanMethods", 0),
                s.get("decompilerExceptions", 0),
                s.get("crashes", 0),
                ac.get("totalMethods", 0),
                ac.get("cleanMethods", 0),
                ac.get("flaggedMethods", 0),
                ac.get("nativeEhHandlers", 0),
                ac.get("issueCountsByCode", {}).get("UninitializedLocalRead", 0),
            ))

            baseline_path = baselines_dir / f"{ver}.json"
            if update_baselines:
                baseline_path.write_text(json.dumps(actual, indent=2) + "\n", encoding="utf-8")
                print(f"  Updated {baseline_path} ({baseline_path.stat().st_size / 1024:.1f} KB)")
            elif baseline_path.is_file():
                expected = json.loads(baseline_path.read_text(encoding="utf-8"))
                failures.extend(compare_baselines(tag, expected, actual, strict))
            else:
                print(f"  No baseline yet at {baseline_path} (run with --update-baselines to create)")

    return rows, failures, provenance_label


def print_summary(title: str, rows: list[tuple]) -> None:
    print(f"\n=== {title} ===")
    print(f"{'Unity':<12} {'Meta':>5} | {'AllTot':>6} {'AllCln':>6} {'Ex':>3} {'Cr':>3} | {'AC.Tot':>6} {'AC.Cln':>6} {'AC.Flg':>6} {'AC.EH':>5} {'AC.Uninit':>9}")
    print("-" * 86)
    for r in rows:
        print(f"{r[0]:<12} {r[1]:>5} | {r[2]:>6} {r[3]:>6} {r[4]:>3} {r[5]:>3} | {r[6]:>6} {r[7]:>6} {r[8]:>6} {r[9]:>5} {r[10]:>9}")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--versions", nargs="+", default=DEFAULT_VERSIONS)
    parser.add_argument("--mode", choices=["both", "no-hints", "hints"], default="both")
    parser.add_argument("--cpp2il", type=Path, default=None)
    parser.add_argument("--release-url", default=os.environ.get("CPP2IL_CANARY_RELEASE_URL", DEFAULT_RELEASE_BASE_URL))
    parser.add_argument("--hints-release-url", default=os.environ.get("CPP2IL_CANARY_HINTS_RELEASE_URL", DEFAULT_HINTS_RELEASE_BASE_URL))
    parser.add_argument("--local-builds", type=Path, default=None)
    parser.add_argument("--local-hints", type=Path, default=None)
    parser.add_argument("--update-baselines", action="store_true")
    parser.add_argument("--strict", action="store_true", help="Fail if any previously clean Assembly-CSharp method becomes flagged")
    args = parser.parse_args()

    cpp2il = resolve_cpp2il_binary(args.cpp2il)
    blob_hashes = load_sha256_manifest(SHA256_MANIFEST)
    hint_hashes = load_sha256_manifest(HINTS_SHA256_MANIFEST)

    all_failures: list[str] = []
    summaries: list[tuple[str, list[tuple]]] = []

    if args.mode in ("both", "no-hints"):
        rows, failures, _ = run_track(
            "no-hints", False, cpp2il, args.versions,
            args.release_url, args.local_builds, blob_hashes,
            args.hints_release_url, args.local_hints, hint_hashes,
            args.update_baselines, args.strict,
        )
        summaries.append(("CROSS-VERSION CANARY SUMMARY (no-hints)", rows))
        all_failures.extend(failures)

    if args.mode in ("both", "hints"):
        rows, failures, prov = run_track(
            "native-hints", True, cpp2il, args.versions,
            args.release_url, args.local_builds, blob_hashes,
            args.hints_release_url, args.local_hints, hint_hashes,
            args.update_baselines, args.strict,
        )
        title = "CROSS-VERSION CANARY SUMMARY (native-hints" + (f", {prov})" if prov else ")")
        summaries.append((title, rows))
        all_failures.extend(failures)

    for title, rows in summaries:
        print_summary(title, rows)

    if all_failures:
        print("\nFAILURES:")
        for f in all_failures:
            print(f"  - {f}")
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
