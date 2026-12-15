#!/usr/bin/env python3
"""Cross-version IL2CPP canary regression runner for Cpp2IL.

Downloads minimal (GameAssembly.dll + global-metadata.dat) release blobs into
TestProject/blobs/ (verified by TestProject/blobs.sha256), runs Cpp2IL
`dll_il_recovery` against each Unity version, builds a compact deterministic
baseline JSON from `recovery-report.json`, and checks for regressions against
TestProject/baselines/<version>.json.

Usage:
  python3 TestProject/scripts/run_canary_baselines.py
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
SHA256_MANIFEST = TEST_PROJECT_DIR / "blobs.sha256"

DEFAULT_RELEASE_BASE_URL = (
    "https://github.com/mixa3607/Cpp2IL/releases/download/canary-blobs-v1"
)
DEFAULT_VERSIONS = [
    "2020.3.17f1",
    "2022.3.62f2",
    "2023.1.22f1",
    "2023.2.22f1",
    "6000.3.30f1",
    "6000.7.0f1",
]


def load_sha256_manifest() -> dict[str, str]:
    hashes: dict[str, str] = {}
    if not SHA256_MANIFEST.exists():
        return hashes
    for line in SHA256_MANIFEST.read_text(encoding="utf-8").splitlines():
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


def compact_baseline(version: str, metadata_version: int, report: dict) -> dict:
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

    return {
        "schemaVersion": 1,
        "unityVersion": version,
        "metadataVersion": metadata_version,
        "summary": _sort_issue_map(report["summary"]),
        "assemblies": assemblies_sorted,
        "assemblyCSharpFlagged": dict(sorted(ac_methods.items())),
    }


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


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--versions", nargs="+", default=DEFAULT_VERSIONS)
    parser.add_argument("--cpp2il", type=Path, default=None)
    parser.add_argument("--release-url", default=os.environ.get("CPP2IL_CANARY_RELEASE_URL", DEFAULT_RELEASE_BASE_URL))
    parser.add_argument("--local-builds", type=Path, default=None)
    parser.add_argument("--update-baselines", action="store_true")
    parser.add_argument("--strict", action="store_true", help="Fail if any previously clean Assembly-CSharp method becomes flagged")
    args = parser.parse_args()

    cpp2il = resolve_cpp2il_binary(args.cpp2il)
    hashes = load_sha256_manifest()
    BASELINES_DIR.mkdir(parents=True, exist_ok=True)

    all_failures: list[str] = []
    rows: list[tuple] = []

    for ver in args.versions:
        ga, md = ensure_blob(ver, args.release_url, args.local_builds, hashes)
        meta_ver = struct.unpack("<I", md.read_bytes()[4:8])[0]
        print(f"=== {ver} (metadata v{meta_ver}) ===")

        with tempfile.TemporaryDirectory(prefix=f"cpp2il-canary-{ver}-") as tmp:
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
            proc = subprocess.run(cmd, stdin=subprocess.DEVNULL, capture_output=True, text=True)
            if proc.returncode != 0:
                print(proc.stdout[-1500:])
                print(proc.stderr[-1500:])
                all_failures.append(f"{ver}: Cpp2IL exited with code {proc.returncode}")
                continue

            report_path = out_dir / "recovery-report.json"
            if not report_path.is_file():
                all_failures.append(f"{ver}: recovery-report.json not generated")
                continue

            report = json.loads(report_path.read_text(encoding="utf-8"))
            actual = compact_baseline(ver, meta_ver, report)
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

            baseline_path = BASELINES_DIR / f"{ver}.json"
            if args.update_baselines:
                baseline_path.write_text(json.dumps(actual, indent=2) + "\n", encoding="utf-8")
                print(f"  Updated {baseline_path} ({baseline_path.stat().st_size / 1024:.1f} KB)")
            elif baseline_path.is_file():
                expected = json.loads(baseline_path.read_text(encoding="utf-8"))
                all_failures.extend(compare_baselines(ver, expected, actual, args.strict))
            else:
                print(f"  No baseline yet at {baseline_path} (run with --update-baselines to create)")

    print("\n=== CROSS-VERSION CANARY SUMMARY ===")
    print(f"{'Unity':<12} {'Meta':>5} | {'AllTot':>6} {'AllCln':>6} {'Ex':>3} {'Cr':>3} | {'AC.Tot':>6} {'AC.Cln':>6} {'AC.Flg':>6} {'AC.EH':>5} {'AC.Uninit':>9}")
    print("-" * 86)
    for r in rows:
        print(f"{r[0]:<12} {r[1]:>5} | {r[2]:>6} {r[3]:>6} {r[4]:>3} {r[5]:>3} | {r[6]:>6} {r[7]:>6} {r[8]:>6} {r[9]:>5} {r[10]:>9}")

    if all_failures:
        print("\nFAILURES:")
        for f in all_failures:
            print(f"  - {f}")
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
