#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."

KUNA_REPO="${KUNA_REPO:-$HOME/REPOS/mixa3607/kuna-il2cpp}"
KUNA_BIN="${KUNA_BIN:-$KUNA_REPO/decompiler/target/release/kuna}"
EXPORTER_CMD="${EXPORTER_CMD:-}"
BLOBS_DIR="${BLOBS_DIR:-$PWD/blobs}"
OUT_DIR="${OUT_DIR:-$PWD/blobs/hints-release}"
BLOBS_TAG="${BLOBS_TAG:-canary-blobs-v1}"

while [[ $# -gt 0 ]]; do
    case "$1" in
        --kuna-repo) KUNA_REPO="$2"; KUNA_BIN="$KUNA_REPO/decompiler/target/release/kuna"; shift 2 ;;
        --kuna-bin) KUNA_BIN="$2"; shift 2 ;;
        --exporter-cmd) EXPORTER_CMD="$2"; shift 2 ;;
        --blobs-dir) BLOBS_DIR="$2"; shift 2 ;;
        --out-dir) OUT_DIR="$2"; shift 2 ;;
        --blobs-tag) BLOBS_TAG="$2"; shift 2 ;;
        *) echo "Unknown argument: $1" >&2; exit 1 ;;
    esac
done

if [[ ! -x "$KUNA_BIN" ]]; then
    echo "Missing kuna binary at $KUNA_BIN (build with: cd \$KUNA_REPO/decompiler && cargo build --release --bin kuna)" >&2
    exit 1
fi
if [[ -z "$EXPORTER_CMD" ]]; then
    echo "Specify --exporter-cmd '<cmd accepting --game-assembly --metadata --out --unity-version>'" >&2
    exit 1
fi

KUNA_COMMIT="$(git -C "$KUNA_REPO" rev-parse HEAD)"
KUNA_SHORT="$(git -C "$KUNA_REPO" rev-parse --short=9 HEAD)"
KUNA_REPO_URL="$(git -C "$KUNA_REPO" remote get-url origin 2>/dev/null || echo "https://github.com/mixa3607/kuna-il2cpp")"
KUNA_REPO_URL="${KUNA_REPO_URL/#git@github.com:/https://github.com/}"
KUNA_REPO_URL="${KUNA_REPO_URL%.git}"
KUNA_DIRTY="false"
if [[ -n "$(git -C "$KUNA_REPO" status --porcelain)" ]]; then
    KUNA_DIRTY="true"
fi

mkdir -p "$OUT_DIR"
VERSIONS=(2020.3.17f1 2022.3.62f2 2023.1.22f1 2023.2.22f1 6000.3.30f1 6000.7.0f1)
: > hints.sha256

for VER in "${VERSIONS[@]}"; do
    GA="$BLOBS_DIR/$VER/GameAssembly.dll"
    MD="$BLOBS_DIR/$VER/global-metadata.dat"
    if [[ ! -s "$GA" || ! -s "$MD" ]]; then
        echo "Missing blob artifacts for $VER under $BLOBS_DIR/$VER (run run_canary_baselines.py --mode no-hints first)" >&2
        exit 1
    fi

    echo "=== Exporting native-hints for $VER (kuna-il2cpp@$KUNA_SHORT) ==="
    STAGE="$(mktemp -d)"
    trap 'rm -rf "$STAGE"' EXIT

    mkdir -p "$STAGE/meta" "$STAGE/pack"
    # shellcheck disable=SC2086
    $EXPORTER_CMD --game-assembly "$GA" --metadata "$MD" --out "$STAGE/meta" --unity-version "$VER" > "$STAGE/export.log" 2>&1

    "$KUNA_BIN" il2cpp hints "$GA" --il2cpp-dir "$STAGE/meta" -o "$STAGE/pack/native-hints.json"

    python3 - "$VER" "$GA" "$MD" "$BLOBS_TAG" "$KUNA_REPO_URL" "$KUNA_COMMIT" "$KUNA_SHORT" "$KUNA_DIRTY" "$STAGE/pack/native-hints.json" "$STAGE/pack/manifest.json" <<'PY'
import hashlib, json, struct, sys
ver, ga, md, blobs_tag, repo_url, commit, short_commit, dirty, hints_path, out_path = sys.argv[1:]
def sha256(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()

with open(md, "rb") as f:
    meta_ver = struct.unpack("<I", f.read(8)[4:8])[0]
hints = json.load(open(hints_path, "r", encoding="utf-8"))
manifest = {
    "schemaVersion": hints.get("schemaVersion", 2),
    "unityVersion": ver,
    "metadataVersion": meta_ver,
    "blobsTag": blobs_tag,
    "producer": {
        "repo": repo_url,
        "commit": commit,
        "shortCommit": short_commit,
        "dirty": dirty == "true",
    },
    "inputs": {
        "gameAssemblySha256": sha256(ga),
        "globalMetadataSha256": sha256(md),
    },
    "counts": {
        "functions": len(hints.get("functions", {})),
        "noreturn": len(hints.get("noreturn", [])),
        "switches": len(hints.get("switches", {})),
        "icallThunks": len(hints.get("icallThunks", {})),
        "symbols": len(hints.get("symbols", {})),
        "eh": len(hints.get("eh", {})),
        "outlinedHelpers": len(hints.get("outlinedHelpers", {})),
        "globals": len(hints.get("globals", {})),
    },
}
with open(out_path, "w", encoding="utf-8") as f:
    json.dump(manifest, f, indent=2)
    f.write("\n")
PY

    ARCHIVE="$OUT_DIR/canary-hints-$VER.tar.gz"
    tar --sort=name --mtime='UTC 1970-01-01' --owner=0 --group=0 --numeric-owner \
        -C "$STAGE/pack" -czf "$ARCHIVE" native-hints.json manifest.json
    (cd "$OUT_DIR" && sha256sum "canary-hints-$VER.tar.gz") >> hints.sha256
    cp "$STAGE/pack/native-hints.json" "$BLOBS_DIR/$VER/native-hints.json"
    cp "$STAGE/pack/manifest.json" "$BLOBS_DIR/$VER/manifest.json"
    ls -lh "$ARCHIVE"

    rm -rf "$STAGE"
    trap - EXIT
done

cp hints.sha256 "$OUT_DIR/hints.sha256"
echo "Wrote $PWD/hints.sha256:"
cat hints.sha256
