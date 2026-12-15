#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."

BUILDS_ROOT="${1:-/mnt/d/Temp/cpp2il-tp}"
OUT_DIR="${2:-$PWD/blobs/release}"
mkdir -p "$OUT_DIR"

VERSIONS=(2020.3.17f1 2022.3.62f2 2023.1.22f1 2023.2.22f1 6000.3.30f1 6000.7.0f1)
: > blobs.sha256

for VER in "${VERSIONS[@]}"; do
    GA="$BUILDS_ROOT/$VER/build/GameAssembly.dll"
    MD="$BUILDS_ROOT/$VER/build/Canary_Data/il2cpp_data/Metadata/global-metadata.dat"
    if [[ ! -s "$GA" || ! -s "$MD" ]]; then
        echo "Missing build artifacts for $VER under $BUILDS_ROOT/$VER/build" >&2
        exit 1
    fi
    STAGE="$(mktemp -d)"
    cp "$GA" "$STAGE/GameAssembly.dll"
    cp "$MD" "$STAGE/global-metadata.dat"
    ARCHIVE="$OUT_DIR/canary-$VER.tar.gz"
    tar -C "$STAGE" -czf "$ARCHIVE" GameAssembly.dll global-metadata.dat
    rm -rf "$STAGE"
    (cd "$OUT_DIR" && sha256sum "canary-$VER.tar.gz") >> blobs.sha256
    ls -lh "$ARCHIVE"
done

echo "Wrote $PWD/blobs.sha256:"
cat blobs.sha256
