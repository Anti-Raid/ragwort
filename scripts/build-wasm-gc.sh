#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
OUT_DIR="$ROOT/assets"
OUT_FILE="$OUT_DIR/ragwort_wasm_gc.wasm"
BUILT="$ROOT/target/wasm32-unknown-unknown/release/ragwort_wasm_gc.wasm"

cargo build \
    --manifest-path "$ROOT/Cargo.toml" \
    --target wasm32-unknown-unknown \
    --release \
    -p ragwort-wasm-gc

if [[ "${1:-}" == "--check" ]]; then
    if ! cmp -s "$BUILT" "$OUT_FILE"; then
        echo "error: $OUT_FILE is out of date; run scripts/build-wasm-gc.sh" >&2
        exit 1
    fi
    echo "ok: $OUT_FILE is up to date"
    exit 0
fi

mkdir -p "$OUT_DIR"
cp "$BUILT" "$OUT_FILE"
ls -lh "$OUT_FILE"
