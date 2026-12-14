#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
OUT_DIR="$ROOT/assets"
OUT_FILE="$OUT_DIR/ragwort_wasm_gc.wasm"
BUILT="$ROOT/target/wasm32-unknown-unknown/wasm-release/ragwort_wasm_gc.wasm"

cargo build \
    --manifest-path "$ROOT/Cargo.toml" \
    --target wasm32-unknown-unknown \
    --profile wasm-release \
    -p ragwort-wasm-gc

TMP="$BUILT"
if command -v wasm-opt >/dev/null 2>&1; then
    TMP="$ROOT/target/wasm32-unknown-unknown/wasm-release/ragwort_wasm_gc.opt.wasm"
    wasm-opt -O3 --strip-debug --strip-producers \
        --enable-bulk-memory --enable-nontrapping-float-to-int --enable-sign-ext --enable-mutable-globals \
        "$BUILT" -o "$TMP"
fi

# The descriptor comes from a host build of the same sources and settings (RAGWORT_REGION_MB) as the runtime. The tests
# of ragwort-wasm-inline check that it equals the one the runtime exports.
# The same tool appends the index of intrinsics (ragwort.intrinsics), from the same host build.
SECTIONED="$ROOT/target/wasm32-unknown-unknown/wasm-release/ragwort_wasm_gc.layout.wasm"
cargo run -q \
    --manifest-path "$ROOT/Cargo.toml" \
    -p ragwort-wasm-inline \
    --bin ragwort-layout-section \
    -- "$TMP" "$SECTIONED"
TMP="$SECTIONED"

if [[ "${1:-}" == "--check" ]]; then
    if ! cmp -s "$TMP" "$OUT_FILE"; then
        echo "error: $OUT_FILE is out of date; run scripts/build-wasm-gc.sh" >&2
        exit 1
    fi
    echo "ok: $OUT_FILE is up to date"
    exit 0
fi

mkdir -p "$OUT_DIR"
cp "$TMP" "$OUT_FILE"
ls -lh "$OUT_FILE"
