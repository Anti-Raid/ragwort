#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
OUT_DIR="$ROOT/assets"
OUT_FILE="$OUT_DIR/ragwort_wasm_gc.wasm"
OUT_JSON="$OUT_DIR/ragwort_wasm_gc.layout.json"
BUILT="$ROOT/target/wasm32-unknown-unknown/wasm-release/ragwort_wasm_gc.wasm"

# The asset must be the same on every machine, so `--check` only fails for a source change: wasm-opt is required and its
# version is pinned.
WASM_OPT_VERSION="134"
if ! command -v wasm-opt >/dev/null 2>&1 || ! command -v wasm-merge >/dev/null 2>&1; then
    echo "error: wasm-opt and wasm-merge (binaryen version $WASM_OPT_VERSION) are required; install binaryen" >&2
    exit 1
fi
WASM_OPT_FOUND="$(wasm-opt --version)"
if [[ "$WASM_OPT_FOUND" != "wasm-opt version $WASM_OPT_VERSION"* ]]; then
    echo "error: wasm-opt version $WASM_OPT_VERSION is required, found: $WASM_OPT_FOUND" >&2
    exit 1
fi

# `finish <built.wasm> <out.wasm>` merges the generated support functions into the built runtime, and optimizes the result. They replace
# the runtime's imports from `support`, and their own exports go. The features are those of the ABI's baseline that the two modules use.
FEATURES=(
    --enable-bulk-memory --enable-bulk-memory-opt --enable-nontrapping-float-to-int --enable-sign-ext --enable-mutable-globals
    --enable-tail-call --enable-multivalue --enable-reference-types
)
finish() {
    local built="$1" out="$2"
    local support="${built%.wasm}.support.wasm" merged="${built%.wasm}.merged.wasm"
    cargo run -q --manifest-path "$ROOT/Cargo.toml" -p ragwort-compiler --bin ragwort-support-module -- "$support"
    wasm-merge -g "${FEATURES[@]}" "$built" gc "$support" support -o "$merged"
    # The interpreter's small loop is only fast as a function of its own. wasm-opt does not know `#[inline(never)]` and would inline it.
    if ! grep -q quick_operations "$merged"; then
        echo "error: the runtime has no function quick_operations, which wasm-opt must not inline" >&2
        exit 1
    fi
    wasm-opt "${FEATURES[@]}" '--remove-exports=support_*' '--no-inline=*quick_operations*' -O3 --strip-debug --strip-producers "$merged" -o "$out"
}

# `--stress` builds the test-only stress runtime (the `stress` feature of ragwort-wasm-gc) in a target directory of its own and
# writes it to `target/wasm-stress/ragwort_wasm_gc.stress.wasm`. It never touches `assets/`. Tests run against it with
# `RAGWORT_TEST_RUNTIME=target/wasm-stress/ragwort_wasm_gc.stress.wasm`; `RAGWORT_STRESS_EVERY=n` makes it collect at every
# nth call that asks for room instead of every one. It also overwrites every line a sweep frees (the `poison` feature of
# ragwort-common-types), so a value read after its object died fails at once. The usual run, about three minutes:
#
#     RAGWORT_STRESS_EVERY=2 scripts/build-wasm-gc.sh --stress
#     export RAGWORT_TEST_RUNTIME=$PWD/target/wasm-stress/ragwort_wasm_gc.stress.wasm
#     cargo test -p ragwort-wasm-wasmtime --lib
#     cargo test -p ragwort-compiler --lib codegen:: -- --skip allocations_make_compiled_code_pause_for_a_due_collection
#
# The compiler crate runs only its code generator tests: the hand-assembled convention tests hold values in Rust locals. The
# skipped test checks that a step's allocations come due, which collections at every call never let happen.
#
# With `RAGWORT_STRESS_INLINE=1` compiled code allocates only through the runtime, so that its own allocations start collections
# too. This is slow, and some tests of the host and of fuel fail in it by design. For single tests, such as:
#
#     RAGWORT_STRESS_INLINE=1 RAGWORT_STRESS_EVERY=2 scripts/build-wasm-gc.sh --stress
#     cargo test -p ragwort --lib a_procedure_lives_while_its_rest_list_is_made
if [[ "${1:-}" == "--stress" ]]; then
    STRESS_DIR="$ROOT/target/wasm-stress"
    CARGO_TARGET_DIR="$STRESS_DIR" cargo build \
        --manifest-path "$ROOT/Cargo.toml" \
        --target wasm32-unknown-unknown \
        --profile wasm-release \
        -p ragwort-wasm-gc \
        --features stress
    STRESS_BUILT="$STRESS_DIR/wasm32-unknown-unknown/wasm-release/ragwort_wasm_gc.wasm"
    finish "$STRESS_BUILT" "$STRESS_DIR/ragwort_wasm_gc.stress.wasm"
    ls -lh "$STRESS_DIR/ragwort_wasm_gc.stress.wasm"
    exit 0
fi

cargo build \
    --manifest-path "$ROOT/Cargo.toml" \
    --target wasm32-unknown-unknown \
    --profile wasm-release \
    -p ragwort-wasm-gc

TMP="$ROOT/target/wasm32-unknown-unknown/wasm-release/ragwort_wasm_gc.opt.wasm"
finish "$BUILT" "$TMP"

# The layout JSON, with the arities of the intrinsics, comes from a host build of the same sources and settings
# (RAGWORT_REGION_MB) as the runtime. The tests of ragwort-wasm-inline check it against the runtime.
JSON="$ROOT/target/wasm32-unknown-unknown/wasm-release/ragwort_wasm_gc.layout.json"
cargo run -q \
    --manifest-path "$ROOT/Cargo.toml" \
    -p ragwort-wasm-layout \
    --bin ragwort-layout-json \
    -- "$JSON"

if [[ "${1:-}" == "--check" ]]; then
    if ! cmp -s "$TMP" "$OUT_FILE"; then
        echo "error: $OUT_FILE is out of date; run scripts/build-wasm-gc.sh" >&2
        exit 1
    fi
    if ! cmp -s "$JSON" "$OUT_JSON"; then
        echo "error: $OUT_JSON is out of date; run scripts/build-wasm-gc.sh" >&2
        exit 1
    fi
    echo "ok: $OUT_FILE and $OUT_JSON are up to date"
    exit 0
fi

mkdir -p "$OUT_DIR"
cp "$TMP" "$OUT_FILE"
cp "$JSON" "$OUT_JSON"
ls -lh "$OUT_FILE" "$OUT_JSON"
