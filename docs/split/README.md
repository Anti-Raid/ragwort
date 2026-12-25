# Ragwort Wasm ABI Documentation

Ragwort's WebAssembly ABI is split into **two separate guides** depending on what you are building:

- **[Host ABI (`host/`)](host/README.md)** — **Start here if you are embedding Ragwort** in Rust, JavaScript/TypeScript, or another host language. Covers initialization, memory & GC rooting rules, values, errors, loading/running Scheme modules, coroutines, host functions (`(rg/host ...)`), GC-tracked externals, and optional direct-memory fast paths.
- **[Internal / Compiled-Code ABI (`internal/`)](internal/README.md)** — **For compiler and runtime developers.** Covers how compiled Scheme Wasm modules and the support module interact with `ragwort_wasm_gc.wasm`: continuation records, O(1) `call/cc`, winders, guards, CFG regions, native calls, GC write barriers, inline bump allocation, inline table/string ops, and the complete intrinsic export table.

> **Do embedders ever need `internal/`?** No. When your host instantiates a compiled Scheme module inside `ragwort.host_link`, simply pass `ragwort_wasm_gc.wasm`'s exports through by name — you never need to call or understand the compiled-code-only exports.

---

## Directory Map

### Host ABI (`host/`)

| File | Summary |
| --- | --- |
| [host/README.md](host/README.md) | Plain-English mental model & lifecycle overview for embedders. |
| [host/setup-and-gc.md](host/setup-and-gc.md) | Wasm requirements, memory growth (including JS `ArrayBuffer` detachment), `gc_init`, layout stamp check, GC & rooting rules, engine traps, and work/fuel budgets. |
| [host/values-stack-and-memory.md](host/values-stack-and-memory.md) | 64-bit `Value` basics, return/error conventions & status codes, Lua-style stack values (`Window`), long-lived root slots (`RootWindow`), and the scratch buffer. |
| [host/loading-and-coroutines.md](host/loading-and-coroutines.md) | `gc_load_module`, compiler options, `gc_run_*`, coroutine states, implementing `ragwort.host_link`, freeing dead modules, printing, and error tracebacks. |
| [host/host-functions-and-externals.md](host/host-functions-and-externals.md) | Declaring & handling `(rg/host ...)` functions, tail calls & host yields, nested calls into Scheme, and opaque/GC-tracked `External` handles (`external_marks`, `gch_charge`). |
| [host/optional-fast-paths.md](host/optional-fast-paths.md) | *Optional* direct-memory reads, inline short strings/flonums, and inline bump allocation using `assets/ragwort_wasm_gc.layout.json`. |
| [host/exports.md](host/exports.md) | Host-facing imports & exports (required vs. optional) and calling `gc_i_<name>` intrinsics. |

### Internal / Compiled-Code ABI (`internal/`)

| File | Summary |
| --- | --- |
| [internal/README.md](internal/README.md) | Overview of how the runtime, support module, and compiled Scheme modules fit together. |
| [internal/calling-convention-and-control.md](internal/calling-convention-and-control.md) | Full `Window` layout, continuation records, delimiters, O(1) `call/cc` & `call/ec`, winders, guards, marks, `VALUES`, pauses, the 12 support functions, closure arities/`Apply`, coroutines, `co/finally`, and host-yield chaining. |
| [internal/modules-and-codegen.md](internal/modules-and-codegen.md) | Program vectors & constants, CFG regions, known callees & native calls, GC spilling, multi-form batching, shared module helpers, source sites/tracebacks/blame/`debug-info`, and weak-root form GC. |
| [internal/layout-barriers-and-inline.md](internal/layout-barriers-and-inline.md) | `layout.json` schema & stamp, inline GC write barrier, inline bump allocation (all 8 types), inline table reads/writes (hint cells & dynamic-key probing), and inline string/cursor ops. |
| [internal/exports-and-intrinsics.md](internal/exports-and-intrinsics.md) | Compiled-code-only exports, the `gc_i_<name>` calling convention, and all 281 intrinsic exports. |

---

## Cross-Reference from `docs/wasm-abi/`

If you are coming from the original single-stream `docs/wasm-abi/` section numbers:

| Original section | New location(s) |
| --- | --- |
| §1 Module exports & memory model | [host/setup-and-gc.md](host/setup-and-gc.md) |
| §2 Values, errors, status codes & printing | [host/values-stack-and-memory.md](host/values-stack-and-memory.md), [host/loading-and-coroutines.md](host/loading-and-coroutines.md#5-printing-values-and-formatting-errors) |
| §4.1–§4.3 GC movement, collections during runs & work/fuel | [host/setup-and-gc.md](host/setup-and-gc.md#4-garbage-collection-rules-plain-english) |
| §4.4 Coroutine segmented stacks & host stack values | [host/values-stack-and-memory.md](host/values-stack-and-memory.md#3-the-current-stack-temporary-host-values) (host), [internal/calling-convention-and-control.md](internal/calling-convention-and-control.md#1-the-stack-window) (internal) |
| §4.5 Externals & `external_marks` | [host/host-functions-and-externals.md](host/host-functions-and-externals.md#2-externals-opaque-host-handles) |
| §4.6 Layout constants, JSON & stamp | [host/optional-fast-paths.md](host/optional-fast-paths.md#1-using-assetsragwort_wasm_gclayoutjson) (host), [internal/layout-barriers-and-inline.md](internal/layout-barriers-and-inline.md#1-layout-constants-json-schema--stamp) (internal) |
| §4.7 Write barrier & inline bump allocation | [host/optional-fast-paths.md](host/optional-fast-paths.md#4-inline-bump-pointer-allocation-advanced) (host), [internal/layout-barriers-and-inline.md](internal/layout-barriers-and-inline.md#2-inline-gc-write-barrier) (internal) |
| §4.8 Intrinsics (`gc_i_<name>`) | [host/exports.md](host/exports.md#8-calling-scheme-intrinsics-from-the-host-gc_i_name), [internal/exports-and-intrinsics.md](internal/exports-and-intrinsics.md#2-the-intrinsic-calling-convention-gc_i_name) |
| §4.9–§4.10 Host calls & host objects | [host/host-functions-and-externals.md](host/host-functions-and-externals.md#1-host-functions) |
| §4.11 & §4.13 Host root slots & host scope | [host/values-stack-and-memory.md](host/values-stack-and-memory.md#4-host-root-slots-long-lived-values) |
| §4.12 Inline table reads & writes | [internal/layout-barriers-and-inline.md](internal/layout-barriers-and-inline.md#4-inline-table-reads-and-writes) |
| §4.14 Host direct reads | [host/optional-fast-paths.md](host/optional-fast-paths.md#2-direct-memory-reads) |
| §4.15–§4.17 Continuation records, `Apply`, coroutines & `co/finally` | [internal/calling-convention-and-control.md](internal/calling-convention-and-control.md) |
| §4.18 Compiled programs | [internal/modules-and-codegen.md](internal/modules-and-codegen.md) |
| §4.19–§4.20 `ragwort.host_link`, `gc_run_*` & `gc_load_module` | [host/loading-and-coroutines.md](host/loading-and-coroutines.md) |
| §4.21 Source places, tracebacks, blame & `debug-info` | [internal/modules-and-codegen.md](internal/modules-and-codegen.md#6-source-places-tracebacks-blame--debug-info) |
| §4.22 Inline string operations | [internal/layout-barriers-and-inline.md](internal/layout-barriers-and-inline.md#5-inline-string-arithmetic--other-fast-paths) |
| §4.23 Freeing dead programs | [host/loading-and-coroutines.md](host/loading-and-coroutines.md#4-freeing-dead-modules) (host), [internal/modules-and-codegen.md](internal/modules-and-codegen.md#7-weak-root-form-garbage-collection) (internal) |
| §5 Export reference & `intrinsics.md` | [host/exports.md](host/exports.md), [internal/exports-and-intrinsics.md](internal/exports-and-intrinsics.md) |
