# How Ragwort Works

A concise map of Ragwort's 26-crate workspace: from source text (`.rg` Scheme) to Wasm running against a wasm runtime module with a generational GC. The bytecode VM was deleted on 2026-12-21.

## Pipeline Overview

```mermaid
flowchart LR
    src["Source (.rg)"] --> read["Reader & Lexer<br/>(scheme/parser, scheme/reader)"]
    read --> exp["Hygienic Expander<br/>(expander, scheme/base)"]
    exp --> core["Core AST"]
    core --> comp["Micropass Compiler (L1–L6)<br/>(compiler)"]
    comp --> wc["Wasm code generator<br/>(wasm/compiler)"]
    wc --> rt["Wasm runtime & Segmented Stack<br/>(wasm/gc)"]
    rt --> gc["Word-Region Heap & GC<br/>(types, gc-region)"]
```

## 1. Front Ends & Hygienic Macros

- **Lexing & reading** (`runtime/scheme/parser`, `runtime/scheme/reader`): Reads S-expressions into syntax objects with byte spans (`SyntaxSession`), supporting `#!fold-case` and shared syntax spans. Datum labels (`#0=`) are refused, so a small text can't read as a huge value.
- **Macro expansion** (`runtime/common/expander`, `runtime/scheme/base`):
  - Uses Racket-style **sets of scopes** for hygiene (`syntax-rules`, `syntax-case`, and cross-module macro hygiene).
  - Macro transformers are compiled and executed in the runtime *during* expansion under a fuel budget (`MACRO_FUEL`).
  - Scheme files (with `match`, structs, optional params) expand to the `Core` AST. A module can have several files, which make up one body (`runtime/scheme/base/src/load.rs`). Scheme's own libraries (`runtime/scheme/base/prelude/*.rg`) are Scheme too: they call primitives with `rg/intr`, and a host's library calls its host functions with `rg/intr` too.

## 2. The Micropass Compiler (`runtime/common/compiler`, `runtime/wasm/compiler`)

A Chez-style 10-pass optimizing compiler operating over 6 arena-allocated, lifetime-branded IRs (`L1`–`L6`). Every pass after `lower` is **iterative** (explicit worklists instead of recursion) so deeply nested or inlined code cannot overflow the host stack. Passes 1–8 are shared (`runtime/common/compiler`); the wasm code generator (`runtime/wasm/compiler`) makes Wasm from `L5`. Passes 9–10 below made bytecode and were deleted with the VM.

1. **`lower` (`Core -> L1`)**: Validates core forms and lowers module variable references into slot primitives.
2. **`letrec` (`L1 -> L2`)**: Waddell–Sarkar–Dybvig `letrec`/`letrec*` fixing into flat `Let` bindings and `Fix` SCCs.
3. **`cp0` (`L2 -> L2`)**: Source optimizer — copy/constant propagation, pure intrinsic constant folding, beta-reduction, small/single-use inlining, branch simplification, dead-binding elimination, and struct-type/field propagation.
4. **`locals` & `letrec::prune` (`L2 -> L2`)**: Unboxes local structs into their fields and prunes unused bindings.
5. **`assign` (`L2 -> L3`)**: Two-phase assignment conversion — only variables captured by a closure are heap-boxed (`MakeBox`/`Unbox`/`SetBox`); other mutated locals stay in registers.
6. **`contify` (`L3 -> L3`)**: Turns local functions whose calls all return to the same point (including self-recursive loops) into in-frame control-flow joins (`Join`/`Jump`).
7. **`closure` (`L3 -> L4`)**: Computes upvalue capture lists and splits references into `Local` vs. `Upvalue`.
8. **`l5` & `merge` (`L4 -> L5`)**: Lowers functions to an **SSA control-flow graph** of basic blocks and eliminates redundant reads.
9. **`select` (`L5 -> L6`)**: Chooses VM instructions, folds immediates (`AddImm`), numbers table and dot inline-cache hints (`TableRefHinted`, `DotRefHinted`; a dot hint place holds a table shape or a struct type and field index), and fuses test+branch (`BranchIntrinsic2`) and intrinsic+return (`TailCallIntrinsic`).
10. **`allocate` & `emit` (`L6 -> Bytecode`)**: Assigns frame registers or spill slots, resolves parallel moves, and emits 8-byte `Op` instructions, constant pools, and line/inline-scope debug tables.

Cross-module compilation (`runtime/common/front/src/module.rs`) records immutable exports and small inline templates in each module's `Interface`, allowing importing modules to inline across module boundaries.

## 3. The Virtual Machine (deleted 2026-12-21)

This section describes the bytecode VM, which is gone. The wasm runtime (`runtime/wasm/gc`) keeps segmented stacks, coroutines and fuel; see `docs/wasm-abi/`.

- **Instructions**: Fixed 8-byte `Op` enum (`crates/bytecode/core/src/op.rs`) with `u8` register operands inside a frame window, plus 280 fast-path `Intrinsic` operations and control-flow `Request`s (`apply`, `call/cc`, prompts, coroutines).
- **Execution loops**: A tight inner loop (`vm/src/run.rs`) executes within the active stack segment and exits to the outer loop (`vm/src/machine.rs`) only on segment overflow/underflow, fuel pause, non-closure calls, control requests, or host deferrals.
- **Segmented stacks & continuations**: Stack frames live in heap-allocated `Segment`s. Capturing a continuation (`call/cc` or delimited prompt capture) splits the segment into immutable `Frames` records without copying the whole stack; one-shot continuations resume in place.
- **Coroutines & host deferral**: Each coroutine is a heap `Task` that can park its segment on `co/yield` or `Reply::HostYield` (allowing async Rust hosts to suspend and resume scripts).
- **Fuel metering**: Calls and backward jumps decrement `Fuel { run, rest }`, pausing cleanly at safepoints so GC slices and host time-slicing stay deterministic.

## 4. Memory Safety, GC & Runtime Types (`runtime/common/types`, `runtime/common/gc-region`, `runtime/common/derive`)

- **Zero `unsafe` above `gc-region`**: Workspace lints forbid `unsafe_code`, `unwrap_used`, and raw pointers everywhere except `runtime/common/gc-region/src/wasm.rs`, one cast in `runtime/common/gc-region/src/boxed.rs`, and the export shims and host imports of `runtime/wasm/gc/src/abi.rs`.
- **Word-addressed heap**: The heap is a contiguous region of `Cell<u64>` words (default 64 MiB, configurable via `RAGWORT_REGION_MB`), where every GC reference is a word index rather than a raw pointer. On wasm it is linear memory taken with `memory.grow`, which never shrinks: a page that a collection frees is refunded to the tenant's budget and reused, not returned to the OS. Native tests use a plain `Box<[Cell<u64>]>`.
- **Collector (`types/src/gc`)**: 4 KiB pages (16 KiB with the `pages-16k` feature of `ragwort-common-types`), 128-byte lines, 512-byte cards, sticky mark bits for minor collections, incremental major marking, weak references and ephemerons, forwarding-header evacuation of fragmented pages, lazy sweeping, and strict memory budgets.
- **Typed descriptors (`runtime/common/derive`)**: The `objects!` macro generates both safe Rust getters/setters and the GC's field descriptors from a single declaration so they cannot disagree.
- **Wire (`types/wire.rs`)**: Encodes values for the wasm ABI. Image snapshots were deleted with the VM.

## 5. Core Data Structures

- **Tables (`types/src/table.rs`)**: Insertion-ordered hash maps with **hidden-class `Shape` trees**, 4-way inline-cached reads/writes (`TableRefHinted`), and zero-copy host-backed `ExternalTable`s.
- **Numeric tower (`runtime/common/num`)**: Heap-agnostic fixnums, arbitrary-precision bigints, exact rationals, flonums, and exact/inexact complex numbers.
- **Strings (`runtime/common/string`)**: Immutable UTF-8 strings with O(1) ASCII fast paths, Unicode case folding, interning, and external host-owned text.

## 6. Back Ends & Host Calls (`runtime/common/front`, `crates/wasm/*`)

- **Back end**: `BackendCompile` is what shared code calls while it compiles. The runtime compiles source itself (`gc_load_module`) with `ragwort-wasm-compiler`; the host generates no wasm.
- **Host calls**: The runtime and its compiler support functions of the host, which a host declares with `gc_set_hosts` (`docs/wasm-abi/host-calls-objects-scope-and-direct-reads.md`, section 4.9). A script calls one with `(rg/host name arg ...)`. The compiler trusts the flags `DISCARD` and `REORDER` of a declaration. In Rust, a host function is a plain `fn` in a static table of `HostFunction`s, which `Runtime::start` takes. Its state arrives as an external argument, so one table serves every runtime. It can load and run code on any coroutine that is not running.
- **Host values**: `ragwort::host` has three ways to name a value. A `GcRef` is a borrowed view that no later call can outlive, a `Slot` is a place on the runtime's stack, and a `Root` is an owned handle that keeps its value alive. `Host::push_external` gives a program an opaque external that stands for a value of the host, which lives until a full collection finds the external unreachable. The runtime can also read tables and vectors that the host owns, through the `ragwort.host_object` import: a host implements `ExternalTable` or `ExternalVector`. `Host::make_external_string` makes a string whose text stays on the host until a program needs its characters.
- **Async hosts**: A host call can yield to the host, which resumes the coroutine later, outside any host call. A host function does it with `Reply::HostYield` (`docs/wasm-abi/host-calls-objects-scope-and-direct-reads.md`, 4.9).
- **Wasm engines**: `ragwort-wasm-engine` holds the traits that a host needs of an engine, `Engine` and the dyn-safe `Access`. It also has every layout fact, as constants that its build script generates from `assets/ragwort_wasm_gc.layout.json`. `ragwort-wasm-wasmtime` implements the traits on wasmtime; it is the only crate with a normal dependency on wasmtime.
- **Wasm hosts**: `ragwort` is the crate that embedders use. Its module `host` is the low-level host: `Runtime` starts a runtime and gives steps, `BaseHost` works on the runtime's stack and reads objects and records in place, and `Host` adds fast paths, roots, externals, external tables and vectors, loading source and printing. The module `modules` lists the sources of Scheme's libraries. An engine crate knows no host: a host gives an instance its imports through the trait `Imports` of `ragwort-wasm-engine`.

## 7. Workspace Crate Map

Crates compiled into the runtime asset are in `runtime/`; crates that the embedder links are in `crates/`. The two sides share no crate: the layout JSON is all that `crates/` takes from the runtime. A common crate depends only on other common crates.

| Section | Crates |
|---|---|
| **Common** (`runtime/common/*`, `ragwort-common-*`) | `gc-region`, `alloc`, `derive`, `types`, `num`, `string`, `core`, `intrinsics`, `front`, `expander`, `compiler` |
| **Wasm** (`runtime/wasm/*`, `ragwort-wasm-*`) | `compiler`, `layout`, `gc` (the runtime module), `inline` (fast paths); in `crates/wasm/*`: `engine`, `wasmtime` |
| **Scheme** (`runtime/scheme/*`) | `parser`, `reader`, `base`, `printer` |
| **Embedding** | `ragwort` (in `crates/wasm/ragwort`): the modules `host` and `modules`; the embedding API is being redone on top of it |
