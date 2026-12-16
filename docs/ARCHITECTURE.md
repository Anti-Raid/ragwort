# How Ragwort Works

A concise map of Ragwort's 29-crate workspace: from source text (`.rg` Scheme) to register bytecode running on a safe-Rust, generational-GC virtual machine.

## Pipeline Overview

```mermaid
flowchart LR
    src["Source (.rg)"] --> read["Reader & Lexer<br/>(scheme/parser, scheme/reader)"]
    read --> exp["Hygienic Expander<br/>(expander, scheme/base)"]
    exp --> core["Core AST"]
    core --> comp["Micropass Compiler (L1–L6)<br/>(compiler)"]
    comp --> bc["Bytecode & Modules<br/>(vm::objects)"]
    bc --> vm["Register VM & Segmented Stack<br/>(vm)"]
    vm --> gc["Word-Region Heap & GC<br/>(types, gc-region)"]
```

## 1. Front Ends & Hygienic Macros

- **Lexing & reading** (`crates/scheme/parser`, `crates/scheme/reader`): Reads S-expressions into syntax objects with byte spans (`SyntaxSession`), supporting `#!fold-case` and shared syntax spans. Datum labels (`#0=`) are refused, so a small text can't read as a huge value.
- **Macro expansion** (`crates/common/expander`, `crates/scheme/base`):
  - Uses Racket-style **sets of scopes** for hygiene (`syntax-rules`, `syntax-case`, and cross-module macro hygiene).
  - Macro transformers are compiled and executed on the VM *during* expansion under a fuel budget (`MACRO_FUEL`).
  - Scheme files (with `match`, structs, keyword/optional params) expand to the `Core` AST. A module can have several files, which make up one body (`crates/modules-core`). Scheme's own libraries (`crates/scheme/base/prelude/*.rg`) are Scheme too: they call primitives with `rg/intr` and `rg/req`, and a host's library calls its host functions with `rg/intr` too.

## 2. The Micropass Compiler (`crates/common/compiler`, `crates/bytecode/compiler`)

A Chez-style 10-pass optimizing compiler operating over 6 arena-allocated, lifetime-branded IRs (`L1`–`L6`). Every pass after `lower` is **iterative** (explicit worklists instead of recursion) so deeply nested or inlined code cannot overflow the host stack. Passes 1–8 are shared by every back end (`crates/common/compiler`); passes 9–10 make bytecode (`crates/bytecode/compiler`).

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

Cross-module compilation (`crates/common/front/src/module.rs`) records immutable exports and small inline templates in each module's `Interface`, allowing importing modules to inline across module boundaries.

## 3. The Virtual Machine (`crates/bytecode/vm`)

- **Instructions**: Fixed 8-byte `Op` enum (`crates/bytecode/core/src/op.rs`) with `u8` register operands inside a frame window, plus 280 fast-path `Intrinsic` operations and control-flow `Request`s (`apply`, `call/cc`, prompts, coroutines).
- **Execution loops**: A tight inner loop (`vm/src/run.rs`) executes within the active stack segment and exits to the outer loop (`vm/src/machine.rs`) only on segment overflow/underflow, fuel pause, non-closure calls, control requests, or host deferrals.
- **Segmented stacks & continuations**: Stack frames live in heap-allocated `Segment`s. Capturing a continuation (`call/cc` or delimited prompt capture) splits the segment into immutable `Frames` records without copying the whole stack; one-shot continuations resume in place.
- **Coroutines & host deferral**: Each coroutine is a heap `Task` that can park its segment on `co/yield` or `Reply::HostYield` (allowing async Rust hosts to suspend and resume scripts).
- **Fuel metering**: Calls and backward jumps decrement `Fuel { run, rest }`, pausing cleanly at safepoints so GC slices and host time-slicing stay deterministic.

## 4. Memory Safety, GC & Runtime Types (`crates/common/types`, `crates/common/gc-region`, `crates/common/derive`)

- **Zero `unsafe` above `gc-region`**: Workspace lints forbid `unsafe_code`, `unwrap_used`, and raw pointers everywhere except `crates/common/gc-region/src/mmap.rs` (121 LOC), `crates/common/gc-region/src/wasm.rs`, one cast in `crates/common/gc-region/src/boxed.rs`, and the export shims and host imports of `crates/wasm/gc/src/abi.rs`.
- **Word-addressed heap**: The heap is a contiguous region of `Cell<u64>` words (default 64 MiB, configurable via `RAGWORT_REGION_MB`), where every GC reference is a word index rather than a raw pointer. On Unix (`mmap` feature), unused pages are returned to the OS via `madvise(MADV_DONTNEED)` (Linux) or `MAP_FIXED` (macOS/BSD); without `mmap`, it falls back to a safe `Box<[u64]>`.
- **Collector (`types/src/gc`)**: 4 KiB pages (16 KiB with the `pages-16k` feature of `ragwort-common-types`), 128-byte lines, 512-byte cards, sticky mark bits for minor collections, incremental major marking, weak references and ephemerons, forwarding-header evacuation of fragmented pages, lazy sweeping, and strict memory budgets.
- **Typed descriptors (`crates/common/derive`)**: The `objects!` macro generates both safe Rust getters/setters and the GC's field descriptors from a single declaration so they cannot disagree.
- **Snapshots (`gc/image.rs`, `types/wire.rs`)**: Entire initialized module graphs can be serialized to `.img` snapshots and restored without recompiling or re-running startup code.

## 5. Core Data Structures

- **Tables (`types/src/table.rs`)**: Insertion-ordered hash maps with **hidden-class `Shape` trees**, 4-way inline-cached reads/writes (`TableRefHinted`), and zero-copy host-backed `ExternalTable`s.
- **Numeric tower (`crates/common/num`)**: Heap-agnostic fixnums, arbitrary-precision bigints, exact rationals, flonums, and exact/inexact complex numbers.
- **Strings (`crates/common/string`)**: Immutable UTF-8 flat strings and balanced ropes with O(1) ASCII fast paths, Unicode case folding, interning, and external host-owned text.

## 6. Back Ends & Host Calls (`crates/common/front`, `crates/common/core`, `crates/wasm/host`)

- **Back ends**: A `Backend` trait holds everything back-end-specific: its value, handle and session types, the host-call context, and coroutine control (`make_coroutine`, `resume`, `raise_in`, `close`, `kill`). Its object-safe supertrait `BackendCompile` is what shared code calls while it compiles. The bytecode `Compiler` is one back end. `Wasm<E>` is the other; it compiles forms to Wasm modules with `ragwort-wasm-compiler` and runs them on the wasm runtime in an engine.
- **Host calls**: An embedder adds Rust functions with `#[host_call]` and groups them with `#[derive(HostLibrary)]`. Arity and conversions come from the Rust signature, and the only trusted flags are `DISCARD`, `REORDER` and `FOR_FIRST`. A host call is generic over its context (`C: HostCx<'gc>`), so the same function runs on both back ends.
- **Host values**: `HostCx` has typed values for tables, shapes, symbols, vectors and strings, checked once when an argument converts. Every operation on them is a method of the context. `Kept` handles hold a value across calls and collections without copying it. `HostTable` and `HostVector` let the host own a table or vector; on wasm each access calls the host through the `ragwort.host_object` import, and nothing is copied.
- **Async hosts**: A host call replies `Reply::HostYield` to pause the run. A driver resumes the coroutine later through `Backend::resume`, outside any host call.
- **Wasm engines**: `ragwort-wasm-host` talks to the engine through the dyn-safe `Engine` and `Access` traits. `ragwort-wasm-wasmtime` implements them on wasmtime; it is the only crate with a normal dependency on wasmtime.

## 7. Workspace Crate Map

A common crate depends only on other common crates. `common/front` and `common/intrinsics` still reach `bytecode/core`; removing that needs a back end passed to the intrinsic tables.

| Section | Crates |
|---|---|
| **Common** (`crates/common/*`, `ragwort-common-*`) | `gc-region`, `alloc`, `types`, `num`, `string`, `derive`, `core`, `intrinsics`, `front`, `expander`, `compiler` |
| **Bytecode** (`crates/bytecode/*`, `ragwort-bytecode-*`) | `core`, `state`, `vm`, `intrinsics`, `verify`, `compiler` |
| **Wasm** (`crates/wasm/*`, `ragwort-wasm-*`) | `gc` (the runtime module), `inline` (fast paths), `host`, `wasmtime` |
| **Scheme** (`crates/scheme/*`) | `parser`, `reader`, `base`, `printer`, `prebuilt` |
| **Linking & Embedding** | `modules-core`, `embedding/ragwort` (package `ragwort`), `fuzz` |
