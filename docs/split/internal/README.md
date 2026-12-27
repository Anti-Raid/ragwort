# Ragwort Internal / Compiled-Code ABI

This guide documents the contract between **compiled Scheme WebAssembly modules**, the **support module**, and the **`ragwort_wasm_gc.wasm` runtime**.

You only need these documents if you are working on Ragwort's compiler (`ragwort-compiler`), inline Wasm code generator (`ragwort-wasm-inline`), or Wasm runtime (`ragwort-wasm-gc`), or if you are building a custom Wasm compiler targeting Ragwort.

> **Embedding Ragwort from Rust, JavaScript, or another host language?** You do *not* need anything in this folder — start with the [Host ABI](../host/README.md) instead. When instantiating compiled Scheme modules, your host simply passes the runtime's internal exports through by name.

---

## How the Pieces Fit Together

When Ragwort runs Scheme code, three WebAssembly modules cooperate through a single shared linear `memory` and a single shared `funcref` table (`env.table`):

1. **`ragwort_wasm_gc.wasm` (the runtime):**
   Owns the garbage-collected heap (**arena**), coroutine stack segments, global runtime windows (`Window`, `RootWindow`, `alloc`, `table_reads`), and all runtime exports: `gch_*` for hosts, `gcc_*` for compiled code, `gc_*` for both, and `gci_*` for the intrinsics.
2. **The Support Module (embedded inside `ragwort_wasm_gc.wasm`):**
   A tiny Wasm module whose bytes live at `gch_support_module()`. It fills `support.count` (17) slots of `env.table`, right above the runtime's own functions, with shared runtime trampolines (`ReturnToHost`, `RaiseToHost`, `Start`, `Finish`, `EscapeExit`, `Wind`, `Apply`, `YieldToHost`, `HostYieldToHost`, `NextForm`, `Underflow`, `RunForms`) and the entries that the runtime calls to run compiled code (`EnterResume`, `EnterRaiseIn`, `EnterClose`, `EnterApply`, `ContinueRun`).
3. **Compiled Scheme Modules (emitted by `ragwort-compiler`):**
   Each loaded file (or batch of forms) compiles to a Wasm module with **no memory or table of its own**. It imports `memory`, `env.table`, `env.table_base`, whichever `gc_*` / `gcc_*` / `gci_*` exports it calls, and host-function imports (`ragwort.host_call` / `ragwort.host/<name>`). It registers its functions into `env.table` starting at `env.table_base`, and exports `init(root)` (or `init<k>(root)` for multi-form modules).

### Why Compiled Scheme Doesn't Use the Wasm Call Stack

WebAssembly's native call stack cannot be inspected by a garbage collector, paused in the middle of execution, switched between coroutines, or copied for `call/cc`.

To support all of those cleanly in standard Wasm, Ragwort keeps Scheme call frames in **continuation records** on a GC-managed heap stack (**segment**), and uses Wasm tail calls (`return_call` / `return_call_indirect`) for every call and return:

- The Wasm stack stays 1 frame deep no matter how deeply Scheme recurses.
- Pausing for fuel/GC, switching coroutines, raising exceptions, and capturing continuations (`call/cc`) all work directly on the heap segment in O(1) time.
- Small leaf functions that never pause, switch, or capture can still be called with a plain Wasm `call` ("native calls") for speed.

---

## Reading Guide

| Document | What it covers |
| --- | --- |
| [Calling Convention, Continuations & Coroutines](calling-convention-and-control.md) | Full 64-byte `Window` layout, continuation records, delimiters, O(1) `call/cc` & `call/ec`, `dynamic-wind` winders, guards & raises, continuation marks, multiple values (`VALUES`), pause points, the 12 support functions, closure arities/`Apply`, coroutines, `co/finally`, and host-yield chaining. |
| [Compiled Modules, Codegen & Debugging](modules-and-codegen.md) | Program vectors & shared constants, CFG regions, known callees & native calls, spilling Wasm locals across GC, one-module-per-file batching (`Builder` & open modules), the 14 shared out-of-line module helpers, source sites / tracebacks / blame / `debug-info`, and weak-root form GC. |
| [Layout JSON, Write Barriers & Inline Fast Paths](layout-barriers-and-inline.md) | `ragwort_wasm_gc.layout.json` schema & stamp, inline GC write barrier (mark bits, cards, marking flag), inline bump-pointer allocation (all 8 types), inline table reads/writes (hint cells & dynamic-key hash probing), and inline string/cursor ops. |
| [Internal Exports & Complete Intrinsic Table](exports-and-intrinsics.md) | Reference table of compiled-code-only exports, the `gci_<name>` stack calling convention, and the complete list of all 282 `gci_<name>` intrinsic exports. |
