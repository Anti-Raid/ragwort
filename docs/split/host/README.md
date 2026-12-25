# Ragwort Host ABI

This guide explains how to embed and drive `ragwort_wasm_gc.wasm` from a **host application** (such as a Rust program using Wasmtime, or a JavaScript/TypeScript app running in a browser or Node/Deno/Bun).

You do **not** need to know how Ragwort's compiler works or how compiled Scheme modules call each other internally. Everything here focuses on the boundary between **your host code** and the **Ragwort runtime**.

> Looking for how compiled Scheme Wasm modules talk to the runtime (continuation frames, write barriers, code generation, and internal exports)? See the [Internal / Compiled-Code ABI](../internal/README.md).

---

## Mental Model: How Ragwort Works from the Outside

If you have ever embedded Lua, Luau, or Python, Ragwort will feel familiar, with one important twist because it runs inside WebAssembly:

1. **One Wasm runtime module holds the whole heap.**
   `ragwort_wasm_gc.wasm` exports a single WebAssembly linear `memory` and a set of `gc_*` / `gch_*` functions. Inside that linear memory lives Ragwort's garbage-collected heap (called the **arena**), the active coroutine stack, and a small scratch buffer for passing text back and forth.

2. **Every Scheme value is a 64-bit integer (`u64` / Wasm `i64`).**
   Small integers, booleans, characters, short strings, and common floating-point numbers are packed directly into those 64 bits. Heap objects (pairs, vectors, tables, longer strings, closures, coroutines, etc.) are represented by a tagged 64-bit reference that points to their current location inside the arena.

3. **The garbage collector moves objects — but only between runs.**
   To keep memory fast and compact, Ragwort's garbage collector (GC) periodically copies live objects to new locations in memory. Whenever an object moves, its 64-bit reference changes.
   - **While Scheme code is running** (including inside your host callbacks), collections can still happen to free dead memory, **but nothing moves**.
   - **Between runs** (when you call `gc_run_*`, `gc_load_module`, `gc_maybe_collect`, or `gc_collect*`), objects *can* move.

4. **How you keep values alive ("rooting").**
   Because the GC cannot see variables sitting inside your Rust stack or JavaScript variables, you must place any heap object you want to keep in one of two places that the GC *does* know about (and automatically updates if objects move):
   - **The current stack** (below `Window.sp`) — for temporary values you are working with right now, just like Lua's C API stack.
   - **Host root slots** (`RootWindow`) — for long-lived values you want to keep across separate runs (for example, loaded libraries, callbacks, or table shapes).

   If you keep a value in either place, the GC will neither free it nor leave you with a stale pointer — just re-read the 64-bit word from that slot after any call that might move objects.

5. **The runtime compiles Scheme for you, and asks your host to link and run the resulting Wasm.**
   `gc_load_module` parses, macro-expands, and compiles Scheme source into WebAssembly bytes right inside `ragwort_wasm_gc.wasm`. Because a Wasm module cannot instantiate other Wasm modules by itself, `ragwort_wasm_gc.wasm` imports a single host function — `ragwort.host_code` — to ask your host to instantiate compiled modules and invoke them.

---

## Lifecycle at a Glance

A typical embedding session looks like this:

1. **Instantiate** `ragwort_wasm_gc.wasm`, providing the single required import `ragwort.host_code`.
2. **Verify compatibility** by comparing `gc_layout_stamp()` against the stamp in `assets/ragwort_wasm_gc.layout.json` that your host was built with.
3. **Initialize** the heap with `gc_init(limit_bytes, initial_root_slots)`.
4. **Instantiate the support module** (tiny helper Wasm bytes embedded inside the runtime at `gc_support_module()`) into a shared Wasm `funcref` table, and call its `init` function.
5. **Declare host functions** (optional) once with `gc_set_hosts(decls)` if scripts will call back into your host via `(rg/host ...)`.
6. **Set a work (fuel) budget** with `gc_set_work(limit)` and a slice size with `gc_set_pause(...)`.
7. **Load Scheme code** with `gc_load_module(...)`, which returns a module and a zero-argument startup procedure.
8. **Run code** with `gc_run_procedure(...)` or `gc_run_coroutine(...)`, handling pauses in `ragwort.host_code` with `gc_maybe_collect()` and `continue_run`.

---

## Reading Guide

| Document | What it covers |
| --- | --- |
| [Setup, Memory & Garbage Collection](setup-and-gc.md) | Wasm engine requirements, memory growth (including JS `ArrayBuffer` detachment), initialization, exact GC & rooting rules, traps, and work/fuel budgets. |
| [Values, Stack, Roots & Scratch Buffer](values-stack-and-memory.md) | 64-bit value format, error checking & status codes, using the stack for temporary values, using root slots for long-lived values, and passing text/bytes via the scratch buffer. |
| [Loading, Running & Coroutines](loading-and-coroutines.md) | Compiling modules (`gc_load_module`), compiler options, running procedures and coroutines, implementing `ragwort.host_code`, freeing dead modules, printing values, and formatting error tracebacks. |
| [Host Functions & Externals](host-functions-and-externals.md) | Exposing host functions to Scheme (`(rg/host ...)`), tail-calling or yielding from host functions, calling back into Scheme from a host call, and managing GC-tracked opaque `External` handles. |
| [Optional Direct-Memory Fast Paths](optional-fast-paths.md) | *Optional* shortcuts for reading/allocating values directly in linear memory using `layout.json` instead of calling runtime exports. |
| [Host Export & Import Reference](exports.md) | Complete table of host-facing exports and imports (clearly split into required vs. optional), plus calling Scheme intrinsics via `gc_i_<name>`. |
