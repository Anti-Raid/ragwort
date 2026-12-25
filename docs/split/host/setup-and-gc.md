# Setup, Memory & Garbage Collection

Part of the [Ragwort Host ABI](README.md).

This page covers what your WebAssembly engine must support, how `ragwort_wasm_gc.wasm` manages memory, how to initialize the runtime safely, and the exact rules for garbage collection and execution budgets.

---

## 1. WebAssembly Engine Requirements

`ragwort_wasm_gc.wasm` is compiled for `wasm32-unknown-unknown` and is **single-threaded per instance** (all runtime state lives in module-local statics; to run Ragwort on multiple threads, create separate Wasm instances).

To run Ragwort (both the runtime and the Scheme modules it compiles), your WebAssembly engine must support:

- **Tail calls** (`return_call`, `return_call_indirect`) — required by compiled Scheme code so deep recursion and continuations never overflow the Wasm call stack. There is no trampoline fallback.
- **Multi-value returns** — used by compiled code and typed host-function imports.
- **Fixed-width SIMD** (`simd128`).
- **Standard post-MVP features** used by the runtime itself: bulk memory operations, sign-extension ops, and non-trapping float-to-int conversions. (The runtime module itself does *not* use reference types, tail calls, multi-value, SIMD, or mutable-global imports.)

Engines without all of these features are not supported. Note also that the ABI is **not stable across builds** — always pair `ragwort_wasm_gc.wasm` with its matching `assets/ragwort_wasm_gc.layout.json` (see [Layout Stamp Check](#3-initialization-and-the-layout-stamp)).

---

## 2. Linear Memory & JavaScript Buffer Growth

The runtime module exports one linear memory named `memory`. It holds:

- the garbage-collected heap (**arena**),
- internal GC metadata (**page records**),
- the reusable **scratch buffer** for transferring text and bytes,
- small fixed-address **windows** (stack window, root window, work counter, last-error word, etc.), and
- the runtime's own Rust heap (used temporarily by the compiler, parser, etc.).

By default, `memory`'s maximum size is **199 MiB**:
- `2 * RAGWORT_REGION_MB` (64 MiB default -> 128 MiB) for the two halves of the GC arena,
- +5% (~7 MiB) for page records, plus
- `RAGWORT_WASM_HEAP_MB` (64 MiB default) for the runtime's Rust heap.

Exceeding the arena budget returns a clean `ERR_OUT_OF_MEMORY` error. An internal Rust allocation past the hard Wasm memory maximum traps the Wasm instance (though `gc_load_module` and `gc_print` cap their off-arena allocations at one-fifth of `RAGWORT_WASM_HEAP_MB` so normal oversized inputs fail cleanly with `ERR_OUT_OF_MEMORY` instead of trapping).

### Important Note for JavaScript Hosts

Any call into a runtime export may grow `memory`. In JavaScript, growing a `WebAssembly.Memory` **detaches** its previous `ArrayBuffer`, making any existing `Uint8Array`, `BigUint64Array`, or `DataView` unusable.

- Always check whether `memory.buffer` has changed (or recreate views when it does) before reading linear memory after an export call.
- **Byte addresses do not change** when memory grows — cached addresses like `gc_stack_window()` or `gc_last_error_addr()` remain valid.

---

## 3. Initialization and the Layout Stamp

### Required Import

`ragwort_wasm_gc.wasm` has **one** import:

- `ragwort.host_code(op: i32, a: i64, b: i64, exchange: i32) -> i32`

You must supply this import when instantiating the module, even if you never intend to run compiled Scheme code (otherwise instantiation will fail). See [Loading, Running & Coroutines](loading-and-coroutines.md#3-implementing-ragworthost_code) for how to implement it.

### Startup Sequence

1. **Check the layout stamp** (callable before `gc_init`):
   Call `gc_layout_stamp() -> u64` and compare it to the `stamp` field in `assets/ragwort_wasm_gc.layout.json` that your host was built against. If they differ, refuse to run — the runtime binary and your host disagree on memory offsets or constants.
2. **Initialize the arena:**
   Call `gc_init(limit_bytes, initial_roots) -> i32`.
   - `limit_bytes`: memory budget for the GC arena (in bytes).
   - `initial_roots`: initial number of long-lived [host root slots](values-stack-and-memory.md#4-host-root-slots-long-lived-values) (they grow on demand later via `gc_grow_roots`).
   - Calling `gc_init` again drops the old arena and starts fresh. It fails with `-ERR_BUSY` if compiled code is currently running, `-ERR_INVALID_ARG` on invalid arguments, or `-ERR_OUT_OF_MEMORY` if the budget cannot fit.
3. **Cache fixed addresses:**
   Once `gc_init` succeeds, you can query and cache the fixed linear-memory addresses you need:
   - Stable for the entire life of the Wasm instance (even before `gc_init`):
     `gc_last_error_addr()`, `gc_work_addr()`, `gc_stack_window()`, `gc_compiler_options_addr()`, `gc_hint_epoch_addr()`, `gc_support_module()`, `gc_support_module_len()`.
   - Stable until the next `gc_init` or `gc_reset`:
     `gc_heap_base()`, `gc_records_base()`, `gc_marking_addr()`, `gc_alloc_window()`, `gc_root_window()`, `gc_external_marks()`, `gc_scratch_window()`.
   - Also callable before `gc_init`: `gc_layout_stamp()`, `gc_reset()`, `gc_hint_cells()`.
4. **Instantiate the support module** (if running compiled Scheme code):
   Read the `gc_support_module_len()` bytes starting at `gc_support_module()`, instantiate them into your shared Wasm `funcref` table, and call the support module's `init` export. See [Loading, Running & Coroutines](loading-and-coroutines.md#3-implementing-ragworthost_code).

To tear down the arena without discarding the Wasm instance, call `gc_reset()` (only allowed when no compiled code is running).

---

## 4. Garbage Collection Rules (Plain English)

Ragwort uses a **generational, moving garbage collector** (a small "nursery" for newly created objects, plus an older generation for objects that survive).

You do **not** need to understand how the collector works internally — you only need to follow **two simple rules**:

### Rule 1: Keep Every Heap Value You Care About in a Rooted Slot

Whenever you call an export that might allocate memory, the GC may run to reclaim unused objects. If the only copy of a heap object's 64-bit `Value` lives in a local Rust variable or JavaScript variable, the GC has no idea you are still using it — it will free the object and reuse its memory!

To protect a heap object (any value whose low 4 bits are `OBJECT_TAG`, i.e., `0b0001`), store it in one of two places before calling any allocating export:

1. **The current coroutine stack (below `Window.sp`)** — best for short-lived values during a host call or while preparing arguments.
2. **A host root slot (in `RootWindow`)** — best for values you want to keep across multiple runs (modules, callbacks, shapes).

*(Immediate values like fixnums, booleans, characters, `#<void>`, `()`, inline flonums, and short inline strings are not heap objects and never need rooting. Also, values you pass directly as arguments to a runtime export are automatically protected by that export while it runs.)*

### Rule 2: Re-read Values After Calls That Can Move Objects

To defragment memory, the GC sometimes **moves** live objects to new addresses in the arena and automatically updates every reference inside the heap, on coroutine stacks, and in host root slots.

**When can objects move?**
Only when **no compiled Scheme code is currently running** — specifically, during these calls:

- Running or loading code from the top level: `gc_run_procedure`, `gc_run_coroutine`, `gc_run_coroutine_error`, `gc_run_close`, `gc_call`, `gc_load_module` (each does any due GC work right when it starts; if an argument moves, the runtime automatically hands the moved object to the code it runs).
- Explicit GC maintenance: `gc_maybe_collect`, `gc_collect`, `gc_collect_minor`, `gc_collect_slice`, `gc_collect_evacuating`, `gc_trim`.

**When do objects NOT move?**
While compiled Scheme code is running — for example, **inside a host function callback** (`ragwort.host_call` / `ragwort.host/<name>`):

- Allocating exports may still run a **non-moving** full collection to free dead memory, so **Rule 1 still applies** (unrooted objects will be freed!).
- However, surviving objects stay at their exact addresses, so raw `Value` bit patterns you already rooted stay unchanged until the run finishes.
- Calling `gc_collect`, `gc_collect_minor`, `gc_collect_slice`, `gc_collect_evacuating`, `gc_trim`, or `gc_init` while compiled code is running fails with `-ERR_BUSY`. `gc_reset` returns nothing, so it does nothing and sets the last-error word to `ERR_BUSY` (`14`) instead.
- Calling `gc_maybe_collect()` inside a run (for example at a pause point) performs any due collection work **without moving objects** (unless inside a nested runtime mutation, where it is a no-op).

**Summary checklist for hosts:**
- After any call that may move objects, discard any cached raw `Value` bits or heap pointers and **re-read them** from the stack or from your root slots.
- During development and testing, you can call `gc_collect_evacuating()` between runs to force the GC to move *every* object it can — this immediately catches any bug where your host held onto a stale raw `Value`.

### Automatic Collections During a Run

You do not have to trigger GC manually during long scripts:
- Before an allocating export runs, it checks whether the arena has allocated at least 1/8 of its budget since the last collection and is dipping into its reserve. If so, it runs a non-moving collection automatically.
- If an allocation still runs out of memory, the runtime runs a non-moving collection and retries once before returning `ERR_OUT_OF_MEMORY` (except `gc_stack_grow`, stack/control operations, and inside `gc_load_module` compilation steps).
- If live data still nearly fills the arena even after a full collection, `gc_maybe_collect()` returns `-ERR_OUT_OF_MEMORY`, and top-level runs/loads fail with `ERR_OUT_OF_MEMORY` before starting. Drop some host-held values (from root slots or the stack) and try again.

### Engine Traps Are Unrecoverable

If your Wasm engine itself traps (for example, Wasmtime fuel exhaustion, epoch interruption, out-of-bounds memory, or native stack overflow), the runtime's internal state may be left half-updated.

**Never call into a trapped instance again — not even `gc_unwind_run()` or `gc_reset()`.** Discard the instance and create a new one.

---

## 5. Work (Fuel) Budgets and Cancellation

Ragwort has a built-in, deterministic execution meter called **work** so untrusted scripts cannot hang your host.

### How the Work Counter Works

- Call `gc_set_work(limit)` to set the remaining work allowance (`u64`). If you never call `gc_set_work`, the arena starts with a default allowance.
- Read the remaining work with `gc_work_left()` or directly as a little-endian `u64` at `gc_work_addr()`.
- Both compiled Scheme code and runtime operations spend from this **same counter**:
  - Compiled code charges `work_per_fuel` (**1,024** work units) per function entry or loop iteration.
  - Runtime operations whose cost depends on input size (such as `gc_make_vector`, `gc_table_keys`, `gc_string_from_scratch`, `gc_grow_roots`, `gc_print`, `gc_load_module`, and intrinsics like `equal?`) deduct work proportional to the size of the work.
  - Emergency retry collections also charge for the bytes they trace.
  - Host functions can deduct work directly from the `u64` at `gc_work_addr()` (the Rust host charges 1 unit per host call so infinite loops of host calls still run out of budget).
- When a runtime export runs out of work, it leaves the counter at `0` and fails with `ERR_OUT_OF_WORK`.

### Slices, Pauses, and Cancelling a Run

Instead of running the counter straight to `0` and failing, compiled Scheme code **pauses** when a work charge would drop the counter below `Window.pause_at` (set via `gc_set_pause(at)`).

This lets you keep the full budget in the work counter while periodically getting control back at safe checkpoints:

1. Suppose you give a run a total budget of `1,000,000` work units and want to check in every `50,000` units (one slice).
2. Set `gc_set_work(1_000_000)` and `gc_set_pause(950_000)`.
3. When compiled code reaches `950,000` (or earlier if the runtime itself requests a GC pause by setting `Window.pause_at` to `pause_now`), it saves its state cleanly on the stack and returns `STATUS_PAUSED` to your `ragwort.host_code` loop.
4. At the pause, your host:
   - Calls `gc_maybe_collect()` so the GC can keep up (this also clears any `pause_now` request).
   - Checks whether the run should be **cancelled** (for example, an atomic flag set by another thread or a wall-clock timeout).
   - If cancelling: calls `gc_unwind_run()` instead of resuming, which cleanly cleans up the paused run and marks its coroutines dead. (Inside a `gc_load_module` or callback, cancelling reports `ERR_OUT_OF_WORK` to the enclosing export; check your own cancel flag to tell cancellation apart from real fuel exhaustion.)
   - If continuing: checks if work is exhausted (`pause_at` was `0` and wasn't `pause_now` -> call `gc_unwind_run()` and return `-ERR_OUT_OF_WORK`). Otherwise, sets the next slice with `gc_set_pause(work_left.saturating_sub(slice))` and calls the support module's `continue_run()`.

> **Pause responsiveness:** Compiled code pauses at least once per slice you configure via `gc_set_pause`, so your slice size determines the worst-case delay before a cancel request takes effect.
