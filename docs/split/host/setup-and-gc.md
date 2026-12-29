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
- **Standard post-MVP features** used by the runtime itself: bulk memory operations, sign-extension ops, non-trapping float-to-int conversions, and the table instructions of the reference types proposal (`table.grow`, `table.get`, `table.set`), with which it adds functions to its own table.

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

Exceeding the arena budget returns a clean `ERR_OUT_OF_MEMORY` error. An internal Rust allocation past the hard Wasm memory maximum traps the Wasm instance (though `gch_load_module` and `gch_print` cap their off-arena allocations at one-fifth of `RAGWORT_WASM_HEAP_MB` so normal oversized inputs fail cleanly with `ERR_OUT_OF_MEMORY` instead of trapping).

### Important Note for JavaScript Hosts

Any call into a runtime export may grow `memory`. In JavaScript, growing a `WebAssembly.Memory` **detaches** its previous `ArrayBuffer`, making any existing `Uint8Array`, `BigUint64Array`, or `DataView` unusable.

- Always check whether `memory.buffer` has changed (or recreate views when it does) before reading linear memory after an export call.
- **Byte addresses do not change** when memory grows — cached addresses like `gc_stack_window()` or `gc_last_error_addr()` remain valid.

---

## 3. Initialization and the Layout Stamp

### Required Imports

`ragwort_wasm_gc.wasm` has **two** imports:

- `ragwort.host_link(program: i64, module: i64) -> i32`
- `ragwort.host_call(index: i32, base: i32, count: i32) -> i32`

You must supply both when instantiating the module, even if you never intend to run Scheme code (otherwise instantiation will fail). See [Loading, Running & Coroutines](loading-and-coroutines.md#3-implementing-ragworthost_link) for how to implement `host_link`. `host_call` is the same function that you give to compiled modules; see [Host Functions & Externals](host-functions-and-externals.md).

### Startup Sequence

1. **Check the layout stamp** (callable before `gch_init`):
   Call `gc_layout_stamp() -> u64` and compare it to the `stamp` field in `assets/ragwort_wasm_gc.layout.json` that your host was built against. If they differ, refuse to run — the runtime binary and your host disagree on memory offsets or constants.
2. **Initialize the arena:**
   Call `gch_init(limit_bytes, initial_roots, seed) -> i32`.
   - `limit_bytes`: memory budget for the GC arena (in bytes).
   - `initial_roots`: initial number of long-lived [host root slots](values-stack-and-memory.md#4-host-root-slots-long-lived-values) (they grow on demand later via `gch_grow_roots`).
   - `seed`: a random `u64` for the arena's hash tables. Pick a new one for every arena. Wasm has no source of randomness of its own, and with a seed that others can guess, untrusted input can use keys that all land in the same slots, which makes table lookups slow. In JavaScript: `crypto.getRandomValues(new BigInt64Array(1))[0]`.
   - Calling `gch_init` again drops the old arena and starts fresh. It fails with `-ERR_BUSY` if compiled code is currently running, `-ERR_INVALID_ARG` on invalid arguments, or `-ERR_OUT_OF_MEMORY` if the budget cannot fit.
3. **Cache fixed addresses:**
   Once `gch_init` succeeds, you can query and cache the fixed linear-memory addresses you need:
   - Stable for the entire life of the Wasm instance (even before `gch_init`):
     `gc_last_error_addr()`, `gc_work_addr()`, `gc_stack_window()`, `gch_compiler_options_addr()`, `gc_hint_epoch_addr()`.
   - Stable until the next `gch_init` or `gch_reset`:
     `gc_heap_base()`, `gc_records_base()`, `gc_marking_addr()`, `gc_alloc_window()`, `gc_root_window()`, `gch_external_marks()`, `gch_scratch_window()`.
   - Also callable before `gch_init`: `gc_layout_stamp()`, `gch_reset()`, `gc_hint_cells()`.

To tear down the arena without discarding the Wasm instance, call `gch_reset()` (only allowed when no compiled code is running).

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

- Running or loading code from the top level: `gch_run_in_coroutine`, `gch_resume_coroutine`, `gch_resume_coroutine_error`, `gch_run_close`, `gch_load_module`, `gch_type_module` (each does any due GC work right when it starts; if an argument moves, the runtime automatically hands the moved object to the code it runs).
- Explicit GC maintenance: `gch_maybe_collect`, `gch_collect`, `gch_collect_minor`, `gch_collect_slice`, `gch_collect_evacuating`, `gch_trim`.

**When do objects NOT move?**
While compiled Scheme code is running — for example, **inside a host function callback** (`ragwort.host_call` / `ragwort.host/<name>`):

- Allocating exports may still run a **non-moving** full collection to free dead memory, so **Rule 1 still applies** (unrooted objects will be freed!).
- However, surviving objects stay at their exact addresses, so raw `Value` bit patterns you already rooted stay unchanged until the run finishes.
- Calling `gch_collect`, `gch_collect_minor`, `gch_collect_slice`, `gch_collect_evacuating`, `gch_trim`, or `gch_init` while compiled code is running fails with `-ERR_BUSY`. `gch_reset` returns nothing, so it does nothing and sets the last-error word to `ERR_BUSY` (`14`) instead.
- Calling `gch_maybe_collect()` inside a run (for example from a host function) performs any due collection work **without moving objects** (unless inside a nested runtime mutation, where it is a no-op).

**Summary checklist for hosts:**
- After any call that may move objects, discard any cached raw `Value` bits or heap pointers and **re-read them** from the stack or from your root slots.
- During development and testing, you can call `gch_collect_evacuating()` between runs to force the GC to move *every* object it can — this immediately catches any bug where your host held onto a stale raw `Value`.

### Automatic Collections During a Run

You do not have to trigger GC manually during long scripts:
- Before an allocating export runs, it checks whether the arena has allocated at least 1/8 of its budget since the last collection and is dipping into its reserve. If so, it runs a non-moving collection automatically.
- If an allocation still runs out of memory, the runtime runs a non-moving collection and retries once before returning `ERR_OUT_OF_MEMORY` (except `gc_stack_grow`, stack/control operations, and inside `gch_load_module` compilation steps).
- If live data still nearly fills the arena even after a full collection, `gch_maybe_collect()` returns `-ERR_OUT_OF_MEMORY`, and top-level runs/loads fail with `ERR_OUT_OF_MEMORY` before starting. Drop some host-held values (from root slots or the stack) and try again.

### Engine Traps Are Unrecoverable

If your Wasm engine itself traps (for example, Wasmtime fuel exhaustion, epoch interruption, out-of-bounds memory, or native stack overflow), the runtime's internal state may be left half-updated.

- **Never call into a trapped instance again — not even `gch_reset()`.** Discard the instance and create a new one.
- **Propagate traps out of host callbacks:** If a host import (`ragwort.host_link`, `ragwort.host_call`, or `ragwort.host/<name>`) calls into the runtime and gets a trap, the import itself must trap too so the enclosing Wasm code does not keep running on broken state. *(On Rust, `ragwort-wasm-wasmtime` records the first trap, refuses all later calls, and propagates traps out of host imports automatically.)*

---

## 5. Work (Fuel) Budgets and Stopping a Run

Ragwort has a built-in, deterministic execution meter called **work** so untrusted scripts cannot hang your host.

### How the Work Counter Works

- Call `gch_set_work(limit)` to set the remaining work allowance (`u64`). If you never call `gch_set_work`, the arena starts with a default allowance.
- The largest allowance is `2^63 - 1`, which is also the default. The runtime lowers a larger `limit` to it, so `gch_work_left()` can report less than you set.
- Read the remaining work with `gch_work_left()` or directly as a little-endian `u64` at `gc_work_addr()`.
- Both compiled Scheme code and runtime operations spend from this **same counter**:
  - Compiled code charges `work_per_fuel` (**1,024** work units) per function entry or loop iteration.
  - Runtime operations whose cost depends on input size (such as `gch_vector`, `gch_table_keys`, `gch_string_from_scratch`, `gch_grow_roots`, `gch_print`, `gch_load_module`, and intrinsics like `equal?`) deduct work proportional to the size of the work.
  - Loading a script and `gch_hot_code` also charge **256** work units for each byte of Wasm that they generate, since your host has to turn it into machine code.
  - Emergency retry collections also charge for the bytes they trace.
  - Host functions can deduct work directly from the `u64` at `gc_work_addr()` (the Rust host charges 1 unit per host call so infinite loops of host calls still run out of budget).
- When a runtime export runs out of work, it leaves the counter at `0` and fails with `ERR_OUT_OF_WORK`.

### Pauses, and Stopping a Run Early

While a script runs, the runtime **pauses** it from time to time, so the GC can do its work at a safe point, and then goes on. All of this happens inside the runtime: your host only sees the final result. When the work budget is spent, the run ends and the export you called fails with `ERR_OUT_OF_WORK`.

If you want to stop a run early, you have two options:

- **From a host function:** return `HOST_FAULT`. The script that called it ends right there, and the runtime stays usable.
- **From the outside** (for example a wall-clock timeout): use your engine's own limit, such as Wasmtime's epoch deadline. This is a trap, so you must throw the instance away afterwards. For most hosts, a sensible `gch_set_work` budget is the better tool.
