# Loading, Running & Coroutines

Part of the [Ragwort Host ABI](README.md).

This page explains how to compile Scheme source into runnable modules, run procedures and coroutines, implement the `ragwort.host_code` import that drives compiled code, reclaim dead modules, and format values and error tracebacks.

---

## 1. Loading Scheme Source (`gc_load_module`)

The runtime embeds Ragwort's entire parser, macro expander, and Wasm code generator, so your host does not need a separate compiler.

```text
gc_load_module(name: u64, sources: u64, libraries: u64, implicit: u64) -> u64
```

### Arguments

- **`name`**: A Ragwort string naming the module.
- **`sources`**: Either:
  - a single Ragwort string (treated as a single file named `name`), or
  - a proper list of `(file-name . source-text)` pairs of strings (read in order as one module whose definitions are shared across all files; each `file-name` appears in error locations and warnings).
- **`libraries`**: A Ragwort table mapping library name strings to loaded `Module` objects (used to resolve `(require ...)`), or `#f` for none. Requiring an unregistered name fails the load.
- **`implicit`**: A proper list of `Module` objects whose exports are automatically visible without `require` (such as a standard prelude), or `()` / `#f` for none.

*(If the source uses `(rg/host ...)` calls, register your host functions once beforehand with `gc_set_hosts`; see [Host Functions & Externals](host-functions-and-externals.md).)*

### Return Value

Like Lua's `load`, **`gc_load_module` compiles and links the module, but does NOT execute its top-level expressions yet.** Instead, it returns:

- **Success:** `(#t . #(module procedure warnings))`
  - `module`: the new `Module` object.
  - `procedure`: a zero-argument closure that runs the module's top-level forms in source order and returns the value of the last form (or `#<void>` if empty).
  - `warnings`: a list of warning strings formatted as `file:line:column: warning: message` (warnings never fail a load).
- **Syntax / compile error in the source:** `(#nil . error)`
  - `error` is a Ragwort error object of kind `syntax`.
  - Its message describes the problem (e.g., `undefined identifier`).
  - Its irritants are `(file-name line column start-byte end-byte)` (1-based line and column, 0-based byte offsets in that file), or just `(file-name)` when no specific span applies.
- **Runtime error (`ERROR_SENTINEL`):**
  - `ERR_TYPE`: invalid argument types.
  - `ERR_INVALID_ARG`: an unknown bit is set in the compiler options record.
  - `ERR_OUT_OF_WORK`: work budget ran out during compilation (or compile-time macro code was cancelled).
  - `ERR_OUT_OF_MEMORY`: arena limit reached or source/form too large to compile. *(After an `ERR_OUT_OF_MEMORY`, the next load or run automatically begins with a full collection to reclaim what the failed load allocated.)*

### Running the Loaded Module & Reading Its Exports

1. Call `procedure` **once** (via `gc_run_procedure` or on a coroutine via `gc_run_coroutine`). Calling it a second time would re-run the module's top-level forms against the same module variables.
2. Wait until `procedure` returns normally before inserting `module` into your `libraries` table for future loads (especially if you ran it on a coroutine that might yield partway through).
3. To read an exported variable from a loaded module, call:
   ```text
   gc_module_get(module: u64, name: u64) -> u64
   ```
   - `name` is a Ragwort string.
   - Returns `(#t . current-value)` (reflecting any `set!` mutations since load), or `#f` if no runtime value is exported under that name (for example, macros, compile-time bindings, match-only struct names, or not-yet-defined variables). Charges 1 work unit per byte of `name`.

### Compiler Options

Before calling `gc_load_module`, you can tune compile-time vs. run-time speed by writing directly to the 16-byte `compiler_options` record at `gc_compiler_options_addr()` (four little-endian `u32` words; offsets and bitmasks are in `layout.json`). Settings persist until overwritten or reset by `gc_init`.

| Offset | Field | Default | Meaning |
| --- | --- | --- | --- |
| `+0` | `passes` | all bits set | Bitmask of optional compiler passes (`passes.cp0`, `passes.escapes`, ..., `passes.split`). |
| `+4` | `cp0` | all bits set | Bitmask of optimizer/inliner sub-features (`cp0.inline`, ..., `cp0.facts`, `cp0.own`). `cp0.own` enables inlining functions defined inside the same module. |
| `+8` | `flags` | `0` | Diagnostic flags (`compiler_options.abort_trials` makes `cp0` abort every trial inline). |
| `+12` | `own_inline_limit` | `0xFFFF_FFFF` (`no_limit`) | Budget (roughly 1 unit per AST operation/variable/constant) for inlining a module's own procedures. Set to `0` (or clear `cp0.own`) for faster single-pass compilation of large modules without waiting for all forms to be read first. |

Setting any unrecognized bit makes `gc_load_module` fail with `ERR_INVALID_ARG`.

---

## 2. Running Procedures and Coroutines

Four high-level exports let your host run compiled Scheme code without manually calling compiled Wasm entry points yourself:

| Export | What it does |
| --- | --- |
| `gc_run_procedure(proc, args_list) -> u64` | Calls `proc` with the elements of proper list `args_list` on the current stack (main stack when idle). Code run this way **cannot yield**. |
| `gc_run_coroutine(co, values_list) -> u64` | Starts a new coroutine (`CORO_NEW`) or resumes a suspended/waiting one (`CORO_SUSPENDED` / `CORO_WAITING`) with the elements of `values_list`, running until it yields, finishes, or raises. |
| `gc_run_coroutine_error(co, err) -> u64` | Resumes `co` by raising `err` at the point where it yielded (so its exception guards can catch it). An unstarted coroutine fails immediately without running its body. |
| `gc_run_close(co, renew) -> u64` | Closes `co` (`renew == #f`) or resets it to a new entry procedure (`renew` is a procedure), running any `dynamic-wind` `after` thunks and `co/finally` finalizers first. Fails with `ERR_TYPE` on the main coroutine or a currently running coroutine. |

To create a coroutine from the host, call `gc_make_coroutine(entry_proc, initial_slots) -> u64` (`0` uses the default 32 slots; minimum is 8).

### Outcome Lists

All four `gc_run_*` exports return a Scheme list tagged with how the run ended (or `ERROR_SENTINEL` on a fatal error like `ERR_TYPE`, `ERR_OUT_OF_WORK`, or `ERR_OUT_OF_MEMORY`):

| Returned list | Meaning |
| --- | --- |
| `(#t val1 val2 ...)` | Returned normally with 0 or more values. |
| `(#nil val1 val2 ...)` | The coroutine yielded via Scheme's `co/yield` (or a host call replied `HOST_CO_YIELD`). |
| `(#none val1 val2 ...)` | A host call inside the coroutine (or a nested coroutine) yielded directly to the host via `HOST_YIELD`. |
| `(#f raised trace)` | An uncaught value `raised` escaped the run. Pass `(raised, trace)` to `gc_render_error` or `gch_traceback` to inspect the stack trace (`trace` is `#f` if `raised` is already an error object carrying its own trace). |

After a fatal failure (such as `ERR_OUT_OF_WORK` or `ERR_OUT_OF_MEMORY`), the coroutine is marked dead (`CORO_DEAD`), and can be recycled with `gc_run_close(co, new_proc)`.

### Coroutine States & `gc_main_coroutine()`

You can read a coroutine's state directly from its `wasm_coroutine.state` field (see [Optional Direct-Memory Fast Paths](optional-fast-paths.md#2-direct-memory-reads)) using the `coroutine_state.*` constants from `layout.json`:

| Constant | Value | Meaning |
| --- | --- | --- |
| `CORO_NEW` | `0` | Created, never started. |
| `CORO_RUNNING` | `1` | Currently executing (or waiting on a child coroutine it resumed). |
| `CORO_SUSPENDED` | `2` | Paused at `co/yield` (can be resumed by host or Scheme). |
| `CORO_DEAD` | `3` | Returned normally, was closed, or was unwound after a fatal error. |
| `CORO_FAILED` | `4` | Exited due to an uncaught exception. |
| `CORO_CLOSING` | `5` | Currently running `dynamic-wind` `after` thunks during close/reset. |
| `CORO_WAITING` | `6` | Parked waiting for the host after a `HOST_YIELD`. Only the **outermost** waiting coroutine can be resumed (by the host, not by Scheme's `co/resume`). |

`gc_main_coroutine()` returns a persistent handle representing the main stack (even while another coroutine is running). If your host API takes a "target coroutine" parameter, compare it against `gc_main_coroutine()`:
- If it is the main coroutine, call `gc_run_procedure(proc, args)`.
- Otherwise, check whether its state is `CORO_SUSPENDED` or `CORO_WAITING` (if you want to preserve suspended work) or reset and run it with `gc_run_close(co, proc)` followed by `gc_run_coroutine(co, args)`.

---

## 3. Implementing `ragwort.host_code`

Because a Wasm module cannot compile or instantiate other Wasm modules on its own, `ragwort_wasm_gc.wasm` imports one function from your host:

```text
ragwort.host_code(op: i32, a: i64, b: i64, exchange: i32) -> i32
```

When you call `gc_load_module`, `gc_run_*`, or `gc_call`, the runtime temporarily releases its internal lock and invokes `ragwort.host_code` to link new Wasm modules or execute compiled Scheme code.

### Setting Up the Shared Function Table & Support Module

Before running any compiled code, your host creates **one shared WebAssembly `funcref` table** (growable, passed as `env.table` to the support module and every compiled Scheme module).

1. Read the support module's Wasm bytes from `memory[gc_support_module() .. + gc_support_module_len()]`.
2. Reserve `support.count` slots in `env.table` (starting at some `table_base`, usually `0`).
3. Instantiate the support module with:
   - `env.table` (the shared `funcref` table),
   - `env.table_base` (an immutable `i32` global equal to `table_base`), and
   - `ragwort_wasm_gc.wasm`'s `memory` and `gc_*` exports.
4. Call the support module's `init()` export once. It registers its table base with the runtime.
5. Keep handles to these five exports of the support module:
   - `enter_resume(co: i64, val: i64, values_list: i64) -> i64`
   - `enter_apply(proc: i64, args_list: i64) -> i64`
   - `enter_close(co: i64, renew: i64) -> i64`
   - `enter_raise_in(co: i64, err: i64) -> i64`
   - `continue_run() -> i64`

### Handling Each `op` in `ragwort.host_code`

Your `ragwort.host_code` function switches on `op` (constants `host_code.*` in `layout.json`), writes the resulting `u64` value to linear memory at byte address `exchange`, and returns a status code:

| `op` | Value | What your host does |
| --- | --- | --- |
| `host_code.resume` | `0` | Drive `enter_resume(a, VALUE_VALUES, b)` through the pause loop below. |
| `host_code.call` | `1` | Drive `enter_apply(a, b)` through the pause loop below. |
| `host_code.link` | `2` | Link compiled form `a` against module `b` (see [Linking a Form](#linking-a-form-host_codelink)) and write the resulting body closure to `exchange`. Do **not** run the form. Return `host_code.returned` (`0`). |
| `host_code.close` | `3` | Drive `enter_close(a, b)` through the pause loop below. |
| `host_code.resume_error` | `4` | Drive `enter_raise_in(a, b)` through the pause loop below. |

Return codes from `ragwort.host_code`:
- `host_code.returned` (`0`) — code returned normally (result written to `exchange`).
- `host_code.raised` (`1`) — code raised an uncaught value (value written to `exchange`).
- `host_code.yielded` (`2`) — coroutine yielded via `co/yield` (value written to `exchange`).
- `host_code.host_yielded` (`3`) — host call yielded via `HOST_YIELD` (value written to `exchange`).
- **Negative status** (`-ERR_OUT_OF_WORK`, `-ERR_OUT_OF_MEMORY`, `-ERR_INVALID_ARG`, etc.) — fatal failure.

### The Pause Loop (For Ops `0`, `1`, `3`, `4`)

1. Set the first pause threshold: `gc_set_pause(work_left.saturating_sub(slice))`.
2. Call the appropriate `enter_*` export on the support module.
3. Loop while the result is `ERROR_SENTINEL` (`1`) and the last-error word is `STATUS_PAUSED` (`10`):
   - Remember whether `Window.pause_at` was `pause_now` or `0`.
   - Call `gc_maybe_collect()`. If it returns a negative error (e.g., `-ERR_OUT_OF_MEMORY`), call `gc_unwind_run()` and return that negative error.
   - Check your host's cancellation flag (if any). If cancelled, call `gc_unwind_run()` and return `-ERR_OUT_OF_WORK`.
   - If the previous `pause_at` was `0` (not `pause_now`), the work budget is spent: call `gc_unwind_run()` and return `-ERR_OUT_OF_WORK`.
   - Set the next slice: `gc_set_pause(work_left.saturating_sub(slice))`.
   - Call `continue_run()`.
4. Once the loop exits, check the result:
   - **Normal return** (result != `ERROR_SENTINEL`): write the returned `u64` to `exchange` and return `host_code.returned` (`0`).
   - **Uncaught raise** (`STATUS_RAISED`): read `Window.value`, write it to `exchange`, and return `host_code.raised` (`1`).
   - **Yield** (`STATUS_YIELDED` or `STATUS_HOST_YIELDED`): read `Window.value`, write it to `exchange`, and return `host_code.yielded` (`2`) or `host_code.host_yielded` (`3`).
   - **Any other error:** call `gc_unwind_run()` and return `-status`.

> **Critical rule for multiple return values (`VALUE_VALUES`):** If the returned or yielded value is `VALUE_VALUES`, the actual values are sitting right at `Window.sp` (with their count in `Window.count`). Write `VALUE_VALUES` to `exchange` and **return immediately without calling any other runtime export** — the runtime will read them directly from the stack.

### Linking a Form (`host_code.link`)

To reduce Wasm compilation overhead, `gc_load_module` batches multiple top-level forms into a single Wasm module (up to 256 KiB of code or 96 intrinsics per module). When `host_code.link` arrives with `(program, module)`:

1. **Fetch metadata (and Wasm bytes, if not yet linked):**
   Call `gc_program_code(program) -> i32`, which writes a header of `program_code.bytes` (16 bytes: four little-endian `u32`s) into the scratch buffer, followed by the Wasm module bytes (only if the module has not been linked yet):
   - `program_code.table_size`: number of `env.table` slots the whole module needs.
   - `program_code.root`: offset (from the module's `table_base`) of this form's entry function.
   - `program_code.init`: `k` for `init<k>`, or `program_code.none` (`0xFFFF_FFFF`) if the export is simply named `init`.
   - `program_code.link`: your host's link ID if this shared module was already instantiated for an earlier form, or `program_code.none` if this is the first form in the module.
2. **Create and root the form's program vector:**
   Call `gc_program(program, module) -> u64` and store the returned vector in a fresh, dedicated host root slot `r` (grow root slots first if needed).
3. **Instantiate the Wasm module (if `link == program_code.none`):**
   - Compile the Wasm bytes from `scratch[program_code.bytes .. total_len]`.
   - Allocate `table_size` free slots in `env.table` at some `table_base`.
   - Instantiate the module, providing:
     - `env.table` and `env.table_base`,
     - `ragwort_wasm_gc.wasm`'s `memory` and whatever `gc_*` / `gc_i_*` exports the module imports (you can simply pass all runtime exports through by name),
     - `ragwort.host_call` and any typed `ragwort.host/<name>` imports for your declared host functions.
   - Assign a fresh numeric `link_id` (never `program_code.none`, never reused from a dead module), store `(instance, table_base, table_size)` under `link_id`, and tell the runtime via `gc_program_linked(program, link_id)`.
   - *(If `link != program_code.none`, look up the existing `(instance, table_base)` for that `link` ID instead.)*
4. **Initialize the form and create its body closure:**
   - Call the instance's `init(r)` (or `init<k>(r)`) export.
     - `1` = success;
     - `0` = layout stamp mismatch;
     - `2` = out of memory (for hint cells or form registration);
     - `3` = invalid program vector in root slot `r`.
   - **Immediately** (before any call that might move objects!) create the form's body closure:
     `closure = gc_make_closure(table_base + root, 0, 0)`.
     *(Once `init` finishes, root slot `r` becomes weak, so this closure is what keeps the form alive until it runs.)*
   - Write `closure` to `exchange` and return `host_code.returned` (`0`).

---

## 4. Freeing Dead Modules

Over time — for instance, if users reload scripts repeatedly — old compiled forms become unreachable (no live closures, continuations, or suspended coroutines reference them).

- Once a form's `init` succeeds, its program-vector root slot becomes **weak**.
- Whenever a full, moving GC determines that nothing can ever run that form again, the runtime frees its internal metadata (guards, debug sites, table hint cells) and **writes `0` into its root slot** (a live program vector is never `0`).
- Your host can periodically scan the root slots of its linked modules:
  - Once **all** forms belonging to a linked Wasm module have `0` in their root slots, that entire Wasm module is dead.
  - You can reclaim its root slots, return its `env.table` slot range to your free list, and drop the Wasm module instance.
  - Whether dropping the instance frees its machine code depends on your engine. In Wasmtime, an instance lives as long as its store, so the code is only freed when the whole store is dropped. See [Freeing Machine Code on Wasmtime](#freeing-machine-code-on-wasmtime).

Reclaiming dead modules is completely optional — if you never scan for `0`, everything still works; you simply keep the old table slots and root slots allocated.

### Freeing Machine Code on Wasmtime

If your engine only frees code together with its whole store, you can move the runtime to a **new instance** and leave the dead modules behind. This works because everything the runtime knows lives in its linear memory: copy the memory, and you have copied the runtime.

*(Using the Rust `ragwort` crate? It does all of this for you: `Host::dead_code()` tells you how much code is dead, and `Runtime::compact()` frees it.)*

Do this only while no Scheme code is running:

1. **Find out what you can skip** by calling `gch_unused_memory()` (see below).
2. **Create the new instance** from the same `ragwort_wasm_gc.wasm`. Grow its memory to the size of the old one and copy the bytes over. Do **not** call `gc_init` — that would start over with an empty heap!
3. **Give it a new, empty `env.table`** and your host imports, then link the support module at the **same** table slots as before.
4. **Link every module that is still alive** at the **same** table slots as before. Call `init` again for each form whose root slot is not `0`, passing that same root slot.
5. **Switch over** to the new instance and drop the old one.

All your root slots, `Value`s, and cached addresses stay valid in the new instance. If any step fails, just drop the new instance and keep using the old one — nothing in it has changed.

#### Skipping Unused Memory (`gch_unused_memory`)

```text
gch_unused_memory() -> u32
```

At startup, the runtime reserves about 130 MB for its heap, but a small program only ever touches a few MB of it. Copying the rest is a waste: on some systems (such as macOS), merely *reading* untouched memory makes it take up real RAM.

This export returns the address of the 16-byte `unused_memory` record, which describes two byte ranges that have never been written:

| Range | What it is |
| --- | --- |
| `heap` up to `heap_end` | The part of the heap that was never used |
| `records` up to `records_end` | The GC's bookkeeping for that part |

Both ranges contain only zeros, and so does the new instance's memory, so you can leave them out of the copy. The answer is only valid until the next call that allocates, so ask right before you copy.

---

## 5. Printing Values and Formatting Errors

### Printing Values (`gc_print`)

```text
gc_print(value: u64, mode: u32) -> u64
```

Formats any Ragwort value into a newly allocated Ragwort string:
- `print_mode.write` (`0`): machine-readable Scheme `write` syntax (strings quoted, cycles labeled with `#0=` / `#0#`).
- `print_mode.display` (`1`): human-readable Scheme `display` syntax.

Non-readable objects format as `#table((k . v) ...)`, structs, `#<procedure name>`, `#<procedure>`, `#<continuation>`, or `#<coroutine>`. Charges 1 work unit per output byte and caps memory so huge shared DAGs fail cleanly with `ERR_OUT_OF_WORK` or `ERR_OUT_OF_MEMORY`.

### Rendering Uncaught Errors (`gc_render_error` & `gch_traceback`)

When a `gc_run_*` call ends with `(#f raised trace)`:

- **`gc_render_error(raised, trace, max_bytes) -> u64`** returns a formatted Ragwort string ready to show to a user:
  - `error: <displayed error>` (for error objects) or `uncaught: <written value>` (for any other raised value), truncated to `max_bytes`,
  - followed by the traceback, innermost call first: `  in name (file:line)` (with `[inlined]` for inlined procedures), `  at file:line` for top-level forms, and `  (...tail calls...)` where tail calls replaced stack frames.
  - Charges 1 work unit per output byte.
- **`gch_traceback(raised, trace) -> u64`** returns the structured call trace as a Scheme list of `(name file line)` triples (at most 64 entries), with `(#f "(...tail calls...)" #f)` for tail-call gaps.

### Constructing Error Objects from the Host (`gc_make_error_object`)

```text
gc_make_error_object(kind: u32, message: u64, irritants: u64, calls: u64) -> u64
```

Creates a Ragwort error object without raising it (useful when translating a host error to pass to `HOST_RAISE` or `gc_run_coroutine_error`):

- `kind`: a `fault_kind.<name>` integer from `layout.json` (e.g., `fault_kind.error`). Fatal engine kinds (`malformed`, `out-of-memory`, `finished`, `out-of-fuel`, `cancelled`) are rejected with `ERR_OUT_OF_BOUNDS`.
- `message`: a Ragwort string, or `#<void>` to use the fault kind's default message.
- `irritants`: a proper list of values associated with the error (or `()`).
- `calls`: a proper list of `(name file line)` host stack frames (innermost first) to prepend to the traceback, or `()`. Each frame has `name` (symbol or `#f`, <= 4,096 bytes), `file` (string or `#f`, <= 4,096 bytes), and `line` (1-based fixnum or `#f`). When this error object is first raised inside Scheme, Ragwort appends the Scheme frames after your host frames (up to 64 total).
