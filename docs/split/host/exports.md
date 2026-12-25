# Host Export & Import Reference

Part of the [Ragwort Host ABI](README.md).

This page lists every import your host provides and every export of `ragwort_wasm_gc.wasm` that a **host** calls directly.

- Exports marked **`required`** are needed by a typical host that loads and runs compiled Scheme code.
- Exports marked **`optional`** are convenience, diagnostic, or fast-path functions you can omit.
- Exports prefixed with `gch_` exist exclusively for hosts.
- Exports used **only** by compiled Scheme modules are listed separately in the [Internal Export Reference](../internal/exports-and-intrinsics.md) — your host simply passes them through when instantiating compiled modules and never needs to call them.

---

## 1. Imports Your Host Provides

| Module & Name | Wasm Signature | Required by | Purpose |
| --- | --- | --- | --- |
| `ragwort.host_code` | `(op: i32, a: i64, b: i64, exchange: i32) -> i32` | `ragwort_wasm_gc.wasm` | Links compiled forms and drives compiled Scheme code (`resume`, `call`, `link`, `close`, `resume_error`). Always required to instantiate the runtime. |
| `env.table` | `Table(funcref)` | Support & compiled modules | Shared function table for closures, continuations, and support functions. |
| `env.table_base` | `Global(i32, immutable)` | Support & compiled modules | Starting slot index in `env.table` for that module's functions. |
| `ragwort.host_call` | `(index: i32, base: i32, count: i32) -> i32` | Compiled modules | General stack-based host function call handler. |
| `ragwort.host` / `<name>` | `(a1: i64, ..., an: i64) -> (i32, i64)` | Compiled modules | Fast typed import for a declared host function of fixed arity `n <= 8`. |

---

## 2. Lifecycle, Layout & Diagnostics

| Export | Signature | Need | Description |
| --- | --- | --- | --- |
| `gc_layout_stamp` | `() -> u64` | required | Returns the FNV-1a stamp of all layout constants. Callable before `gc_init`. |
| `gc_init` | `(limit_bytes: u32, roots: u32) -> i32` | required | Initializes (or re-initializes) the arena with `limit_bytes` budget and `roots` host root slots. Fails with `-ERR_BUSY` during a run. |
| `gc_reset` | `()` | optional | Drops the arena, clears scratch buffer, and resets error flags. Callable before `gc_init`. During a run it does nothing and sets the last-error word to `ERR_BUSY` (`14`). |
| `gc_last_error_addr` | `() -> u32` | required | Fixed byte address of the `i32` last-error status word. Callable before `gc_init`. |
| `gc_support_module` | `() -> u32` | required | Byte address of the embedded support Wasm module. Callable before `gc_init`. |
| `gc_support_module_len` | `() -> u32` | required | Byte length of the embedded support Wasm module. Callable before `gc_init`. |
| `gc_heap_base` | `() -> u32` | optional | Byte address of arena word `0` (`0` if uninitialized). Needed for direct memory reads/inline allocation. |
| `gc_records_base` | `() -> u32` | optional | Byte address of GC page records (`0` if uninitialized). Needed for inline bump allocation. |
| `gch_unused_memory` | `() -> u32` | optional | Fills in the 16-byte `unused_memory` record and returns its byte address (`0` if uninitialized): the parts of the heap that were never written. See [Skipping Unused Memory](loading-and-coroutines.md#skipping-unused-memory-gch_unused_memory). |
| `gc_marking_addr` | `() -> u32` | required* | Byte address of the `u64` marking flag (`1` while major GC marks, `0` otherwise). Required if sweeping `external_marks` or using inline allocation. |
| `gc_alloc_window` | `() -> u32` | optional | Byte address of the 12-byte inline bump-allocation window (`cursor`, `end`, `young`). |
| `gc_hint_epoch_addr` | `() -> u32` | optional | Fixed byte address of the 16-byte `table_reads` record (`epoch`, `seed`) for host-side hinted table reads. Callable before `gc_init`. |
| `gc_hint_cells` | `(count: u32) -> u32` | optional | Allocates `count` zeroed 24-byte hint cells for fast table reads (`0` on error). Callable before `gc_init`. |
| `gc_used_bytes` | `() -> u32` | optional | Approximate bytes currently used in the arena (`0` if uninitialized). |
| `gc_limit_bytes` | `() -> u32` | optional | Configured arena byte limit (`0` if uninitialized). |
| `gc_majors` | `() -> u64` | optional | Total completed major GC cycles (`0` if uninitialized). |
| `gc_minors` | `() -> u64` | optional | Total completed minor GC cycles (`0` if uninitialized). |

---

## 3. Garbage Collection & Work Metering

| Export | Signature | Need | Description |
| --- | --- | --- | --- |
| `gc_maybe_collect` | `() -> i32` | required | Performs any GC work currently due (minor, incremental major slice, or full) and clears a runtime-requested pause. Call at every pause point. Moves objects only when no compiled code is running. |
| `gc_collect` | `() -> i32` | required | Runs a full major collection. Fails with `-ERR_BUSY` during a run. |
| `gc_collect_evacuating` | `() -> i32` | optional | Runs a full GC that moves every movable object (great for catching rooting bugs in tests). Fails with `-ERR_BUSY` during a run. |
| `gc_collect_minor` | `() -> i32` | optional | Runs a minor (nursery) collection. Fails with `-ERR_BUSY` during a run. |
| `gc_collect_slice` | `(work: u32) -> i32` | optional | Advances incremental marking by `work` units (`1` = finished, `0` = more slices needed). Fails with `-ERR_BUSY` during a run. |
| `gc_trim` | `() -> i32` | optional | Returns unused freed pages back to the arena budget. Fails with `-ERR_BUSY` during a run. |
| `gc_set_work` | `(limit: u64) -> i32` | required | Sets the shared work/fuel budget to `limit`. |
| `gc_work_addr` | `() -> u32` | required | Fixed byte address of the shared `u64` work-left counter. Callable before `gc_init`. |
| `gc_work_left` | `() -> u64` | optional | Reads remaining work units (`0` if uninitialized). |
| `gc_set_pause` | `(at: u64) -> i32` | required | Sets `Window.pause_at` so compiled code pauses before dropping below `at` work units. |

---

## 4. Stack, Roots & Scratch Buffer

| Export | Signature | Need | Description |
| --- | --- | --- | --- |
| `gc_stack_window` | `() -> u32` | required | Fixed byte address of the 64-byte coroutine stack `Window`. Callable before `gc_init`. |
| `gc_stack_grow` | `(slots: u32) -> i32` | required | Grows the active stack segment by at least `slots` free words (at least doubling capacity). Never triggers GC. |
| `gc_root_window` | `() -> u32` | required | Fixed byte address of the 8-byte `RootWindow` (`base`, `len`). |
| `gc_grow_roots` | `(len: u32) -> i32` | required | Grows host root slots to at least `len` (and at least `2x` current length), updating `RootWindow`. |
| `gc_scratch_window` | `() -> u32` | required | Fixed byte address of the 8-byte `scratch` record (`base`, `len`). |
| `gc_scratch_reserve` | `(len: u32) -> u32` | required | Ensures the scratch buffer holds at least `len` bytes and returns its byte address (`0` on OOM — always check!). |
| `gc_string_from_scratch` | `(len: u32) -> u64` | required | Decodes `scratch[..len]` as UTF-8 into a Ragwort string. Spends `len` work units. |
| `gch_strings_from_scratch` | `(count: u32, len: u32) -> i32` | optional | Decodes `count` packed strings from `scratch[..len]`, pushes them onto the stack, and returns the first slot index. |
| `gc_string_to_scratch` | `(s: u64) -> i32` | required | Copies UTF-8 bytes of string `s` into `scratch`, growing if needed, and returns byte length. |
| `gc_intern_from_scratch` | `(len: u32) -> u64` | required | Decodes `scratch[..len]` as UTF-8 and interns a Ragwort symbol. |
| `gc_symbol_to_scratch` | `(sym: u64) -> i32` | required | Copies UTF-8 name of symbol `sym` into `scratch` and returns byte length. |
| `gc_bytevector_from_scratch` | `(len: u32, immutable: u32) -> u64` | optional | Copies `scratch[..len]` into a new bytevector (immutable if `immutable != 0`). |

---

## 5. Loading, Running, Coroutines & Host Calls

| Export | Signature | Need | Description |
| --- | --- | --- | --- |
| `gc_compiler_options_addr` | `() -> u32` | optional | Fixed byte address of the 16-byte `compiler_options` record. Callable before `gc_init`. |
| `gc_set_hosts` | `(decls: u64) -> i32` | required* | Declares host functions once before the first load. Required if scripts use `(rg/host ...)`. |
| `gc_host_clash` | `() -> i32` | optional | Returns the flat index of the duplicate host function name rejected by the last `gc_set_hosts` (or `-ERR_NOT_FOUND`). |
| `gc_load_module` | `(name: u64, sources: u64, libraries: u64, implicit: u64) -> u64` | required | Compiles and links a Scheme module without running its forms; returns `(#t . #(module proc warnings))` or `(#nil . error)`. |
| `gc_program_code` | `(program: u64) -> i32` | required | Writes the `program_code` header (and Wasm bytes if unlinked) to `scratch` for `host_code.link`; returns byte count. |
| `gc_program` | `(program: u64, module: u64) -> u64` | required | Builds a form's program vector for `host_code.link`. |
| `gc_program_linked` | `(program: u64, link: u32) -> i32` | required | Records your host's link ID for a newly instantiated multi-form module. |
| `gc_make_closure` | `(func_idx: u32, arity: u32, upvalues: u32) -> u64` | required | Allocates a `WasmClosure` (used in `host_code.link` to wrap a form's entry point). |
| `gc_module_get` | `(module: u64, name: u64) -> u64` | required | Reads an exported variable from `module` by string `name`: `(#t . val)` or `#f`. |
| `gc_run_procedure` | `(proc: u64, args: u64) -> u64` | required | Calls `proc` with list `args` on the active stack (non-yielding). Returns `(#t ...)` or `(#f raised trace)`. |
| `gc_run_coroutine` | `(co: u64, vals: u64) -> u64` | required | Starts or resumes coroutine `co` with list `vals`. Returns `(#t ...)`, `(#nil ...)`, `(#none ...)`, or `(#f raised trace)`. |
| `gc_run_coroutine_error` | `(co: u64, err: u64) -> u64` | required | Resumes `co` by raising `err` inside it. Same outcome list format as `gc_run_coroutine`. |
| `gc_run_close` | `(co: u64, renew: u64) -> u64` | required | Closes `co` (`renew == #f`) or resets it to procedure `renew`, running winders & finalizers. |
| `gc_call` | `(proc: u64, args: u64) -> u64` | optional | Calls `proc` inside a temporary coroutine via `host_code.resume`; returns `(#t . val)` or `(#f . raised)`. |
| `gc_unwind_run` | `() -> i32` | required | Unwinds the innermost paused/failed run after a fatal status or cancellation. |
| `gc_make_coroutine` | `(entry: u64, slots: u32) -> u64` | required | Creates a new `CORO_NEW` coroutine with body `entry` (`slots == 0` uses default 32; min 8). |
| `gc_main_coroutine` | `() -> u64` | required | Returns the persistent coroutine handle representing the main stack. |
| `gc_coroutine_current` | `() -> u64` | optional | Returns the currently running coroutine, or `#f` when on the main stack. |

---

## 6. Values, Containers, Printing & Errors

| Export | Signature | Need | Description |
| --- | --- | --- | --- |
| `gc_cons` | `(head: u64, tail: u64) -> u64` | required | Allocates an immutable pair `(head . tail)`. |
| `gc_car` | `(pair: u64) -> u64` | optional | Reads `head` of `pair`. |
| `gc_cdr` | `(pair: u64) -> u64` | optional | Reads `tail` of `pair`. |
| `gc_make_box` | `(val: u64) -> u64` | optional | Allocates a mutable 1-slot box containing `val`. |
| `gc_make_vector` | `(len: u32, fill: u64) -> u64` | required | Allocates a mutable vector of length `len` filled with `fill`. |
| `gch_vector` | `(count: u32) -> u64` | optional | Pops the top `count` values from the stack (deepest first) into a new mutable vector. |
| `gc_vector_len` | `(vec: u64) -> i32` | optional | Length of a mutable or immutable vector. |
| `gc_vector_ref` | `(vec: u64, index: u32) -> u64` | optional | Reads element `index` of a vector. |
| `gc_vector_set` | `(vec: u64, index: u32, val: u64) -> i32` | required | Writes `val` to element `index` of a mutable vector. |
| `gc_vector_freeze` | `(vec: u64) -> u64` | optional | Returns an immutable copy of `vec`. |
| `gc_make_table` | `() -> u64` | required | Allocates an empty mutable hash table. |
| `gc_table_len` | `(table: u64) -> i32` | optional | Number of entries in `table`. |
| `gc_table_get` | `(table: u64, key: u64) -> u64` | required | Looks up `key` (`ERROR_SENTINEL` + `ERR_NOT_FOUND` if absent). |
| `gc_table_get_hinted` | `(table: u64, key: u64, cell: u32) -> u64` | optional | Same as `gc_table_get`, and populates a host hint cell at `cell`. |
| `gc_table_has` | `(table: u64, key: u64) -> i32` | optional | Returns `1` if `key` is in `table`, `0` if absent, or negative error. |
| `gc_table_set` | `(table: u64, key: u64, val: u64) -> i32` | required | Inserts or updates `(key, val)` (`-ERR_IMMUTABLE` if frozen). |
| `gc_table_delete` | `(table: u64, key: u64) -> i32` | optional | Removes `key` (`1` if removed, `0` if absent, `-ERR_IMMUTABLE` if frozen). |
| `gc_table_keys` | `(table: u64) -> u64` | optional | Returns a new vector of all keys in insertion order. |
| `gch_table_freeze` | `(table: u64) -> i32` | optional | Permanently freezes `table` (read-only). |
| `gch_shape_from_scratch` | `(count: u32, len: u32) -> u64` | optional | Creates a reusable table `Shape` from `count` packed symbol names in `scratch[..len]` (max 64). |
| `gch_shaped_table` | `(shape: u64, count: u32) -> u64` | optional | Pops top `count` stack values into a new table of `shape` (deepest first, matching key order). |
| `gc_string_len` | `(s: u64) -> i32` | optional | Character (Unicode scalar value) count of string `s`. |
| `gc_string_byte_len` | `(s: u64) -> i32` | optional | UTF-8 byte length of string `s`. |
| `gc_flonum` | `(val: f64) -> u64` | required | Encodes an `f64` as a Ragwort flonum (inline or boxed). |
| `gc_as_flonum` | `(val: u64) -> f64` | required | Decodes a flonum (`NaN` + nonzero last-error word if not a flonum). |
| `gc_num_from_i64` | `(n: i64) -> u64` | required | Converts a signed 64-bit integer to a fixnum or bignum. |
| `gc_struct_is` | `(inst: u64, ty: u64) -> i32` | optional | Returns `1` if `inst` is an instance of `StructType` `ty` or any subtype, `0` otherwise. |
| `gc_struct_ref` | `(inst: u64, index: u32) -> u64` | optional | Reads field `index` of struct instance `inst`. |
| `gc_print` | `(val: u64, mode: u32) -> u64` | required | Formats `val` as a Ragwort string (`print_mode.write` or `print_mode.display`). |
| `gc_render_error` | `(raised: u64, trace: u64, limit: u32) -> u64` | required | Renders an uncaught raised value and its traceback as a string (capped at `limit` bytes). |
| `gc_make_error_object` | `(kind: u32, msg: u64, irritants: u64, calls: u64) -> u64` | optional | Creates an error object of `fault_kind.<name>` without raising it. |
| `gch_host_fault` | `(host: u32, kind: u32) -> u64` | required* | Creates an error object blaming host function `host` for fault `kind` (for `HOST_RAISE`). |
| `gc_last_fault` | `() -> i32` | optional | Returns the `fault_kind.*` index of the last failed `gc_i_<name>` call (`-1` if it did not fail with a Scheme fault), and forgets that failure. See [Section 8](#8-calling-scheme-intrinsics-from-the-host-gc_i_name). |
| `gc_error_kind` | `(err: u64) -> i32` | optional | Returns the `fault_kind.*` index of an error object. |
| `gc_error_message` | `(err: u64) -> u64` | optional | Returns the message string of an error object. |
| `gc_error_irritants` | `(err: u64) -> u64` | optional | Returns the irritants list of an error object. |
| `gch_traceback` | `(raised: u64, trace: u64) -> u64` | optional | Returns the structured traceback list `(name file line)` for a run's uncaught raise. |

---

## 7. Externals

| Export | Signature | Need | Description |
| --- | --- | --- | --- |
| `gc_make_external` | `(kind: u32, number: u32) -> u64` | optional | Creates a 1-word `External` token (and sets its mark bit if `kind & external.indexed != 0`). |
| `gc_external_marks` | `() -> u32` | optional | Fixed byte address of the 12-byte `external_marks` record (`base`, `len`, `cycles`). |
| `gc_grow_external_marks` | `(len: u32) -> i32` | optional | Grows the external mark bitset to cover at least `len` indices (at least doubling capacity). |
| `gch_charge` | `(bytes: i64, against_heap: u32) -> i32` | optional | Reports off-heap bytes owned by externals (`against_heap = 0` for GC pacing, `1` for hard budget). |

---

## 8. Calling Scheme Intrinsics from the Host (`gc_i_<name>`)

Any Scheme intrinsic — including full numeric-tower arithmetic (`+`, `/`, `expt`), equality (`eqv?`, `equal?`), bytevector ops, weak references (`make-weak`, `weak/upgrade`), ephemeron tables (`make-ephemeron-table`, `ephemeron-table-set!`), and string builders/buffers — is exported as:

```text
gc_i_<name>(count: u32) -> u64
```

To call one from your host:
1. Push the `count` arguments onto the active stack below `Window.sp`, first argument deepest, growing the stack first with `gc_stack_grow` if needed.
2. Call `gc_i_<name>(count)`. It pops all `count` arguments whether it succeeds or fails, and returns the result (or `ERROR_SENTINEL`).
3. **Important:** If the call fails with `ERROR_SENTINEL`, call **`gc_last_fault() -> i32`** before running any compiled code again. This returns the `fault_kind.*` index (or `-1` if not a Scheme fault) and clears the stored blame so the next unrelated Scheme error isn't misattributed to your host call.

See the [full list of all 280 `gc_i_<name>` exports](../internal/exports-and-intrinsics.md#3-complete-list-of-intrinsics-gc_i_name).
