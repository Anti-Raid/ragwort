# Export reference

Part of the [`ragwort_wasm_gc` Wasm ABI](README.md). Section numbers are those of the index.

## 5. Exported Function Reference

An operation that a program can run as an intrinsic, such as arithmetic, string and bytevector operations, `eqv?` and `equal?`,
weak references and string builders, has the export `gc_i_<name>` (5.20), which takes its arguments on the stack. A plain read that no export gives, such as the kind of a value, is a read of `memory`
by the facts of the layout JSON (4.14).

**Called by** says who calls the export: the `host`, `compiled code`, or `both`. `host (optional)` marks an export that a host
can load and run programs without. A host passes the exports of `compiled code` through when it instantiates a
compiled module, and needs to know nothing more about them. The exception is `gc_i_<name>`, which a host may call too.

The prefix `gch_` marks an export that exists only for hosts, such as `gch_vector`, `gch_shaped_table` and `gch_table_freeze`, which stand in for an intrinsic call, `gch_charge` and `gch_host_fault`.

### 5.1 Lifecycle & Arena Statistics

| Function | Signature | Called by | Description |
| --- | --- | --- | --- |
| `gc_init` | `(limit_bytes: u32, roots: u32) -> i32` | host | Initializes (or re-initializes, dropping the old arena first) the arena with `limit_bytes` memory budget and `roots` host root slots, which grow (4.11). Disables collection requests. Returns `OK`, `-ERR_INVALID_ARG`, or `-ERR_OUT_OF_MEMORY`. |
| `gc_heap_base` | `() -> u32` | both | Returns byte address of arena word `0` in `memory` (`0` if uninitialized). |
| `gc_records_base` | `() -> u32` | both | Returns the byte address of the page records in `memory` (`0` if uninitialized). |
| `gch_unused_memory` | `() -> u32` | host (optional) | Writes the record `unused_memory` and returns its byte address (`0` if uninitialized): which parts of the arena were never written, so that a host that copies `memory` can leave them out (4.23). |
| `gc_marking_addr` | `() -> u32` | both | Returns the byte address of the marking flag (`0` if uninitialized). |
| `gc_alloc_window` | `() -> u32` | both | Returns the byte address of the 12-byte bump-allocation window (`cursor`, `end`, `young`; `0` if uninitialized). |
| `gc_layout_stamp` | `() -> u64` | both | Returns the stamp of the layout constants (Section 4.6). Works even if uninitialized. |
| `gc_support_module` | `() -> u32` | host | Returns the byte address of the support module's bytes (Section 4.15). Works even if uninitialized. |
| `gc_support_module_len` | `() -> u32` | host | Returns the length in bytes of the support module. Works even if uninitialized. |
| `gc_reset` | `()` | host (optional) | Drops the arena, clears the scratch buffer, and resets error and collection-request flags. |
| `gc_last_error_addr` | `() -> u32` | both | Returns the fixed byte address of the last-error word, the `i32` status of the most recent ABI call (Section 2). Works even if uninitialized. |
| `gc_hint_epoch_addr` | `() -> u32` | both | Returns the fixed byte address of the record `table_reads`: the epoch word of the inline table reads and the seed of the arena's hashes (Section 4.12). Works even if uninitialized. |
| `gc_hint_cells` | `(count: u32) -> u32` | both | Returns the address of `count` new zeroed cells for inline table reads, or `0` (Section 4.12). The arena's budget counts them. Works even if uninitialized. |
| `gc_used_bytes` | `() -> u32` | host (optional) | Approximate bytes currently occupied in the arena (`0` if uninitialized). |
| `gc_limit_bytes` | `() -> u32` | host (optional) | Configured arena byte limit (`0` if uninitialized). |
| `gc_majors` | `() -> u64` | host (optional) | Total major collections completed (`0` if uninitialized). |
| `gc_minors` | `() -> u64` | host (optional) | Total minor collections completed (`0` if uninitialized). |

### 5.2 Collection & Work Metering

| Function | Signature | Called by | Description |
| --- | --- | --- | --- |
| `gc_collect` | `() -> i32` | host | Runs a full major collection. Fails with `-ERR_BUSY` while compiled code runs. |
| `gc_collect_evacuating` | `() -> i32` | host (optional) | Runs a full major collection that moves every object it can. Hosts and tests use it to find raw addresses kept too long (4.1). Fails with `-ERR_BUSY` while compiled code runs. |
| `gc_collect_minor` | `() -> i32` | host (optional) | Runs a minor (nursery) collection. Fails with `-ERR_BUSY` while compiled code runs. |
| `gc_collect_slice` | `(work: u32) -> i32` | host (optional) | Advances incremental marking by `work` units. Returns `1` if collection finished, `0` if more slices are needed, or negative error. Fails with `-ERR_BUSY` while compiled code runs. |
| `gc_trim` | `() -> i32` | host (optional) | Releases unused pages after collection. Fails with `-ERR_BUSY` while compiled code runs. On wasm, where memory never shrinks, the pages stay in memory, but their bytes go back to the arena's budget, as after every collection that frees whole pages. |
| `gc_maybe_collect` | `() -> i32` | host | Does the collector's work that is due: a minor collection once the nursery is full, a slice of a major cycle as the pacing asks, or a full collection once the budget is due. Usually there is none. Objects may move, except while compiled code runs (4.1). Clears a pause that an allocation asked for (4.18). A host calls it at each pause of a run. Returns `-ERR_OUT_OF_MEMORY` if live data nearly fills the arena also after a full collection. |
| `gc_set_work` | `(limit: u64) -> i32` | host | Sets the shared work/fuel allowance to `limit`. |
| `gc_work_addr` | `() -> u32` | both | Fixed byte address of the `u64` work-left counter in linear memory. |
| `gc_work_left` | `() -> u64` | host (optional) | Reads remaining work units (`0` if uninitialized). |
| `gc_set_pause` | `(at: u64) -> i32` | host | Sets `Window.pause_at`: compiled code pauses at a charge that would leave less than `at` units (4.15). |

### 5.3 Roots

See Section 4.11. The vector shadow stack is gone: values live in root slots or on the running segment (4.4).

| Function | Signature | Called by | Description |
| --- | --- | --- | --- |
| `gc_root_window` | `() -> u32` | both | Fixed byte address of the `RootWindow` (`0` if uninitialized). |
| `gc_grow_roots` | `(len: u32) -> i32` | host | Grows the root slots to at least `len` and at least twice as many, and updates the `RootWindow`. Returns `OK`, `-ERR_OUT_OF_MEMORY` or `-ERR_OUT_OF_WORK`. |

### 5.4 Scratch Buffer

Text and code pass between the host and the runtime through one reusable buffer. The record `scratch` at `gc_scratch_window()` shows where it is: `scratch.base` is its byte address and `scratch.len` its length in bytes, both `u32`. The runtime keeps the record up to date, and the host only reads it.

To make a string, the host writes the text at `scratch.base` and calls `gc_string_from_scratch`. It calls `gc_scratch_reserve` first only if the text is longer than `scratch.len`. To read a string, it calls `gc_string_to_scratch` and reads the bytes at `scratch.base`. A string of up to 7 bytes, and the text of a flat string, need neither (4.14).

`gch_strings_from_scratch` and `gch_shape_from_scratch` (5.9) take several texts in one call. The host first writes the length of each text in bytes, as a little-endian `u32`, and then the texts themselves, one directly after the other. `count` is the number of texts, and `len` the number of bytes with the lengths. For `"id"` and `"name"`, `count` is 2 and `len` is 14:

```text
02 00 00 00  04 00 00 00  69 64  6e 61 6d 65
length 2     length 4     i  d   n  a  m  e
```

| Function | Signature | Called by | Description |
| --- | --- | --- | --- |
| `gc_scratch_window` | `() -> u32` | host | Fixed byte address of the record `scratch` (`0` if uninitialized). |
| `gc_scratch_reserve` | `(len: u32) -> u32` | host | Ensures the scratch buffer has at least `len` bytes and returns its linear-memory byte address. Returns `0` if uninitialized, and with `ERR_OUT_OF_MEMORY` if the heap has no room: a host must check, since writing the text at `0` would overwrite the runtime's own data. The buffer moves when it grows. |
| `gc_string_from_scratch` | `(len: u32) -> u64` | host | Decodes `scratch[..len]` as UTF-8 into a Ragwort string. Spends `len` work units; fails with `ERR_INVALID_ARG` on invalid UTF-8 or `ERR_OUT_OF_BOUNDS` if `len` exceeds buffer size. |
| `gch_strings_from_scratch` | `(count: u32, len: u32) -> i32` | host | Pushes a string for each of the `count` texts in `scratch[..len]`, in order, and returns the slot of the first one, counted from `Window.base`. Grows the stack segment if needed. Spends `len` work units. Pushes nothing on a failure: `-ERR_INVALID_ARG` for invalid UTF-8, `-ERR_OUT_OF_BOUNDS` for texts that reach past `len`. |
| `gc_string_to_scratch` | `(s: u64) -> i32` | host | Copies the UTF-8 bytes of string `s` to `scratch[..len]` and returns `len`, growing the buffer if needed: `scratch.base` is its address after. Spends `len` work units before it copies (`ERR_TYPE` if `s` is not a string). |
| `gc_intern_from_scratch` | `(len: u32) -> u64` | host | Decodes `scratch[..len]` as UTF-8 and interns it as a Ragwort symbol. Spends `len` work units. |
| `gc_bytevector_from_scratch` | `(len: u32, immutable: u32) -> u64` | host (optional) | Copies `scratch[..len]` into a new bytevector (immutable when `immutable != 0`, mutable otherwise). |
| `gc_symbol_to_scratch` | `(sym: u64) -> i32` | host | Copies the UTF-8 bytes of the name of symbol `sym` to `scratch[..len]` and returns `len`, as `gc_string_to_scratch` does. Spends `len` work units (`ERR_TYPE` if `sym` is not a symbol). |

### 5.5 Write Barrier & Type Tags

The kind and the type number of a value are read from its bits (4.14).

| Function | Signature | Called by | Description |
| --- | --- | --- | --- |
| `gc_write_barrier` | `(owner: u64, slot_offset: u32, value: u64) -> i32` | compiled code | Applies the GC write barrier after compiled Wasm directly writes `value` to word `owner_index + slot_offset` in `owner`. Section 4.7 says when the call can be skipped. |

### 5.6 Pairs

| Function | Signature | Called by | Description |
| --- | --- | --- | --- |
| `gc_cons` | `(head: u64, tail: u64) -> u64` | both | Allocates an immutable pair `(head . tail)`. |
| `gc_car` | `(pair: u64) -> u64` | both | Returns `head` of `pair` (`ERR_TYPE` if not a pair, which blames `car`: 4.21). |
| `gc_cdr` | `(pair: u64) -> u64` | both | Returns `tail` of `pair` (`ERR_TYPE` if not a pair, which blames `cdr`: 4.21). |

### 5.7 Vectors

| Function | Signature | Called by | Description |
| --- | --- | --- | --- |
| `gc_make_vector` | `(len: u32, fill: u64) -> u64` | host | Allocates a mutable vector of `len` slots initialized to `fill`. Spends `len` work units. |
| `gch_vector` | `(count: u32) -> u64` | host | Makes a mutable vector of the top `count` slots below `Window.sp`, deepest first, and lowers `sp` past them, also on a failure. Fails with `ERR_OUT_OF_BOUNDS`, and pops nothing, if fewer slots are in use. |
| `gc_vector_len` | `(vec: u64) -> i32` | host | Returns length of a mutable or immutable vector. |
| `gc_vector_ref` | `(vec: u64, index: u32) -> u64` | host | Reads element `index` of a mutable or immutable vector. |
| `gc_vector_set` | `(vec: u64, index: u32, val: u64) -> i32` | host | Writes `val` at `index` of a mutable vector (`-ERR_IMMUTABLE` if frozen). |
| `gc_vector_freeze` | `(vec: u64) -> u64` | host (optional) | Returns an immutable snapshot of `vec`. Spends `len` work units. |

### 5.8 Bytevectors

A host makes a bytevector from the scratch buffer with `gc_bytevector_from_scratch` (5.4). Every other bytevector operation is an
intrinsic.

### 5.9 Tables

| Function | Signature | Called by | Description |
| --- | --- | --- | --- |
| `gc_make_table` | `() -> u64` | host | Allocates an empty mutable hash table. |
| `gc_table_len` | `(table: u64) -> i32` | host | Number of entries in `table`. |
| `gc_table_get` | `(table: u64, key: u64) -> u64` | host | Looks up `key`; returns `ERROR_SENTINEL` with `ERR_NOT_FOUND` if absent. |
| `gc_table_get_hinted` | `(table: u64, key: u64, cell: u32) -> u64` | both | As `gc_table_get`, and fills the cell at `cell` for the inline read (Section 4.12). |
| `gc_table_set_hinted` | `(cell: u32) -> u64` | compiled code | Runs `table-set!` on the top three slots, the table, the key and the value, and pops them as `gc_i_table-set!` does. Fills the cell at `cell` for the inline write (Section 4.12). Returns `#<void>`. With a `cell` that is none it fails with `ERR_INVALID_ARG` and pops nothing. |
| `gc_table_has` | `(table: u64, key: u64) -> i32` | host (optional) | Returns `1` if `key` is present, `0` if absent, or negative error. |
| `gc_table_set` | `(table: u64, key: u64, val: u64) -> i32` | host | Inserts or updates `(key, val)`. Fails with `-ERR_IMMUTABLE` if frozen. |
| `gc_table_delete` | `(table: u64, key: u64) -> i32` | host (optional) | Removes `key`. Returns `1` if removed, `0` if absent, or negative error (`-ERR_IMMUTABLE` if frozen). |
| `gc_table_keys` | `(table: u64) -> u64` | host | Returns a newly allocated vector of all keys in insertion order. Spends `len` work units. |
| `gch_table_freeze` | `(table: u64) -> i32` | host | Makes `table` read-only for good, as `table-freeze!` does. The values in it can still change, and so can other tables of its shape. |
| `gch_shape_from_scratch` | `(count: u32, len: u32) -> u64` | host | Returns the shape of tables whose keys are the symbols named by the `count` texts in `scratch[..len]`, in this order. The texts are laid out as in 5.4. Spends `len` work units. A duplicate key or invalid UTF-8 fails with `ERR_INVALID_ARG`. More than 64 keys, or texts that reach past `len`, fail with `ERR_OUT_OF_BOUNDS`. |
| `gch_shaped_table` | `(shape: u64, count: u32) -> u64` | host | Returns a table of `shape` whose values are the top `count` slots below `Window.sp`, deepest first, in the order of its keys, and lowers `sp` past them, also on a failure. Fails with `ERR_OUT_OF_BOUNDS`, and pops nothing, if fewer slots are in use. Spends `count` work units. Keys past the last value stay absent, and values past the last key are ignored. A host can also write a small table itself (4.7). |

### 5.10 Strings, Symbols & Equality

| Function | Signature | Called by | Description |
| --- | --- | --- | --- |
| `gc_string_len` | `(s: u64) -> i32` | host | Character (Unicode scalar value) count of `s`. |
| `gc_string_byte_len` | `(s: u64) -> i32` | host | UTF-8 byte length of `s`. |

### 5.11 Numbers (Full Numeric Tower)

All arithmetic functions accept any Ragwort number (fixnum, bignum, rational, flonum, complex) unless noted as real-only. The
arithmetic itself runs through intrinsics such as `gc_i_+` (5.20).

| Function | Signature | Called by | Description |
| --- | --- | --- | --- |
| `gc_flonum` | `(val: f64) -> u64` | host | Boxes an `f64` as a flonum. |
| `gc_as_flonum` | `(val: u64) -> f64` | host | Unboxes a flonum (`NaN` + `ERR_TYPE` if not a flonum). |
| `gc_num_from_i64` | `(n: i64) -> u64` | host | Converts `i64` to a fixnum or bignum. |

### 5.12 Boxes & Closures

| Function | Signature | Called by | Description |
| --- | --- | --- | --- |
| `gc_make_box` | `(val: u64) -> u64` | both | Allocates a mutable 1-slot box (`objects::Box`) initialized to `val`. |
| `gc_box_get` | `(b: u64) -> u64` | compiled code | Reads the value inside `b`. |
| `gc_box_set` | `(b: u64, val: u64) -> i32` | compiled code | Overwrites the value inside `b`. |
| `gc_make_closure` | `(func_idx: u32, arity: u32, upvalues: u32) -> u64` | both | Allocates a `WasmClosure` with table index `func_idx`, encoded `arity`, and `upvalues` GC-traced slots initialized to `NULL`. |
| `gc_make_case_closure` | `(table_base: u32, clauses: u64, upvalues: u32) -> u64` | compiled code | Allocates a `WasmCaseClosure` for `clauses`, whose functions count from the funcref-table slot `table_base`, the first one of the form, with `upvalues` GC-traced slots initialized to `NULL`. |
| `gc_closure_set` | `(cl: u64, index: u32, val: u64) -> i32` | compiled code | Writes `val` to upvalue `index` (supports both `WasmClosure` and `WasmCaseClosure`). |

### 5.13 Structs & Subtypes

A program makes struct types with a `struct` form in the source that `gc_load_module` loads. The procedures of that form make instances
with the intrinsic `make-struct`.

Backed by `ragwort_common_core::structs::Structs`.

| Function | Signature | Called by | Description |
| --- | --- | --- | --- |
| `gc_struct_is` | `(inst: u64, ty: u64) -> i32` | host | Returns `1` if `inst` is an instance of `ty` or any subtype of `ty`, `0` otherwise (including when `inst` is not a struct). Fails with `-ERR_TYPE` if `ty` is not a `StructType`. |
| `gc_struct_ref` | `(inst: u64, index: u32) -> u64` | host | Reads field `index` of `inst`. |

### 5.14 Records, Winders, Continuations & Control

See [Section 4.15](coroutines-records-and-calls.md#415-continuation-records-and-the-calling-convention). The calls that return a record's offset return it with the value at `Window.value`, or a negative fatal status.

| Function | Signature | Called by | Description |
| --- | --- | --- | --- |
| `gc_set_support` | `(base: u32) -> i32` | compiled code | Records the support module's table base. Stays through `gc_init`. |
| `gc_add_guard` | `(resume: u32, handler: u32, winders_slot: u32) -> i32` | compiled code | Registers a guard: a raise that reaches a record with resume `resume` calls `handler`. Bit 31 of `winders_slot` says the guard opts out of tracebacks (`#:no-traceback`), and bit 30 that `handler` calls `gc_caught_trace` first. Forgotten together with its form (4.23). |
| `gc_capture` | `(kind: u32) -> u64` | compiled code | Captures a continuation of kind `continuation_kind.full` or `continuation_kind.escape` (including an empty continuation at the delimiter). May move the records above the delimiter into it (4.15). |
| `gc_throw` | `(k: u64, val: u64) -> i32` | compiled code | Throws `val` to `k`, running winders. Returns the record to return into. With `VALUES` it lists the values first, which may collect (4.15). |
| `gc_raise` | `(val: u64) -> i32` | compiled code | Raises `val` to the nearest guard, running winders. |
| `gc_raise_again` | `(val: u64, trace: u64) -> i32` | compiled code | Raises `val` as `gc_raise` does, with the calls that `gc_caught_trace` gave when a guard caught it (4.18). |
| `gc_caught_trace` | `() -> u64` | compiled code | Returns the calls that led to the raise that a guard with bit 30 has just caught, for `gc_raise_again`, and forgets them. `#f` for an error object, which holds its own. |
| `gc_call` | `(procedure: u64, args: u64) -> u64` | host (optional) | Calls `procedure` with the items of the list `args` from inside the runtime, through `ragwort.host_code` (4.19), and returns `(#t . value)` if it returned `value` or `(#f . raised)` if it raised `raised`. Fails with the status of the call, such as `ERR_OUT_OF_WORK`. |
| `gc_run_procedure` | `(procedure: u64, arguments: u64) -> u64` | host | Calls `procedure` with the items of the list `arguments` on the running stack, where it cannot yield. Returns `(#t value ...)` or `(#f raised trace)` (4.19). Fails with `ERR_TYPE` if `arguments` is no proper list, or with the status of the run. |
| `gc_run_coroutine` | `(co: u64, values: u64) -> u64` | host | Resumes or starts `co` with the items of the list `values`, and runs it until it yields or ends. Returns `(#t value ...)`, `(#nil value ...)` if it yielded, `(#none value ...)` if a host call yielded to the host, or `(#f raised trace)` (4.19). Fails with `ERR_TYPE` or the status of the run. |
| `gc_run_coroutine_error` | `(co: u64, error: u64) -> u64` | host | Resumes `co` by raising `error` inside it, and runs it until it yields or ends. Returns the same lists as `gc_run_coroutine` (4.19). Fails with `ERR_TYPE` or the status of the run. |
| `gc_run_close` | `(co: u64, renew: u64) -> u64` | host | Closes `co` (`renew == #f`) or resets it to procedure `renew`, running its `after` thunks first. Returns a list that starts with `#t`, or `(#f raised trace)` if a thunk raised (4.19). Fails with `ERR_TYPE`, also for a coroutine that is running or the main one, or with the status of the run. |
| `gc_load_module` | `(name: u64, sources: u64, libraries: u64, implicit: u64) -> u64` | host | Reads, expands and compiles the module `name` from `sources` (a string, or a list of `(file-name . text)` pairs), resolving its `require`s in the table `libraries` (or `#f`) and seeing the modules of the list `implicit` (or `#f`). Returns `(#t . #(module procedure warnings))`, where `procedure` runs the module's forms, or `(#nil . error)` for a source that does not load; fails with `ERR_TYPE`, `ERR_OUT_OF_WORK` or `ERR_OUT_OF_MEMORY`, or `ERR_INVALID_ARG` for a compiler options record with a bit that names nothing (4.20). |
| `gc_set_hosts` | `(decls: u64) -> i32` | host | Takes the declarations of the host's host calls, once, so that source the runtime loads calls them by name (4.9). Fails with `ERR_INVALID_ARG` or `ERR_TYPE`. |
| `gc_host_clash` | `() -> i32` | host | The position of the host call whose name the last `gc_set_hosts` refused, counted over every library's entries in order, so the host can name it (4.9). Fails with `ERR_NOT_FOUND` if that call refused no name. |
| `gc_compiler_options_addr` | `() -> u32` | host | Fixed byte address of the compiler options record (`compiler_options.bytes`, 16 bytes): four `u32` words that the host writes in place and each `gc_load_module` reads when it starts (4.20). `gc_init` writes the defaults. Works even if uninitialized. |
| `gc_module_get` | `(module: u64, name: u64) -> u64` | host | Reads the variable that `module` provides as the string `name`: `(#t . value)`, or `#f` if it provides no value of that name (4.20). |
| `gc_print` | `(value: u64, mode: u32) -> u64` | host | Returns `value` written as text in a new string, as `write` (`print_mode.write`) or `display` (`print_mode.display`) writes it (section 2). `ERR_OUT_OF_WORK` or `ERR_OUT_OF_MEMORY` if the text needs more than is left. |
| `gc_render_error` | `(raised: u64, trace: u64, limit: u32) -> u64` | host | Returns the text that a host shows for an uncaught raised value, with its traceback (section 2). `trace` is what the run returned beside `raised`, or `#f`. |
| `gc_program` | `(program: u64, module: u64) -> u64` | host | Makes the program vector of the program value `program`, which a load in this runtime compiled, for the module object `module`: the module, then the values of the constants as they are. Fails with `ERR_TYPE` if either is of the wrong kind, and with `ERR_OUT_OF_BOUNDS` if the code uses more variables than the module has (4.20). |
| `gc_program_code` | `(program: u64) -> i32` | host | Copies the code of the program value `program` to the scratch buffer after a header of `program_code.bytes` bytes (table size of the module, root, `init<k>` number, link number), and returns the count of bytes written. A linked module's code is not copied. Fails with `ERR_INVALID_ARG` if the module is not finished (4.20). |
| `gc_program_linked` | `(program: u64, link: u32) -> i32` | host | Records `link`, the number that the host gave the module of `program` when it linked it, in the module's code cell, so the other forms of the module reuse the instance. Records nothing for a module of one form. Fails with `ERR_TYPE` for no program value and `ERR_OUT_OF_BOUNDS` for `program_code.none` (4.20). |
| `gc_raise_site` | `(program: u64, item: u32) -> i32` | compiled code | Gives the site entry at item `item` of the program vector `program`, for the raise that compiled code makes next (4.21). Fails with `ERR_TYPE` if there is no such item. |
| `gc_add_sites` | `(start: u32, len: u32, root: u32, item: u32, cells: u32) -> i32` | compiled code | Registers a form: the funcref-table slots `start` to `start + len`, the root slot `root` of its program vector, the item `item` of that vector that holds its sites vector (4.21), and the address `cells` of its hint cells, or `0` for none. From then on the root slot is weak (4.23). Returns `OK`, or `-ERR_OUT_OF_MEMORY` after freeing the cells. `gc_init` and `gc_reset` forget every form. |
| `gc_debug` | `(kind: u32, count: u32, site: u64) -> u64` | compiled code | Runs `debug-info` or `debug-traceback` on the top `count` slots below `sp`, and pops them (4.21). Several results take their place, as `VALUES` (4.15). |
| `gc_raise_fault` | `(code: i32) -> i32` | compiled code | Raises the error object of a status (`code >= 0`), of the last refused call target (`-1`), or of fault kind `-(code + 2)`. |
| `gc_jump` | `(jump: u64) -> i32` | compiled code | Goes on with a jump after a winder's thunk returned (the `Wind` support function). |
| `gc_escape_done` | `(k: u64) -> i32` | compiled code | Marks the escape continuation `k` used, since its `call/ec` returned (the `EscapeExit` support function). |
| `gc_underflow` | `(record: u32) -> i32` | compiled code | Copies records back from the continuation that the link record at `record` names, and returns the offset of the top one (the `Underflow` support function, 4.15). The values that go with a `VALUES` stay on top of the stack. |
| `gc_unwind_run` | `() -> i32` | host | Ends the innermost run after a fatal status (4.15). `-ERR_OUT_OF_BOUNDS` without an entry record. |
| `gc_set_mark` | `(key: u64, val: u64) -> i32` | compiled code | Sets mark `key` of the running frame. |
| `gc_set_winders` | `(winders: u64) -> i32` | compiled code | Validates that `winders` is a proper winder chain (`WasmWinder` or `(WasmWinder . parent)` pairs) and sets `Window.winders`. |
| `gc_mark_value` | `(key: u64, default: u64) -> u64` | compiled code | Returns the nearest mark for `key`, or `default`. |
| `gc_values_list` | `(val: u64) -> u64` | compiled code | Returns the list of values that `val` stands for: with `VALUES`, pops `Window.count` slots and lists them, else `(val)` (4.15). It may collect. |
| `gc_call_target` | `(procedure: u64, count: u32) -> i32` | compiled code | Table index of a closure that takes `count` arguments as parameters, `-1` for a continuation called with one, `-3` for a call through `Apply`, `-2` when the call cannot happen (4.16). |
| `gc_apply` | `(procedure: u64, arguments: u64) -> i32` | compiled code | Writes an apply record for a call through `Apply`, with `#<void>` at `Window.value`. Returns the record. |
| `gc_apply_target` | `(procedure: u64, arguments: u64) -> i64` | compiled code | Where `Apply` calls: `index \| positional << 32 \| listed << 40` for a closure/`WasmCaseClosure`, `-1` for a continuation, `-2` for a refused fault (4.16). |
| `gc_make_winder` | `(before: u64, after: u64, parent: u64) -> u64` | compiled code | Allocates a `dynamic-wind` chain node (`WasmWinder`). |

### 5.15 Coroutines & Segmented Stacks

See [Section 4.4](coroutines-records-and-calls.md#44-coroutine-segmented-stacks) for `Window` layout and invariants, and 4.15 for the switches.

| Function | Signature | Called by | Description |
| --- | --- | --- | --- |
| `gc_stack_window` | `() -> u32` | both | Fixed byte address of the 64-byte `Window` struct in linear memory. |
| `gc_make_coroutine` | `(entry: u64, slots: u32) -> u64` | both | Allocates a `WasmCoroutine` in `CORO_NEW` state with body `entry` and a segment of `slots` words (`0` → 32; minimum 8) that starts with a start record. `ERR_INVALID_ARG` before `gc_set_support`. |
| `gc_coroutine_current` | `() -> u64` | host | Returns the currently running coroutine, or `#f` when running on the main stack. |
| `gc_running` | `() -> u64` | compiled code | Returns the currently running coroutine, or a persistent `CORO_RUNNING` coroutine handle representing the main stack (for `co/running`). |
| `gc_main_coroutine` | `() -> u64` | host | Returns the persistent coroutine handle that represents the main stack, also while a coroutine runs (4.19). |
| `gc_coroutine_resume` | `(co: u64, val: u64) -> i32` | compiled code | Moves to `co` and returns its top record, with `val` to deliver. Raises `not-pending` for a running, closing, waiting, or dead coroutine. |
| `gc_coroutine_resume_error` | `(co: u64, err: u64) -> i32` | compiled code | Switches onto pending `co` and raises `err` inside it (4.17). |
| `gc_coroutine_close` | `(co: u64, renew: u64) -> i32` | compiled code | Closes `co` (`renew == #f`) or resets it to procedure `renew`, unwinding `after` winders first in `CORO_CLOSING` state (4.17). |
| `gc_coroutine_finally` | `(co: u64, finalizer: u64) -> i32` | compiled code | Adds procedure `finalizer` to those that run once `co` has ended, and returns the top record, with `#<void>` to deliver (4.17). Raises `not-pending` for a coroutine that has ended or is closing and for the main one, and `wrong-type` for other values. |
| `gc_coroutine_host_resume` | `(co: u64, val: u64) -> i32` | compiled code | Host entry resume (`Wasm::resume`): enters `CORO_NEW`, `CORO_SUSPENDED`, or rejoins a `CORO_WAITING` chain (4.17). |
| `gc_coroutine_host_resume_error` | `(co: u64, err: u64) -> i32` | compiled code | Host entry raise (`Wasm::raise_in`): enters `CORO_NEW`, `CORO_SUSPENDED`, or rejoins a `CORO_WAITING` chain and raises `err` (4.17). |
| `gc_coroutine_host_yield` | `(status: i32) -> i32` | compiled code | Yields the top `Window.count` slots for a host call that answered `status` (4.9): `HOST_YIELD` parks the running coroutine chain in `CORO_WAITING` and gives them to the host through `HostYieldToHost` (4.17), and `HOST_CO_YIELD` does what `gc_coroutine_suspend` does. |
| `gc_coroutine_suspend` | `(val: u64) -> i32` | compiled code | Leaves the running coroutine suspended with its top record at `Window.frame`, and returns the resumer's top record with `val` (rewriting a `HostEntry` record to `YieldToHost`). Raises `no-coroutine` in the main program. |
| `gc_coroutine_finish` | `(val: u64) -> i32` | compiled code | Marks the running coroutine dead and returns the resumer's top record with `val`. |
| `gc_stack_grow` | `(slots: u32) -> i32` | both | Moves the running segment's records to one with at least `slots` more free words (at least doubling capacity), and updates `Window`. Never collects. |
| `gc_stack_spread` | `(count: u32) -> i32` | compiled code | Unpacks the final list argument among the top `count` slots on the running segment, growing the segment if needed; returns the new total slot count. On a failure it pops the `count` slots, so `sp` is back where the caller found it, and returns a negative value with the failure in the last-error word: `-1` for an improper list (the refused fault, `improper-list`, which `gc_raise_fault` raises from that word as from any other), or a fatal status. It charges one unit of work per item. Spread intrinsic calls (`(rg/intr/apply op args...)`) use it: the caller pushes its arguments, spreads, then calls `gc_i_<name>` with the new count. `(apply values args...)` uses it to return the items (4.15). |
| `gc_host_spread` | `(host: u32, count: u32) -> i32` | compiled code | Does what `gc_stack_spread` does, for a spread call of host function `host` (4.9). If the function's declaration does not allow the new number of arguments, it fails in the same way with the refused fault `arity`, and the error object names the function. |

### 5.16 Error Objects

Backed by `ragwort_common_core::objects::Condition`.

| Function | Signature | Called by | Description |
| --- | --- | --- | --- |
| `gc_make_error_object` | `(kind: u32, message: u64, irritants: u64, calls: u64) -> u64` | host | Makes an error object of kind `kind`, not raised. See below. |
| `gch_host_fault` | `(host: u32, kind: u32) -> u64` | host | Makes the error object of a fault of kind `kind` in host call `host`, not raised. Its report names the host call (4.9). Fails with `ERR_OUT_OF_BOUNDS` for a kind that ends a program and for a host call that was not declared. |
| `gc_error_kind` | `(err: u64) -> i32` | host (optional) | Returns the kind of the error as an index into `Fault::KINDS` (`Fault::Error` = `10`), or negative error. |
| `gc_error_message` | `(err: u64) -> u64` | host | Returns the error message string. |
| `gc_error_irritants` | `(err: u64) -> u64` | both | Returns the irritants list, as `error-object-irritants` gives it. |
| `gc_error_who` | `(err: u64) -> u64` | compiled code | Returns the name of the operation or procedure that the error blames, or `#f`: `error-object-who`. |
| `gc_error_traceback` | `(err: u64) -> u64` | compiled code | Returns the call trace as a list of `(name file line)`: `error-object-traceback` (4.21). |
| `gch_traceback` | `(raised: u64, trace: u64) -> u64` | host | Returns the calls that led to a raise that a run ended with, in the form of `gc_error_traceback`. `raised` and `trace` are what the run returned (4.21). |

A kind is a number: the layout JSON gives each as `fault_kind.<name>`, where the name is what `error-object-kind` returns.

`gc_make_error_object` makes an error object without raising it. `message` is `#<void>` for the kind's own words, `irritants` is
a list, and `calls` is a list of `(name file line)` that the traceback shows first (4.21). Scripts have no such operation: they
make errors of kind `error` with the `make-error` intrinsic, and cannot forge calls. It fails with:

- `ERR_OUT_OF_BOUNDS` for an unknown kind, for `malformed`, `out-of-memory`, `finished`, `out-of-fuel` and `cancelled`, which end a
  program instead, and for a name or a line in `calls` that is out of range;
- `ERR_TYPE` for `irritants` or `calls` of another form.

### 5.17 Externals

| Function | Signature | Called by | Description |
| --- | --- | --- | --- |
| `gc_make_external` | `(kind: u32, number: u32) -> u64` | host | Makes an external of the host's kind `kind` with the number `number`, and sets the bit of its index if `kind` has the bit `external.indexed` (4.5). `ERR_OUT_OF_BOUNDS` for a kind of more than 15 bits, and for an index that has no bit. |
| `gc_external_marks` | `() -> u32` | host | Fixed byte address of the record `external_marks` (4.5; `0` if uninitialized). |
| `gc_grow_external_marks` | `(len: u32) -> i32` | host | Makes room for the bits of at least `len` indexes and at least twice as many as before, and updates the record `external_marks` (4.5). Returns `OK`, `-ERR_OUT_OF_MEMORY` or `-ERR_OUT_OF_WORK`. |
| `gch_charge` | `(bytes: i64, against_heap: u32) -> i32` | host | Reports `bytes` that the host keeps for externals, or gives them back if `bytes` is negative (4.5). With `against_heap` not `0` they count against the arena's limit. Returns `OK`, `-ERR_OUT_OF_MEMORY` or `-ERR_OUT_OF_WORK`. |

### 5.18 Weak References & Ephemeron Tables

These operations are intrinsics, which a host runs with `gc_i_<name>` (5.20): `make-weak`, `weak/upgrade`,
`make-ephemeron-table`, `ephemeron-table-set!` and the others of `scheme/weak`.

### 5.19 String Builders & String Buffers

These operations are intrinsics, which a host runs with `gc_i_<name>` (5.20): `make-string-builder`, `string-builder-add!`,
`make-string-buffer`, `string-buffer-add!` and the others.

### 5.20 Intrinsics

See Section 4.8. [Intrinsics](intrinsics.md) lists every `<name>`.

| Function | Signature | Called by | Description |
| --- | --- | --- | --- |
| `gc_i_<name>` | `(count: u32) -> u64` | both | Runs the intrinsic `<name>` on the top `count` slots below `Window.sp`, deepest first, and lowers `sp` past them. |
| `gc_last_fault` | `() -> i32` | host (optional) | Fault of the last `gc_i_<name>` call as an index into `Fault::KINDS`, or `-1`. Forgets the failure. A host whose call failed reads it before compiled code runs again, or the next error may be blamed on that call. |

### 5.21 Syntax Objects

The runtime makes the syntax constants of compiled code itself when it loads source (4.20), and a program makes syntax with
intrinsics such as `datum->syntax`, so no export does.
