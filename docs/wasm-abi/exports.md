# Export reference

Part of the [`ragwort_wasm_gc` Wasm ABI](README.md). Section numbers are those of the index.

## 5. Exported Function Reference

An operation that a program can run as an intrinsic, such as arithmetic, string and bytevector operations, `eqv?` and `equal?`,
ephemeron table and string builder reads, has no export of its own: a host runs it through `gc_intrinsic` (5.20), with the
intrinsic's number from the layout JSON. The exports below make, read and change what an intrinsic cannot, or what a host
needs faster or without a program.

### 5.1 Lifecycle & Arena Statistics

| Function | Signature | Description |
| --- | --- | --- |
| `gc_init` | `(limit_bytes: u32, roots: u32) -> i32` | Initializes (or re-initializes, dropping the old arena first) the arena with `limit_bytes` memory budget and `roots` host root slots, which grow (4.11). Disables collection requests. Returns `OK`, `-ERR_INVALID_ARG`, or `-ERR_OUT_OF_MEMORY`. |
| `gc_heap_base` | `() -> u32` | Returns byte address of arena word `0` in `memory` (`0` if uninitialized). |
| `gc_records_base` | `() -> u32` | Returns the byte address of the page records in `memory` (`0` if uninitialized). |
| `gc_marking_addr` | `() -> u32` | Returns the byte address of the marking flag (`0` if uninitialized). |
| `gc_alloc_window` | `() -> u32` | Returns the byte address of the 12-byte bump-allocation window (`cursor`, `end`, `young`; `0` if uninitialized). |
| `gc_layout_stamp` | `() -> u64` | Returns the stamp of the layout constants (Section 4.6). Works even if uninitialized. |
| `gc_support_module` | `() -> u32` | Returns the byte address of the support module's bytes (Section 4.15). Works even if uninitialized. |
| `gc_support_module_len` | `() -> u32` | Returns the length in bytes of the support module. Works even if uninitialized. |
| `gc_reset` | `()` | Drops the arena, clears scratch/dead-handle queue, and resets error and collection-request flags. |
| `gc_last_error_addr` | `() -> u32` | Returns the fixed byte address of the last-error word, the `i32` status of the most recent ABI call (Section 2). Works even if uninitialized. |
| `gc_hint_epoch_addr` | `() -> u32` | Returns the fixed byte address of the epoch word of the inline table reads (Section 4.12). Works even if uninitialized. |
| `gc_hint_cells` | `(count: u32) -> u32` | Returns the address of `count` new zeroed cells for inline table reads, or `0` (Section 4.12). The arena's budget counts them. Works even if uninitialized. |
| `gc_used_bytes` | `() -> u32` | Approximate bytes currently occupied in the arena (`0` if uninitialized). |
| `gc_limit_bytes` | `() -> u32` | Configured arena byte limit (`0` if uninitialized). |
| `gc_majors` | `() -> u64` | Total major collections completed (`0` if uninitialized). |
| `gc_minors` | `() -> u64` | Total minor collections completed (`0` if uninitialized). |

### 5.2 Steps, Collection & Work Metering

| Function | Signature | Description |
| --- | --- | --- |
| `gc_begin_step` | `() -> i32` | Marks a Wasm execution step active and publishes the active coroutine `Window`. Returns `-ERR_INVALID_ARG` if already in a step. |
| `gc_end_step` | `() -> i32` | Ends the active step, records `Window.sp`, and settles coroutine stacks for collection. Returns `-ERR_INVALID_ARG` if not in a step. |
| `gc_collect` | `() -> i32` | Runs a full major collection. Fails with `-ERR_INVALID_ARG` if a step is active. |
| `gc_collect_evacuating` | `() -> i32` | Runs a full major collection that moves every object it can. Hosts and tests use it to find raw addresses kept across a step boundary. |
| `gc_collect_minor` | `() -> i32` | Runs a minor (nursery) collection. Fails with `-ERR_INVALID_ARG` if a step is active. |
| `gc_collect_slice` | `(work: u32) -> i32` | Advances incremental marking by `work` units. Returns `1` if collection finished, `0` if more slices are needed, or negative error. Fails with `-ERR_INVALID_ARG` if a step is active. |
| `gc_trim` | `() -> i32` | Releases unused pages after collection. Fails with `-ERR_INVALID_ARG` if a step is active. On wasm, where memory never shrinks, the pages stay in memory, but their bytes go back to the arena's budget, as after every collection that frees whole pages. |
| `gc_collect_in_step` | `() -> i32` | Does inside the held step the collector's work that the end of a step would do, without moving anything: a minor collection once the nursery is full, a slice of a major cycle as the pacing asks, and a full collection only once the budget is due. It keeps the stacks and the roots, and clears a pause that an allocation asked for. For a host that runs compiled code from inside an export and so cannot end the step at a pause (4.19). Does nothing in a nested mutation or outside a held step. |
| `gc_set_work` | `(limit: u64) -> i32` | Sets the shared work/fuel allowance to `limit`. |
| `gc_work_addr` | `() -> u32` | Fixed byte address of the `u64` work-left counter in linear memory. |
| `gc_work_left` | `() -> u64` | Reads remaining work units (`0` if uninitialized). |
| `gc_set_pause` | `(at: u64) -> i32` | Sets `Window.pause_at`: compiled code pauses at a charge that would leave less than `at` units (4.15). |

### 5.3 Roots

See Section 4.11. The vector shadow stack is gone: values live in root slots or on the running segment (4.4).

| Function | Signature | Description |
| --- | --- | --- |
| `gc_get_root` | `(index: u32) -> u64` | Reads host root slot `index` (`0..len`). Returns `ERROR_SENTINEL` with `ERR_OUT_OF_BOUNDS` if out of range. |
| `gc_set_root` | `(index: u32, bits: u64) -> i32` | Writes `bits` to host root slot `index`. |
| `gc_root_window` | `() -> u32` | Fixed byte address of the `RootWindow` (`0` if uninitialized). |
| `gc_grow_roots` | `(len: u32) -> i32` | Grows the root slots to at least `len` and at least twice as many, and updates the `RootWindow`. Returns `OK`, `-ERR_OUT_OF_MEMORY` or `-ERR_OUT_OF_WORK`. |

### 5.4 Scratch Buffer

| Function | Signature | Description |
| --- | --- | --- |
| `gc_scratch_reserve` | `(len: u32) -> u32` | Ensures the scratch buffer has at least `len` bytes and returns its linear-memory byte address (`0` if uninitialized). |
| `gc_string_from_scratch` | `(len: u32) -> u64` | Decodes `scratch[..len]` as UTF-8 into a Ragwort string. Spends `len` work units; fails with `ERR_INVALID_ARG` on invalid UTF-8 or `ERR_OUT_OF_BOUNDS` if `len` exceeds buffer size. |
| `gc_string_to_scratch` | `(s: u64) -> i32` | Copies the UTF-8 bytes of string `s` to `scratch[..len]` and returns `len`, growing the buffer if needed: `gc_scratch_reserve(0)` gives its address after. Spends `len` work units before it copies (`ERR_TYPE` if `s` is not a string). |
| `gc_intern_from_scratch` | `(len: u32) -> u64` | Decodes `scratch[..len]` as UTF-8 and interns it as a Ragwort symbol. Spends `len` work units. |
| `gc_keyword_from_scratch` | `(len: u32) -> u64` | Decodes `scratch[..len]` as UTF-8 and interns it as a Ragwort keyword (`#:name`). Spends `len` work units. |
| `gc_uninterned_from_scratch` | `(len: u32) -> u64` | Decodes `scratch[..len]` as UTF-8 and allocates a fresh uninterned symbol with that name. Spends `len` work units. |
| `gc_bytevector_from_scratch` | `(len: u32, immutable: u32) -> u64` | Copies `scratch[..len]` into a new bytevector (immutable when `immutable != 0`, mutable otherwise). |
| `gc_big_from_scratch` | `(limbs: u32, negative: u32) -> u64` | Reads `limbs` little-endian `u64` magnitude limbs from `scratch[..limbs * 8]` and returns a normalized exact integer (fixnum or `Big`). |
| `gc_symbol_to_scratch` | `(sym: u64) -> i32` | Copies the UTF-8 bytes of the name of symbol `sym` to `scratch[..len]` and returns `len`, as `gc_string_to_scratch` does. Spends `len` work units (`ERR_TYPE` if `sym` is not a symbol). |

### 5.5 Write Barrier & Type Tags

| Function | Signature | Description |
| --- | --- | --- |
| `gc_write_barrier` | `(owner: u64, slot_offset: u32, value: u64) -> i32` | Applies the GC write barrier after compiled Wasm directly writes `value` to word `owner_index + slot_offset` in `owner`. Section 4.7 says when the call can be skipped. |
| `gc_object_tag` | `(bits: u64) -> i32` | Extracts the 16-bit type tag (`0..=65535`) from `bits`, or `-1` if `bits` is not an object reference. Works even if uninitialized. |
| `gc_kind_of` | `(bits: u64) -> i32` | Returns the number of the kind of `bits` (`type-of`). Reads only the bits, works even if uninitialized, and leaves the last-error word `0`. |
| `gc_tag_box` | `() -> i32` | Dynamic arena type tag for boxes (`objects::Box`), or `-1` if none allocated yet. |
| `gc_tag_closure` | `() -> i32` | Dynamic arena type tag for `WasmClosure`, or `-1`. |
| `gc_tag_struct` | `() -> i32` | Dynamic arena type tag for struct instances (`objects::Struct`), or `-1`. |
| `gc_tag_continuation` | `() -> i32` | Dynamic arena type tag for `WasmContinuation`, or `-1`. |
| `gc_tag_coroutine` | `() -> i32` | Dynamic arena type tag for `WasmCoroutine`, or `-1`. |
| `gc_tag_error` | `() -> i32` | Dynamic arena type tag for error conditions (`objects::Condition`), or `-1`. |
| `gc_tag_weak` | `() -> i32` | Dynamic arena type tag for weak references (`objects::WeakRef`), or `-1`. |
| `gc_tag_ephemeron_table` | `() -> i32` | Dynamic arena type tag for ephemeron tables (`objects::EphemeronTable`), or `-1`. |
| `gc_tag_string_builder` | `() -> i32` | Dynamic arena type tag for string builders (`objects::StringBuilder`), or `-1`. |
| `gc_tag_string_buffer` | `() -> i32` | Dynamic arena type tag for string buffers (`objects::StringBuffer`), or `-1`. |

### 5.6 Pairs

| Function | Signature | Description |
| --- | --- | --- |
| `gc_cons` | `(head: u64, tail: u64) -> u64` | Allocates an immutable pair `(head . tail)`. |
| `gc_car` | `(pair: u64) -> u64` | Returns `head` of `pair` (`ERR_TYPE` if not a pair, which blames `car`: 4.21). |
| `gc_cdr` | `(pair: u64) -> u64` | Returns `tail` of `pair` (`ERR_TYPE` if not a pair, which blames `cdr`: 4.21). |

### 5.7 Vectors

| Function | Signature | Description |
| --- | --- | --- |
| `gc_make_vector` | `(len: u32, fill: u64) -> u64` | Allocates a mutable vector of `len` slots initialized to `fill`. Spends `len` work units. |
| `gc_vector_len` | `(vec: u64) -> i32` | Returns length of a mutable or immutable vector. |
| `gc_vector_ref` | `(vec: u64, index: u32) -> u64` | Reads element `index` of a mutable or immutable vector. |
| `gc_fill_constant` | `(object: u64, item: u32, val: u64) -> i32` | Writes item `item` of a vector, immutable ones too, field `item` of a struct, immutable ones too, or the value of a box (`item` 0), to close a cyclic constant while the loader builds it (4.18). |
| `gc_vector_set` | `(vec: u64, index: u32, val: u64) -> i32` | Writes `val` at `index` of a mutable vector (`-ERR_IMMUTABLE` if frozen). |
| `gc_vector_freeze` | `(vec: u64) -> u64` | Returns an immutable snapshot of `vec`. Spends `len` work units. |

### 5.8 Bytevectors

A host makes a bytevector from the scratch buffer with `gc_bytevector_from_scratch` (5.4). Every other bytevector operation is an
intrinsic.

### 5.9 Tables

| Function | Signature | Description |
| --- | --- | --- |
| `gc_make_table` | `() -> u64` | Allocates an empty mutable hash table. |
| `gc_table_len` | `(table: u64) -> i32` | Number of entries in `table`. |
| `gc_table_get` | `(table: u64, key: u64) -> u64` | Looks up `key`; returns `ERROR_SENTINEL` with `ERR_NOT_FOUND` if absent. |
| `gc_table_get_hinted` | `(table: u64, key: u64, cell: u32) -> u64` | As `gc_table_get`, and fills the cell at `cell` for the inline read (Section 4.12). |
| `gc_table_has` | `(table: u64, key: u64) -> i32` | Returns `1` if `key` is present, `0` if absent, or negative error. |
| `gc_table_set` | `(table: u64, key: u64, val: u64) -> i32` | Inserts or updates `(key, val)`. Fails with `-ERR_IMMUTABLE` if frozen. |
| `gc_table_delete` | `(table: u64, key: u64) -> i32` | Removes `key`. Returns `1` if removed, `0` if absent, or negative error (`-ERR_IMMUTABLE` if frozen). |
| `gc_table_freeze` | `(table: u64) -> i32` | Freezes `table` in place so future mutations fail with `-ERR_IMMUTABLE`. |
| `gc_table_keys` | `(table: u64) -> u64` | Returns a newly allocated vector of all keys in insertion order. Spends `len` work units. |
| `gc_make_shape` | `(keys: u64) -> u64` | Returns the shape of tables whose keys are the items of vector `keys`, in order. Spends `len` work units. A duplicate key or one without a stable identity fails with `ERR_INVALID_ARG`, too many keys with `ERR_OUT_OF_BOUNDS`. |
| `gc_is_shape` | `(value: u64) -> i32` | Returns `1` if `value` is a shape, `0` otherwise. |
| `gc_make_shaped_table` | `(shape: u64, values: u64) -> u64` | Returns a table of `shape` whose values are the items of vector `values`, in the order of its keys. Spends `len` work units. |

### 5.10 Strings, Symbols & Equality

| Function | Signature | Description |
| --- | --- | --- |
| `gc_string_len` | `(s: u64) -> i32` | Character (Unicode scalar value) count of `s`. |
| `gc_string_byte_len` | `(s: u64) -> i32` | UTF-8 byte length of `s`. |

### 5.11 Numbers (Full Numeric Tower)

All arithmetic functions accept any Ragwort number (fixnum, bignum, rational, flonum, complex) unless noted as real-only. The
arithmetic itself runs through `gc_intrinsic` (5.20).

| Function | Signature | Description |
| --- | --- | --- |
| `gc_flonum` | `(val: f64) -> u64` | Boxes an `f64` as a flonum. |
| `gc_as_flonum` | `(val: u64) -> f64` | Unboxes a flonum (`NaN` + `ERR_TYPE` if not a flonum). |
| `gc_num_from_i64` | `(n: i64) -> u64` | Converts `i64` to a fixnum or bignum. |
| `gc_make_ratio` | `(num: u64, den: u64) -> u64` | Constructs a normalized exact rational `num / den`. |
| `gc_make_complex` | `(re: u64, im: u64) -> u64` | Constructs a rectangular complex number `re + im*i`. |

### 5.12 Boxes & Closures

| Function | Signature | Description |
| --- | --- | --- |
| `gc_make_box` | `(val: u64) -> u64` | Allocates a mutable 1-slot box (`objects::Box`) initialized to `val`. |
| `gc_box_get` | `(b: u64) -> u64` | Reads the value inside `b`. |
| `gc_box_set` | `(b: u64, val: u64) -> i32` | Overwrites the value inside `b`. |
| `gc_make_closure` | `(func_idx: u32, arity: u32, upvalues: u32) -> u64` | Allocates a `WasmClosure` with table index `func_idx`, encoded `arity`, and `upvalues` GC-traced slots initialized to `NULL`. |
| `gc_make_clauses` | `(count: u32) -> u64` | Allocates a `WasmClauses` table with `count` slots initialized to `0`. |
| `gc_clauses_set` | `(clauses: u64, index: u32, rel_func: u32, arity: u32) -> i32` | Writes clause `index` of `clauses` as `(rel_func, arity)`. |
| `gc_make_case_closure` | `(table_base: u32, clauses: u64, upvalues: u32) -> u64` | Allocates a `WasmCaseClosure` for `table_base` and `clauses` with `upvalues` GC-traced slots initialized to `NULL`. |
| `gc_closure_func` | `(cl: u64) -> i32` | Returns `func_idx` of a `WasmClosure` (or negative error). |
| `gc_closure_arity` | `(cl: u64) -> i64` | Returns encoded `arity` zero-extended to `i64` (so `ARITY_REST` stays non-negative), or a negative error code. |
| `gc_closure_len` | `(cl: u64) -> i32` | Number of upvalue slots (supports both `WasmClosure` and `WasmCaseClosure`). |
| `gc_closure_get` | `(cl: u64, index: u32) -> u64` | Reads upvalue `index` (supports both `WasmClosure` and `WasmCaseClosure`). |
| `gc_closure_set` | `(cl: u64, index: u32, val: u64) -> i32` | Writes `val` to upvalue `index` (supports both `WasmClosure` and `WasmCaseClosure`). |

### 5.13 Structs & Subtypes

Backed by `ragwort_common_core::structs::Structs`.

| Function | Signature | Description |
| --- | --- | --- |
| `gc_make_struct_type` | `(name: u64, parent: u64, fields: u64, field_flags: u64, flags: u64, owner: u64) -> u64` | Defines a `StructType`: `name` (symbol), `parent` (`StructType` or `#f`), `fields` (list of symbols), `field_flags` (list of fixnum `FieldFlags`), `flags` (fixnum `TypeFlags`), `owner` (value or `#f`). |
| `gc_make_enum` | `(name: u64, variants: u64, fold: u32) -> u64` | Defines an enum base `StructType` and its variant subtypes from a list of `(variant-name fields-list field-flags-list)` triples; returns the base type. |
| `gc_enum_variant` | `(base: u64, index: u32) -> u64` | Returns variant `StructType` at `index` of enum base type `base`. |
| `gc_struct_set_meta` | `(ty: u64, meta: u64) -> i32` | Attaches metadata table `meta` (freezes it in place) or `#f` for none. |
| `gc_make_struct` | `(ty: u64) -> u64` | Allocates an instance of `ty` with all fields initialized to `VOID` (fails with `ERR_INVALID_ARG` if `ty` is abstract). |
| `gc_struct_type_meta` | `(ty: u64) -> u64` | Returns the metadata table of `ty`, or `#f`. |
| `gc_struct_is` | `(inst: u64, ty: u64) -> i32` | Returns `1` if `inst` is an instance of `ty` or any subtype of `ty`, `0` otherwise (including when `inst` is not a struct). Fails with `-ERR_TYPE` if `ty` is not a `StructType`. |
| `gc_struct_ref` | `(inst: u64, index: u32) -> u64` | Reads field `index` of `inst`. |
| `gc_struct_set` | `(inst: u64, index: u32, val: u64) -> i32` | Writes `val` to mutable field `index` (`-ERR_IMMUTABLE` if the field is immutable). |
| `gc_struct_init_field` | `(inst: u64, index: u32, val: u64) -> i32` | Initializes field `index` during construction (bypasses immutability check). |

### 5.14 Records, Winders, Continuations & Control

See [Section 4.15](coroutines-records-and-calls.md#415-continuation-records-and-the-calling-convention). The calls that return a record's offset return it with the value at `Window.value`, or a negative fatal status.

| Function | Signature | Description |
| --- | --- | --- |
| `gc_set_support` | `(base: u32) -> i32` | Records the support module's table base. Stays through `gc_init`. |
| `gc_add_guard` | `(resume: u32, handler: u32, winders_slot: u32) -> i32` | Registers a guard: a raise that reaches a record with resume `resume` calls `handler`. Bit 31 of `winders_slot` says the guard opts out of tracebacks (`#:no-traceback`). Stays through `gc_init`. |
| `gc_capture` | `(kind: u32) -> u64` | Captures a continuation of kind `continuation_kind.*` (including an empty continuation at the delimiter). |
| `gc_throw` | `(k: u64, val: u64) -> i32` | Throws `val` to `k`, running winders. Returns the record to return into. |
| `gc_raise` | `(val: u64) -> i32` | Raises `val` to the nearest guard, running winders. |
| `gc_call` | `(procedure: u64, args: u64) -> u64` | Calls `procedure` with the items of the list `args` from inside the runtime, through `ragwort.host_code` (4.19), and returns `(#t . value)` if it returned `value` or `(#f . raised)` if it raised `raised`. Fails with the status of the call, such as `ERR_OUT_OF_WORK`. |
| `gc_load_module` | `(name: u64, sources: u64, libraries: u64, implicit: u64) -> u64` | Reads, expands, compiles and runs the module `name` from `sources` (a string, or a list of `(file-name . text)` pairs), resolving its `require`s in the table `libraries` (or `#f`) and seeing the modules of the list `implicit` (or `#f`). Returns `(#t . #(module last warnings))`, `(#f . raised)`, or `(#nil . error)` for a source that does not load; fails with `ERR_TYPE`, `ERR_OUT_OF_WORK` or `ERR_OUT_OF_MEMORY`, or `ERR_INVALID_ARG` for a compiler options record with a bit that names nothing (4.20). |
| `gc_set_hosts` | `(decls: u64) -> i32` | Takes the declarations of the host's host calls, once, so that source the runtime loads calls them by name (4.9). Fails with `ERR_INVALID_ARG` or `ERR_TYPE`. |
| `gc_host_clash` | `() -> i32` | The position of the host call whose name the last `gc_set_hosts` refused, counted over every library's entries in order, so the host can name it (4.9). Fails with `ERR_NOT_FOUND` if that call refused no name. |
| `gc_compiler_options_addr` | `() -> u32` | Fixed byte address of the compiler options record (`compiler_options.bytes`, 16 bytes): four `u32` words that the host writes in place and each `gc_load_module` reads when it starts (4.20). `gc_init` writes the defaults. Works even if uninitialized. |
| `gc_module_get` | `(module: u64, name: u64) -> u64` | Reads the variable that `module` provides as the string `name`: `(#t . value)`, or `#f` if it provides no value of that name (4.20). |
| `gc_print` | `(value: u64, mode: u32, limit: u32) -> u64` | Returns `value` written as text in a new string, as `write` (`print_mode.write`) or `display` (`print_mode.display`) writes it, in at most `limit` bytes (section 2). |
| `gc_render_error` | `(raised: u64, limit: u32) -> u64` | Returns the text that a host shows for an uncaught raised value, with its traceback, as the VM renders it (section 2). |
| `gc_program` | `(program: u64, module: u64) -> u64` | Makes the program vector of the program value `program`, which a load in this runtime compiled, for the module object `module`: the module, then the values of the constants as they are. Fails with `ERR_TYPE` if either is of the wrong kind, and with `ERR_OUT_OF_BOUNDS` if the code uses more variables than the module has (4.20). |
| `gc_program_code` | `(program: u64) -> i32` | Copies the code of the program value `program` to the scratch buffer after a header of `program_code.header` bytes (table size of the module, root, `init<k>` number, link number), and returns the count of bytes written. A linked module's code is not copied. Fails with `ERR_INVALID_ARG` if the module is not finished (4.20). |
| `gc_program_linked` | `(program: u64, link: u32) -> i32` | Records `link`, the number that the host gave the module of `program` when it linked it, in the module's code cell, so the other forms of the module reuse the instance. Records nothing for a module of one form. Fails with `ERR_TYPE` for no program value and `ERR_OUT_OF_BOUNDS` for `program_code.none` (4.20). |
| `gc_raise_site` | `(program: u64, item: u32) -> i32` | Gives the site entry at item `item` of the program vector `program`, for the raise that compiled code makes next (4.21). Fails with `ERR_TYPE` if there is no such item. |
| `gc_add_sites` | `(start: u32, len: u32, root: u32, item: u32) -> i32` | Registers a form's sites vector: item `item` of the program vector in root slot `root`, for the funcref-table slots `start` to `start + len` (4.21). Stays through `gc_init`. |
| `gc_debug` | `(kind: u32, count: u32, site: u64) -> u64` | Runs `debug-info` or `debug-traceback` on the top `count` slots below `sp`, and pops them (4.21). |
| `gc_raise_fault` | `(code: i32) -> i32` | Raises the error object of a status (`code >= 0`), of the last refused call target (`-1`), or of fault kind `-(code + 2)`. |
| `gc_jump` | `(jump: u64) -> i32` | Goes on with a jump after a winder's thunk returned (the `Wind` support function). |
| `gc_escape_done` | `(k: u64, record: u32) -> i32` | Marks `k` used and drops it from the one-shot chain when `record` is its escape record (the `EscapeExit` support function). `1` when a throw used the one-shot `k` already: `EscapeExit` raises `continuation-used`. |
| `gc_unwind_run` | `() -> i32` | Ends the innermost run after a fatal status (4.15). `-ERR_OUT_OF_BOUNDS` without an entry record. |
| `gc_set_mark` | `(key: u64, val: u64) -> i32` | Sets mark `key` of the running frame. |
| `gc_set_winders` | `(winders: u64) -> i32` | Validates that `winders` is a proper winder chain (`WasmWinder` or `(WasmWinder . parent)` pairs) and sets `Window.winders`. |
| `gc_mark_value` | `(key: u64, default: u64) -> u64` | Returns the nearest mark for `key`, or `default`. |
| `gc_values_list` | `(val: u64) -> u64` | Returns the list of values that `val` stands for. |
| `gc_call_target` | `(procedure: u64, count: u32) -> i32` | Table index of a closure that takes `count` arguments as parameters, `-1` for a continuation called with one, `-3` for a call through `Apply`, `-2` when the call cannot happen (4.16). |
| `gc_apply` | `(procedure: u64, arguments: u64) -> i32` | Writes an apply record for a call through `Apply`, with `#<void>` at `Window.value`. Returns the record. |
| `gc_apply_target` | `(procedure: u64, arguments: u64) -> i64` | Where `Apply` calls: `index \| positional << 32 \| listed << 40` for a closure/`WasmCaseClosure`, `-1` for a continuation, `-2` for a refused fault, `-3` for a custom `Condition` at `Window.value`, `-4` for unwrapped `(procedure, arguments)` at `Window.value`/`Window.values` (4.16). |
| `gc_make_winder` | `(before: u64, after: u64, parent: u64) -> u64` | Allocates a `dynamic-wind` chain node (`WasmWinder`). |
| `gc_winder_before` | `(w: u64) -> u64` | Returns `before` thunk. |
| `gc_winder_after` | `(w: u64) -> u64` | Returns `after` thunk. |
| `gc_winder_parent` | `(w: u64) -> u64` | Returns enclosing winder. |
| `gc_continuation_winders` | `(k: u64) -> u64` | Returns captured winder chain. |

### 5.15 Coroutines & Segmented Stacks

See [Section 4.4](coroutines-records-and-calls.md#44-coroutine-segmented-stacks) for `Window` layout and invariants, and 4.15 for the switches.

| Function | Signature | Description |
| --- | --- | --- |
| `gc_stack_window` | `() -> u32` | Fixed byte address of the 56-byte `Window` struct in linear memory. |
| `gc_make_coroutine` | `(entry: u64, slots: u32) -> u64` | Allocates a `WasmCoroutine` in `CORO_NEW` state with body `entry` and a segment of `slots` words (`0` → 128; minimum 8) that starts with a start record. `ERR_INVALID_ARG` before `gc_set_support`. |
| `gc_coroutine_state` | `(co: u64) -> i32` | Returns `CORO_NEW` (`0`), `CORO_RUNNING` (`1`), `CORO_SUSPENDED` (`2`), `CORO_DEAD` (`3`), `CORO_FAILED` (`4`), `CORO_CLOSING` (`5`), or `CORO_WAITING` (`6`). |
| `gc_coroutine_entry` | `(co: u64) -> u64` | Returns the coroutine's `entry` value. |
| `gc_coroutine_winders` | `(co: u64) -> u64` | Returns the coroutine's saved winder chain. |
| `gc_coroutine_set_winders` | `(co: u64, winders: u64) -> i32` | Updates the coroutine's saved winder chain. |
| `gc_coroutine_current` | `() -> u64` | Returns the currently running coroutine, or `#f` when running on the main stack. |
| `gc_running` | `() -> u64` | Returns the currently running coroutine, or a persistent `CORO_RUNNING` coroutine handle representing the main stack (for `co/running`). |
| `gc_coroutine_resume` | `(co: u64, val: u64) -> i32` | Moves to `co` and returns its top record, with `val` to deliver. Raises `not-pending` for a running, closing, waiting, or dead coroutine. |
| `gc_coroutine_resume_error` | `(co: u64, err: u64) -> i32` | Switches onto pending `co` and raises `err` inside it (4.17). |
| `gc_coroutine_close` | `(co: u64, renew: u64) -> i32` | Closes `co` (`renew == #f`) or resets it to procedure `renew`, unwinding `after` winders first in `CORO_CLOSING` state (4.17). |
| `gc_coroutine_host_resume` | `(co: u64, val: u64) -> i32` | Host entry resume (`Wasm::resume`): enters `CORO_NEW`, `CORO_SUSPENDED`, or rejoins a `CORO_WAITING` chain (4.17). |
| `gc_coroutine_host_resume_error` | `(co: u64, err: u64) -> i32` | Host entry raise (`Wasm::raise_in`): enters `CORO_NEW`, `CORO_SUSPENDED`, or rejoins a `CORO_WAITING` chain and raises `err` (4.17). |
| `gc_coroutine_host_yield` | `(values: u64) -> i32` | Parks the running coroutine chain in `CORO_WAITING` and returns `values` through `HostYieldToHost` (4.17). |
| `gc_coroutine_suspend` | `(val: u64) -> i32` | Leaves the running coroutine suspended with its top record at `Window.frame`, and returns the resumer's top record with `val` (rewriting a `HostEntry` record to `YieldToHost`). Raises `no-coroutine` in the main program. |
| `gc_coroutine_finish` | `(val: u64) -> i32` | Marks the running coroutine dead and returns the resumer's top record with `val`. |
| `gc_stack_grow` | `(slots: u32) -> i32` | Moves the running segment's records to one with at least `slots` more free words (at least doubling capacity), and updates `Window`. Never collects. |
| `gc_stack_spread` | `(count: u32) -> i32` | Unpacks the final list argument among the top `count` slots on the running segment, growing the segment if needed; returns the new total slot count. On a failure it pops the `count` slots, so `sp` is back where the caller found it, and returns a negative value with the failure in the last-error word: `-1` for an improper list (the refused fault, `improper-list`, which `gc_raise_fault` raises from that word as from any other), or a fatal status. It charges one unit of work per item. Spread host calls and spread intrinsic calls (`(rg/intr/apply op args...)`) both use it: the caller pushes its arguments, spreads, then calls `ragwort.host_call` or `gc_intrinsic` with the new count. |

### 5.16 Error Objects

Backed by `ragwort_common_core::objects::Condition`.

| Function | Signature | Description |
| --- | --- | --- |
| `gc_error_kind` | `(err: u64) -> i32` | Returns the VM `Fault` kind index (`Fault::Error` = `11`), or negative error. |
| `gc_error_message` | `(err: u64) -> u64` | Returns the error message string. |
| `gc_error_irritants` | `(err: u64) -> u64` | Returns the irritants list, as `error-object-irritants` gives it. |
| `gc_error_who` | `(err: u64) -> u64` | Returns the name of the operation or procedure that the error blames, or `#f`: `error-object-who`. |
| `gc_error_traceback` | `(err: u64) -> u64` | Returns the call trace as a list of `(name file line)`: `error-object-traceback` (4.21). |
| `gc_condition_from_scratch` | `(len: u32, message: u64, irritants: u64, trace: u64) -> u64` | Makes an error object whose failure is the first `len` bytes of the scratch buffer, as `Wire` writes one: an error-object constant (4.18). |
| `gc_error_trace` | `(err: u64) -> u64` | Returns the attached stack trace value (`#f` initially). |
| `gc_error_set_trace` | `(err: u64, trace: u64) -> i32` | Sets the stack trace value on `err`. |

### 5.17 Host External Handles

| Function | Signature | Description |
| --- | --- | --- |
| `gc_make_external` | `(kind_id: u32, handle: u64) -> u64` | Wraps `(kind_id, handle)` in a GC-managed `ExternalRef` (`handle` should be non-zero). |
| `gc_external_kind` | `(ext: u64) -> i32` | Returns `kind_id` as `i32` (or negative error). |
| `gc_external_handle` | `(ext: u64) -> u64` | Returns the `u64` handle (or `ERROR_SENTINEL`). |
| `gc_dead_handle` | `() -> u64` | Pops and returns the oldest finalized `handle` collected by GC, or `0` if the queue is empty. |
| `gc_make_host_table` | `(handle: u64, shape: u64, writable: u32, bytes: u32, limit: u32) -> u64` | Makes an external table of the host's table `handle` (4.10), with `shape` or `#f`. Takes the handle. |
| `gc_make_host_vector` | `(handle: u64, len: u32, writable: u32, bytes: u32, limit: u32) -> u64` | Makes an external vector of `len` items of the host's vector `handle` (4.10). Takes the handle. |
| `gc_make_host_string` | `(handle: u64, bytes: u32, chars: u32) -> u64` | Makes a string of the host's text `handle` of `bytes` bytes and `chars` characters, without reading it (4.10). Takes the handle. `ERR_INVALID_ARG` if the counts cannot be UTF-8. |
| `gc_string_host_text` | `(s: u64) -> u64` | The handle of the host's text that string `s` is a part of, with the part's byte range left at `gc_host_text_addr()` (4.10), or `0` and the area unchanged if `s` is no part of one. Reads no text. Sets the last-error word. |
| `gc_host_text_addr` | `() -> u32` | The fixed byte address of the `HOST_TEXT_BYTES` (8) bytes where `gc_string_host_text` leaves a byte range (4.10). Works even if uninitialized. |

### 5.18 Weak References & Ephemeron Tables

These are the VM's `scheme/weak` objects (`objects::WeakRef`, `objects::EphemeronTable`).

| Function | Signature | Description |
| --- | --- | --- |
| `gc_make_weak` | `(target: u64) -> u64` | Returns a weak reference to `target`. An object is held weakly; any other value never dies and is held as it is. |
| `gc_weak_get` | `(weak: u64) -> u64` | Returns the target, or `#nil` once the object it held has died. |
| `gc_make_ephemeron_table` | `() -> u64` | Returns an empty ephemeron table. Keys compare with `eq?`, and an entry lives only while its key does: its value does not keep the key alive. |
| `gc_ephemeron_set` | `(table: u64, key: u64, val: u64) -> i32` | Inserts or updates `(key, val)`. |

### 5.19 String Builders & String Buffers

These are the VM's string builder objects (`objects::StringBuilder`, `objects::StringBuffer`), with the same operations (`ragwort_common_core::builder`). Characters are values: append one with its character `Value`.

A builder's caller carries a length: the number of the builder's bytes that belong to its string. Appending at the end of what the builder holds writes in place. Appending at any other length copies the first `length` bytes to a new builder first, so the first `length` bytes of a builder never change. A buffer keeps its length itself and always appends in place.

| Function | Signature | Description |
| --- | --- | --- |
| `gc_make_string_builder` | `(bytes: u32) -> u64` | Returns an empty builder with room for `bytes` bytes. |
| `gc_string_builder_add` | `(builder: u64, length: u32, added: u64) -> u64` | Appends character or string `added` to the first `length` bytes. Returns the builder that holds the result: `builder` or a new one. `-ERR_OUT_OF_BOUNDS` if `length` is past the builder's bytes or inside a character. |
| `gc_make_string_buffer` | `(bytes: u32) -> u64` | Returns an empty buffer with room for `bytes` bytes. |
| `gc_string_buffer_add` | `(buffer: u64, added: u64) -> i32` | Appends character or string `added` in place. |

### 5.20 Intrinsics

See Section 4.8.

| Function | Signature | Description |
| --- | --- | --- |
| `gc_intrinsic` | `(op: u32, count: u32) -> u64` | Runs intrinsic number `op` on the top `count` slots below `Window.sp`, deepest first, and lowers `sp` past them. |
| `gc_last_fault` | `() -> i32` | Fault of the last `gc_intrinsic` call as an index into `Fault::KINDS`, or `-1`. |
| `gc_intrinsic_index` | `() -> u32` | Returns the byte address of the index of intrinsics. Works even if uninitialized. |
| `gc_intrinsic_index_len` | `() -> u32` | Returns the length in bytes of the index of intrinsics. |

### 5.21 Syntax Objects

The loader makes the syntax constants of compiled code (4.18) with these exports. An optional part is `#f` for none, and a span is `start | end << 32` of its source.

| Function | Signature | Description |
| --- | --- | --- |
| `gc_make_syntax_scope` | `() -> u64` | Makes a scope, distinct from every other. |
| `gc_make_syntax_source` | `(name_len: u32, size: u32, lines: u32) -> u64` | Makes the metadata of a source of `size` bytes without its text. The scratch buffer holds the offsets where its `lines` start, each a little-endian `u32`, then its name of `name_len` bytes (`u32::MAX` for none). `ERR_INVALID_ARG` unless the offsets start at zero, rise, and stay within `size`. Spends a work unit per byte. |
| `gc_make_syntax_context` | `(scopes: u64) -> u64` | Makes the context whose scopes are the items of the vector `scopes`. |
| `gc_make_syntax_origin` | `(source: u64, span: u64, parent: u64) -> u64` | Makes the origin of `span` of `source`, after the origin `parent`. |
| `gc_make_syntax_meta` | `(kind: u32, context: u64, origin: u64) -> u64` | Makes the metadata of syntax of `kind` (`SyntaxKind::tag`), with `context` and `origin`. |
| `gc_make_syntax` | `(datum: u64, source: u64, span: u64, meta: u64, binding: u64) -> u64` | Makes the syntax node of `datum`, with `span` of `source`, `meta`, and the binding value `binding`. |
| `gc_make_syntax_pattern` | `(shape_len: u32, items: u64) -> u64` | Makes a pattern of `syntax-case` whose `PatternShape` is `scratch[..shape_len]` as `Wire` writes it, with the items of the vector `items`. `ERR_INVALID_ARG` if the shape does not read or an index of it is out of range. Spends a work unit per byte and item. |
| `gc_make_syntax_template` | `(shape_len: u32, items: u64) -> u64` | Makes a template of `syntax` from a `TemplateShape`, as `gc_make_syntax_pattern` makes a pattern. |
