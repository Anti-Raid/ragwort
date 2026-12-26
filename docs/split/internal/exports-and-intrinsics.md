# Internal Exports & Complete Intrinsic Table

Part of the [Ragwort Internal / Compiled-Code ABI](README.md).

This page lists:
1. All exports of `ragwort_wasm_gc.wasm` called **exclusively by compiled Scheme modules and the support module** (hosts simply pass these through when instantiating compiled modules).
2. The `gc_i_<name>` stack calling convention for Scheme intrinsics.
3. The complete list of all **282** `gc_i_<name>` intrinsic exports.

*(For exports called by the host — including exports shared by both host and compiled code such as `gc_cons`, `gc_stack_grow`, `gc_make_coroutine`, `gc_table_get_hinted`, etc. — see the [Host Export Reference](../host/exports.md).)*

---

## 1. Compiled-Code-Only Exports

### Write Barrier, Tables, Boxes & Closures

| Export | Signature | Description |
| --- | --- | --- |
| `gc_write_barrier` | `(owner: u64, slot_offset: u32, value: u64) -> i32` | Slow path of the GC write barrier after compiled code writes `value` to word `owner_index + slot_offset`. |
| `gc_table_set_hinted` | `(cell: u32) -> u64` | Pops `(table, key, value)` from the stack, performs `table-set!`, updates hint cell `cell`, and returns `#<void>` (`ERR_INVALID_ARG` without popping if `cell` is invalid). |
| `gc_box_get` | `(b: u64) -> u64` | Reads the value inside mutable box `b`. |
| `gc_box_set` | `(b: u64, val: u64) -> i32` | Overwrites the value inside mutable box `b`. |
| `gc_make_closure` | `(func_idx: u32, arity: u32, upvalues: u32) -> u64` | Allocates a `WasmClosure` for table index `func_idx` with encoded `arity` and `upvalues` `NULL`-initialized slots. |
| `gc_make_case_closure` | `(table_base: u32, clauses: u64, upvalues: u32) -> u64` | Allocates a `WasmCaseClosure` for `clauses` rooted at form `table_base` with `upvalues` `NULL`-initialized slots. |
| `gc_closure_set` | `(cl: u64, index: u32, val: u64) -> i32` | Stores `val` into upvalue `index` of a `WasmClosure` or `WasmCaseClosure`. |

### Control, Continuations, Guards, Marks & Calls

| Export | Signature | Description |
| --- | --- | --- |
| `gc_set_support` | `(base: u32) -> i32` | Records the support module's `env.table` base index (persists across `gc_init`). |
| `gc_add_guard` | `(resume: u32, handler: u32, winders_slot: u32) -> i32` | Registers an exception guard (`resume` -> `handler`; bit 31 = `#:no-traceback`, bit 30 = save trace for `gc_caught_trace`). Forgotten together with its form (when the form is freed, or on `gc_init` / `gc_reset`). |
| `gc_capture` | `(kind: u32) -> u64` | Captures a `full` (`call/cc`) or `escape` (`call/ec`) continuation above `Window.delimiter`. Never triggers GC. |
| `gc_throw` | `(k: u64, val: u64) -> i32` | Throws `val` (or `VALUES`) to continuation `k`, running winders; returns landing record offset (or negative fatal status). |
| `gc_raise` | `(val: u64) -> i32` | Raises `val` to the nearest enclosing guard, running winders; returns landing record offset. |
| `gc_raise_again` | `(val: u64, trace: u64) -> i32` | Re-raises `val` preserving `trace` obtained from `gc_caught_trace`. |
| `gc_caught_trace` | `() -> u64` | Retrieves and clears the saved trace for a bit-30 guard (`#f` for error objects, which carry their own). |
| `gc_raise_fault` | `(code: i32) -> i32` | Raises the Scheme error object for status `code >= 0`, last refused call (`-1`), or `fault_kind` `-(code + 2)`. |
| `gc_jump` | `(jump: u64) -> i32` | Advances a winder/finalizer `WasmJump` after a thunk returns (called by `Wind`). |
| `gc_escape_done` | `(k: u64) -> i32` | Marks escape continuation `k` as used when `call/ec` returns (called by `EscapeExit`). |
| `gc_underflow` | `(record: u32) -> i32` | Restores records from the continuation named by `Link` record `record` (called by `Underflow`). |
| `gc_set_mark` | `(key: u64, val: u64) -> i32` | Sets or updates continuation mark `key` on the current frame. |
| `gc_mark_value` | `(key: u64, default: u64) -> u64` | Reads the innermost continuation mark for `key`, or `default`. |
| `gc_set_winders` | `(winders: u64) -> i32` | Validates a `WasmWinder` chain and installs it into `Window.winders`. |
| `gc_make_winder` | `(before: u64, after: u64, parent: u64) -> u64` | Allocates a `dynamic-wind` `WasmWinder` node. |
| `gc_values_list` | `(val: u64) -> u64` | Converts `val` to a list: pops `Window.count` slots if `val == VALUES`, otherwise `(val)`. May collect. |
| `gc_call_target` | `(proc: u64, count: u32) -> i32` | Returns table index of exact-arity closure, `-1` for 1-arg continuation throw, `-3` for `Apply`, or `-2` for refused fault. |
| `gc_apply` | `(proc: u64, args: u64) -> i32` | Pushes an `apply` record for `(proc, args)` with `Window.value = #<void>` and returns its offset. |
| `gc_apply_target` | `(proc: u64, args: u64) -> i64` | Used by `Apply`: returns `index \| (positional << 32) \| (listed << 40)`, `-1` for continuation throw, or `-2` for refused fault. |

### Coroutines & Argument Spreading

| Export | Signature | Description |
| --- | --- | --- |
| `gc_running` | `() -> u64` | Returns the active coroutine, or the main stack's persistent `CORO_RUNNING` handle (implements `co/running`). |
| `gc_coroutine_resume` | `(co: u64, val: u64) -> i32` | Switches onto pending coroutine `co` delivering `val` (raises `not-pending` if running, closing, waiting, or dead). |
| `gc_coroutine_resume_error` | `(co: u64, err: u64) -> i32` | Switches onto pending coroutine `co` and raises `err` inside it. |
| `gc_coroutine_close` | `(co: u64, renew: u64) -> i32` | Closes `co` (`renew == #f`) or resets it to procedure `renew`, unwinding `after` winders and running finalizers. |
| `gc_coroutine_finally` | `(co: u64, finalizer: u64) -> i32` | Registers a `co/finally` procedure on `co`. |
| `gc_coroutine_host_resume` | `(co: u64, val: u64) -> i32` | Support `EnterResume` helper: enters `CORO_NEW`, `CORO_SUSPENDED`, or an outermost `CORO_WAITING` chain. |
| `gc_coroutine_host_resume_error` | `(co: u64, err: u64) -> i32` | Support `EnterRaiseIn` helper: enters `co` (including `CORO_WAITING`) and raises `err`. |
| `gc_coroutine_host_yield` | `(status: i32) -> i32` | Handles `HOST_YIELD` (parks chain in `CORO_WAITING` via `HostYieldToHost`) and `HOST_CO_YIELD` (suspends like `co/yield`). |
| `gc_coroutine_suspend` | `(val: u64) -> i32` | Suspends the running coroutine and delivers `val` to its resumer (rewriting `HostEntry` to `YieldToHost`). |
| `gc_coroutine_finish` | `(val: u64) -> i32` | Marks the running coroutine `CORO_DEAD`, runs finalizers, and delivers `val` to its resumer. |
| `gc_stack_spread` | `(count: u32) -> i32` | Unpacks the final list argument among the top `count` stack slots (charging 1 work/item) and returns new total count; pops and returns `-1` (refused `improper-list`) or negative fatal status on error. |
| `gc_host_spread` | `(host: u32, count: u32) -> i32` | Like `gc_stack_spread`, and also validates the resulting count against declared host function `host`'s arity (failing with `-1` / `arity` blaming `host`). |

### Source Sites, Debugging & Error Inspection

| Export | Signature | Description |
| --- | --- | --- |
| `gc_add_sites` | `(start: u32, len: u32, root: u32, item: u32, cells: u32) -> i32` | Registers a compiled form's table slot range, program-vector root slot (making it weak), sites vector item index, and hint-cells address (`0` if none). |
| `gc_raise_site` | `(program: u64, item: u32) -> i32` | Supplies site entry `item` from `program` for the immediately following raise. |
| `gc_debug` | `(kind: u32, count: u32, site: u64) -> u64` | Executes `debug-info` / `debug-traceback` on the top `count` stack slots (popping them); may return `VALUES`. |
| `gc_error_who` | `(err: u64) -> u64` | Reads the blamed procedure/operation name of error object `err`, or `#f` (`error-object-who`). |
| `gc_error_traceback` | `(err: u64) -> u64` | Reads the `(name file line)` call trace list of error object `err` (`error-object-traceback`). |

---

## 2. The Intrinsic Calling Convention (`gc_i_<name>`)

Every Scheme intrinsic from `ragwort-common-intrinsics` is exported directly as:

```text
gc_i_<name>(count: u32) -> u64
```

where `<name>` is its exact Scheme name (e.g., `gc_i_+`, `gc_i_string-append`, `gc_i_table-set!`).

- **Passing arguments:** Push the `count` arguments in order onto the active stack at `Window.sp` (first argument deepest, calling `gc_stack_grow(count)` first if needed), raise `Window.sp` past them, and call `gc_i_<name>(count)`.
- **Cleanup:** The export always pops `count` slots (lowering `Window.sp`) whether it succeeds or fails — *except* when fewer than `count` slots exist below `sp`, in which case it fails with `ERR_OUT_OF_BOUNDS` without changing `sp`.
- **Arity & layout:** `layout.json` lists `intrinsic.<name>.args_min`, `args_max` (`-1` for unbounded), and `args_even` (`1` if count must be even). Wrong counts fail with Scheme fault `arity`.
- **Work & GC:** Intrinsics spend from the shared work counter (`gc_work_addr()`), checking for a small allocation before running (collecting if needed). If an operation fails with a Scheme fault, it returns `ERROR_SENTINEL` and stores the fault for `gc_raise_fault` (compiled code) or `gc_last_fault()` (hosts).

---

## 3. Complete List of Intrinsics (`gc_i_<name>`)

| Function | Arguments |
| --- | --- |
| `gc_i_length` | 1 |
| `gc_i_list-tail` | 2 |
| `gc_i_list-ref` | 2 |
| `gc_i_reverse` | 1 |
| `gc_i_append` | 0 or more |
| `gc_i_assq` | 2 |
| `gc_i_assv` | 2 |
| `gc_i_assoc` | 2 |
| `gc_i_cons` | 2 |
| `gc_i_car` | 1 |
| `gc_i_cdr` | 1 |
| `gc_i_null?` | 1 |
| `gc_i_pair?` | 1 |
| `gc_i_list?` | 1 |
| `gc_i_memq` | 2 |
| `gc_i_memv` | 2 |
| `gc_i_member` | 2 |
| `gc_i_/` | 1 or more |
| `gc_i_expt` | 2 |
| `gc_i_quotient` | 2 |
| `gc_i_remainder` | 2 |
| `gc_i_modulo` | 2 |
| `gc_i_floor-quotient` | 2 |
| `gc_i_bitwise-and` | 0 or more |
| `gc_i_bitwise-ior` | 0 or more |
| `gc_i_bitwise-xor` | 0 or more |
| `gc_i_bitwise-not` | 1 |
| `gc_i_arithmetic-shift` | 2 |
| `gc_i_integer-length` | 1 |
| `gc_i_bit-count` | 1 |
| `gc_i_bit-set?` | 2 |
| `gc_i_bit-field` | 3 |
| `gc_i_bit-field-replace` | 4 |
| `gc_i_exact?` | 1 |
| `gc_i_inexact?` | 1 |
| `gc_i_nan?` | 1 |
| `gc_i_infinite?` | 1 |
| `gc_i_finite?` | 1 |
| `gc_i_positive?` | 1 |
| `gc_i_negative?` | 1 |
| `gc_i_odd?` | 1 |
| `gc_i_even?` | 1 |
| `gc_i_max` | 1 or more |
| `gc_i_min` | 1 or more |
| `gc_i_abs` | 1 |
| `gc_i_gcd` | 0 or more |
| `gc_i_lcm` | 0 or more |
| `gc_i_numerator` | 1 |
| `gc_i_denominator` | 1 |
| `gc_i_floor` | 1 |
| `gc_i_ceiling` | 1 |
| `gc_i_truncate` | 1 |
| `gc_i_round` | 1 |
| `gc_i_integer-sqrt` | 1 |
| `gc_i_exact` | 1 |
| `gc_i_inexact` | 1 |
| `gc_i_string->number` | 1 to 2 |
| `gc_i_exp` | 1 |
| `gc_i_log` | 1 to 2 |
| `gc_i_sin` | 1 |
| `gc_i_cos` | 1 |
| `gc_i_tan` | 1 |
| `gc_i_asin` | 1 |
| `gc_i_acos` | 1 |
| `gc_i_atan` | 1 to 2 |
| `gc_i_sqrt` | 1 |
| `gc_i_make-rectangular` | 2 |
| `gc_i_make-polar` | 2 |
| `gc_i_real-part` | 1 |
| `gc_i_imag-part` | 1 |
| `gc_i_magnitude` | 1 |
| `gc_i_angle` | 1 |
| `gc_i_number->string` | 1 to 2 |
| `gc_i_+` | 0 or more |
| `gc_i_-` | 1 or more |
| `gc_i_*` | 0 or more |
| `gc_i_=` | 1 or more |
| `gc_i_<` | 1 or more |
| `gc_i_>` | 1 or more |
| `gc_i_<=` | 1 or more |
| `gc_i_>=` | 1 or more |
| `gc_i_number?` | 1 |
| `gc_i_real?` | 1 |
| `gc_i_rational?` | 1 |
| `gc_i_integer?` | 1 |
| `gc_i_exact-integer?` | 1 |
| `gc_i_fixnum?` | 1 |
| `gc_i_string-length` | 1 |
| `gc_i_string-append` | 0 or more |
| `gc_i_substring` | 2 to 3 |
| `gc_i_string-ref` | 2 |
| `gc_i_string=?` | 1 or more |
| `gc_i_string<?` | 1 or more |
| `gc_i_string>?` | 1 or more |
| `gc_i_string<=?` | 1 or more |
| `gc_i_string>=?` | 1 or more |
| `gc_i_string->list` | 1 to 3 |
| `gc_i_string-join` | 1 to 2 |
| `gc_i_char->integer` | 1 |
| `gc_i_integer->char` | 1 |
| `gc_i_char-alphabetic?` | 1 |
| `gc_i_char-numeric?` | 1 |
| `gc_i_char-whitespace?` | 1 |
| `gc_i_char-upper-case?` | 1 |
| `gc_i_char-lower-case?` | 1 |
| `gc_i_digit-value` | 1 |
| `gc_i_char-upcase` | 1 |
| `gc_i_char-downcase` | 1 |
| `gc_i_char-foldcase` | 1 |
| `gc_i_char-ci=?` | 1 or more |
| `gc_i_char-ci<?` | 1 or more |
| `gc_i_char-ci>?` | 1 or more |
| `gc_i_char-ci<=?` | 1 or more |
| `gc_i_char-ci>=?` | 1 or more |
| `gc_i_make-string` | 1 to 2 |
| `gc_i_list->string` | 1 |
| `gc_i_string-upcase` | 1 |
| `gc_i_string-downcase` | 1 |
| `gc_i_string-foldcase` | 1 |
| `gc_i_string-ci=?` | 1 or more |
| `gc_i_string-ci<?` | 1 or more |
| `gc_i_string-ci>?` | 1 or more |
| `gc_i_string-ci<=?` | 1 or more |
| `gc_i_string-ci>=?` | 1 or more |
| `gc_i_string->vector` | 1 to 3 |
| `gc_i_vector->string` | 1 to 3 |
| `gc_i_string->utf8` | 1 to 3 |
| `gc_i_utf8->string` | 1 to 3 |
| `gc_i_string-prefix?` | 2 |
| `gc_i_string-suffix?` | 2 |
| `gc_i_string-contains?` | 2 |
| `gc_i_string-find` | 2 to 3 |
| `gc_i_string-find-last` | 2 to 3 |
| `gc_i_string-find-cursor` | 2 to 3 |
| `gc_i_string-find-last-cursor` | 2 to 3 |
| `gc_i_string-cursor-start` | 1 |
| `gc_i_string-cursor-end` | 1 |
| `gc_i_string-cursor-next` | 2 |
| `gc_i_string-cursor-prev` | 2 |
| `gc_i_string-cursor->index` | 2 |
| `gc_i_string-index->cursor` | 2 |
| `gc_i_string-cursor<?` | 2 |
| `gc_i_string-cursor-offset` | 1 |
| `gc_i_string-offset->cursor` | 2 |
| `gc_i_string-byte-length` | 1 |
| `gc_i_string-byte-ref` | 2 |
| `gc_i_string-split` | 4 |
| `gc_i_string-trim` | 5 |
| `gc_i_string-replace` | 4 |
| `gc_i_symbol->string` | 1 |
| `gc_i_string->symbol` | 1 |
| `gc_i_gensym` | 0 to 1 |
| `gc_i_string->uninterned-symbol` | 1 |
| `gc_i_make-inherited-mark-key` | 1 |
| `gc_i_symbol-interned?` | 1 |
| `gc_i_keyword->string` | 1 |
| `gc_i_string->keyword` | 1 |
| `gc_i_external-kind` | 1 |
| `gc_i_keyword?` | 1 |
| `gc_i_symbol?` | 1 |
| `gc_i_string?` | 1 |
| `gc_i_string-interpolate` | 0 or more |
| `gc_i_char?` | 1 |
| `gc_i_string-cursor?` | 1 |
| `gc_i_string-cursor=?` | 2 |
| `gc_i_string-cursor-after` | 2 |
| `gc_i_char=?` | 1 or more |
| `gc_i_char<?` | 1 or more |
| `gc_i_char>?` | 1 or more |
| `gc_i_char<=?` | 1 or more |
| `gc_i_char>=?` | 1 or more |
| `gc_i_string-builder-add!` | 3 |
| `gc_i_string-builder->string` | 2 |
| `gc_i_string-buffer-add!` | 2 |
| `gc_i_string-buffer-length` | 1 |
| `gc_i_string-buffer->string` | 1 |
| `gc_i_make-string-builder` | 1 |
| `gc_i_string-builder?` | 1 |
| `gc_i_string-builder-length-after` | 2 |
| `gc_i_make-string-buffer` | 1 |
| `gc_i_string-buffer?` | 1 |
| `gc_i_make-bytevector` | 1 to 2 |
| `gc_i_bytevector-length` | 1 |
| `gc_i_bytevector-copy` | 1 to 3 |
| `gc_i_bytevector-append` | 0 or more |
| `gc_i_bytevector-mutable?` | 1 |
| `gc_i_bytevector-int-ref` | 4 |
| `gc_i_bytevector-int-set!` | 5 |
| `gc_i_make-vector` | 1 to 2 |
| `gc_i_vector` | 0 or more |
| `gc_i_vector-length` | 1 |
| `gc_i_vector-set!` | 3 |
| `gc_i_vector->list` | 1 |
| `gc_i_list->vector` | 1 |
| `gc_i_bytevector?` | 1 |
| `gc_i_vector?` | 1 |
| `gc_i_vector-ref` | 2 |
| `gc_i_make-table` | 0 to 1 |
| `gc_i_table-delete!` | 2 |
| `gc_i_table-clear!` | 1 |
| `gc_i_table->vector` | 1 |
| `gc_i_table-copy` | 1 |
| `gc_i_table-meta` | 1 |
| `gc_i_table-set-meta!` | 2 |
| `gc_i_table?` | 1 |
| `gc_i_table` | an even number |
| `gc_i_make-shaped-table` | 1 or more |
| `gc_i_table-ref` | 3 |
| `gc_i_table-set!` | 3 |
| `gc_i_table-has?` | 2 |
| `gc_i_table-length` | 1 |
| `gc_i_table-freeze!` | 1 |
| `gc_i_table-frozen?` | 1 |
| `gc_i_struct-fields` | 1 |
| `gc_i_struct-field-mutable?` | 2 |
| `gc_i_struct-type` | 1 |
| `gc_i_struct->list` | 1 |
| `gc_i_make-struct` | 1 or more |
| `gc_i_struct?` | 1 |
| `gc_i_struct-type?` | 1 |
| `gc_i_struct-derived-from?` | 2 |
| `gc_i_variant-index` | 2 |
| `gc_i_struct-ref` | 3 |
| `gc_i_struct-field` | 2 |
| `gc_i_struct-fixed-field` | 2 |
| `gc_i_struct-set!` | 4 |
| `gc_i_set-struct-field-check!` | 3 |
| `gc_i_set-struct-meta!` | 2 |
| `gc_i_struct-meta` | 1 |
| `gc_i_struct-meta-ref` | 2 |
| `gc_i_struct-field-check` | 2 |
| `gc_i_dot-ref` | 3 |
| `gc_i_dot-set!` | 4 |
| `gc_i_make-error` | 1 or more |
| `gc_i_wrong-type` | 1 or more |
| `gc_i_out-of-range` | 1 or more |
| `gc_i_error-object-message` | 1 |
| `gc_i_error-object-kind` | 1 |
| `gc_i_procedure?` | 1 |
| `gc_i_continuation?` | 1 |
| `gc_i_coroutine?` | 1 |
| `gc_i_error-object?` | 1 |
| `gc_i_syntax-e` | 1 |
| `gc_i_syntax->datum` | 1 |
| `gc_i_datum->syntax` | 2 |
| `gc_i_bound-identifier=?` | 2 |
| `gc_i_free-identifier=?` | 2 |
| `gc_i_generate-temporaries` | 2 |
| `gc_i_make-syntax-error` | 2 or more |
| `gc_i_syntax?` | 1 |
| `gc_i_identifier?` | 1 |
| `gc_i_syntax-match` | 2 |
| `gc_i_syntax-build` | 1 or more |
| `gc_i_weak?` | 1 |
| `gc_i_ephemeron-table?` | 1 |
| `gc_i_make-weak` | 1 |
| `gc_i_weak/upgrade` | 1 |
| `gc_i_make-ephemeron-table` | 0 |
| `gc_i_ephemeron-table-ref` | 3 |
| `gc_i_ephemeron-table-set!` | 3 |
| `gc_i_ephemeron-table-delete!` | 2 |
| `gc_i_ephemeron-table-has?` | 2 |
| `gc_i_ephemeron-table-length` | 1 |
| `gc_i_ephemeron-table->vector` | 1 |
| `gc_i_eq?` | 2 |
| `gc_i_eqv?` | 2 |
| `gc_i_equal?` | 2 |
| `gc_i_box?` | 1 |
| `gc_i_not` | 1 |
| `gc_i_nil?` | 1 |
| `gc_i_none?` | 1 |
| `gc_i_void?` | 1 |
| `gc_i_type-of` | 1 |
| `gc_i_kind-index` | 1 |
| `gc_i_kind-in?` | 2 |
| `gc_i_boolean?` | 1 |
| `gc_i_external?` | 1 |
| `gc_i_void` | 0 or more |
| `gc_i_box` | 1 |
| `gc_i_unbox` | 1 |
| `gc_i_set-box!` | 2 |
| `gc_i_module-ref` | 2 |
