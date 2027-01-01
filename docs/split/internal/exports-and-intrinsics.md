# Internal Exports & Complete Intrinsic Table

Part of the [Ragwort Internal / Compiled-Code ABI](README.md).

This page lists:
1. The `gcc_` exports of `ragwort_wasm_gc.wasm`, called **exclusively by compiled Scheme modules and the support functions** (hosts simply pass these through when instantiating compiled modules).
2. The `gci_<name>` stack calling convention for Scheme intrinsics.
3. The complete list of all **283** `gci_<name>` intrinsic exports.

*(For exports called by the host — `gch_`, and `gc_` for the ones that compiled code calls too, such as `gc_cons`, `gc_stack_grow`, `gc_make_coroutine`, `gc_table_get_hinted`, etc. — see the [Host Export Reference](../host/exports.md).)*

---

## 1. Compiled-Code-Only Exports

### Write Barrier, Pairs, Boxes & Closures

| Export | Signature | Description |
| --- | --- | --- |
| `gcc_write_barrier` | `(owner: u64, slot_offset: u32, value: u64) -> i32` | Slow path of the GC write barrier after compiled code writes `value` to word `owner_index + slot_offset`. |
| `gcc_car` | `(pair: u64) -> u64` | Reads `head` of `pair`. |
| `gcc_cdr` | `(pair: u64) -> u64` | Reads `tail` of `pair`. |
| `gcc_box_get` | `(b: u64) -> u64` | Reads the value inside mutable box `b`. |
| `gcc_box_set` | `(b: u64, val: u64) -> i32` | Overwrites the value inside mutable box `b`. |
| `gcc_make_closure` | `(func_idx: u32, arity: u32, upvalues: u32) -> u64` | Allocates a `WasmClosure` for table index `func_idx` with encoded `arity` and `upvalues` `NULL`-initialized slots. |
| `gcc_make_case_closure` | `(table_base: u32, clauses: u64, upvalues: u32) -> u64` | Allocates a `WasmCaseClosure` for `clauses` rooted at form `table_base` with `upvalues` `NULL`-initialized slots. |
| `gcc_closure_set` | `(cl: u64, index: u32, val: u64) -> i32` | Stores `val` into upvalue `index` of a `WasmClosure` or `WasmCaseClosure`. |

### Control, Continuations, Guards, Marks & Calls

| Export | Signature | Description |
| --- | --- | --- |
| `gcc_support_slot` | `(which: u32) -> u32` | Table slot of [support function](calling-convention-and-control.md#the-31-support-functions) number `which`, or `0` if there is none. Only the support functions call it, for the records that they write. |
| `gcc_interpret` | `(record: u32, val: u64) -> i32` | Returns `val` into the record of a [bytecode function](calling-convention-and-control.md#8-bytecode-functions) and runs it. Only `Interpret` calls it. Returns a landing record offset, a negative status, or `1` (`INTERPRET_CALLS`) to have a compiled procedure called. |
| `gcc_call_bytecode` | `(this: u64, params: u32, rest: u32, a..f: u64) -> i32` | Calls bytecode closure `this` with the first `params` of the six arguments. If `rest` is not 0, the last of them is a list of more arguments. Only `Call0`..`CallRest6` call it. Returns what `gcc_interpret` returns. |
| `gcc_add_guard` | `(resume: u32, handler: u32, winders_slot: u32) -> i32` | Registers an exception guard (`resume` -> `handler`; bit 31 = `#:no-traceback`, bit 30 = save trace for `gcc_caught_trace`). Forgotten together with its form (when the form is freed, or on `gch_init` / `gch_reset`). |
| `gcc_capture` | `(kind: u32) -> u64` | Captures a `full` (`call/cc`) or `escape` (`call/ec`) continuation above `Window.delimiter`. Never triggers GC. |
| `gcc_throw` | `(k: u64, val: u64) -> i32` | Throws `val` (or `VALUES`) to continuation `k`, running winders; returns landing record offset (or negative fatal status). |
| `gcc_raise` | `(val: u64) -> i32` | Raises `val` to the nearest enclosing guard, running winders; returns landing record offset. |
| `gcc_raise_again` | `(val: u64, trace: u64) -> i32` | Re-raises `val` preserving `trace` obtained from `gcc_caught_trace`. |
| `gcc_caught_trace` | `() -> u64` | Retrieves and clears the saved trace for a bit-30 guard (`#f` for error objects, which carry their own). |
| `gcc_raise_fault` | `(code: i32) -> i32` | Raises the Scheme error object for status `code >= 0`, last refused call (`-1`), or `fault_kind` `-(code + 2)`. |
| `gcc_jump` | `(jump: u64) -> i32` | Advances a winder/finalizer `WasmJump` after a thunk returns (called by `Wind`). |
| `gcc_escape_done` | `(k: u64) -> i32` | Marks escape continuation `k` as used when `call/ec` returns (called by `EscapeExit`). |
| `gcc_underflow` | `(record: u32) -> i32` | Restores records from the continuation named by `Link` record `record` (called by `Underflow`). |
| `gcc_set_mark` | `(key: u64, val: u64) -> i32` | Sets or updates continuation mark `key` on the current frame. |
| `gcc_mark_value` | `(key: u64, default: u64) -> u64` | Reads the innermost continuation mark for `key`, or `default`. |
| `gcc_set_winders` | `(winders: u64) -> i32` | Validates a `WasmWinder` chain and installs it into `Window.winders`. |
| `gcc_make_winder` | `(before: u64, after: u64, parent: u64) -> u64` | Allocates a `dynamic-wind` `WasmWinder` node. |
| `gcc_values_list` | `(val: u64) -> u64` | Converts `val` to a list: pops `Window.count` slots if `val == VALUES`, otherwise `(val)`. May collect. |
| `gcc_call_target` | `(proc: u64, count: u32) -> i32` | Returns table index of exact-arity closure, `-1` for 1-arg continuation throw, `-3` for `Apply`, or `-2` for refused fault. |
| `gcc_apply` | `(proc: u64, args: u64) -> i32` | Pushes an `apply` record for `(proc, args)` with `Window.value = #<void>` and returns its offset. |
| `gcc_apply_target` | `(proc: u64, args: u64) -> i64` | Used by `Apply`: returns `index \| (positional << 32) \| (listed << 40)`, `-1` for continuation throw, or `-2` for refused fault. |

### Coroutines & Argument Spreading

| Export | Signature | Description |
| --- | --- | --- |
| `gcc_running` | `() -> u64` | Returns the innermost running coroutine without tags, or the main stack's persistent `CORO_RUNNING` handle (implements `co/running`). |
| `gcc_make_tagged_coroutine` | `(entry: u64, tags: u64) -> u64` | Creates a new coroutine as `gc_make_coroutine` does, which catches the values in the list `tags` (see [`co/yield-to`](calling-convention-and-control.md#yields-that-pass-through-coroutines-coyield-to)). |
| `gcc_copy_resumption` | `(resumption: u64) -> u64` | Returns a new resumption for copies of the coroutines that the unused `resumption` would wake (fails with `continuation-used`, or with `cannot-copy` if one of them has no tags). Costs one unit of work per slot. |
| `gcc_own_resumption` | `(resumption: u64) -> u64` | Returns the resumption that answers in place of `resumption` in the running branch of a copied body: itself, or a copy if other branches share it (fails with `continuation-used` if this branch has used it). |
| `gcc_coroutine_resume` | `(co: u64, val: u64) -> i32` | Switches onto pending coroutine `co` delivering `val` (raises `not-pending` if running, closing, waiting, or dead). Takes a resumption too (raises `continuation-used` if it was used). |
| `gcc_coroutine_resume_error` | `(co: u64, err: u64) -> i32` | Switches onto pending coroutine `co` and raises `err` inside it. |
| `gcc_coroutine_close` | `(co: u64, renew: u64) -> i32` | Closes `co` (`renew == #f`) or resets it to procedure `renew`, unwinding `after` winders and running finalizers. |
| `gcc_coroutine_finally` | `(co: u64, finalizer: u64) -> i32` | Registers a `co/finally` procedure on `co`. |
| `gcc_coroutine_host_resume` | `(co: u64, val: u64) -> i32` | Support `EnterResume` helper: enters `CORO_NEW`, `CORO_SUSPENDED`, or an outermost `CORO_WAITING` chain. |
| `gcc_coroutine_host_resume_error` | `(co: u64, err: u64) -> i32` | Support `EnterRaiseIn` helper: enters `co` (including `CORO_WAITING`) and raises `err`. |
| `gcc_coroutine_host_yield` | `(status: i32) -> i32` | Handles `HOST_YIELD` (parks chain in `CORO_WAITING` via `HostYieldToHost`) and `HOST_CO_YIELD` (suspends like `co/yield`). |
| `gcc_coroutine_yield_to` | `(tag: u64, val: u64) -> i32` | Parks the running coroutine and those around it up to the nearest one that has `tag`, and delivers a resumption, `tag` and `val` to its resumer (raises `unhandled-effect` if there is none). |
| `gcc_coroutine_suspend` | `(val: u64) -> i32` | Suspends the running coroutine and delivers `val` to its resumer (rewriting `HostEntry` to `YieldToHost`). |
| `gcc_coroutine_finish` | `(val: u64) -> i32` | Marks the running coroutine `CORO_DEAD`, runs finalizers, and delivers `val` to its resumer. |
| `gcc_stack_spread` | `(count: u32) -> i32` | Unpacks the final list argument among the top `count` stack slots (charging 1 work/item) and returns new total count; pops and returns `-1` (refused `improper-list`) or negative fatal status on error. |
| `gcc_host_spread` | `(host: u32, count: u32) -> i32` | Like `gcc_stack_spread`, and also validates the resulting count against declared host function `host`'s arity (failing with `-1` / `arity` blaming `host`). |

### Source Sites, Debugging & Error Inspection

| Export | Signature | Description |
| --- | --- | --- |
| `gcc_add_sites` | `(start: u32, len: u32, root: u32, item: u32, cells: u32) -> i32` | Registers a compiled form's table slot range, program-vector root slot (making it weak), sites vector item index, and hint-cells address (`0` if none). |
| `gcc_raise_site` | `(program: u64, item: u32) -> i32` | Supplies site entry `item` from `program` for the immediately following raise, or a tail-call gap if `program` is `#f`. |
| `gcc_debug` | `(kind: u32, count: u32, site: u64) -> u64` | Executes `debug-info` / `debug-traceback` on the top `count` stack slots (popping them); may return `VALUES`. |
| `gcc_error_who` | `(err: u64) -> u64` | Reads the blamed procedure/operation name of error object `err`, or `#f` (`error-object-who`). |
| `gcc_error_traceback` | `(err: u64) -> u64` | Reads the `(name file line)` call trace list of error object `err` (`error-object-traceback`). |

---

## 2. The Intrinsic Calling Convention (`gci_<name>`)

Every Scheme intrinsic from `ragwort-common-intrinsics` is exported directly as:

```text
gci_<name>(count: u32) -> u64
```

where `<name>` is its exact Scheme name (e.g., `gci_+`, `gci_string-append`, `gci_table-set!`).

- **Passing arguments:** Push the `count` arguments in order onto the active stack at `Window.sp` (first argument deepest, calling `gc_stack_grow(count)` first if needed), raise `Window.sp` past them, and call `gci_<name>(count)`.
- **Cleanup:** The export always pops `count` slots (lowering `Window.sp`) whether it succeeds or fails — *except* when fewer than `count` slots exist below `sp`, in which case it fails with `ERR_OUT_OF_BOUNDS` without changing `sp`.
- **Arity & layout:** `layout.json` lists `intrinsic.<name>.args_min`, `args_max` (`-1` for unbounded), and `args_even` (`1` if count must be even). Wrong counts fail with Scheme fault `arity`.
- **Work & GC:** Intrinsics spend from the shared work counter (`gc_work_addr()`), checking for a small allocation before running (collecting if needed). If an operation fails with a Scheme fault, it returns `ERROR_SENTINEL` and stores the fault for `gcc_raise_fault` (compiled code) or `gch_last_fault()` (hosts).

---

## 3. Complete List of Intrinsics (`gci_<name>`)

| Function | Arguments |
| --- | --- |
| `gci_length` | 1 |
| `gci_list-tail` | 2 |
| `gci_list-ref` | 2 |
| `gci_reverse` | 1 |
| `gci_append` | 0 or more |
| `gci_assq` | 2 |
| `gci_assv` | 2 |
| `gci_assoc` | 2 |
| `gci_cons` | 2 |
| `gci_car` | 1 |
| `gci_cdr` | 1 |
| `gci_null?` | 1 |
| `gci_pair?` | 1 |
| `gci_list?` | 1 |
| `gci_memq` | 2 |
| `gci_memv` | 2 |
| `gci_member` | 2 |
| `gci_/` | 1 or more |
| `gci_expt` | 2 |
| `gci_quotient` | 2 |
| `gci_remainder` | 2 |
| `gci_modulo` | 2 |
| `gci_floor-quotient` | 2 |
| `gci_bitwise-and` | 0 or more |
| `gci_bitwise-ior` | 0 or more |
| `gci_bitwise-xor` | 0 or more |
| `gci_bitwise-not` | 1 |
| `gci_arithmetic-shift` | 2 |
| `gci_integer-length` | 1 |
| `gci_bit-count` | 1 |
| `gci_bit-set?` | 2 |
| `gci_bit-field` | 3 |
| `gci_bit-field-replace` | 4 |
| `gci_exact?` | 1 |
| `gci_inexact?` | 1 |
| `gci_nan?` | 1 |
| `gci_infinite?` | 1 |
| `gci_finite?` | 1 |
| `gci_positive?` | 1 |
| `gci_negative?` | 1 |
| `gci_odd?` | 1 |
| `gci_even?` | 1 |
| `gci_max` | 1 or more |
| `gci_min` | 1 or more |
| `gci_abs` | 1 |
| `gci_gcd` | 0 or more |
| `gci_lcm` | 0 or more |
| `gci_numerator` | 1 |
| `gci_denominator` | 1 |
| `gci_floor` | 1 |
| `gci_ceiling` | 1 |
| `gci_truncate` | 1 |
| `gci_round` | 1 |
| `gci_integer-sqrt` | 1 |
| `gci_exact` | 1 |
| `gci_inexact` | 1 |
| `gci_string->number` | 1 to 2 |
| `gci_exp` | 1 |
| `gci_log` | 1 to 2 |
| `gci_sin` | 1 |
| `gci_cos` | 1 |
| `gci_tan` | 1 |
| `gci_asin` | 1 |
| `gci_acos` | 1 |
| `gci_atan` | 1 to 2 |
| `gci_sqrt` | 1 |
| `gci_make-rectangular` | 2 |
| `gci_make-polar` | 2 |
| `gci_real-part` | 1 |
| `gci_imag-part` | 1 |
| `gci_magnitude` | 1 |
| `gci_angle` | 1 |
| `gci_number->string` | 1 to 2 |
| `gci_+` | 0 or more |
| `gci_-` | 1 or more |
| `gci_*` | 0 or more |
| `gci_=` | 1 or more |
| `gci_<` | 1 or more |
| `gci_>` | 1 or more |
| `gci_<=` | 1 or more |
| `gci_>=` | 1 or more |
| `gci_number?` | 1 |
| `gci_real?` | 1 |
| `gci_rational?` | 1 |
| `gci_integer?` | 1 |
| `gci_exact-integer?` | 1 |
| `gci_fixnum?` | 1 |
| `gci_string-length` | 1 |
| `gci_string-append` | 0 or more |
| `gci_substring` | 2 to 3 |
| `gci_string-ref` | 2 |
| `gci_string=?` | 1 or more |
| `gci_string<?` | 1 or more |
| `gci_string>?` | 1 or more |
| `gci_string<=?` | 1 or more |
| `gci_string>=?` | 1 or more |
| `gci_string->list` | 1 to 3 |
| `gci_string-join` | 1 to 2 |
| `gci_char->integer` | 1 |
| `gci_integer->char` | 1 |
| `gci_char-alphabetic?` | 1 |
| `gci_char-numeric?` | 1 |
| `gci_char-whitespace?` | 1 |
| `gci_char-upper-case?` | 1 |
| `gci_char-lower-case?` | 1 |
| `gci_digit-value` | 1 |
| `gci_char-upcase` | 1 |
| `gci_char-downcase` | 1 |
| `gci_char-foldcase` | 1 |
| `gci_char-ci=?` | 1 or more |
| `gci_char-ci<?` | 1 or more |
| `gci_char-ci>?` | 1 or more |
| `gci_char-ci<=?` | 1 or more |
| `gci_char-ci>=?` | 1 or more |
| `gci_make-string` | 1 to 2 |
| `gci_list->string` | 1 |
| `gci_string-upcase` | 1 |
| `gci_string-downcase` | 1 |
| `gci_string-foldcase` | 1 |
| `gci_string-ci=?` | 1 or more |
| `gci_string-ci<?` | 1 or more |
| `gci_string-ci>?` | 1 or more |
| `gci_string-ci<=?` | 1 or more |
| `gci_string-ci>=?` | 1 or more |
| `gci_string->vector` | 1 to 3 |
| `gci_vector->string` | 1 to 3 |
| `gci_string->utf8` | 1 to 3 |
| `gci_utf8->string` | 1 to 3 |
| `gci_string-prefix?` | 2 |
| `gci_string-suffix?` | 2 |
| `gci_string-contains?` | 2 |
| `gci_string-find` | 2 to 3 |
| `gci_string-find-last` | 2 to 3 |
| `gci_string-find-cursor` | 2 to 3 |
| `gci_string-find-last-cursor` | 2 to 3 |
| `gci_string-cursor-start` | 1 |
| `gci_string-cursor-end` | 1 |
| `gci_string-cursor-next` | 2 |
| `gci_string-cursor-prev` | 2 |
| `gci_string-cursor->index` | 2 |
| `gci_string-index->cursor` | 2 |
| `gci_string-cursor<?` | 2 |
| `gci_string-cursor-offset` | 1 |
| `gci_string-offset->cursor` | 2 |
| `gci_string-byte-length` | 1 |
| `gci_string-byte-ref` | 2 |
| `gci_string-split` | 4 |
| `gci_string-trim` | 5 |
| `gci_string-replace` | 4 |
| `gci_symbol->string` | 1 |
| `gci_string->symbol` | 1 |
| `gci_gensym` | 0 to 1 |
| `gci_string->uninterned-symbol` | 1 |
| `gci_make-inherited-mark-key` | 1 |
| `gci_symbol-interned?` | 1 |
| `gci_keyword->string` | 1 |
| `gci_string->keyword` | 1 |
| `gci_external-kind` | 1 |
| `gci_keyword?` | 1 |
| `gci_symbol?` | 1 |
| `gci_string?` | 1 |
| `gci_string-interpolate` | 0 or more |
| `gci_char?` | 1 |
| `gci_string-cursor?` | 1 |
| `gci_string-cursor=?` | 2 |
| `gci_string-cursor-after` | 2 |
| `gci_char=?` | 1 or more |
| `gci_char<?` | 1 or more |
| `gci_char>?` | 1 or more |
| `gci_char<=?` | 1 or more |
| `gci_char>=?` | 1 or more |
| `gci_string-builder-add!` | 3 |
| `gci_string-builder->string` | 2 |
| `gci_string-buffer-add!` | 2 |
| `gci_string-buffer-length` | 1 |
| `gci_string-buffer->string` | 1 |
| `gci_make-string-builder` | 1 |
| `gci_string-builder?` | 1 |
| `gci_string-builder-length-after` | 2 |
| `gci_make-string-buffer` | 1 |
| `gci_string-buffer?` | 1 |
| `gci_make-bytevector` | 1 to 2 |
| `gci_bytevector-length` | 1 |
| `gci_bytevector-copy` | 1 to 3 |
| `gci_bytevector-append` | 0 or more |
| `gci_bytevector-mutable?` | 1 |
| `gci_bytevector-int-ref` | 4 |
| `gci_bytevector-int-set!` | 5 |
| `gci_make-vector` | 1 to 2 |
| `gci_vector` | 0 or more |
| `gci_vector-length` | 1 |
| `gci_vector-set!` | 3 |
| `gci_vector->list` | 1 |
| `gci_list->vector` | 1 |
| `gci_bytevector?` | 1 |
| `gci_vector?` | 1 |
| `gci_vector-ref` | 2 |
| `gci_make-table` | 0 to 1 |
| `gci_table-delete!` | 2 |
| `gci_table-clear!` | 1 |
| `gci_table->vector` | 1 |
| `gci_table-copy` | 1 |
| `gci_table-meta` | 1 |
| `gci_table-set-meta!` | 2 |
| `gci_table?` | 1 |
| `gci_table` | an even number |
| `gci_make-typed-table` | 1 or more |
| `gci_make-checked-table` | 1 or more |
| `gci_table-ref` | 2 to 3 |
| `gci_table-set!` | 3 |
| `gci_table-has?` | 2 |
| `gci_table-length` | 1 |
| `gci_table-freeze!` | 1 |
| `gci_table-frozen?` | 1 |
| `gci_table-freeze-keys!` | 2 or more |
| `gci_table-key-frozen?` | 2 |
| `gci_table-seal!` | 1 |
| `gci_table-sealed?` | 1 |
| `gci_table-strict!` | 1 |
| `gci_table-strict?` | 1 |
| `gci_make-table-type` | 3 to 4 |
| `gci_set-table-type-meta!` | 2 |
| `gci_table-type?` | 1 |
| `gci_table-of-type?` | 2 |
| `gci_variant-index` | 2 |
| `gci_make-error` | 1 or more |
| `gci_wrong-type` | 1 or more |
| `gci_out-of-range` | 1 or more |
| `gci_error-object-message` | 1 |
| `gci_error-object-kind` | 1 |
| `gci_procedure?` | 1 |
| `gci_continuation?` | 1 |
| `gci_coroutine?` | 1 |
| `gci_error-object?` | 1 |
| `gci_syntax-e` | 1 |
| `gci_syntax->datum` | 1 |
| `gci_datum->syntax` | 2 |
| `gci_bound-identifier=?` | 2 |
| `gci_free-identifier=?` | 2 |
| `gci_syntax-property` | 2 |
| `gci_syntax-with-property` | 3 |
| `gci_generate-temporaries` | 2 |
| `gci_make-syntax-error` | 2 or more |
| `gci_syntax?` | 1 |
| `gci_identifier?` | 1 |
| `gci_syntax-match` | 2 |
| `gci_syntax-build` | 1 or more |
| `gci_weak?` | 1 |
| `gci_ephemeron-table?` | 1 |
| `gci_make-weak` | 1 |
| `gci_weak/upgrade` | 1 |
| `gci_make-ephemeron-table` | 0 |
| `gci_ephemeron-table-ref` | 3 |
| `gci_ephemeron-table-set!` | 3 |
| `gci_ephemeron-table-delete!` | 2 |
| `gci_ephemeron-table-has?` | 2 |
| `gci_ephemeron-table-length` | 1 |
| `gci_ephemeron-table->vector` | 1 |
| `gci_eq?` | 2 |
| `gci_eqv?` | 2 |
| `gci_equal?` | 2 |
| `gci_box?` | 1 |
| `gci_not` | 1 |
| `gci_nil?` | 1 |
| `gci_none?` | 1 |
| `gci_void?` | 1 |
| `gci_type-of` | 1 |
| `gci_kind-index` | 1 |
| `gci_kind-in?` | 2 |
| `gci_boolean?` | 1 |
| `gci_external?` | 1 |
| `gci_void` | 0 or more |
| `gci_box` | 1 |
| `gci_unbox` | 1 |
| `gci_set-box!` | 2 |
| `gci_module-ref` | 2 |
| `gci_dummy-unsafe` | 1 |
| `gci_defined` | 1 |
