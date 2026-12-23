# Values, errors and object identity

Part of the [`ragwort_wasm_gc` Wasm ABI](README.md). Section numbers are those of the index.

## 2. Values & Error Conventions

### Value encoding (`u64`)

All Ragwort values cross the ABI as raw 64-bit `Value` bit patterns (`u64` / Wasm `i64`):

- Even bit patterns (LSB `0`) are fixnums.
- Object references have low tag `0b0001`, a 16-bit type tag, and a non-zero word index into the arena.
- **`ERROR_SENTINEL = 1` (`0x0000_0000_0000_0001`)**: Impossible `Value` bit pattern (object tag with word index `0`). Returned by `-> u64` functions on error.

In the tables below, every `u64` parameter is a value, except `gc_set_work`'s `limit` and the `handle` of `gc_make_external`, `gc_make_host_table`, `gc_make_host_vector` and `gc_make_host_string`, which are plain numbers. `src/abi.rs` declares each export once, and a value parameter there has the kind `value`: a collection inside the call (4.2) keeps it alive.

### Return conventions

| Return type | Success | Failure |
| --- | --- | --- |
| `-> i32` | `0` (`OK`) or a non-negative integer / boolean (`0` or `1`) / enum tag | Negative error code (`-code`), and the last-error word is `code`. |
| `-> u64` | Valid `Value` bits (or count/handle) | `ERROR_SENTINEL` (`1`), and the last-error word is `code`. `gc_external_handle` may return `1` as a handle, so only the word tells. *(Exception: `gc_majors`, `gc_minors`, `gc_work_left`, `gc_dead_handle` return `0` when uninitialized/empty.)* |
| `-> u32` | Byte address or count | `0` if uninitialized (check the last-error word). |
| `-> f64` | Decoded float (`gc_as_flonum`) | `NaN` with the last-error word `ERR_TYPE` or `ERR_NOT_INITIALIZED` (a valid `NaN` flonum leaves the word `0`). |

**Last-error word.** Every export sets the `i32` at `gc_last_error_addr()` to `0` (`OK`) when it starts, and to the status `code` when it fails, so after any call the word is that call's status. A caller checks the result first, `ERROR_SENTINEL`, a negative `i32` or `NaN`, and only then reads the word with one `i32.load`; a success needs no read. It is a word, not a byte, because statuses are `i32`s that compiled code compares with `i32` instructions. The address is fixed once the module is instantiated, so a host or compiled code reads it once; reading it again is an export call, which clears the word. `ragwort_wasm_gc::EXPORTS` lists each export with its kind of result (`Returns`).

### Status codes

| Name | Value | Meaning |
| --- | --- | --- |
| `OK` | `0` | Success. |
| `ERR_NOT_INITIALIZED` | `1` | `gc_init` has not been called (or `gc_reset` was called). |
| `ERR_OUT_OF_MEMORY` | `2` | Arena memory limit reached. |
| `ERR_TYPE` | `3` | Wrong Ragwort value type for the operation. |
| `ERR_OUT_OF_BOUNDS` | `4` | Index or slice out of bounds, or length overflows `i32`. |
| `ERR_IMMUTABLE` | `5` | Attempted mutation of an immutable/frozen value or field. |
| `ERR_INVALID_ARG` | `6` | Invalid argument (e.g. invalid UTF-8, byte > 255, division by zero, invalid step/coroutine state transition, invalid struct spec). |
| `ERR_NOT_FOUND` | `7` | Key not present in table (`gc_table_get`). |
| `ERR_OUT_OF_WORK` | `8` | Shared work/fuel allowance exhausted. |
| — | `9` | Reserved. The runtime uses it internally and never returns it. |
| `STATUS_PAUSED` | `10` | A run of compiled code paused at a charge (4.15). Only in the last-error word, with `ERROR_SENTINEL` from `enter_n` or `continue_run`. |
| `STATUS_RAISED` | `11` | A raise in a run found no guard (4.15). Only in the last-error word, with `ERROR_SENTINEL` from `enter_n` or `continue_run`. |
| `ERR_BUSY` | `14` | An export that runs compiled code shares the arena (4.19), so a step, a collection, `gc_init` or `gc_reset` waits for it to return. |

### Printing

The runtime prints values with the Scheme printer, written for compiled code, which is also the arena's printer: `to-string` and
interpolated strings (`#~"..."`) write their values with it, as `display` does.

- `gc_print(value, mode)` returns `value` written as text in a new string: as `write` writes it for `mode`
  `print_mode.write` (`0`), and as `display` does for `print_mode.display` (`1`). The text reads back as the value, except for
  values with no read syntax: tables (`#table((key . value) ...)`), structs, and the runtime's own objects, written as
  `#<procedure name>`, `#<procedure>`, `#<continuation>` or `#<coroutine>`. A cycle is labelled `#n=` and `#n#`. The text
  has no fixed limit, but data that is shared without a cycle can be far longer as text than in memory. So printing fails with
  `ERR_OUT_OF_WORK` once the text costs more work than is left, and with `ERR_OUT_OF_MEMORY` once it needs more memory than the
  arena's budget has left, or more than a fifth of the heap that the runtime has outside the arena. `to-string` and interpolated
  strings have the same limits.
- `gc_render_error(raised, limit)` returns the text that a host shows for a value that a program raised and nothing caught, as
  the VM renders it: `error:` and the error object displayed, or `uncaught:` and any other value written, in at most `limit`
  bytes, then one line for each call of its traceback (4.21), innermost first: `  in name (file:line)`, `[inlined]` after a
  procedure the compiler inlined, `  at file:line` for top-level code, and `  (...tail calls...)` where tail calls replaced
  frames. The frames are the ones the runtime recorded, so a call that the VM's compiler inlines and the runtime's does not shows
  as a frame of its own, and a native call shows no frame.

Both charge a unit of work for each byte of their text.

## 3. Object Identity & VM Compatibility

Boxes (`gc_make_box`), structs, and error conditions (the `make-error` intrinsic and `gc_make_error_object`) are the same `ragwort-common-core` object types used by the bytecode VM (`objects::Box`, `objects::Struct`, `objects::StructType`, `objects::Condition`). `equal?` uses `VmContent`, so structural equality matches the bytecode VM.

Wasm-specific runtime objects (`WasmClosure`, `WasmWinder`, `WasmContinuation`, `WasmJump`, `WasmCoroutine`) are assigned type tags immediately after `ragwort_bytecode_core::objects::Vm`.
