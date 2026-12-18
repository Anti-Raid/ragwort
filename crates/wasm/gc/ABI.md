# `ragwort_wasm_gc` Wasm ABI

This document specifies the `extern "C"` ABI exported by `ragwort-wasm-gc` (`ragwort_wasm_gc.wasm`, built for `wasm32-unknown-unknown`).

The module is a standalone, single-threaded WebAssembly GC and runtime core. Compiled user Wasm modules (and the host) import its functions and share its exported linear `memory` to allocate, read, mutate, and collect Ragwort values.

---

## 1. Module Exports & Memory Model

| Export | Kind | Description |
| --- | --- | --- |
| `memory` | `Memory` | Shared linear memory containing the GC arena, scratch buffer, work counter, and coroutine stack `Window`. Its maximum is twice the region size (`RAGWORT_REGION_MB`, 64 by default) plus 5% for page records, plus `RAGWORT_WASM_HEAP_MB` (64 by default) of Rust heap: 199 MiB by default. A Rust allocation past it traps; an arena that does not fit fails with `ERR_OUT_OF_MEMORY`. |
| `gc_*` | `Func` | Runtime ABI functions documented in [Section 5](#5-exported-function-reference). |

- **Imports:** The runtime module imports two functions, `ragwort.host_object` (4.10) and `ragwort.host_code` (4.19). A host must define both even if it keeps no tables or vectors and runs no compiled code from inside the runtime, or the module does not instantiate. Compiled code imports `ragwort.host_call` and one `ragwort.host` function per host call of fixed arity (4.9).
- **Wasm baseline:**
  - Compiled code and hosts may rely on multi-value and tail calls (`return_call`, `return_call_indirect`) in every engine. Tail calls are required: there is no trampoline fallback. On wasmtime 51.0.1, Cranelift and Winch both pass a check of 10M mutual tail calls plus multi-value returns, on arm64 and x86-64.
  - Engines must support fixed-width SIMD (`simd128`).
  - The runtime module itself uses bulk memory, sign extension and non-trapping float-to-int conversions, beyond the MVP. It uses no reference types, multi-value, tail calls, SIMD or mutable-global imports (checked with `wasm-tools validate`).
  - An engine without all of these is not supported. Like the rest of this ABI, the baseline is unstable.
- **Single-threaded per instance:** All state lives in module-local statics/thread-locals (`wasm32-unknown-unknown`). Call `gc_init` before any other operation (except `gc_last_error_addr`, `gc_object_tag`, `gc_kind_of`, `gc_reset`, `gc_work_addr`, `gc_stack_window`, `gc_layout_stamp`, `gc_intrinsic_index`, `gc_intrinsic_index_len`, `gc_hint_epoch_addr`, `gc_hint_cells`, `gc_host_text_addr`).
- **Shared memory addresses:**
  - `gc_heap_base() -> u32`: Byte offset of word `0` of the GC arena in `memory`. Word index `w` lives at `heap_base + w * 8`. Stable for the lifetime of an initialized arena until `gc_init` or `gc_reset`.
  - `gc_records_base() -> u32`: Byte offset of the page records, whose mark bits and cards tell compiled code when a store needs `gc_write_barrier`. Stable until `gc_init` or `gc_reset`. See 4.7.
  - `gc_marking_addr() -> u32`: Byte address of a `u64` that is 1 while a major collection marks, else 0. While it is 0, a store into a marked object whose card is already dirty needs no `gc_write_barrier`, and compiled code may bump-allocate inline. Stable until `gc_init` or `gc_reset`. See 4.7.
  - `gc_alloc_window() -> u32`: Byte address of the 12-byte `#[repr(C)]` bump-allocation window (`cursor`, `end`, `young`, three little-endian `u32`s at `ALLOC_CURSOR`, `ALLOC_END`, `ALLOC_YOUNG`). Stable until `gc_init` or `gc_reset`. See 4.7.
  - `gc_last_error_addr() -> u32`: Fixed byte address of the last-error word, the little-endian `i32` status of the last export call (see section 2). It does not depend on `gc_init`.
  - `gc_layout_stamp() -> u64`: The stamp of the layout constants that the runtime was built with (see 4.6). It does not depend on `gc_init`.
  - `gc_work_addr() -> u32`: Fixed byte address of the shared `u64` work-left counter (little-endian). Compiled code decrements this directly to share the allowance with runtime operations.
  - `gc_stack_window() -> u32`: Fixed byte address of the 56-byte `#[repr(C)]` coroutine stack `Window` (see [Section 4.4](#44-coroutine-segmented-stacks)).
  - `gc_root_window() -> u32`: Fixed byte address of the 8-byte `RootWindow`, which shows where the host root slots are (see [Section 4.11](#411-host-root-slots)). Stable until `gc_init` or `gc_reset`.
  - `gc_scratch_reserve(len) -> u32`: Byte address of a reusable host/Wasm scratch buffer for passing raw UTF-8 bytes into `gc_string_from_scratch` / `gc_intern_from_scratch`. Pointer may move on subsequent `gc_scratch_reserve` calls that grow the buffer.

### Host conformance

What a host must do, and what it may do for speed. Every fact comes from `assets/ragwort_wasm_gc.layout.json` (4.6). The exports are the normative path: each speedup gives the answer of the exports it names, so a host in pure JavaScript can implement the ABI with the exports and the windows only.

**Required of every host:**

- the imports: `ragwort.host_object` and `ragwort.host_code` for the runtime (4.10, 4.19); `ragwort.host_call` for compiled code (4.9); and, if a module imports `ragwort.host` / `<name>`, that import. A module decides which imports it uses, and an instance needs every one. A JavaScript host can define the typed imports generically, one function per host-call name in the import object: its `i64` parameters arrive as `BigInt`, and it returns its three results as an array, which the JS API takes for multi-value. That costs a `BigInt` per argument and an array per call. A later compile option could emit only `ragwort.host_call`, whose arguments are on the segment and read as two `u32` halves without `BigInt`; it is not built.
- the exports for every operation (section 5), the statuses and the last-error word (section 2);
- the stack window: arguments at `Window.sp`, and segments that move when they grow (4.4, 4.8, 4.9);
- the root window, for values kept across steps (4.11);
- the scope window with collections inside steps on, `gc_collect_inside_steps(1)`, and its rules (4.2, 4.13): every object that the host holds inside a step is in a slot below `top` at each export call. A host that leaves collections inside steps off, the default after `gc_init`, needs no scope, but a long step then never frees its garbage. A host that runs compiled programs may leave them on, as compiled code keeps its live values below `sp` at each call that may collect (4.18).
- entering and driving compiled code (4.15): one shared `funcref` table, imported by every module as `env.table` with its own `env.table_base`; the support module instantiated first and its `init` called; runs entered through its `enter_n` exports; and the loop over a run's result:
  - a value: the run returned it;
  - `ERROR_SENTINEL` with `STATUS_PAUSED`: compiled code paused at a charge. The host reaches a step boundary (`gc_end_step`, any collection, `gc_begin_step`), sets the next slice with `gc_set_pause`, and calls `continue_run`. A host that wants the run to end instead calls `gc_unwind_run`;
  - `ERROR_SENTINEL` with `STATUS_RAISED`: a raise found no guard. The run's records are gone, and the raised value is at `Window.value` until the next control call;
  - `ERROR_SENTINEL` with any other status: a fatal fault. The host calls `gc_unwind_run` before it enters again.
  - an engine trap, such as a fuel or epoch limit of the engine: the trap may have stopped compiled code or the runtime part way, with its state half changed, and the host cannot tell. The host makes no more calls of that instance, not even `gc_unwind_run` or `gc_end_step`, and starts a new one. `WasmRuntime` marks itself broken and refuses every later call with `Fault::Finished`. The same holds for a trap of any export call, inside a run or not: the wasmtime engine records the first trap and refuses every call after it, and the host checks it before each step.
- loading a compiled program (4.18): instantiating its module at its own `table_base`, building its program vector and constants in a root slot, and calling its `init` with that slot. A host with no compiler of its own loads source through `gc_load_module` instead (4.20), which needs `ragwort.host_code`.

**Optional speedups**, each with the exports that give the same answer:

| Speedup | Section | Export equivalent |
| --- | --- | --- |
| Host direct reads | 4.14 | `gc_car`, `gc_cdr`, `gc_vector_len`, `gc_vector_ref`, `gc_string_len`, `gc_string_byte_len`, `gc_string_to_scratch`, `gc_string_host_text`, `gc_is_shape`, `gc_as_flonum`, `gc_table_get` |
| Lazy scope writes | 4.13 | Writing each value to the scope when the host gets it |
| Inline table-read cells, for compiled code | 4.12 | `gc_table_get` |
| Barrier fast path | 4.7 | `gc_write_barrier` |
| Records and windows written in place, for compiled code | 4.15 | None: the convention is the protocol. The control exports are the normative part, and every window field and record word is a layout fact |
| Not built: host direct writes, inline allocation | — | The allocating and storing exports |

---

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

> **Note:** Tag query functions (`gc_object_tag`, `gc_tag_*`) return `-1` when the value is not an object or the type has not yet been registered in the arena. That `-1` is not an error; for `gc_tag_*` it leaves the last-error word `0`.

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

---

## 3. Object Identity & VM Compatibility

Boxes (`gc_make_box`), structs (`gc_make_struct_type`, `gc_make_struct`), and error conditions (`gc_make_error`) are the same `ragwort-common-core` object types used by the bytecode VM (`objects::Box`, `objects::Struct`, `objects::StructType`, `objects::Condition`). `gc_equal` uses `VmContent`, so structural equality matches the bytecode VM.

Wasm-specific runtime objects (`WasmClosure`, `WasmWinder`, `WasmContinuation`, `WasmJump`, `WasmCoroutine`) are assigned type tags immediately after `ragwort_bytecode_core::objects::Vm`.

---

## 4. Execution Protocols

### 4.1 Step lifecycle & GC

The GC is a **moving** collector (nursery + old generation). Any collection (`gc_collect`, `gc_collect_minor`, `gc_collect_slice`) can relocate live objects and invalidate raw `Value` bits held in Wasm locals or globals.

1. Call `gc_begin_step()` before running compiled Wasm.
2. While inside a step, raw `Value` bits remain valid because objects only move outside a step (`gc_collect*` and `gc_trim` return `-ERR_INVALID_ARG` if a step is active). With collections inside steps on (4.2), a step can free objects, but it never moves them.
3. Save any live `Value`s across a step boundary in:
   - host root slots (4.11), or
   - the active coroutine's segmented stack below `Window.sp`.
4. Call `gc_end_step()`, then optionally `gc_collect()` / `gc_collect_minor()` / `gc_collect_slice(work)` / `gc_trim()`.
5. Call `gc_begin_step()` again and **re-read** roots and `Window` (because moving GC may have relocated segments and objects).

### 4.2 Collections inside a step (`gc_collect_inside_steps`)

Call `gc_collect_inside_steps(1)` to let a long step free its garbage (`gc_init` and `gc_reset` turn it off). While it is off, nothing collects inside a step, so a host that never writes to the scope (4.13) is still correct; its long steps keep their garbage until the step ends.

When on, an allocating call checks whether the arena has allocated at least `1/8` of its limit since the last collection and whether the requested size would draw on the collector's reserve. If so, it runs a full collection that **moves nothing** before it allocates, then goes on. It keeps its own value arguments alive. Calls that only read never collect.

The host's calls collect the same way: it keeps the values that it holds inside a step in the scope (4.13), so an allocation inside a host call may collect.

The caller promises that, at every allocating call, each value it still needs is in a root slot, in the active segment below `Window.sp`, in the scope's slots below `top` (4.13), or in an object that one of those reaches. A value held only in a Wasm local or global is freed, and its memory is reused. Compiled code keeps values in Wasm locals, so before each call that may collect it stores the live ones below `sp` (4.18). Raw bits stay valid after the call, because nothing moved.

### 4.3 Work / fuel metering (`ERR_OUT_OF_WORK`)

`gc_set_work(limit)` sets the shared `u64` work allowance (also readable via `gc_work_left()` and directly in linear memory at `gc_work_addr()`).

- Runtime operations whose cost scales with input size (vector/bytevector allocation & freeze, `gc_table_keys`, `gc_grow_roots`, `gc_string_from_scratch`, `gc_intern_from_scratch`, `gc_eqv`, `gc_equal`, numeric tower & string/table ops) charge the same counter.
- When the counter runs out, the call returns `ERR_OUT_OF_WORK` (leaving the counter at `0`).
- `gc_set_work(limit)` resets the counter for the next slice; if `gc_set_work` is never called, the arena starts with its default unlimited/initial allowance.
- Compiled code charges the same counter, and pauses at `Window.pause_at` instead of running it out (4.15). So the counter can stay the whole allowance of a run while `gc_set_pause` sets each slice, and a runtime operation fails only when the allowance itself runs out.

### 4.4 Coroutine segmented stacks

Coroutines run on Ragwort GC-managed `Segment`s exposed to compiled Wasm through a single 56-byte `#[repr(C)]` `Window` at `gc_stack_window()`:

| Byte offset | Field | Wasm type | Meaning |
| --- | --- | --- | --- |
| `+0` | `base` | `u32` | Linear-memory byte address of slot `0` of the active segment. |
| `+4` | `end` | `u32` | Byte address one past the last slot (`base + capacity * 8`). |
| `+8` | `sp` | `u32` | Current stack-top byte address (`base <= sp <= end`, 8-byte aligned). |
| `+12` | `frame` | `u32` | Byte offset from `base` of the top continuation record (4.15). |
| `+16` | `marks` | `u64` value | The running program's continuation marks: a list of `(key . value)` pairs, innermost first. |
| `+24` | `winders` | `u64` value | The running program's winders: a chain of `WasmWinder`s, innermost first, or `()`. |
| `+32` | `values` | `u64` value | The list of values that goes with a returned `VALUES`. |
| `+40` | `value` | `u64` value | The value that a control call leaves for compiled code to return into the record whose offset it returns. |
| `+48` | `pause_at` | `u64` | Compiled code pauses at a charge that would leave less work than this (4.15). |

Compiled code writes the four values with no barrier: the runtime keeps them in root slots from one step boundary to the next. A switch saves and restores `frame`, `marks` and `winders` for each coroutine.

**Coroutine states:**

| Constant | Value | Meaning |
| --- | --- | --- |
| `CORO_NEW` | `0` | Created, never resumed yet. |
| `CORO_RUNNING` | `1` | Currently running (or on the active resume chain). |
| `CORO_SUSPENDED` | `2` | Yielded via `gc_coroutine_suspend`. |
| `CORO_DEAD` | `3` | Its body returned normally (or was unwound by `gc_unwind_run`). |
| `CORO_FAILED` | `4` | An uncaught raise left it. |

**Compiled-code contract:**
- Each slot is 8 bytes (`u64` `Value`). Check `sp + needed > end` before writing and call `gc_stack_grow(slots)` if needed. `gc_stack_grow` never collects, so values held in Wasm locals survive it.
- Every word in `[base, sp)` **must** be either a valid Ragwort `Value` or an even `u64` (fixnum / non-pointer) so the GC can trace it safely. A record's header words are even (4.15).
- Store record links as **byte offsets from `base`**, never raw linear-memory addresses: both `gc_stack_grow` and moving GC relocate the segment.
- Before `gc_end_step`, every Wasm function has returned to the host (a pause, 4.15), and `Window.sp` is current.
- With collections inside steps on, before any call that may allocate, store the live values below `sp` and write `Window.sp` (see 4.2).
- Re-read `base` and `end` after `gc_begin_step`, `gc_stack_grow`, every control call (4.15), `gc_intrinsic` and `ragwort.host_call`: the segment may have moved or switched. Offsets from `base` stay valid.
- `gc_intrinsic` (4.8) and `ragwort.host_call` (4.9) take their arguments from the top of the segment and leave their results there.
- Main program starts with a 2048-slot segment. New coroutines default to 128 slots (`slots == 0`, minimum 8 slots).

### 4.5 Host external handles

`gc_make_external(kind_id, handle)` wraps a `(kind_id: u32, handle: u64)` pair in an `ExternalRef` with by-value equality (two externals with the same `kind_id` and `handle` are `equal?` and hash identically as table keys).

- **Do not use `0` as a handle**: `gc_dead_handle()` returns `0` to mean "queue empty".
- When the GC collects an unreachable external, its `handle` is pushed onto an internal FIFO queue. The host drains it after collections by calling `gc_dead_handle()` until it returns `0`. The handles of host tables and vectors (4.10) go on the same queue, so the host numbers them apart from these.
- `gc_reset()` clears the dead-handle queue.

### 4.6 Layout constants and stamp

Compiled code and the host read objects without calling the runtime by constants that all three share: the module `ragwort_wasm_layout`, which the runtime, `ragwort-wasm-inline` and `ragwort-wasm-host` are built with. The constants come from the declarations they describe (`objects!` layouts, the value encoding, the page records, the windows), and the runtime asserts the window offsets against its own structs when it is built for wasm32. Nothing reads a layout fact at run time and no fact is optional, so a fast path always reads memory.

**Stamp.** `ragwort_wasm_layout::stamp()` is the FNV-1a hash of every fact in `ragwort_wasm_layout::facts()`: each fact's name, a zero byte, and its value as a little-endian `i128`. The facts are the value encoding and the constant values, the kind numbers and the kind of every immediate class, type number and constant id, the header layout, the object layouts and the field numbers that code reads, the flat string counts, the page-record facts of the barrier (4.7), the window offsets (4.4, 4.11), the objects that a host reads in place (4.14), the statuses and the last-error word (section 2), the host-call statuses (4.9), the cells of the inline table reads (4.12), and the hash of the index of intrinsics (4.8). `gc_layout_stamp()` returns the runtime's. There is one stamp and no versioning: any changed fact changes it, and the ABI is not stable across builds.

- The host compares `gc_layout_stamp()` with its own when it loads the runtime and refuses another with `EngineError::Stamp`.
- A compiled module embeds the stamp it was built with and compares it with `gc_layout_stamp()` before its first direct read (`FastPaths::stamp_matches`). On a mismatch the module must be rebuilt.

**JSON.** `scripts/build-wasm-gc.sh` also writes every fact to `assets/ragwort_wasm_gc.layout.json`, for a host or compiler that cannot use the Rust crates, such as one in JavaScript. It is one flat object: `format` (`1`, the shape of the file), `stamp`, and one key per fact, named as in `facts()` (such as `tag_mask`, `pair.head`, `status.type`, `kind_of_type.17`), in that order. A value that JavaScript's numbers hold exactly is a number; a larger one, and the stamp, are strings of their 64 bits in hex (`"0x8000000000000000"`), for `BigInt`. `scripts/build-wasm-gc.sh --check` checks that it is up to date, and the tests of `ragwort-wasm-inline` that its values are the constants and its stamp the asset's.

### 4.7 Inline write barrier

After compiled code writes a value into a slot of an object, it either calls `gc_write_barrier(owner, slot_offset, value)` or skips the call by the rules below. Skipping gives the same result as the call. The names are constants of `ragwort_wasm_layout` (4.6): `PAGE`, `RECORD_WORDS`, `MARKS_OFFSET`, `CARDS_OFFSET`, `CARD` and `INDEX_MASK`. All words are little-endian `u64`, and `CARD_SHIFT = log2(CARD)`.

- `index = (owner >> 32) & INDEX_MASK` is the owner's header word. The slot is word `index + slot_offset`: a field `f` is at `1 + f`, and item `i` of an object with `n` fields is at `1 + n + i`.
- Each page of `PAGE` words has a record of `RECORD_WORDS` words at `gc_records_base()`. The record of page `p` starts at byte `records_base + p * RECORD_WORDS * 8`.
- **Mark bit** of the owner: bit `index % 64` of record word `MARKS_OFFSET + (index % PAGE) / 64`, on page `index / PAGE`.
- **Card bit** of the slot: bit `(slot % PAGE) >> CARD_SHIFT` of record word `CARDS_OFFSET`, on page `slot / PAGE`.
- **Marking flag:** the `u64` at `gc_marking_addr()` is 1 while a major collection marks and 0 otherwise.

The call may be skipped when:

1. the value is not an object (`value & TAG_MASK != OBJECT_TAG`);
2. the owner's mark bit is 0, because an unmarked owner is young and a collection traces it anyway; or
3. the marking flag is 0 and the slot's card bit is already 1.

Otherwise the call is needed: it sets the card bit and, while a major collection marks, marks the value. Their addresses stay the same until `gc_init` or `gc_reset`, so code loads them once after either. `ragwort-wasm-inline` emits this sequence (`FastPaths::write_barrier`).

**Inline bump-pointer allocation.** Compiled code may allocate fixed-size pre-registered objects (`Pair`, `Box`, `WasmWinder`, and `WasmClosure` with up to `MAX_INLINE_UPVALUES` slots) without calling the runtime when:

1. the marking flag at `gc_marking_addr()` is 0 (during `Phase::Marking`, new objects must be colored marked by the runtime); and
2. `cursor + size <= end` in the 12-byte bump window at `gc_alloc_window()` (`ALLOC_CURSOR`, `ALLOC_END`, `ALLOC_YOUNG`, all little-endian `u32`s), where `size = 1 + fields + items` words.

The fast path advances `cursor` by `size`, adds `size * 8` to `young`, sets bit `at % 64` of page record word `STARTS_OFFSET + (at % PAGE) / 64` on page `at / PAGE`, writes the header (`type | (items << LENGTH_SHIFT)`) and every field and item word at `heap_base + at * 8`, and returns `(at << INDEX_SHIFT) | (type << TYPE_SHIFT) | OBJECT_TAG`. Otherwise it falls back to the corresponding runtime export (`gc_cons`, `gc_make_box`, `gc_make_winder`, `gc_make_closure`). `gc_init` pre-registers those four descriptors so the collector traces inline-allocated objects even before Rust allocates one. `ragwort-wasm-inline` emits these sequences (`FastPaths::cons`, `make_box`, `make_winder`, `make_closure`).

### 4.8 Intrinsics

The runtime runs the intrinsics of `ragwort-common-intrinsics` for compiled code. The VM runs the same intrinsics. Each has a number: its position in the `Intrinsic` enum.

**Call.** Compiled code stores the arguments in order at `Window.sp` (4.4), raises `sp` past them, and calls `gc_intrinsic(op, count)`, with no call for the stores. If `sp + count * 8 > end`, it calls `gc_stack_grow(count)` first and reads `Window` again. `op` is the intrinsic's number, from the index below. The call lowers `sp` by `count` whether it succeeds or fails, and the segment keeps the arguments through a collection in the call. `ragwort-wasm-inline` emits the sequence (`FastPaths::intrinsic_call`).

**Refusals.** Nothing runs when:

- fewer than `count` slots are in use below `sp`: `ERR_OUT_OF_BOUNDS`, and `sp` stays;
- the intrinsic does not exist: fault `malformed`;
- the arity refuses `count`: fault `arity`.

**Faults.** A failed operation returns `ERROR_SENTINEL` with its status in the last-error word. If `gc_stack_grow` fails, `FastPaths::intrinsic_call` returns `ERROR_SENTINEL`, and the word holds the status of the growth. `gc_last_fault()` returns its fault as an index into `ragwort_common_core::Fault::KINDS`, or `-1` when the call did not fail with a fault.

**Work.** The operation pays from the shared allowance (4.3): whole units of `PER_FUEL` as fuel, and the rest as work, as in a run of the VM. If the operation spends more than is left, its result stands and the allowance becomes `0`. An operation that runs out fails with `ERR_OUT_OF_WORK`.

**Collections.** With `gc_collect_inside_steps` on, the call asks for room for a small allocation before it runs, and collects first when the arena needs it. The operation itself never asks, so one call that allocates a lot can draw on the reserve; the next call asks for what it took.

**Index.** A compiler finds numbers in the index of intrinsics: the `ragwort.intrinsics` custom section of the runtime module, or the same bytes at `gc_intrinsic_index()`. `ragwort_common_intrinsics::IntrinsicIndex` reads and writes the format (format 3). It lists the intrinsics in the order of their numbers, with each one's name, encoded arity, traits, and the kind facts a compiler may use (`returns`, `makes`, `needs`, `test`). An arity of `Shape::EVEN` means an even count. The layout stamp (4.6) covers the index's hash.

### 4.9 Host calls

Compiled code calls a host call through imports that the host defines (`ragwort-wasm-host`'s `HostDispatch`):

| Import | Signature | Description |
| --- | --- | --- |
| `ragwort.host` / `<name>` | `(a1: i64, .., an: i64) -> (i32, i64, i64)` | Runs the host call `<name>` on its `n` arguments, given as parameters. Only for a host call of fixed arity `n`, at most `MAX_FLAT_HOST = 8`. Returns a status and the two slots of the reply below. |
| `ragwort.host_call` | `(index: i32, base: i32, count: i32) -> i32` | Runs host call `index` on the `count` arguments in slots `base..base + count` of the running segment, where slot `n` is at `Window.base + n * 8`. They must be the top slots: `base + count` slots are in use below `Window.sp`. Returns a status. For any host call; compiled code uses it for an optional or rest arity, for more than 8 arguments, and for a spread call. |

A typed import takes no stores and no `Window` reads: the reply comes back as results, and its unused words are `0`. The host refuses to link a module that imports a `ragwort.host` name it has no host call of that fixed arity for (`EngineError::UnknownHost`).

For `ragwort.host_call`, compiled code

stores the arguments and raises `Window.sp` as for an intrinsic (4.8). The host reads them in memory and writes the reply there, with no export call: on success it writes its reply from slot `base` up and sets `Window.sp` past it. A reply takes up to two slots. If `base + 2` slots do not fit the segment, the host calls `gc_stack_grow` before the call runs, while the arguments are below `sp`, since growing may collect. So compiled code reads `Window` again after the call. Host calls are numbered across the host's libraries in order, as the compiler numbers them (`ragwort_common_front::Callable`):

| Status | Name | Slots from `base` |
| --- | --- | --- |
| `0` | `HOST_VALUE` | The value of the call. |
| `1` | `HOST_RAISE` | A value to raise at the call. |
| `2` | `HOST_CALL` | A procedure, then the list of its arguments: a tail call that replaces the host call. |
| `3` | `HOST_YIELD` | A list of yielded values (`Reply::HostYield`), parking the coroutine chain in `CORO_WAITING` (4.17). |
| `-1` | `HOST_FAULT` | Unchanged, and `sp` too. The host keeps the fault and writes `-(fault.kind() + 2)` to the last-error word for `gc_raise_fault`. |

A host call reads immediates from their bits, and flat strings, pairs, vectors and the other objects of 4.14 in memory by the layout constants (4.6). It makes its values with the exports below. It may spend work through the counter at `gc_work_addr()`. An allocation during the call may collect (4.2), but nothing moves inside a step, and the host keeps the arguments of a typed import and every value that it makes or reads in the scope (4.13), so they stay valid until it returns. A host yield outside a host-resumed coroutine raises `no-coroutine`; inside one, compiled code calls `gc_coroutine_host_yield`, parking the coroutine chain in `CORO_WAITING` and returning `Ran::Yielded { values, host: true }` to the host (4.17).

### 4.10 Host objects

A table or vector that the host keeps is an external table or vector of the arena, made by `gc_make_host_table(handle, shape, writable, bytes, limit)` or `gc_make_host_vector(handle, len, writable, bytes, limit)`. `handle` is the host's number for the object, `shape` a shape for position reads or `#f`, `writable` whether programs may change it, `len` the vector's length, which is read once, `bytes` what the arena counts for it, and `limit` its cache limit, `u32::MAX` for none. The runtime takes the handle: it reports it through `gc_dead_handle` when the table or vector is collected, or at once if making it fails, so the host never frees it itself.

The table and vector exports (`gc_table_len`, `gc_table_get`, `gc_table_has`, `gc_table_set`, `gc_table_delete`, `gc_table_keys`, `gc_vector_len`, `gc_vector_ref`, `gc_vector_set`) and the intrinsics work on them as on the VM's external tables. Nothing is copied when the object is made. The runtime caches each value it reads: the host sees a key, position or index once, until a program writes it or the cache limit pushes it out. Past `limit` plain values, each new one pushes out the oldest; `0` caches none. A miss is not cached. `has` and `len` ask the host each time. The key listing is cached until the next write. A set stores the written value in the cache, a delete drops it, and a clear drops everything. A nested table or vector is always cached and does not count against the limit, so later reads give the same object. A miss asks the host through one import:

| Import | Signature | Description |
| --- | --- | --- |
| `ragwort.host_object` | `(op: i32, handle: i64, exchange: i32) -> i64` | Runs operation `op` of the host object `handle`, with the exchange record at address `exchange`. Returns the answer, or a status code negated. |

The operations, the item tags and the word offsets below are `ragwort_wasm_layout::host_object`, and the layout facts give them as `host_object.*` (4.6). The exchange record is 14 little-endian `u64` words. Words `0..4` are the key item, `4..8` the value item and `8..12` the result item. A key or value item is `[tag, bits, text address, text length]`; its text stays where the runtime keeps it, and the host reads it there. Words `12` and `13` are the address and capacity of the buffer that the host writes the result's text to. A result item is `[tag, bits, extra, text length]`.

| Tag | Kind | Bits |
| --- | --- | --- |
| `0` | void | — |
| `1` | none | — |
| `2` | boolean | `0` or `1` |
| `3` | char | Unicode scalar value |
| `4` | integer | `i64` |
| `5` | real | `f64` bits |
| `6` | string | — (text) |
| `7` | symbol | — (name in text) |
| `8` | host table | the host's handle of a new table. `extra` is `bytes << 1 \| writable`, and word 3 is `limit << 32`. Result only. |
| `9` | host vector | as for a table, with the length in the low half of word 3. Result only. |

| `op` | Name | Items read | Answer |
| --- | --- | --- | --- |
| `0` | `TABLE_LEN` | — | Number of entries. |
| `1` | `TABLE_HAS` | key | `1` or `0`. |
| `2` | `TABLE_GET` | key | `1` with the result item, or `0` if absent. |
| `3` | `TABLE_SET` | key, value | `0`, or `1` if the host refuses the value. `-ERR_IMMUTABLE` for a read-only table. |
| `4` | `TABLE_DELETE` | key | `1` if removed, `0` if absent. `-ERR_IMMUTABLE` for a read-only table. |
| `5` | `TABLE_KEYS` | — | The number of keys. The result's text lists them, each as `tag`, `bits` and text length as words, then its text padded to a word. |
| `6` | `TABLE_GET_AT` | key (bits: position) | As `TABLE_GET` for position `position` of the table's shape, or `2` if the host reads by key only. |
| `7` | `TABLE_CLEAR` | — | `0`. `-ERR_IMMUTABLE` for a read-only table. |
| `8` | `VECTOR_GET` | key (bits: index) | `1` with the result item. `-ERR_OUT_OF_BOUNDS` past the end. |
| `9` | `VECTOR_SET` | key (bits: index), value | `0`, or `1` if the host refuses the value. `-ERR_IMMUTABLE` for a read-only vector. |
| `10` | `TAKE_TEXT` | — | Writes the text of the last result to the buffer, which the runtime grew to its length. |
| `11` | `STRING_TEXT` | — | Writes the text of the host string `handle` to the buffer, which the runtime made as long as the string. Answers the bytes written. `-ERR_INVALID_ARG` if the text does not fit. |

The result buffer holds 256 bytes. When the result's text is longer, the host keeps it, and the runtime grows the buffer and asks again with `TAKE_TEXT`. An unknown handle answers `-ERR_TYPE`. A key or value that is not void, none, a boolean, a char, an integer, a real, a string or a symbol never reaches the host: a read answers absent and a write fails with `ERR_TYPE`, as does a value the host refuses.

The import runs inside the export's mutation. The export asks for room (4.2) before the access and never after it, so a collection never repeats a question to the host. Making a result spends the length of its text in work, and the arena counts the cache. A failed question fails the export with its status. The host must answer without calling back into the runtime.

**Host strings.** `gc_make_host_string(handle, bytes, chars)` makes a string of the host's text `handle`, which has `bytes` UTF-8 bytes and `chars` characters, without reading it. The arena counts `bytes` for it, and the runtime takes the handle as for a table. The length, the byte length, `eq?`, storing it and passing it on read no text, and neither does a substring of an ASCII text that is long enough to share it. The first operation that needs the characters, such as `equal?`, a search, hashing it as a table key, interning it or printing it, reads the whole text once with `STRING_TEXT` and keeps it. The read checks that the host wrote exactly `bytes` bytes of UTF-8 with `chars` characters. Otherwise it fails with `ERR_INVALID_ARG`, as does every later operation that reads the text. The string keeps its lengths, and what an operation keeps of it, such as its hash, is that of text of the same lengths. The export that read the text pays its length in work when it ends. `gc_string_host_text(s)` gives the handle of the host's text that `s` is a part of and leaves the part's byte range in the area at `gc_host_text_addr()`: the start, a `u32`, at `HOST_TEXT_START` (`+0`) and the length, a `u32`, at `HOST_TEXT_LEN` (`+4`). So the host reads its own text with one export call and no read into the runtime. The string also holds the handle in a field, so a host may find it with no export call (4.14).

### 4.11 Host root slots

The host keeps values across steps in root slots: a table of `u64` values outside the arena that the host reads and writes in memory, with no export call. `gc_root_window()` gives the address of a `RootWindow`:

| Byte offset | Field | Wasm type | Meaning |
| --- | --- | --- | --- |
| `+0` | `base` | `u32` | Byte address of slot `0`. Slot `n` is the little-endian `u64` at `base + n * 8`. |
| `+4` | `len` | `u32` | Number of slots. |

`gc_init(limit, roots)` starts with `roots` slots. `gc_grow_roots(len)` grows them to at least `len`, and at least twice as many as before; the new slots hold `()`. It moves the slots, so read `base` and `len` again after it. The window's own address stays until `gc_init` or `gc_reset`. The slots cost 8 bytes each of the arena's budget, so growing fails cleanly with `-ERR_OUT_OF_MEMORY`. It spends one unit of work per old slot.

A store into a slot needs no write barrier: every collection scans every slot, minor collections and the atomic phase of a major one alike, and an evacuation fixes them to where their values moved. So a value stored in a slot, at any time between export calls, lives until it is overwritten, and a slot read after a collection holds the value's new bits. `gc_get_root` and `gc_set_root` do the same reads and writes as exports.

### 4.12 Inline table reads

Compiled code reads a table's value with no call when a cell of its read site remembers where the value was last time (`FastPaths::table_ref_hinted`), or that the key was absent. The cells live outside the arena, so the collector does not see them; instead, an epoch makes every cell stale when a collection could have freed or moved what a cell names.

- `gc_hint_cells(count) -> u32` returns the address of `count` zeroed cells of `HINT_CELL_BYTES` (24) bytes each, or `0` with `ERR_INVALID_ARG` for `0` or more than `HINT_CELLS_MAX` (`1 << 20`) cells, or `ERR_OUT_OF_MEMORY`. They stay for the life of the module, through `gc_init` and `gc_reset`, so a module asks once. The arena's budget counts them: a call whose cells do not fit fails with `ERR_OUT_OF_MEMORY`, and `gc_init` counts the cells already given against the new arena's budget and fails with `ERR_OUT_OF_MEMORY` if they do not fit. A call before `gc_init` has no budget to count against. All calls together give at most `HINT_CELLS_MAX` cells, and a call past that fails with `ERR_OUT_OF_MEMORY`.
- A cell holds the key's bits at `HINT_CELL_KEY` (`+0`), the shape word at `HINT_CELL_SHAPE` (`+8`) and the position, a `u32`, at `HINT_CELL_POSITION` (`+16`). The shape word is `epoch << HINT_EPOCH_SHIFT | shape`: `shape` is the word index of the shape of the object that holds the values, or `0` if that object has none. A position of `HINT_ABSENT` (`u32::MAX`) means the shape lacks the key.
- `gc_hint_epoch_addr() -> u32` is the fixed address of a `u64` that holds `epoch << HINT_EPOCH_SHIFT`. The epoch starts at `1`, so a zeroed cell matches nothing. It changes after a collection, minor or major, that moves objects or frees a table shape or a symbol, including one inside a step (4.2) and the one of `gc_trim`, and at `gc_init` and `gc_reset`. A collection that frees only other objects keeps it. The runtime fills a cell only with a shape that the shape tree holds weakly, with its keys or an absent key that is not an object or is an interned symbol, so a cell filled in the current epoch names a live shape and a live key. When the epoch would pass `u32::MAX`, every cell is zeroed and it starts again at `1`.
- `gc_table_get_hinted(table, key, cell) -> u64` answers as `gc_table_get`, and fills the cell at address `cell` when the read below would find the value, or with `HINT_ABSENT` when the key is absent from a table or record that is no host table and has a shape. A `cell` that is not the start of a cell from `gc_hint_cells` fails with `ERR_INVALID_ARG`.

The read, with names from `ragwort_wasm_layout` (4.6):

1. The cell's key must be `key`.
2. The object that holds the values is the table itself for a `TABLE` or a `TABLE_RECORD`. For an `EXTERN_TABLE`, it is the record in field `EXTERN_TABLE_FIELDS` if that is not `0`, else the table in field `EXTERN_TABLE_MEMO`. The field holds the object's word index.
3. That object's shape field (`TABLE_RECORD_SHAPE` or `TABLE_SHAPE`), joined with the epoch word, must be the cell's shape word. A record whose shape field is `0` grew past its shape, and its values are elsewhere.
4. A record holds the value at item `position`. A table with a shape holds it at item `position` of its entries array, a `TABLE_ENTRIES` in field `TABLE_PAIRS`. A table without a shape holds `(key, value)` pairs there: item `2 * position` must be `key`, and item `2 * position + 1` is the value. The position must be below the item count.
5. A value of `BROKEN` is absent.
6. With a shape, a position of `HINT_ABSENT`, which is past every item count, means the key is absent if `table` is no `EXTERN_TABLE`. The read then stores `ERR_NOT_FOUND` in the last-error word and answers `ERROR_SENTINEL`, as `gc_table_get` does. A host table never takes this answer, though its cache can share a shape with a record, because its host may answer for any key.

Any other failed check calls `gc_table_get_hinted`. Table reads have no meta-table fallback, so a shape that lacks a key answers absent.

A host may read tables the same way, with cells of its own (4.14).

### 4.13 Host scope

Inside a step the host keeps the values that it holds in the scope: slots of `u64` values outside the arena that the host writes in memory, with no export call, like V8's handle scopes. A collection inside a step (4.2) keeps the value of every slot below `top`. `gc_scope_window()` gives the address of a `ScopeWindow`:

| Byte offset | Field | Wasm type | Meaning |
| --- | --- | --- | --- |
| `+0` | `base` | `u32` | Byte address of slot `0`. Slot `n` is the little-endian `u64` at `base + n * 8`. |
| `+4` | `len` | `u32` | Number of slots. |
| `+8` | `top` | `u32` | Number of slots in use. The host writes it. |

To keep a value, the host writes it to slot `top` and raises `top`. To drop values, it lowers `top`. A value that is not an object (its tag is not `OBJECT_TAG`) needs no slot. `gc_begin_step` and `gc_end_step` set `top` to `0`, since a step's values are of no use after it; the collections between steps do not read the scope.

`gc_grow_scope(len)` grows the slots to at least `len`, at least twice as many as before, and at least 64; the slots below `top` keep their values. It moves the slots, so read `base` and `len` again after it. It never collects, so a value that the host holds while it grows the slots stays. The window's own address stays until `gc_init` or `gc_reset`, and the runtime starts with no slots. The slots cost 8 bytes each of the arena's budget for as long as the arena lives, so growing fails cleanly with `-ERR_OUT_OF_MEMORY`. It spends one unit of work per old slot.

`ragwort-wasm-host` keeps a host call's typed arguments (the arguments of `ragwort.host_call` are below `Window.sp`) and every value that the call makes or reads, and drops them when the call returns. It writes the lower `top` with its next push, not at once, so they stay kept until then. The values that a host makes outside a call stay until the step ends.

**Lazy writes (optional).** Only an export call collects, so a value needs its slot only from the host's next export call on. `ragwort-wasm-host` keeps the values of a host call in a list of its own and writes them to the slots, and `top`, right before each export call. A call that makes no export call writes no slot. Outside a host call it writes each value at once, since compiled code may run next. A host may also write each value when it gets it.

### 4.14 Host direct reads (optional)

A host may read some objects in memory instead of calling an export. Each read gives the answer of the export named, and a host that uses only exports is correct (see Host conformance). Inside a step nothing moves (4.1), so an address read in a step stays valid until the step ends; a value from another step may be stale, and the host must not read it. A value that a host reads this way is a value it holds, and it keeps it in the scope as one an export returned (4.13).

Names are facts of the layout JSON (4.6). An object reference `bits` is of layout `L` when `bits & (tag_mask | type_mask << type_shift) == L.number << type_shift | object_tag`. Its header is the `u64` at `heap_base + ((bits >> index_shift) & index_mask) * 8`. The header holds the type number in `header & type_mask` and the item count in `header >> length_shift`. Field `f` is the word at `header + 8 * (1 + f)`, and item `i` at `header + 8 * (1 + L.fields + i)`.

Every read checks that the header's type number is `L.number` and that each word it reads is in memory. Memory that fails a check is broken: `ragwort-wasm-host` fails with the fault `malformed`, and never reads past the end.

| Read | How | Export |
| --- | --- | --- |
| Kind of a value | From its bits, as `gc_kind_of` | `gc_kind_of` |
| Shape test | Of layout `shape` | `gc_is_shape` |
| Boxed flonum | Field 0 of a `boxed_flonum` is the `f64`'s bits | `gc_as_flonum` |
| Pair | Fields `pair.head` and `pair.tail` | `gc_car`, `gc_cdr` |
| Vector | `vector` or `immutable_vector`: the item count is the length; item `i` below it | `gc_vector_len`, `gc_vector_ref` |
| Inline string | Tag `inline_string_tag`; the byte count in the 4 bits at `inline_string.len_shift`; the bytes from `inline_string.bytes_shift`, little-endian | `gc_string_len`, `gc_string_byte_len`, `gc_string_to_scratch` |
| Flat string | Field `flat_string.chars`: the character count in its low `flat_string.chars_bits` bits, and the unused bytes of the last item in the 3 bits at `flat_string.unused_shift`. The bytes are the items, `8 * count - unused` of them | The same |
| Counted view | An `extern_string` whose field `extern_string.hash` has its low `extern_string.counted_bits` bits not `0`: they are the character count plus one. Field `extern_string.range` is `start << 32 \| len`, `len` in bytes | `gc_string_len`, `gc_string_byte_len` |
| Host's text | An `extern_string` whose field `extern_string.host` is not `0`: it is the handle of `gc_make_host_string`, and the part is `start..start + len` of field `extern_string.range`. Anything else has no host text | `gc_string_host_text` |
| Table value | The read of 4.12, through cells of the host's own from `gc_hint_cells`. A miss calls `gc_table_get_hinted`, which fills the cell | `gc_table_get` |

The text of a view without a host handle is outside the arena, out of the host's reach: `gc_string_to_scratch` copies it. Writes, allocations, hash-table lookups and the host references of `gc_make_external` stay exports.

### 4.15 Continuation records and the calling convention

Compiled code keeps its continuation in **records** on the running segment, not on the Wasm stack. A call that may switch, capture, raise, pause or set a mark is a **continuation call**: the caller writes a record of its live values at `sp` and makes a tail call. A return is a tail call into the function that the top record names. So the Wasm stack never grows with the depth of the program, and a switch or a capture costs the same at any depth. `ragwort-wasm-compiler` emits every sequence below (`Convention`) and the support module. Every name in this section is a fact of the layout JSON (4.6).

**Record layout.** A record starts at an 8-byte-aligned offset `R` from `base` and holds `record.header_slots` (3) header words, then its values from slot `record.header_slots`:

| Word | Contents |
| --- | --- |
| `record.link` (`+0`) | `parent \| marked \| resume << record.resume_shift`. `parent` (masked by `record.parent_mask`) is the offset of the record below; `marked` is `record.marked` (2); `resume` is the funcref-table index of the record's resume function. |
| `record.size` (`+8`) | `slots << record.slots_shift \| kind << record.kind_shift`: the record's slots, header included, and its kind (`record_kind.call` 0, `record_kind.entry` 1, `record_kind.start` 2, `record_kind.host_entry` 3). |
| `record.marks` (`+16`) | The marks that a return into the record restores. Read only when `marked` is set. |

Both header words are even, so a collection reads them as fixnums. The window's `frame` is the offset of the top record. Every record below `frame` is reachable by following `parent`. The first record below the top that is not a call is the **delimiter**: the run's entry record or the running coroutine's start record.

**Function types.** A procedure of `n` arguments has type `(this: i64, args: i64 × n) -> i64`, for `n` up to `params_max` (6); a call of more arguments goes through `Apply` (4.16). A resume function has type `(record: i32, value: i64) -> i64`. Every function that a record or a closure names is in the shared table.

**Shared table.** Every module imports one `funcref` table as `env.table`, and the `i32` global `env.table_base`, the index of its first function. An active element segment at `table_base` places its functions. The host instantiates the support module first and calls its `init`, which loads the runtime's addresses and calls `gc_set_support(table_base)`; the runtime then writes records that return into the support functions at `table_base + support.<name>`. Each compiled module's own `init` loads its addresses and registers its guards.

**Continuation call.** If `sp + slots * 8 > end`, call `gc_stack_grow(slots)` (a failure returns `ERROR_SENTINEL`). Write the record at `sp` with `parent = frame`, set `frame = sp - base` and `sp += slots * 8`, then `return_call` the callee. A **native call**, a plain Wasm `call`, writes nothing; it is only for callees that never switch, capture, pause or set a mark. A native callee that raises returns `ERROR_SENTINEL` instead, and its caller raises in its own place (4.18).

**Return.** To return `v`: read the record `R = frame`, set `frame = parent`, and when `marked` is set copy `record.marks` to `Window.marks`; then `return_call_indirect` the record's resume function with `(R, v)`. The **resume function** reads its values from the record, then lowers `sp` to `base + R`. It must lower `sp` before it writes a record or makes a control call; until then the record stays below `sp`, so a collection inside the step keeps its values.

**Control calls.** `gc_coroutine_resume`, `gc_coroutine_suspend`, `gc_coroutine_finish`, `gc_throw`, `gc_raise`, `gc_raise_fault` and `gc_jump` return the offset of a record that they made the top record, with the value to deliver at `Window.value`. Compiled code returns that value into the record, as for an ordinary return. A Scheme error inside the call, such as resuming a dead coroutine, becomes a raise, so the record is then a guard's. A negative result is a fatal status: compiled code returns `ERROR_SENTINEL`, and the host calls `gc_unwind_run`.

**Entry.** The support module exports `enter_n(function: i32, this: i64, args: i64 × n) -> i64` for `n` up to `params_max`. It writes an entry record of kind `entry` (`record.entry_slots`; slot `record.entry_winders` holds `Window.winders`), marked with the current marks, whose resume is `ReturnToHost`; sets `marks` and `winders` to `()`; and tail-calls the function. `ReturnToHost` restores the winders, lowers `sp` and returns the value to the host. A run that the host enters inside a host call nests: its entry record sits above the outer run's records.

**Coroutines.** `gc_make_coroutine(body, slots)` writes a start record (`record.start_slots`, the body at slot `record.start_body`) at offset `0` of the new segment, whose resume is `Start`. The first resume returns its value into it: `Start` rewrites the record's resume to `Finish`, keeps the record, and calls the body with the value. When the body returns, `Finish` calls `gc_coroutine_finish` with the value. `gc_coroutine_resume(co, v)`, `gc_coroutine_suspend(v)` and `gc_coroutine_finish(v)` save the leaving program's `sp`, `frame`, marks and winders, show the other's, and return its `frame` with `v` at `Window.value`. A resume of a coroutine that is running or dead raises `not-pending`; a suspend in the main program raises `no-coroutine`.

**Captures.** `gc_capture(kind)` makes a continuation of the code that returns into the top record, which the caller wrote first; the caller then calls the procedure with it as a tail call.

| `continuation_kind` | Scheme | What `gc_capture` does |
| --- | --- | --- |
| `full` (0) | `call/cc` | Copies the records above the delimiter, with the marks and winders. |
| `one_shot` (1) | `call/1cc` | Copies nothing: the records stay where they are and the continuation owns them. Writes an escape record above the caller's, so the return of `call/1cc` uses the continuation. |
| `escape` (2) | `call/ec` | Copies nothing, and writes an escape record (`record.escape_slots`, the continuation at `record.escape_continuation`) whose resume, `EscapeExit`, marks the continuation used when `call/ec` returns. |

`gc_throw(k, v)` runs the winders between here and `k`, then:

- for `full`, replaces the records above the **running** program's delimiter with a copy of `k`'s, fixes their parents, shows `k`'s marks, and returns `v` into `k`'s top record. A continuation captured in coroutine A and thrown while coroutine B (or the main program) runs replaces B's records up to B's base: it does not switch to A, and A stays as it was. When the copied records have all returned, the last one returns into B's start record, which finishes B with the value, or into the run's entry record, which returns it to the host. The bytecode VM does the same (its `go_to` clears the current task's chain to its base and installs the continuation there);
- for `escape`, checks in O(1) that the escape record is still at its offset in the coroutine that made it, cuts the stack to it, and returns `v` into it;
- for `one_shot`, does what `escape` does when the escape record is still there, so its return uses the continuation. Otherwise a jump cut the records, and the runtime copied them first (below), so the throw installs that copy as for `full` and the continuation is used. Thrown from another coroutine, it installs a copy of the owner's records and is used, so the owner's own records raise `continuation-used` when the owner resumes into them.

**One-shot records.** The runtime keeps the one-shot continuations of each program whose escape records may still be on its stack, in a chain from the newest (`WasmContinuation.below`, the head saved per coroutine in `WasmCoroutine.one_shot`). A throw, raise or `gc_unwind_run` that cuts the stack below an escape record in the chain first copies that continuation's records into `WasmContinuation.copy`, charging work for each slot, so a capture costs O(1) and only a cut pays for the copy. `EscapeExit` calls `gc_escape_done(k, record)`, which drops `k` from the chain; when a throw already used `k`, the return is refused and `EscapeExit` raises `continuation-used`.

A used one-shot continuation, an escape continuation whose `call/ec` returned, and a throw to something that is no procedure raise (`continuation-used`, `not-procedure`). With `v` `VALUES`, `Window.values` goes along. A continuation called with one argument throws it; called with none or several, it throws them as `VALUES` through `Apply`, so `(k 1 2)` delivers two values, as in the VM. There are no prompts: a continuation is delimited only by its run or its coroutine.

**Winders.** `Window.winders` is the running program's chain: either linked `WasmWinder` nodes or a Scheme list of `(WasmWinder . parent)` pairs (as `prelude/dynamic-wind.rg` builds with `make-winder` and `cons`). `gc_set_winders(winders)` validates the chain and installs it in `Window.winders`. A jump (a throw or a raise) runs the thunks between the current chain and the target's: the `after`s of the winders that the target lacks, innermost first, then the `before`s of the winders that the current chain lacks, outermost first. Each thunk runs on top of the stack, with the winders outside its winder: the runtime writes a wind record (`record.wind_slots`: the jump at `record.wind_jump`, the winders after the thunk at `record.wind_winders`), and above it an apply record (`record.apply_slots`: the thunk at `record.apply_procedure`, the arguments at `record.apply_arguments`), and returns the apply record's offset. `Apply` calls the thunk; when it returns into the wind record, `Wind` sets the winders and calls `gc_jump`, which takes the next step. The jump finds its target again at each step, so a thunk that escapes or raises abandons it.

**Raises and guards.** Compiled code registers each guard once with `gc_add_guard(resume, handler, winders_slot)`: a raise that reaches a record whose resume is `resume` calls `handler` in its place. `winders_slot`, when not `0`, is the record slot that holds the winders at the guard's start. `gc_raise(v)` walks the records from the top and takes the first guard whose winders are the current chain or a tail of it; a guard inside a winder that the raise is leaving is passed over, as in the VM. It runs the winders down to the guard's, rewrites the guard record's resume to `handler`, cuts the stack to it, and returns `v` into it. With no guard before the delimiter:

- an entry record: its resume becomes `RaiseToHost`, which restores the winders and returns `ERROR_SENTINEL` with `STATUS_RAISED`, the value at `Window.value`;
- a start record: the coroutine dies, and the raise goes on in its resumer.

**Faults.** A runtime call that fails returns `ERROR_SENTINEL` and a status. Compiled code raises it with `gc_raise_fault(status)`, which makes the error object that the VM raises for the same fault: the intrinsic's own fault after `gc_intrinsic`, or `wrong-type`, `out-of-range`, `immutable`... for a status. `gc_raise_fault(-(kind + 2))` raises the fault of index `kind` in `Fault::KINDS` (for `value-count`, `arity`...), and `gc_raise_fault(-1)` the fault of the last refused `gc_call_target`. A fault that no guard may catch (`out-of-memory`, `out-of-fuel`) is fatal instead.

**Marks.** `Window.marks` holds the running program's marks. A frame's own marks lie above the marks saved in its top record, or above `()` when the top record is an entry or start record. `gc_set_mark(key, value)` replaces the frame's own mark for `key` (by identity) or adds one, so a loop that sets a mark in tail position runs in constant space; the first mark that a frame sets saves the old marks in its top call record and sets `marked`. A return restores them, so a callee's marks end with it. `gc_mark_value(key, default)` returns the nearest mark. A capture keeps the marks and a throw restores them; each coroutine has its own, and a run starts with none.

**Values.** A function returns several values as `VALUES` (`value.values`) with their list at `Window.values`. A place that reads one value checks for `VALUES` and raises `value-count`. `receive` and `collect` take `gc_values_list(v)`: the list for `VALUES`, else `(v)`.

**Step boundaries.** Objects move only between steps, and only after every Wasm function has returned to the host. Compiled code charges its work at `gc_work_addr`. A charge that would leave less than `Window.pause_at` writes a record of the live values, sets the last-error word to `STATUS_PAUSED` and returns `ERROR_SENTINEL` to the host. The host reaches a boundary, sets the next slice with `gc_set_pause(gc_work_left() - slice)`, and calls the support module's `continue_run`, which returns `#<void>` into the record. The resume functions read their values from records, so a collection between them moves every value with its segment. `gc_unwind_run()` ends a run instead: it kills the coroutines the run entered and did not leave, and lowers `sp` and `frame` below its entry record, restoring the marks and winders of the code that entered.

**Support functions**, at `table_base + support.<name>`:

| Name | Index | Resume of |
| --- | --- | --- |
| `ReturnToHost` | 0 | An entry record. |
| `RaiseToHost` | 1 | An entry record that a raise reached. |
| `Start` | 2 | A new coroutine's start record. |
| `Finish` | 3 | A start record whose body is running. |
| `EscapeExit` | 4 | An escape record. |
| `Wind` | 5 | A wind record. |
| `Apply` | 6 | An apply record: calls its procedure with its list of arguments (4.16). |
| `YieldToHost` | 7 | A `HostEntry` record that `co/yield` reached: returns `ERROR_SENTINEL` with `STATUS_YIELDED` (`12`) and the yielded values list at `Window.value`. |
| `HostYieldToHost` | 8 | A `HostEntry` record that `Reply::HostYield` reached: returns `ERROR_SENTINEL` with `STATUS_HOST_YIELDED` (`13`) and the yielded values list at `Window.value`. |

`gc_call_target(procedure, count)` gives the table index of a closure that takes `count` arguments as parameters, `-1` for a continuation called with one argument (the call is a throw), `-3` for a call that goes through `Apply` (4.16), or `-2` when the call cannot happen (`gc_raise_fault(-1)` raises why).

### 4.16 Arguments: optional parameters, rest lists, `case-lambda` and `apply`

A closure's `arity` holds `required | (optional << arity.optional_shift) | (rest ? arity.rest : 0)`. Its function has `params = min(required + optional + rest, params_max)` parameters after `this`, of type `calls[params]`. A closure is **listed** when it has a rest list or more than `params_max` positional (`required + optional`) parameters: its last parameter takes the arguments after the first `params - 1` as a list. Omitted trailing optional parameters receive `Value::UNSUPPLIED`.

- A call site that knows its callee calls it directly (4.18). One that does not first reads the procedure in place: a `WasmClosure` whose `wasm_closure.arity` word equals `count` takes exactly `count` parameters, so the call is a `return_call_indirect` of its `wasm_closure.func`. Any other procedure goes through `gc_call_target(procedure, count)`. A fixed-arity non-listed closure (or matching clause of a `WasmCaseClosure`) gives its table index. A listed closure, an optional-parameter closure, or a continuation called with a count other than one gives `-3`. The caller then calls `gc_apply(procedure, list)` with the list of its arguments (`gc_cons`, from the last), which writes an apply record and returns it with `#<void>` at `Window.value`, and returns into it.
- A call of more than `params_max` arguments does the same without `gc_call_target`.
- `Apply` calls `gc_apply_target(procedure, list)` in a loop:
  - `>= 0`: `index | positional << 32 | listed << 40` for a closure or matching `WasmCaseClosure` clause (`Apply` pads omitted optional parameters with `Value::UNSUPPLIED`, and passes the remaining list when `listed` is set).
  - `-1`: continuation throw (`Apply` throws the single item, or `VALUES` with the list at `Window.values`).
  - `-2`: refused fault (`gc_raise_fault(-1)`).
- `WasmCaseClosure` stores `(table_base, clauses: Member<WasmClauses>)` plus captured upvalues (`items Value`). `WasmClauses` is a position-independent constant holding packed `(rel_func_idx, arity)` entries in declaration order; `gc_call_target` and `gc_apply_target` pick the first clause that fits `count` and add `table_base`.

### 4.17 Closing, resetting, `co/resume-error` and host yields

- `co/close`: `gc_coroutine_close(co, #f)` closes a coroutine. If it is `CORO_NEW` or `CORO_SUSPENDED` with active winders, it enters `co` in state `CORO_CLOSING` (`5`), cuts its suspended body frames down to its `Start` record, and runs a `JumpKind::Close` jump to unwind all `after` winders innermost-first, then marks `co` `CORO_DEAD` and returns `#<void>` to the closer. `co/yield` raises `not-pending` while `CORO_CLOSING`.
- `co/reset`: `gc_coroutine_close(co, thunk)` validates `thunk` is a procedure first, closes `co` as above, then re-initializes `co` as `CORO_NEW` with `thunk` on its segment and returns `co` (even if an `after` thunk raises an uncaught error, which still propagates to the caller).
- `co/resume-error`: `gc_coroutine_resume_error(co, err)` switches onto pending `co` and raises `err` there, so `co`'s guards see it (an unstarted coroutine fails immediately without running its body).
- Host yields and `Backend` coroutine control: the support module exports `enter_resume(co, val, values_list)`, `enter_raise_in(co, err)` (pushing a `RecordKind::HostEntry` record), and `enter_close(co)` (pushing `RecordKind::Entry`). When a host call inside a host-resumed coroutine returns `Reply::HostYield(values)` (`HOST_YIELD`), compiled code calls `gc_coroutine_host_yield(values)`, which saves the coroutine chain in state `CORO_WAITING` (`6`, linked via `WasmCoroutine.waiting`), rewrites the `HostEntry` record to `HostYieldToHost`, and returns `Ran::Yielded { values, host: true }`. A `co/yield` reaching `HostEntry` rewrites it to `YieldToHost` (`Ran::Yielded { values, host: false }`). `gc_coroutine_host_resume` and `gc_coroutine_host_resume_error` accept `CORO_WAITING` (rejoining down to the innermost waiting coroutine), while Scheme `co/resume` refuses `CORO_WAITING` with `not-pending` and `coroutine-state` reports `5` (`waiting`).

### 4.18 Compiled programs

`ragwort_wasm_compiler::codegen::compile` turns a program of the shared compiler into one Wasm module and a description of its constants (`Compiled`). It compiles arithmetic, comparisons, intrinsics (including spread intrinsics), branches, loops, switches, module variables, constants, closures, optional parameters, `case-lambda`, upvalues, calls, tail calls, rest arguments, `> PARAMS_MAX` parameters, `apply` (including spread `apply`), multi-value returns (`values` including spread `values`, `Take`, `ReturnAll`, `receive`, `collect`), guards and `raise`, `with-mark`, `call/cc` / `call/ec` / `call/1cc`, `dynamic-wind`, coroutines (`make-coroutine`, `co/resume`, `co/resume-error`, `co/yield`, `co/close`, `co/reset`, `co/running`, `coroutine-state`), host calls (typed `ragwort.host/<name>` for fixed arity `<= 8`, and `ragwort.host_call` + `gc_stack_spread` for variadic, `> 8`, and spread host calls), and all machine operations. Anything else fails at compile time with `CompileError::NotYet`, which names the construct: debug requests and cyclic constants. Nothing is miscompiled in its place.

**Known callees and native calls.** A value is known to be a closure of one function of the program when the code made it with `Inst::Closures`, when it is a function's own closure, or when it is an upvalue that every closure of the function captures from such a value. A call of a known value picks the clause that `gc_call_target` would: the first of the function and its `case-lambda` clauses that takes the count of arguments. If that clause takes them as parameters, with no rest list and no more than `params_max` of them, the call is a `return_call` of the clause's entry with the closure as `this`, and `Value::UNSUPPLIED` for omitted optional parameters. Otherwise, as when no clause takes the count, the call goes through the paths of 4.16. A function or clause is **native** when its code is one region with no loop that makes no continuation call: no call, guard, or request but `raise`. When some call runs it natively, its module also holds a native variant of it, of the same type, in no table slot. A non-tail call that picks a native clause is a plain `call` of that variant, and the caller goes on in place:

- the variant charges its work at its start without pausing, down to `0`, so the caller's next charge pauses. It has no loop or call, so its work is bounded;
- it returns its value, or `VALUES` with the list at `Window.values`, which the caller checks as a resume function would;
- to raise, it returns `ERROR_SENTINEL`: the last-error word `i32::MAX` (`NATIVE_RAISE`) raises the value at `Window.value`, and any other word is a status that the caller passes to `gc_raise_fault`. The caller raises in its own guard.

**Through the back end.** `ragwort_wasm_host::Wasm` compiles source as the bytecode compiler does (`load_with` in `ragwort-modules-core`). Each thunk it returns is a **program value** in the compiling arena: an immutable vector `[mark, module bytes, constants, table_size, root, slots, cells]`, which `Compiled::from_value` reads back. A host loads it with `WasmRuntime::load` and runs it with `WasmSession::start` and `Backend::run`, which do the steps below. Because Wasm-compiled libraries live in Wasm linear memory rather than the compiling arena, `BackendCompile::imports_by_slot` returns `true` for `Wasm`, setting `Interface::by_slot`: imported variables read dynamically via `module-ref`, while `Export::mutable` stays accurate so immutable library exports keep their `Export::inline` templates and `cp0` still inlines cross-module calls (e.g. prelude `+`, `car`, `map`).

**Compile work.** The code generator charges the compiling arena's work meter, as the bytecode compiler does: each pass over the blocks and edges of a function, liveness for each word of its sets, each byte that it emits, and each item of each constant. A compile past the allowance fails with `CompileError::OutOfFuel`, and one whose tables do not fit in memory with `CompileError::TooLarge`.

**Imports and exports.** A compiled module imports what 4.15 lists, plus `gc_make_case_closure`, `gc_closure_set`, `gc_closure_get`, `gc_root_window`, `gc_intrinsic_apply`, `gc_apply_spread`, `gc_set_winders`, `gc_running`, `gc_make_coroutine`, `gc_error_irritants`, `gc_stack_spread`, `ragwort.host_call`, and typed `ragwort.host/<name>` imports for fixed-arity (`<= 8`) host calls (plus `gc_cons`, `gc_make_box`, `gc_make_winder`, `gc_make_closure`, `gc_alloc_window` via `ragwort-wasm-inline`, and `gc_coroutine_resume_error`, `gc_coroutine_close`, `gc_coroutine_host_resume`, `gc_coroutine_host_resume_error`, `gc_coroutine_host_yield` via `Control`). It exports one function, `init(root: i32) -> i32`, and no memory or table of its own. A linked module (below) exports one `init<k>` for each form `k` instead.

**Program vector.** A program's constants and its module variables live in one vector, the **program vector**, which a host root slot (4.11) keeps for the lifetime of the runtime (so closures created by a form never alias a reused root slot):

| Item | Contents |
| --- | --- |
| `program.module` (0) | The **module vector**: the value of module variable `k` at item `k`. A variable not yet defined holds `UNDEFINED`. Programs of one module share it. |
| `program.constants` (1) onwards | Constant `i` of `Compiled.constants` at item `program.constants + i`. |

Each region function reads the program vector from its root slot when it starts, so it sees the vector wherever the last collection moved it. A constant that fits in a value word is an immediate in the code and needs no item.

**Constants.** `Compiled.constants` lists the objects that the code uses, each once, parts first: strings, interned symbols, uninterned symbols, interned keywords, boxed flonums, exact bignums, exact rationals, complex numbers, mutable and immutable bytevectors, pairs, immutable vectors, table shapes, mutable and frozen tables, plain `StructType` descriptors, enum bases and variants, `Struct` instances, `case-lambda` clause tables (`WasmClauses`), library modules (by name), and syntax: scopes, sources (without their text), contexts, origins, metadata, syntax nodes, and the patterns and templates of `syntax-case` (their shapes as `Wire` bytes, which the runtime checks before it builds them; see 5.21). The binding value `#(module key)` of an identifier bound to a module's variable comes in as `#(name key)`, as the runtime has no module objects, so `free-identifier=?` compares such bindings by their keys. Identity-bearing constants (`StructType`, `EnumBase`, `UninternedSymbol`, syntax scopes and sources) carry a compiler-side id cached on `WasmModule` so all forms of a module share the exact same runtime object. Cyclic constants fail with `NotYet`.

**Inline operations.** Besides `+`, `-`, the comparisons, `eq?`, `car`, `cdr`, `not` and `null?`, the code does these with no runtime call in the common case, and calls `gc_intrinsic` otherwise:

- `*` and `fx*` on two fixnums that each fit in 32 bits, whose product is a fixnum. Any other operands, and a product past the fixnums, take the call, which makes a bignum or faults.
- `vector-ref`, `vector-set!` and `vector-length` on a vector and a fixnum index inside it. `vector-set!` takes only a mutable vector and applies the write barrier (4.5).
- Type predicates that test only the kind (`pair?`, `vector?`, `string?`, `symbol?`, `procedure?`, `table?` and the like), and `fixnum?`. They read no memory.

**Inline table reads.** A `table-ref` whose key is a constant reads through a hint cell of its own (4.12). A module asks for all of its cells in `init` with `gc_hint_cells(cells)`, where `cells` is the last item of the program value. An absent key gives the read's default; any fault raises as from `gc_intrinsic`.

**Library imports.** A program reads an assigned variable of a library it requires with `module-ref` on the library's module, a constant. The loader puts the library's own module vector in that constant's place, so the read sees every later store to it. The host registers each library's vector by name first: `WasmRuntime::register_library` for a library that runs in the runtime, or `WasmRuntime::add_library` with a `LibraryImage` for a library that ran on the VM. An image copies the library's variables as constants once; a variable that no constant can hold, such as a procedure, is `UNDEFINED`, so reading it raises `unbound`. A variable that the library never assigns comes in as a constant at compile time and needs no registration. A load whose library is not registered fails with `LoadError::UnknownLibrary`.

**Functions and the table.** The shared compiler gives each procedure a control-flow graph. The code generator splits each graph into **regions**: the entry block's, and one for each block that a back edge reaches or whose predecessors lie in different regions. Within a region the graph is a loop around acyclic code, so it compiles to structured Wasm (`block`, `loop`, `if`, `br_table`), with no dispatch loop. An edge to another region is a `return_call` of that region's function, with the target's parameters and the values live into it. The module fills `table_size` table slots from its `table_base`:

| Slots | Contents |
| --- | --- |
| `0 ..< functions` | Each procedure's entry, type `calls[params]` (4.15, 4.16). A closure of procedure `f` names slot `f`. The program's body is slot `root`, a procedure of no arguments. |
| `functions ..< table_size` | A resume function for each region, type `resume`. Its record holds the region function's parameters from slot `record.header_slots`. |

**Pause points.** Each region charges its work when it starts, and a region with a loop charges at every iteration, at the loop's head. A charge that would leave less than `Window.pause_at` pauses as in 4.15: it writes a record of the region's parameters, whose resume function reloads them and goes on in the region. So a loop never runs a slice past its allowance, and its values move with the segment at a collection between steps. Running out of the whole allowance or of memory stays fatal.

**Fuel.** Each charge is one unit of fuel, `PER_FUEL` (1024) units of work, as the VM charges one for a call or a jump. A charge never fails on its own: it pauses. So a host that set `pause_at` to `0` for the allowance's last slice treats a pause there as the allowance's end, unless `Window.pause_at` is `pause_now`. It calls `gc_unwind_run` and fails the run with `OutOfFuel`.

**Collections inside steps stay on.** A collection inside a step (4.2) does not see Wasm locals. So before a call that may collect, compiled code stores the values that are live after the call at `sp` and raises `Window.sp` past them. After the call it lowers `Window.sp` by as many slots, reading it again, as the call may have moved the segment. Nothing moves inside a step, so the locals stay valid and are not read back. If the segment has no room, the code calls `gc_stack_grow` first; if that fails, it raises as a failed call would. Values that come from constants need no slot: they are immediates, or items of the program vector, which a root holds.

The code stores values only where a call may collect, and only on that call's path:

- `gc_intrinsic` and `gc_intrinsic_apply`: the values go just below the arguments, with one check for room.
- The slow paths of inline allocations (`gc_cons`, `gc_make_box`, `gc_make_winder`, `gc_make_closure`) and of inline table reads (`gc_table_get_hinted`). The fast paths store nothing.
- `gc_make_case_closure`, `gc_running`, `gc_make_coroutine` and `gc_error_irritants`.
- Each call of a native function, whose own calls may collect.
- The conses that build a list of arguments or values: the procedure and the values not yet in the list are kept around all of them.

A call stop stores nothing more: its record already holds the values live after it, and the host keeps the arguments of a host call (4.17). Exports that never collect, such as `gc_stack_grow`, `gc_capture`, `gc_set_mark`, `gc_values_list`, `gc_call_target` and the reads, need nothing.

Inline allocations bump the allocation window without asking the collector, so they can use up the step's allocation allowance before any call collects. An allocating export that finds the allowance used (`step_due`) therefore sets `Window.pause_at` to `pause_now` (`u64::MAX >> 1`). The next charge then pauses, and the host collects at the boundary, where objects may also move. `gc_begin_step` sets a `pause_at` of `pause_now` back to `0`, and the host sets the next slice with `gc_set_pause`, as after every pause.

The loader holds values in host locals between its export calls, so `WasmRuntime::load` and `WasmRuntime::add_library` turn collections inside steps off for their own step and on again after it.

**Loading** (`Loaded` in `ragwort-wasm-compiler`'s tests does each step with wasmtime, and so does `WasmRuntime::load` in `ragwort-wasm-host` on any engine):

1. Instantiate the module against the runtime's `gc` exports, the shared table and its own `env.table_base`, with `table_size` free slots from there. Keep the support module's instance (4.15).
2. Make the module vector, `gc_make_vector(slots, UNDEFINED)` or a shared one, and store the values of variables that are already defined. `Compiled.slots` is one more than the highest variable that the code uses.
3. Make the program vector, `gc_make_vector(program.constants + constants, #<void>)`, put it in a root slot `r` with `gc_set_root`, and store the module vector at `program.module`.
4. Make each constant in order and store it at `program.constants + i`: `gc_string_from_scratch` and `gc_intern_from_scratch` for text, `gc_flonum`, `gc_cons`, and `gc_make_vector`, `gc_vector_set` and `gc_vector_freeze` for a vector. An item that is an earlier constant is read back from the program vector, so a collection between the steps of a load moves nothing that the loader holds.
   A library constant is the library's registered module vector itself, not a copy.
5. Call the module's `init(r)`. It returns `0` when the runtime's layout stamp differs from the one the module was compiled against, `2` when `gc_hint_cells` refused the module's cells, and `1` after it has read the runtime's addresses.
6. Make a closure of the body, `gc_make_closure(table_base + root, 0, 0)`, enter it with `enter_0(table_base + root, closure)`, and drive the run as 4.15 says. A closure that the run returns is entered with `gc_closure_func` and `enter_n`.

**One module per file.** The forms of a file can share one module, so the engine compiles a file once, not once per form. A `codegen::Builder` takes the forms in order and writes each with its final indices: its functions, region types, globals and table slots come after those of the forms before it, and the imports are written once. Nothing is linked afterwards and no Wasm is read back. Each form keeps its own functions, globals, program vector and cells. For form `k`, `Linked.forms[k]` gives its constants, `slots`, `cells`, `table_size`, `root`, counted from the module's table base, and its `init<k>` export. `Wasm::linking()` is a back end whose compiles add each form to its builder; `Wasm::finish_module()` returns the module, and each compile's program value then holds no bytes. `WasmRuntime::load_linked` instantiates the module once with `Linked.table_size` slots, then does steps 2 to 5 for each form with its own `init<k>`. The forms still compile one at a time through the shared passes and the code generator, and each still gets its own program vector and `init` call at load. A single form compiled alone is a builder with one form, exported as `init`.

### 4.19 Compiled code inside an export

An export of the runtime holds the runtime while it runs, so compiled code that it ran could not call the runtime's exports. An export that runs compiled procedures, such as an expander that runs macro transformers, releases the runtime first: it keeps only the arena, in a mutation that it holds open, and asks the host to run each procedure through an import:

| Import | Signature | Description |
| --- | --- | --- |
| `ragwort.host_code` | `(op: i32, a: i64, b: i64, exchange: i32) -> i32` | Runs operation `op` of compiled code. Operation `0` calls the procedure `a` with the items of the list `b` and runs it to completion. It writes the value that the procedure returned or raised to the little-endian `u64` at address `exchange`, and returns `0` if it returned or `1` if it raised. A failure returns a status negated: `ERR_BUSY` while a run of compiled code is under way (an export called from compiled code cannot nest another run), `ERR_OUT_OF_WORK` once the allowance is spent, and `ERR_INVALID_ARG` if the procedure yielded or `op` is unknown. |

The host runs the call as it runs a coroutine: it makes one with `gc_make_coroutine(a, 0)`, enters it with `enter_resume`, passing one argument as itself and several as a list, and goes on with `continue_run` after each pause (4.15). It cannot end the step at a pause, so it calls `gc_collect_in_step` there first: a collection that moves nothing, which keeps the scope and the stacks and clears a pause that an allocation asked for. It collects only when the export runs the code from outside its mutation, as `gc_load_module` runs a module's forms (4.20); in a nested mutation it does nothing. The exports that the host calls meanwhile, and those that the procedure calls, run nested in the export's mutation. A nested mutation never collects, whatever `gc_collect_inside_steps` says, so the values that the export holds stay where they are. What needs the arena alone (`gc_begin_step`, `gc_end_step`, the collections, `gc_trim`, `gc_init`, `gc_reset`) fails with `ERR_BUSY` until the export returns. The host must not hold anything across the call that the nested exports could need: on wasmtime, the import gets the store from its caller, and links and calls code through it as the host does outside.

`gc_call` (5.14) is such an export. It is for hosts and tests: an expander inside the runtime runs its transformers the same way.

### 4.20 Loading source inside the runtime (`gc_load_module`)

The runtime holds the reader, the expander, the front end and the code generator, so a host can load a module from source with
no compiler of its own. `gc_load_module(name, source, libraries)` takes:

- `name`: a string, the module's name. It also names the source in syntax spans and errors.
- `source`: a string, the whole text of the module.
- `libraries`: a table from library name strings to `Module` objects, which the module's `require`s resolve against, or `#f` for
  none. A `require` of a name that is not in the table fails the load.

It reads, expands and compiles the module into the runtime's own arena, then runs its top-level forms in order, each through
`ragwort.host_code` (4.19). So the host must define that import. The two parts follow different rules:

- **Reading, expanding and compiling** run with the runtime released, as 4.19 says: the runtime is busy, and nothing collects. The
  expander runs macro transformers and `for-syntax` code as compiled code in that state.
- **Running the forms** happens from outside that mutation. The exports that the host and the forms call run as at the top level,
  so with collections inside steps on (4.2) they collect when the step's room runs short, and at each pause the host's
  `gc_collect_in_step` collects (4.19). The module, the forms and the last value stay in a frame that a root of the runtime holds
  until the load returns. The host keeps what it holds itself, such as the `libraries` table, in its scope or a root slot as at
  any export call.

Memory that the load keeps outside the arena's pages, such as the text of the source, the syntax tree and the compiler's tables, is
charged to the arena's budget. A runtime built for wasm also limits those charges to a fifth of the Rust heap that its memory has
room for (`RAGWORT_WASM_HEAP_MB`, 64 MiB unless the build sets it), since a compile uses a few times the charged bytes besides. So a
source too large to read or compile fails with `ERR_OUT_OF_MEMORY` before the heap runs out, and never traps.

It returns:

- `(#t . (module . last))` when every form ran: `module` is the new `Module` object, which can go into the `libraries` table of later
  loads, and `last` is the value of the last form, or `#<void>`;
- `(#f . raised)` when a form raised `raised` and nothing caught it. The forms before it have run.

It fails with `ERR_TYPE` if `name` or `source` is not a string or `libraries` is not a table or `#f`, with `ERR_OUT_OF_WORK` when
the allowance runs out while reading, expanding, compiling or running, with `ERR_OUT_OF_MEMORY` when the arena does or a form is too
large to compile, and with `ERR_INVALID_ARG` for any other read, expand or compile error. Those errors carry no message or source
position yet.

Running out of memory fails the step (4.1), so after `ERR_OUT_OF_MEMORY` the host ends the step and goes on in a new one. The
collection at the step's end frees what the failed load made, and the runtime loads again as before.

---

## 5. Exported Function Reference

### 5.1 Lifecycle & Arena Statistics

| Function | Signature | Description |
| --- | --- | --- |
| `gc_init` | `(limit_bytes: u32, roots: u32) -> i32` | Initializes (or re-initializes, dropping the old arena first) the arena with `limit_bytes` memory budget and `roots` host root slots, which grow (4.11). Disables collection requests. Returns `OK`, `-ERR_INVALID_ARG`, or `-ERR_OUT_OF_MEMORY`. |
| `gc_heap_base` | `() -> u32` | Returns byte address of arena word `0` in `memory` (`0` if uninitialized). |
| `gc_records_base` | `() -> u32` | Returns the byte address of the page records in `memory` (`0` if uninitialized). |
| `gc_marking_addr` | `() -> u32` | Returns the byte address of the marking flag (`0` if uninitialized). |
| `gc_alloc_window` | `() -> u32` | Returns the byte address of the 12-byte bump-allocation window (`cursor`, `end`, `young`; `0` if uninitialized). |
| `gc_layout_stamp` | `() -> u64` | Returns the stamp of the layout constants (Section 4.6). Works even if uninitialized. |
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
| `gc_collect_inside_steps` | `(on: u32) -> i32` | Turns collections inside a step on (`on != 0`) or off (`on == 0`). See 4.2. |
| `gc_collect_in_step` | `() -> i32` | Collects inside the held step without moving anything, keeping the scope and the stacks, and clears a pause that an allocation asked for. For a host that runs compiled code from inside an export and so cannot end the step at a pause (4.19). Does nothing in a nested mutation or outside a held step. |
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
| `gc_scope_window` | `() -> u32` | Fixed byte address of the `ScopeWindow` (`0` if uninitialized). See Section 4.13. |
| `gc_grow_scope` | `(len: u32) -> i32` | Grows the scope's slots to at least `len`, at least twice as many and at least 64, and updates the `ScopeWindow`. Never collects. Returns `OK`, `-ERR_OUT_OF_MEMORY` or `-ERR_OUT_OF_WORK`. |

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
| `gc_car` | `(pair: u64) -> u64` | Returns `head` of `pair` (`ERR_TYPE` if not a pair). |
| `gc_cdr` | `(pair: u64) -> u64` | Returns `tail` of `pair` (`ERR_TYPE` if not a pair). |

### 5.7 Vectors

| Function | Signature | Description |
| --- | --- | --- |
| `gc_make_vector` | `(len: u32, fill: u64) -> u64` | Allocates a mutable vector of `len` slots initialized to `fill`. Spends `len` work units. |
| `gc_vector_len` | `(vec: u64) -> i32` | Returns length of a mutable or immutable vector. |
| `gc_vector_ref` | `(vec: u64, index: u32) -> u64` | Reads element `index` of a mutable or immutable vector. |
| `gc_vector_set` | `(vec: u64, index: u32, val: u64) -> i32` | Writes `val` at `index` of a mutable vector (`-ERR_IMMUTABLE` if frozen). |
| `gc_vector_freeze` | `(vec: u64) -> u64` | Returns an immutable snapshot of `vec`. Spends `len` work units. |

### 5.8 Bytevectors

| Function | Signature | Description |
| --- | --- | --- |
| `gc_make_bytevector` | `(len: u32, fill: u32) -> u64` | Allocates a mutable bytevector of `len` bytes initialized to `fill` (`0..=255`, else `ERR_INVALID_ARG`). Spends `ceil(len / 8)` work units. |
| `gc_bytevector_len` | `(bv: u64) -> i32` | Returns byte length of a mutable or immutable bytevector. |
| `gc_bytevector_ref` | `(bv: u64, index: u32) -> i32` | Returns byte at `index` (`0..=255`), or negative error. |
| `gc_bytevector_set` | `(bv: u64, index: u32, byte: u32) -> i32` | Writes `byte` (`0..=255`) at `index` (`-ERR_IMMUTABLE` if frozen). |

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
| `gc_string_from_bv` | `(bv: u64, start: u32, end: u32) -> u64` | Decodes UTF-8 byte range `[start..end)` of `bv` into a string (`ERR_OUT_OF_BOUNDS` or `ERR_INVALID_ARG`). |
| `gc_string_len` | `(s: u64) -> i32` | Character (Unicode scalar value) count of `s`. |
| `gc_string_byte_len` | `(s: u64) -> i32` | UTF-8 byte length of `s`. |
| `gc_string_equal` | `(a: u64, b: u64) -> i32` | Returns `1` if `a` and `b` have equal contents, `0` otherwise, or negative error. |
| `gc_string_compare` | `(a: u64, b: u64) -> i32` | Lexicographic comparison: `0` = less, `1` = equal, `2` = greater, or negative error. |
| `gc_string_concat` | `(a: u64, b: u64) -> u64` | Returns concatenation of `a` and `b`. |
| `gc_string_char_at` | `(s: u64, index: u32) -> i32` | Unicode scalar value (`u32` as `i32`) at character index `index`. |
| `gc_string_slice` | `(s: u64, start: u32, end: u32) -> u64` | Substring `[start..end)` by character index. |
| `gc_intern_symbol` | `(s: u64) -> u64` | Interns string `s` in the arena's symbol table and returns the symbol. |
| `gc_eqv` | `(a: u64, b: u64) -> i32` | Scheme `eqv?`: `1` = true, `0` = false, or negative error. Fast-paths `a == b`. |
| `gc_equal` | `(a: u64, b: u64) -> i32` | Scheme `equal?` (handles cycles, VM boxes & structs): `1` = true, `0` = false, or negative error (`-ERR_OUT_OF_WORK` if work allowance is exhausted). |

### 5.11 Numbers (Full Numeric Tower)

All arithmetic functions accept any Ragwort number (fixnum, bignum, rational, flonum, complex) unless noted as real-only.

| Function | Signature | Description |
| --- | --- | --- |
| `gc_flonum` | `(val: f64) -> u64` | Boxes an `f64` as a flonum. |
| `gc_as_flonum` | `(val: u64) -> f64` | Unboxes a flonum (`NaN` + `ERR_TYPE` if not a flonum). |
| `gc_num_from_i64` | `(n: i64) -> u64` | Converts `i64` to a fixnum or bignum. |
| `gc_make_ratio` | `(num: u64, den: u64) -> u64` | Constructs a normalized exact rational `num / den`. |
| `gc_make_complex` | `(re: u64, im: u64) -> u64` | Constructs a rectangular complex number `re + im*i`. |
| `gc_num_add` | `(a: u64, b: u64) -> u64` | `a + b` |
| `gc_num_sub` | `(a: u64, b: u64) -> u64` | `a - b` |
| `gc_num_mul` | `(a: u64, b: u64) -> u64` | `a * b` |
| `gc_num_div` | `(a: u64, b: u64) -> u64` | `a / b` (`ERR_INVALID_ARG` on exact zero divisor). |
| `gc_num_equal` | `(a: u64, b: u64) -> i32` | Numeric `=`: `1` = equal, `0` = not equal, or negative error. |
| `gc_num_compare` | `(a: u64, b: u64) -> i32` | Compares two real numbers: `0` = less, `1` = equal, `2` = greater, `3` = unordered (`NaN`), or negative error. |
| `gc_num_quotient` | `(a: u64, b: u64) -> u64` | Integer quotient (real integer inputs). |
| `gc_num_remainder` | `(a: u64, b: u64) -> u64` | Integer remainder (real integer inputs). |
| `gc_num_modulo` | `(a: u64, b: u64) -> u64` | Integer modulo (real integer inputs). |
| `gc_num_expt` | `(a: u64, b: u64) -> u64` | Exponentiation `a^b`. |
| `gc_num_sqrt` | `(a: u64) -> u64` | Square root (may return complex). |
| `gc_num_floor` | `(a: u64) -> u64` | Real floor. |
| `gc_num_ceiling` | `(a: u64) -> u64` | Real ceiling. |
| `gc_num_truncate` | `(a: u64) -> u64` | Real truncate toward zero. |
| `gc_num_round` | `(a: u64) -> u64` | Real round to nearest even. |
| `gc_num_inexact` | `(a: u64) -> u64` | Converts number to inexact representation. |
| `gc_num_exact` | `(a: u64) -> u64` | Converts number to exact representation (`ERR_INVALID_ARG` for non-finite). |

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
| `gc_struct_type` | `(inst: u64) -> u64` | Returns the `StructType` of `inst`. |
| `gc_struct_type_meta` | `(ty: u64) -> u64` | Returns the metadata table of `ty`, or `#f`. |
| `gc_struct_is` | `(inst: u64, ty: u64) -> i32` | Returns `1` if `inst` is an instance of `ty` or any subtype of `ty`, `0` otherwise (including when `inst` is not a struct). Fails with `-ERR_TYPE` if `ty` is not a `StructType`. |
| `gc_struct_ref` | `(inst: u64, index: u32) -> u64` | Reads field `index` of `inst`. |
| `gc_struct_set` | `(inst: u64, index: u32, val: u64) -> i32` | Writes `val` to mutable field `index` (`-ERR_IMMUTABLE` if the field is immutable). |
| `gc_struct_init_field` | `(inst: u64, index: u32, val: u64) -> i32` | Initializes field `index` during construction (bypasses immutability check). |

### 5.14 Records, Winders, Continuations & Control

See [Section 4.15](#415-continuation-records-and-the-calling-convention). The calls that return a record's offset return it with the value at `Window.value`, or a negative fatal status.

| Function | Signature | Description |
| --- | --- | --- |
| `gc_set_support` | `(base: u32) -> i32` | Records the support module's table base. Stays through `gc_init`. |
| `gc_add_guard` | `(resume: u32, handler: u32, winders_slot: u32) -> i32` | Registers a guard: a raise that reaches a record with resume `resume` calls `handler`. Stays through `gc_init`. |
| `gc_capture` | `(kind: u32) -> u64` | Captures a continuation of kind `continuation_kind.*` (including an empty continuation at the delimiter). |
| `gc_throw` | `(k: u64, val: u64) -> i32` | Throws `val` to `k`, running winders. Returns the record to return into. |
| `gc_raise` | `(val: u64) -> i32` | Raises `val` to the nearest guard, running winders. |
| `gc_call` | `(procedure: u64, args: u64) -> u64` | Calls `procedure` with the items of the list `args` from inside the runtime, through `ragwort.host_code` (4.19), and returns `(#t . value)` if it returned `value` or `(#f . raised)` if it raised `raised`. Fails with the status of the call, such as `ERR_OUT_OF_WORK`. |
| `gc_load_module` | `(name: u64, source: u64, libraries: u64) -> u64` | Reads, expands, compiles and runs the module `name` from the string `source`, resolving its `require`s in the table `libraries` (or `#f`). Returns `(#t . (module . last))` or `(#f . raised)`; fails with `ERR_TYPE`, `ERR_INVALID_ARG`, `ERR_OUT_OF_WORK` or `ERR_OUT_OF_MEMORY` (4.20). |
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
| `gc_apply_spread` | `(procedure: u64, args_list: u64) -> i32` | Unpacks the final list element of `args_list` onto the leading elements and writes an apply record for `Apply`. |
| `gc_apply_target` | `(procedure: u64, arguments: u64) -> i64` | Where `Apply` calls: `index \| positional << 32 \| listed << 40` for a closure/`WasmCaseClosure`, `-1` for a continuation, `-2` for a refused fault, `-3` for a custom `Condition` at `Window.value`, `-4` for unwrapped `(procedure, arguments)` at `Window.value`/`Window.values` (4.16). |
| `gc_make_winder` | `(before: u64, after: u64, parent: u64) -> u64` | Allocates a `dynamic-wind` chain node (`WasmWinder`). |
| `gc_winder_before` | `(w: u64) -> u64` | Returns `before` thunk. |
| `gc_winder_after` | `(w: u64) -> u64` | Returns `after` thunk. |
| `gc_winder_parent` | `(w: u64) -> u64` | Returns enclosing winder. |
| `gc_continuation_winders` | `(k: u64) -> u64` | Returns captured winder chain. |

### 5.15 Coroutines & Segmented Stacks

See [Section 4.4](#44-coroutine-segmented-stacks) for `Window` layout and invariants, and 4.15 for the switches.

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
| `gc_coroutine_host_resume` | `(co: u64, val: u64) -> i32` | Host entry resume (`Backend::resume`): enters `CORO_NEW`, `CORO_SUSPENDED`, or rejoins a `CORO_WAITING` chain (4.17). |
| `gc_coroutine_host_resume_error` | `(co: u64, err: u64) -> i32` | Host entry raise (`Backend::raise_in`): enters `CORO_NEW`, `CORO_SUSPENDED`, or rejoins a `CORO_WAITING` chain and raises `err` (4.17). |
| `gc_coroutine_host_yield` | `(values: u64) -> i32` | Parks the running coroutine chain in `CORO_WAITING` and returns `values` through `HostYieldToHost` (4.17). |
| `gc_coroutine_suspend` | `(val: u64) -> i32` | Leaves the running coroutine suspended with its top record at `Window.frame`, and returns the resumer's top record with `val` (rewriting a `HostEntry` record to `YieldToHost`). Raises `no-coroutine` in the main program. |
| `gc_coroutine_finish` | `(val: u64) -> i32` | Marks the running coroutine dead and returns the resumer's top record with `val`. |
| `gc_stack_grow` | `(slots: u32) -> i32` | Moves the running segment's records to one with at least `slots` more free words (at least doubling capacity), and updates `Window`. Never collects. |
| `gc_stack_spread` | `(count: u32) -> i32` | Unpacks the final list argument among the top `count` slots on the running segment, growing the segment if needed; returns the new total slot count, or `i32::MIN` (setting `REFUSED = ImproperList`) on an improper list. |

### 5.16 Error Objects

Backed by `ragwort_common_core::objects::Condition`.

| Function | Signature | Description |
| --- | --- | --- |
| `gc_make_error` | `(message: u64, irritants: u64) -> u64` | Allocates a `Condition` with `Fault::Error`, `message` (string), and `irritants` (proper list). |
| `gc_error_kind` | `(err: u64) -> i32` | Returns the VM `Fault` kind index (`Fault::Error` = `11`), or negative error. |
| `gc_error_message` | `(err: u64) -> u64` | Returns the error message string. |
| `gc_error_irritants` | `(err: u64) -> u64` | Returns the irritants list. |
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
| `gc_ephemeron_get` | `(table: u64, key: u64) -> u64` | Looks up `key`; returns `ERROR_SENTINEL` with `ERR_NOT_FOUND` if absent. |
| `gc_ephemeron_has` | `(table: u64, key: u64) -> i32` | Returns `1` if `key` has an entry, `0` if not, or a negative error. |
| `gc_ephemeron_set` | `(table: u64, key: u64, val: u64) -> i32` | Inserts or updates `(key, val)`. |
| `gc_ephemeron_delete` | `(table: u64, key: u64) -> i32` | Removes `key`. Returns `1` if removed, `0` if absent, or a negative error. |
| `gc_ephemeron_len` | `(table: u64) -> i32` | Number of live entries. Spends work for every slot of the table. |
| `gc_ephemeron_entries` | `(table: u64) -> u64` | Returns a new vector of the live entries, alternating key and value. Spends work for every slot of the table. |

### 5.19 String Builders & String Buffers

These are the VM's string builder objects (`objects::StringBuilder`, `objects::StringBuffer`), with the same operations (`ragwort_common_core::builder`). Characters are values: append one with its character `Value`.

A builder's caller carries a length: the number of the builder's bytes that belong to its string. Appending at the end of what the builder holds writes in place. Appending at any other length copies the first `length` bytes to a new builder first, so the first `length` bytes of a builder never change. A buffer keeps its length itself and always appends in place.

| Function | Signature | Description |
| --- | --- | --- |
| `gc_make_string_builder` | `(bytes: u32) -> u64` | Returns an empty builder with room for `bytes` bytes. |
| `gc_string_builder_add` | `(builder: u64, length: u32, added: u64) -> u64` | Appends character or string `added` to the first `length` bytes. Returns the builder that holds the result: `builder` or a new one. `-ERR_OUT_OF_BOUNDS` if `length` is past the builder's bytes or inside a character. |
| `gc_string_builder_length_after` | `(length: u32, added: u64) -> i32` | Returns `length` plus the UTF-8 bytes of `added`: the length after appending it. |
| `gc_string_builder_to_string` | `(builder: u64, length: u32) -> u64` | Returns the string of the first `length` bytes. Spends `length` work units. |
| `gc_make_string_buffer` | `(bytes: u32) -> u64` | Returns an empty buffer with room for `bytes` bytes. |
| `gc_string_buffer_add` | `(buffer: u64, added: u64) -> i32` | Appends character or string `added` in place. |
| `gc_string_buffer_len` | `(buffer: u64) -> i32` | Number of characters in the buffer. |
| `gc_string_buffer_to_string` | `(buffer: u64) -> u64` | Returns the string of the buffer's characters. Later appends do not change it. Spends work for every byte. |

### 5.20 Intrinsics

See Section 4.8.

| Function | Signature | Description |
| --- | --- | --- |
| `gc_intrinsic` | `(op: u32, count: u32) -> u64` | Runs intrinsic number `op` on the top `count` slots below `Window.sp`, deepest first, and lowers `sp` past them. |
| `gc_intrinsic_apply` | `(op: u32, count: u32) -> u64` | Runs intrinsic number `op` with `count - 1` leading arguments and a final proper list argument unpacked from the top `count` slots below `Window.sp`, lowering `sp` past them. |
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
