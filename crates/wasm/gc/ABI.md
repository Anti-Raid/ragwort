# `ragwort_wasm_gc` Wasm ABI

This document specifies the `extern "C"` ABI exported by `ragwort-wasm-gc` (`ragwort_wasm_gc.wasm`, built for `wasm32-unknown-unknown`).

The module is a standalone, single-threaded WebAssembly GC and runtime core. Compiled user Wasm modules (and the host) import its functions and share its exported linear `memory` to allocate, read, mutate, and collect Ragwort values.

---

## 1. Module Exports & Memory Model

| Export | Kind | Description |
| --- | --- | --- |
| `memory` | `Memory` | Shared linear memory containing the GC arena, scratch buffer, work counter, and coroutine stack `Window`. Its maximum is twice the region size (`RAGWORT_REGION_MB`, 64 by default) plus 5% for page records, plus `RAGWORT_WASM_HEAP_MB` (64 by default) of Rust heap: 199 MiB by default. A Rust allocation past it traps; an arena that does not fit fails with `ERR_OUT_OF_MEMORY`. |
| `gc_*` | `Func` | Runtime ABI functions documented in [Section 5](#5-exported-function-reference). |

- **Imports:** The runtime module imports one function, `ragwort.host_object` (4.10). A host must define it even if it keeps no tables or vectors, or the module does not instantiate. Compiled code imports `ragwort.host_call` (4.9).
- **Wasm baseline:**
  - Compiled code and hosts may rely on multi-value and tail calls (`return_call`, `return_call_indirect`) in every engine. Tail calls are required: there is no trampoline fallback. On wasmtime 51.0.1, Cranelift and Winch both pass a check of 10M mutual tail calls plus multi-value returns, on arm64 and x86-64.
  - The runtime module itself uses bulk memory, sign extension and non-trapping float-to-int conversions, beyond the MVP. It uses no reference types, multi-value, tail calls, SIMD or mutable-global imports (checked with `wasm-tools validate`).
  - An engine without all of these is not supported. Like the rest of this ABI, the baseline is unstable.
- **Single-threaded per instance:** All state lives in module-local statics/thread-locals (`wasm32-unknown-unknown`). Call `gc_init` before any other operation (except `gc_last_error`, `gc_object_tag`, `gc_kind_of`, `gc_reset`, `gc_work_addr`, `gc_stack_window`, `gc_layout_stamp`, `gc_layout_descriptor`, `gc_layout_descriptor_len`, `gc_intrinsic_index`, `gc_intrinsic_index_len`).
- **Shared memory addresses:**
  - `gc_heap_base() -> u32`: Byte offset of word `0` of the GC arena in `memory`. Word index `w` lives at `heap_base + w * 8`. Stable for the lifetime of an initialized arena until `gc_init` or `gc_reset`.
  - `gc_records_base() -> u32`: Byte offset of the page records, whose mark bits and cards tell compiled code when a store needs `gc_write_barrier`. Stable until `gc_init` or `gc_reset`. See 4.7.
  - `gc_marking_addr() -> u32`: Byte address of a `u64` that is 1 while a major collection marks, else 0. While it is 0, a store into a marked object whose card is already dirty needs no `gc_write_barrier`. Stable until `gc_init` or `gc_reset`. See 4.7.
  - `gc_layout_descriptor() -> u32`, `gc_layout_descriptor_len() -> u32`: Address and length of the layout descriptor, the facts compiled code reads memory by (see 4.6). The module also carries it as its `ragwort.layout` custom section. It does not depend on `gc_init`.
  - `gc_layout_stamp() -> u64`: FNV-1a hash of the descriptor's bytes. A compiled module built from another descriptor must not read objects directly. It does not depend on `gc_init`.
  - `gc_work_addr() -> u32`: Fixed byte address of the shared `u64` work-left counter (little-endian). Compiled code decrements this directly to share the allowance with runtime operations.
  - `gc_stack_window() -> u32`: Fixed byte address of the 16-byte `#[repr(C)]` coroutine stack `Window` (see [Section 4.4](#44-coroutine-segmented-stacks)).
  - `gc_root_window() -> u32`: Fixed byte address of the 8-byte `RootWindow`, which shows where the host root slots are (see [Section 4.11](#411-host-root-slots)). Stable until `gc_init` or `gc_reset`.
  - `gc_scratch_reserve(len) -> u32`: Byte address of a reusable host/Wasm scratch buffer for passing raw UTF-8 bytes into `gc_string_from_scratch` / `gc_intern_from_scratch`. Pointer may move on subsequent `gc_scratch_reserve` calls that grow the buffer.

---

## 2. Values & Error Conventions

### Value encoding (`u64`)

All Ragwort values cross the ABI as raw 64-bit `Value` bit patterns (`u64` / Wasm `i64`):

- Even bit patterns (LSB `0`) are fixnums.
- Object references have low tag `0b0001`, a 16-bit type tag, and a non-zero word index into the arena.
- **`ERROR_SENTINEL = 1` (`0x0000_0000_0000_0001`)**: Impossible `Value` bit pattern (object tag with word index `0`). Returned by `-> u64` functions on error.

In the tables below, every `u64` parameter is a value, except `gc_set_work`'s `limit` and the `handle` of `gc_make_external`, `gc_make_host_table` and `gc_make_host_vector`, which are plain numbers. `src/abi.rs` declares each export once, and a value parameter there has the kind `value`: a collection inside the call (4.2) keeps it alive.

### Return conventions

| Return type | Success | Failure |
| --- | --- | --- |
| `-> i32` | `0` (`OK`) or a non-negative integer / boolean (`0` or `1`) / enum tag | Negative error code (`-code`), and `gc_last_error()` is set to `code`. |
| `-> u64` | Valid `Value` bits (or count/handle) | `ERROR_SENTINEL` (`1`), and `gc_last_error()` is set to `code`. *(Exception: `gc_majors`, `gc_minors`, `gc_work_left`, `gc_dead_handle` return `0` when uninitialized/empty.)* |
| `-> u32` | Byte address or count | `0` if uninitialized (check `gc_last_error()`). |
| `-> f64` | Decoded float (`gc_as_flonum`) | `NaN` with `gc_last_error()` set to `ERR_TYPE` or `ERR_NOT_INITIALIZED` (a valid `NaN` flonum leaves `gc_last_error() == 0`). |

> **Note:** Tag query functions (`gc_object_tag`, `gc_tag_*`) return `-1` when the value is not an object or the type has not yet been registered in the arena. That `-1` is not an error; for `gc_tag_*` it leaves `gc_last_error() == 0`.

### Status codes

| Name | Value | Meaning |
| --- | --- | --- |
| `OK` | `0` | Success. |
| `ERR_NOT_INITIALIZED` | `1` | `gc_init` has not been called (or `gc_reset` was called). |
| `ERR_OUT_OF_MEMORY` | `2` | Arena memory limit reached. |
| `ERR_TYPE` | `3` | Wrong Ragwort value type for the operation. |
| `ERR_OUT_OF_BOUNDS` | `4` | Index or slice out of bounds, or length overflows `i32`. |
| `ERR_IMMUTABLE` | `5` | Attempted mutation of an immutable/frozen value or field. |
| `ERR_INVALID_ARG` | `6` | Invalid argument (e.g. invalid UTF-8, byte > 255, division by zero, already-consumed one-shot continuation, invalid step/coroutine state transition, invalid struct spec). |
| `ERR_NOT_FOUND` | `7` | Key not present in table (`gc_table_get`). |
| `ERR_OUT_OF_WORK` | `8` | Shared work/fuel allowance exhausted. |
| — | `9` | Reserved. The runtime uses it internally and never returns it. |

---

## 3. Object Identity & VM Compatibility

Boxes (`gc_make_box`), structs (`gc_make_struct_type`, `gc_make_struct`), and error conditions (`gc_make_error`) are the same `ragwort-common-core` object types used by the bytecode VM (`objects::Box`, `objects::Struct`, `objects::StructType`, `objects::Condition`). `gc_equal` uses `VmContent`, so structural equality matches the bytecode VM.

Wasm-specific runtime objects (`WasmClosure`, `WasmFrame`, `WasmWinder`, `WasmContinuation`, `WasmCoroutine`) are assigned type tags immediately after `ragwort_bytecode_core::objects::Vm`.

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

Call `gc_collect_inside_steps(1)` to let a long step free its garbage (`gc_init` and `gc_reset` turn it off).

When on, an allocating call checks whether the arena has allocated at least `1/8` of its limit since the last collection and whether the requested size would draw on the collector's reserve. If so, it runs a full collection that **moves nothing** before it allocates, then goes on. It keeps its own value arguments alive. Calls that only read never collect.

The caller promises that, at every allocating call, each value it still needs is in a root slot, in the active segment below `Window.sp`, or in an object that one of those reaches. A value held only in a Wasm local or global is freed, and its memory is reused. Compiled code therefore stores the live values of a frame into its slots and writes `Window.sp` before each call that may allocate. Raw bits stay valid after the call, because nothing moved.

### 4.3 Work / fuel metering (`ERR_OUT_OF_WORK`)

`gc_set_work(limit)` sets the shared `u64` work allowance (also readable via `gc_work_left()` and directly in linear memory at `gc_work_addr()`).

- Runtime operations whose cost scales with input size (vector/bytevector allocation & freeze, `gc_table_keys`, `gc_grow_roots`, `gc_string_from_scratch`, `gc_intern_from_scratch`, `gc_eqv`, `gc_equal`, numeric tower & string/table ops) charge the same counter.
- When the counter runs out, the call returns `ERR_OUT_OF_WORK` (leaving the counter at `0`).
- `gc_set_work(limit)` resets the counter for the next slice; if `gc_set_work` is never called, the arena starts with its default unlimited/initial allowance.

### 4.4 Coroutine segmented stacks

Coroutines run on Ragwort GC-managed `Segment`s exposed to compiled Wasm through a single 16-byte `#[repr(C)]` `Window` at `gc_stack_window()`:

| Byte offset | Field | Wasm type | Meaning |
| --- | --- | --- | --- |
| `+0` | `base` | `u32` | Linear-memory byte address of slot `0` of the active segment. |
| `+4` | `end` | `u32` | Byte address one past the last slot (`base + capacity * 8`). |
| `+8` | `sp` | `u32` | Current stack-top byte address (`base <= sp <= end`, 8-byte aligned). |
| `+12` | `frame` | `u32` | Byte offset from `base` of the innermost frame (`0` when empty). |

**Coroutine states:**

| Constant | Value | Meaning |
| --- | --- | --- |
| `CORO_NEW` | `0` | Created, never resumed yet. |
| `CORO_RUNNING` | `1` | Currently running (or on the active resume chain). |
| `CORO_SUSPENDED` | `2` | Yielded via `gc_coroutine_suspend`. |
| `CORO_DEAD` | `3` | Completed via `gc_coroutine_finish`. |

**Compiled-code contract:**
- Each slot is 8 bytes (`u64` `Value`). Push a frame by bumping `sp`; check `sp + needed > end` before writing and call `gc_stack_grow(slots)` if needed.
- Every word in `[base, sp)` **must** be either a valid Ragwort `Value` or an even `u64` (fixnum / non-pointer) so the GC can trace it safely.
- Store parent-frame links as **byte offsets from `base`**, never raw linear-memory addresses — both `gc_stack_grow` and moving GC relocate the segment.
- Before calling `gc_stack_grow`, `gc_coroutine_suspend`, `gc_coroutine_finish`, or `gc_end_step`, unwind Wasm frames and write the current top into `Window.sp`.
- With collections inside steps on, before any call that may allocate, store the frame's live values below `sp` and write `Window.sp` (see 4.2).
- After `gc_begin_step`, `gc_stack_grow`, `gc_coroutine_resume`, `gc_coroutine_suspend`, or `gc_coroutine_finish`, re-read `Window` because `base`/`end`/`sp`/`frame` may have changed.
- `gc_intrinsic` (4.8) and `ragwort.host_call` (4.9) take their arguments from the top of the segment and leave their results there. Both may grow the segment, so re-read `Window` after them too. Offsets from `base` stay valid.
- Main program starts with a 2048-slot segment. New coroutines default to 128 slots (`slots == 0`, minimum 8 slots).

### 4.5 Host external handles

`gc_make_external(kind_id, handle)` wraps a `(kind_id: u32, handle: u64)` pair in an `ExternalRef` with by-value equality (two externals with the same `kind_id` and `handle` are `equal?` and hash identically as table keys).

- **Do not use `0` as a handle**: `gc_dead_handle()` returns `0` to mean "queue empty".
- When the GC collects an unreachable external, its `handle` is pushed onto an internal FIFO queue. The host drains it after collections by calling `gc_dead_handle()` until it returns `0`. The handles of host tables and vectors (4.10) go on the same queue, so the host numbers them apart from these.
- `gc_reset()` clears the dead-handle queue.

### 4.6 Layout descriptor

Compiled code that reads objects without calling the runtime does so by the facts in the runtime's layout descriptor, not by constants of its own. A compiler reads the descriptor from the `ragwort.layout` custom section of the runtime module, or from memory at `gc_layout_descriptor()`; both hold the same bytes. It emits the facts as constants, so reading them costs nothing at run time. `ragwort_common_core::layout::Descriptor` reads and writes the format, and `ragwort-wasm-inline` builds fast paths from it.

**Format.** The magic `rgly`, then the format (`1`) and the entry count as little-endian `u32`s, then each entry as a little-endian `u32` key and `u64` value. Some keys repeat.

**Rules.**

1. A key's meaning never changes, and a retired key's number is never reused. A new meaning gets a new key, or a new value of a `kind` key (such as `Barrier`).
2. A compiler ignores keys it does not know.
3. A fast path is emitted only if every key it reads is present, valid, and of a kind the compiler knows. Otherwise the compiler emits the runtime call the fast path stands for, which gives the same result.
4. The value encoding and the kind numbers (keys 1 to 15) are not optional. A compiler refuses a runtime whose values for them differ from its own.

A compiled module embeds the stamp of the descriptor it was built from and compares it with `gc_layout_stamp()` before its first direct read. On a mismatch the module must be rebuilt from the new descriptor.

**Keys.** `ragwort_common_core::layout::Key` documents each one.

| Keys | Facts |
| --- | --- |
| 1-14 | Value encoding: tag mask, object tag, type shift and mask, index shift, fixnum and flonum masks, inline string and cursor tags, constant tag and shift, character bit, `#f`, and the bits in which the false values differ. |
| 15 | FNV-1a hash of the kind names in number order, each followed by a zero byte. Kind numbers are what `gc_kind_of` returns. |
| 32-34 | `Objects` (kind `1`: a header has its type in the low 16 bits and its item count from bit `LengthShift`; fields follow the header and items the fields), `IndexMask`, `LengthShift`. A reference's word index is `(value >> 32) & IndexMask`. |
| 64-69 | Object layouts of pairs, vectors, immutable vectors, boxes, struct instances and struct types: `number \| fields << 16 \| items << 32 \| first << 40 \| second << 48`, where `first` and `second` are the field numbers the key names (a pair's head and tail, a box's value, an instance's type). |
| 70-71 | Wasm runtime only. `FlatString`: the layout of a flat string, packed as above, whose `first` field packs its counts; its UTF-8 bytes are its items, packed little-endian. `FlatStringCounts`: `chars_bits \| unused_shift << 8`; the character count is the low `chars_bits` bits of the counts field, and the count of unused bytes in the last item is the 3 bits from `unused_shift`. The host reads strings in place by them (4.9). |
| 96-98 | Kind map, repeated entries: `class << 8 \| kind` for each immediate class, then runs `first << 8 \| kind` of type numbers and of constant ids. A run lasts until the next one starts. |
| 128-133 | `Barrier` (kind `1`, see 4.7), `PageShift`, `RecordWords`, `MarksOffset`, `CardsOffset`, `CardShift`. |
| 160 | `Intrinsics`: FNV-1a hash of the index of intrinsics (4.8), so the stamp changes when an operation is added, removed or moved. |

### 4.7 Inline write barrier

After compiled code writes a value into a slot of an object, it either calls `gc_write_barrier(owner, slot_offset, value)` or skips the call by the rules below. Skipping gives the same result as the call. The names are descriptor keys (4.6) of `Barrier` kind `1`; without them, every store calls `gc_write_barrier`. All words are little-endian `u64`, and `PAGE = 1 << PageShift`.

- `index = (owner >> 32) & IndexMask` is the owner's header word. The slot is word `index + slot_offset`: a field `f` is at `1 + f`, and item `i` of an object with `n` fields is at `1 + n + i`.
- Each page of `PAGE` words has a record of `RecordWords` words at `gc_records_base()`. The record of page `p` starts at byte `records_base + p * RecordWords * 8`.
- **Mark bit** of the owner: bit `index % 64` of record word `MarksOffset + (index % PAGE) / 64`, on page `index / PAGE`.
- **Card bit** of the slot: bit `(slot % PAGE) >> CardShift` of record word `CardsOffset`, on page `slot / PAGE`.
- **Marking flag:** the `u64` at `gc_marking_addr()` is 1 while a major collection marks and 0 otherwise.

The call may be skipped when:

1. the value is not an object (`value & TAG_MASK != OBJECT_TAG`);
2. the owner's mark bit is 0, because an unmarked owner is young and a collection traces it anyway; or
3. the marking flag is 0 and the slot's card bit is already 1.

Otherwise the call is needed: it sets the card bit and, while a major collection marks, marks the value. Compiled code only reads the records and the flag; it never writes them. Their addresses stay the same until `gc_init` or `gc_reset`, so code loads them once after either. `ragwort-wasm-inline` emits this sequence (`FastPaths::write_barrier`).

### 4.8 Intrinsics

The runtime runs the intrinsics of `ragwort-common-intrinsics` for compiled code. The VM runs the same intrinsics. Each has a number: its position in the `Intrinsic` enum.

**Call.** Compiled code stores the arguments in order at `Window.sp` (4.4), raises `sp` past them, and calls `gc_intrinsic(op, count)`, with no call for the stores. If `sp + count * 8 > end`, it calls `gc_stack_grow(count)` first and reads `Window` again. `op` is the intrinsic's number, from the index below. The call lowers `sp` by `count` whether it succeeds or fails, and the segment keeps the arguments through a collection in the call. `ragwort-wasm-inline` emits the sequence (`FastPaths::intrinsic_call`).

**Refusals.** Nothing runs when:

- fewer than `count` slots are in use below `sp`: `ERR_OUT_OF_BOUNDS`, and `sp` stays;
- the intrinsic does not exist: fault `malformed`;
- the arity refuses `count`: fault `arity`.

**Faults.** A failed operation returns `ERROR_SENTINEL` with its status in `gc_last_error`. `gc_last_fault()` returns its fault as an index into `ragwort_common_core::Fault::KINDS`, or `-1` when the call did not fail with a fault.

**Work.** The operation pays from the shared allowance (4.3): whole units of `PER_FUEL` as fuel, and the rest as work, as in a run of the VM. If the operation spends more than is left, its result stands and the allowance becomes `0`. An operation that runs out fails with `ERR_OUT_OF_WORK`.

**Collections.** With `gc_collect_inside_steps` on, the call asks for room for a small allocation before it runs, and collects first when the arena needs it. The operation itself never asks, so one call that allocates a lot can draw on the reserve; the next call asks for what it took.

**Index.** A compiler finds numbers in the index of intrinsics: the `ragwort.intrinsics` custom section of the runtime module, or the same bytes at `gc_intrinsic_index()`. `ragwort_common_intrinsics::IntrinsicIndex` reads and writes the format (format 3). It lists the intrinsics in the order of their numbers, with each one's name, encoded arity, traits, and the kind facts a compiler may use (`returns`, `makes`, `needs`, `test`). An arity of `Shape::EVEN` means an even count. Descriptor key `Intrinsics` (4.6) holds the index's hash.

### 4.9 Host calls

Compiled code calls a host call through one import, which the host defines (`ragwort-wasm-host`'s `HostDispatch`):

| Import | Signature | Description |
| --- | --- | --- |
| `ragwort.host_call` | `(index: i32, base: i32, count: i32) -> i32` | Runs host call `index` on the `count` arguments in slots `base..base + count` of the running segment, where slot `n` is at `Window.base + n * 8`. They must be the top slots: `base + count` slots are in use below `Window.sp`. Returns a status. |

Compiled code stores the arguments and raises `Window.sp` as for an intrinsic (4.8). The host reads them in memory and writes the reply there, with no export call: on success it writes its reply from slot `base` up and sets `Window.sp` past it. A reply takes up to two slots. If `base + 2` slots do not fit the segment, the host calls `gc_stack_grow` before the call runs, while the arguments are below `sp`, since growing may collect. So compiled code reads `Window` again after the call. Host calls are numbered across the host's libraries in order, as the compiler numbers them (`ragwort_common_front::Callable`):

| Status | Name | Slots from `base` |
| --- | --- | --- |
| `0` | `HOST_VALUE` | The value of the call. |
| `1` | `HOST_RAISE` | A value to raise at the call. |
| `2` | `HOST_CALL` | A procedure, then the list of its arguments: a tail call that replaces the host call. |
| `-1` | `HOST_FAULT` | Unchanged, and `sp` too. The host keeps the fault. |

A host call reads immediates from their bits, and flat strings, pairs and vectors in memory by the layout descriptor (4.6); without a layout key it calls the export instead. It makes its values with the exports below. It may spend work through the counter at `gc_work_addr()`. Nothing collects during the call, so the values it is given stay valid until it returns. A host yield fails with a fault: a coroutine switch unwinds the frames of compiled code (4.4), so it needs code that returns to the resume loop.

### 4.10 Host objects

A table or vector that the host keeps is an external table or vector of the arena, made by `gc_make_host_table(handle, shape, writable, bytes, limit)` or `gc_make_host_vector(handle, len, writable, bytes, limit)`. `handle` is the host's number for the object, `shape` a shape for position reads or `#f`, `writable` whether programs may change it, `len` the vector's length, which is read once, `bytes` what the arena counts for it, and `limit` its cache limit, `u32::MAX` for none. The runtime takes the handle: it reports it through `gc_dead_handle` when the table or vector is collected, or at once if making it fails, so the host never frees it itself.

The table and vector exports (`gc_table_len`, `gc_table_get`, `gc_table_has`, `gc_table_set`, `gc_table_delete`, `gc_table_keys`, `gc_vector_len`, `gc_vector_ref`, `gc_vector_set`) and the intrinsics work on them as on the VM's external tables. Nothing is copied when the object is made. The runtime caches each value it reads: the host sees a key, position or index once, until a program writes it or the cache limit pushes it out. Past `limit` plain values, each new one pushes out the oldest; `0` caches none. A miss is not cached. `has` and `len` ask the host each time. The key listing is cached until the next write. A set stores the written value in the cache, a delete drops it, and a clear drops everything. A nested table or vector is always cached and does not count against the limit, so later reads give the same object. A miss asks the host through one import:

| Import | Signature | Description |
| --- | --- | --- |
| `ragwort.host_object` | `(op: i32, handle: i64, exchange: i32) -> i64` | Runs operation `op` of the host object `handle`, with the exchange record at address `exchange`. Returns the answer, or a status code negated. |

The exchange record is 14 little-endian `u64` words. Words `0..4` are the key item, `4..8` the value item and `8..12` the result item. A key or value item is `[tag, bits, text address, text length]`; its text stays where the runtime keeps it, and the host reads it there. Words `12` and `13` are the address and capacity of the buffer that the host writes the result's text to. A result item is `[tag, bits, extra, text length]`.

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

The result buffer holds 256 bytes. When the result's text is longer, the host keeps it, and the runtime grows the buffer and asks again with `TAKE_TEXT`. An unknown handle answers `-ERR_TYPE`. A key or value that is not void, none, a boolean, a char, an integer, a real, a string or a symbol never reaches the host: a read answers absent and a write fails with `ERR_TYPE`, as does a value the host refuses.

The import runs inside the export's mutation. The export asks for room (4.2) before the access and never after it, so a collection never repeats a question to the host. Making a result spends the length of its text in work, and the arena counts the cache. A failed question fails the export with its status. The host must answer without calling back into the runtime.

### 4.11 Host root slots

The host keeps values across steps in root slots: a table of `u64` values outside the arena that the host reads and writes in memory, with no export call. `gc_root_window()` gives the address of a `RootWindow`:

| Byte offset | Field | Wasm type | Meaning |
| --- | --- | --- | --- |
| `+0` | `base` | `u32` | Byte address of slot `0`. Slot `n` is the little-endian `u64` at `base + n * 8`. |
| `+4` | `len` | `u32` | Number of slots. |

`gc_init(limit, roots)` starts with `roots` slots. `gc_grow_roots(len)` grows them to at least `len`, and at least twice as many as before; the new slots hold `()`. It moves the slots, so read `base` and `len` again after it. The window's own address stays until `gc_init` or `gc_reset`. The slots cost 8 bytes each of the arena's budget, so growing fails cleanly with `-ERR_OUT_OF_MEMORY`. It spends one unit of work per old slot.

A store into a slot needs no write barrier: every collection scans every slot, minor collections and the atomic phase of a major one alike, and an evacuation fixes them to where their values moved. So a value stored in a slot, at any time between export calls, lives until it is overwritten, and a slot read after a collection holds the value's new bits. `gc_get_root` and `gc_set_root` do the same reads and writes as exports.

---

## 5. Exported Function Reference

### 5.1 Lifecycle & Arena Statistics

| Function | Signature | Description |
| --- | --- | --- |
| `gc_init` | `(limit_bytes: u32, roots: u32) -> i32` | Initializes (or re-initializes, dropping the old arena first) the arena with `limit_bytes` memory budget and `roots` host root slots, which grow (4.11). Disables collection requests. Returns `OK`, `-ERR_INVALID_ARG`, or `-ERR_OUT_OF_MEMORY`. |
| `gc_heap_base` | `() -> u32` | Returns byte address of arena word `0` in `memory` (`0` if uninitialized). |
| `gc_records_base` | `() -> u32` | Returns the byte address of the page records in `memory` (`0` if uninitialized). |
| `gc_marking_addr` | `() -> u32` | Returns the byte address of the marking flag (`0` if uninitialized). |
| `gc_layout_descriptor` | `() -> u32` | Returns the byte address of the layout descriptor (Section 4.6). Works even if uninitialized. |
| `gc_layout_descriptor_len` | `() -> u32` | Returns the length in bytes of the layout descriptor. |
| `gc_layout_stamp` | `() -> u64` | Returns the FNV-1a hash of the layout descriptor's bytes (Section 4.6). |
| `gc_reset` | `()` | Drops the arena, clears scratch/dead-handle queue, and resets error and collection-request flags. |
| `gc_last_error` | `() -> u32` | Returns the status code (`0..=9`) of the most recent ABI call. |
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
| `gc_collect_minor` | `() -> i32` | Runs a minor (nursery) collection. Fails with `-ERR_INVALID_ARG` if a step is active. |
| `gc_collect_slice` | `(work: u32) -> i32` | Advances incremental marking by `work` units. Returns `1` if collection finished, `0` if more slices are needed, or negative error. Fails with `-ERR_INVALID_ARG` if a step is active. |
| `gc_trim` | `() -> i32` | Releases unused pages after collection. Fails with `-ERR_INVALID_ARG` if a step is active. |
| `gc_collect_inside_steps` | `(on: u32) -> i32` | Turns collections inside a step on (`on != 0`) or off (`on == 0`). See 4.2. |
| `gc_set_work` | `(limit: u64) -> i32` | Sets the shared work/fuel allowance to `limit`. |
| `gc_work_addr` | `() -> u32` | Fixed byte address of the `u64` work-left counter in linear memory. |
| `gc_work_left` | `() -> u64` | Reads remaining work units (`0` if uninitialized). |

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
| `gc_symbol_to_scratch` | `(sym: u64) -> i32` | Copies the UTF-8 bytes of the name of symbol `sym` to `scratch[..len]` and returns `len`, as `gc_string_to_scratch` does. Spends `len` work units (`ERR_TYPE` if `sym` is not a symbol). |

### 5.5 Write Barrier & Type Tags

| Function | Signature | Description |
| --- | --- | --- |
| `gc_write_barrier` | `(owner: u64, slot_offset: u32, value: u64) -> i32` | Applies the GC write barrier after compiled Wasm directly writes `value` to word `owner_index + slot_offset` in `owner`. Section 4.7 says when the call can be skipped. |
| `gc_object_tag` | `(bits: u64) -> i32` | Extracts the 16-bit type tag (`0..=65535`) from `bits`, or `-1` if `bits` is not an object reference. Works even if uninitialized. |
| `gc_kind_of` | `(bits: u64) -> i32` | Returns the number of the kind of `bits` (`type-of`). Reads only the bits, works even if uninitialized, and leaves `gc_last_error` alone. Compiled code calls it for a type test when the descriptor has no kind map. |
| `gc_tag_box` | `() -> i32` | Dynamic arena type tag for boxes (`objects::Box`), or `-1` if none allocated yet. |
| `gc_tag_closure` | `() -> i32` | Dynamic arena type tag for `WasmClosure`, or `-1`. |
| `gc_tag_struct` | `() -> i32` | Dynamic arena type tag for struct instances (`objects::Struct`), or `-1`. |
| `gc_tag_frame` | `() -> i32` | Dynamic arena type tag for `WasmFrame`, or `-1`. |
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
| `gc_closure_func` | `(cl: u64) -> i32` | Returns `func_idx` (or negative error). |
| `gc_closure_arity` | `(cl: u64) -> i32` | Returns encoded `arity` as `i32` (or negative error). |
| `gc_closure_len` | `(cl: u64) -> i32` | Number of upvalue slots. |
| `gc_closure_get` | `(cl: u64, index: u32) -> u64` | Reads upvalue `index`. |
| `gc_closure_set` | `(cl: u64, index: u32, val: u64) -> i32` | Writes `val` to upvalue `index`. |

### 5.13 Structs & Subtypes

Backed by `ragwort_common_core::structs::Structs`.

| Function | Signature | Description |
| --- | --- | --- |
| `gc_make_struct_type` | `(name: u64, parent: u64, fields: u64, field_flags: u64, flags: u64, owner: u64) -> u64` | Defines a `StructType`: `name` (symbol), `parent` (`StructType` or `#f`), `fields` (list of symbols), `field_flags` (list of fixnum `FieldFlags`), `flags` (fixnum `TypeFlags`), `owner` (value or `#f`). |
| `gc_struct_set_meta` | `(ty: u64, meta: u64) -> i32` | Attaches metadata table `meta` (freezes it in place) or `#f` for none. |
| `gc_make_struct` | `(ty: u64) -> u64` | Allocates an instance of `ty` with all fields initialized to `VOID` (fails with `ERR_INVALID_ARG` if `ty` is abstract). |
| `gc_struct_type` | `(inst: u64) -> u64` | Returns the `StructType` of `inst`. |
| `gc_struct_type_meta` | `(ty: u64) -> u64` | Returns the metadata table of `ty`, or `#f`. |
| `gc_struct_is` | `(inst: u64, ty: u64) -> i32` | Returns `1` if `inst` is an instance of `ty` or any subtype of `ty`, `0` otherwise (including when `inst` is not a struct). Fails with `-ERR_TYPE` if `ty` is not a `StructType`. |
| `gc_struct_ref` | `(inst: u64, index: u32) -> u64` | Reads field `index` of `inst`. |
| `gc_struct_set` | `(inst: u64, index: u32, val: u64) -> i32` | Writes `val` to mutable field `index` (`-ERR_IMMUTABLE` if the field is immutable). |
| `gc_struct_init_field` | `(inst: u64, index: u32, val: u64) -> i32` | Initializes field `index` during construction (bypasses immutability check). |

### 5.14 Direct+Resume Frames, Winders & Continuations

| Function | Signature | Description |
| --- | --- | --- |
| `gc_make_frame` | `(func_idx: u32, resume_pc: u32, parent: u64, marks: u64, locals: u32) -> u64` | Allocates a heap-materialized activation frame (`WasmFrame`) with `locals` slots initialized to `VOID`. |
| `gc_frame_func` | `(frame: u64) -> i32` | Returns `func_idx`. |
| `gc_frame_pc` | `(frame: u64) -> i32` | Returns `resume_pc`. |
| `gc_frame_parent` | `(frame: u64) -> u64` | Returns `parent` frame value. |
| `gc_frame_marks` | `(frame: u64) -> u64` | Returns continuation `marks` value. |
| `gc_frame_get` | `(frame: u64, index: u32) -> u64` | Reads local slot `index`. |
| `gc_frame_set` | `(frame: u64, index: u32, val: u64) -> i32` | Writes `val` to local slot `index`. |
| `gc_make_winder` | `(before: u64, after: u64, parent: u64) -> u64` | Allocates a `dynamic-wind` chain node (`WasmWinder`). |
| `gc_winder_before` | `(w: u64) -> u64` | Returns `before` thunk. |
| `gc_winder_after` | `(w: u64) -> u64` | Returns `after` thunk. |
| `gc_winder_parent` | `(w: u64) -> u64` | Returns enclosing winder. |
| `gc_make_continuation` | `(frame: u64, winders: u64, one_shot: u32) -> u64` | Allocates a captured continuation (`WasmContinuation`); `one_shot != 0` for `call/1cc`. |
| `gc_continuation_frame` | `(k: u64) -> u64` | Returns captured frame chain. |
| `gc_continuation_winders` | `(k: u64) -> u64` | Returns captured winder chain. |
| `gc_continuation_consume` | `(k: u64) -> i32` | Marks a one-shot continuation as used (no-op for multi-shot). Fails with `-ERR_INVALID_ARG` if already consumed. |

### 5.15 Coroutines & Segmented Stacks

See [Section 4.4](#44-coroutine-segmented-stacks) for `Window` layout and invariants.

| Function | Signature | Description |
| --- | --- | --- |
| `gc_stack_window` | `() -> u32` | Fixed byte address of the 16-byte `Window` struct in linear memory. |
| `gc_make_coroutine` | `(entry: u64, slots: u32) -> u64` | Allocates a `WasmCoroutine` in `CORO_NEW` state with entry closure `entry` and a stack segment of `slots` words (`0` → 128; minimum 8). |
| `gc_coroutine_state` | `(co: u64) -> i32` | Returns `CORO_NEW` (`0`), `CORO_RUNNING` (`1`), `CORO_SUSPENDED` (`2`), or `CORO_DEAD` (`3`). |
| `gc_coroutine_entry` | `(co: u64) -> u64` | Returns the coroutine's `entry` value. |
| `gc_coroutine_winders` | `(co: u64) -> u64` | Returns the coroutine's saved winder chain. |
| `gc_coroutine_set_winders` | `(co: u64, winders: u64) -> i32` | Updates the coroutine's saved winder chain. |
| `gc_coroutine_current` | `() -> u64` | Returns the currently running coroutine, or `#f` when running on the main stack. |
| `gc_coroutine_resume` | `(co: u64) -> i32` | Switches the active `Window` from the caller to `co` (must be `CORO_NEW` or `CORO_SUSPENDED`, else `-ERR_INVALID_ARG`). Marks `co` `CORO_RUNNING` and returns its previous state (`0` or `2`). |
| `gc_coroutine_suspend` | `(frame: u32) -> i32` | Suspends the current coroutine with innermost frame at byte offset `frame` from `base`, marks it `CORO_SUSPENDED`, and switches `Window` back to its resumer. Fails with `-ERR_INVALID_ARG` on main stack. |
| `gc_coroutine_finish` | `() -> i32` | Marks the current coroutine `CORO_DEAD` (clearing kept slots to `0`) and switches `Window` back to its resumer. Fails with `-ERR_INVALID_ARG` on main stack. |
| `gc_stack_grow` | `(slots: u32) -> i32` | Grows the active coroutine's segment so at least `slots` free words remain above `Window.sp` (at least doubling capacity), copies live words, and updates `Window`. Caller must unwind frames before calling and reload `Window` afterwards. |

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
| `gc_last_fault` | `() -> i32` | Fault of the last `gc_intrinsic` call as an index into `Fault::KINDS`, or `-1`. |
| `gc_intrinsic_index` | `() -> u32` | Returns the byte address of the index of intrinsics. Works even if uninitialized. |
| `gc_intrinsic_index_len` | `() -> u32` | Returns the length in bytes of the index of intrinsics. |
