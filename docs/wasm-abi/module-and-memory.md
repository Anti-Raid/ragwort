# Module exports and memory model

Part of the [`ragwort_wasm_gc` Wasm ABI](README.md). Section numbers are those of the index.

## 1. Module Exports & Memory Model

| Export | Kind | Description |
| --- | --- | --- |
| `memory` | `Memory` | Shared linear memory containing the GC arena, scratch buffer, work counter, and coroutine stack `Window`. Its maximum is twice the region size (`RAGWORT_REGION_MB`, 64 by default) plus 5% for page records, plus `RAGWORT_WASM_HEAP_MB` (64 by default) of Rust heap: 199 MiB by default. A Rust allocation past it traps; an arena that does not fit fails with `ERR_OUT_OF_MEMORY`. |
| `gc_*` | `Func` | Runtime ABI functions documented in [Section 5](exports.md#5-exported-function-reference). |

- **Imports:** The runtime module imports two functions, `ragwort.host_object` (4.10) and `ragwort.host_code` (4.19). A host must define both even if it keeps no tables or vectors and runs no compiled code from inside the runtime, or the module does not instantiate. Compiled code imports `ragwort.host_call` and one `ragwort.host` function per host call of fixed arity (4.9).
- **Wasm baseline:**
  - Compiled code and hosts may rely on multi-value and tail calls (`return_call`, `return_call_indirect`) in every engine. Tail calls are required: there is no trampoline fallback. On wasmtime 51.0.1, Cranelift and Winch both pass a check of 10M mutual tail calls plus multi-value returns, on arm64 and x86-64.
  - Engines must support fixed-width SIMD (`simd128`).
  - The runtime module itself uses bulk memory, sign extension and non-trapping float-to-int conversions, beyond the MVP. It uses no reference types, multi-value, tail calls, SIMD or mutable-global imports (checked with `wasm-tools validate`).
  - An engine without all of these is not supported. Like the rest of this ABI, the baseline is unstable.
- **Single-threaded per instance:** All state lives in module-local statics/thread-locals (`wasm32-unknown-unknown`). Call `gc_init` before any other operation (except `gc_last_error_addr`, `gc_reset`, `gc_work_addr`, `gc_stack_window`, `gc_layout_stamp`, `gc_support_module`, `gc_support_module_len`, `gc_hint_epoch_addr`, `gc_hint_cells`, `gc_host_text_addr`).
- **Memory growth in JavaScript:** Any export call may grow `memory`. The old `ArrayBuffer` is then detached, so a host in JavaScript makes its typed arrays and `DataView` again when `memory.buffer` is no longer the buffer they were made from. Addresses stay the same.
- **Shared memory addresses:**
  - `gc_heap_base() -> u32`: Byte offset of word `0` of the GC arena in `memory`. Word index `w` lives at `heap_base + w * 8`. Stable for the lifetime of an initialized arena until `gc_init` or `gc_reset`.
  - `gc_records_base() -> u32`: Byte offset of the page records, whose mark bits and cards tell compiled code when a store needs `gc_write_barrier`. Stable until `gc_init` or `gc_reset`. See 4.7.
  - `gc_marking_addr() -> u32`: Byte address of a `u64` that is 1 while a major collection marks, else 0. While it is 0, a store into a marked object whose card is already dirty needs no `gc_write_barrier`, and compiled code may bump-allocate inline. Stable until `gc_init` or `gc_reset`. See 4.7.
  - `gc_alloc_window() -> u32`: Byte address of the 12-byte `#[repr(C)]` bump-allocation window (`cursor`, `end`, `young`, three little-endian `u32`s at `ALLOC_CURSOR`, `ALLOC_END`, `ALLOC_YOUNG`). Stable until `gc_init` or `gc_reset`. See 4.7.
  - `gc_last_error_addr() -> u32`: Fixed byte address of the last-error word, the little-endian `i32` status of the last export call (see section 2). It does not depend on `gc_init`.
  - `gc_layout_stamp() -> u64`: The stamp of the layout constants that the runtime was built with (see 4.6). It does not depend on `gc_init`.
  - `gc_work_addr() -> u32`: Fixed byte address of the shared `u64` work-left counter (little-endian). Compiled code decrements this directly to share the allowance with runtime operations.
  - `gc_stack_window() -> u32`: Fixed byte address of the 56-byte `#[repr(C)]` coroutine stack `Window` (see [Section 4.4](coroutines-records-and-calls.md#44-coroutine-segmented-stacks)).
  - `gc_root_window() -> u32`: Fixed byte address of the 8-byte `RootWindow`, which shows where the host root slots are (see [Section 4.11](host-calls-objects-scope-and-direct-reads.md#411-host-root-slots)). Stable until `gc_init` or `gc_reset`.
  - `gc_external_marks() -> u32`: Fixed byte address of the 12-byte record `external_marks`, which shows where the bits of the host's externals are (see [Section 4.5](host-calls-objects-scope-and-direct-reads.md#45-externals)). Stable until `gc_init` or `gc_reset`.
  - `gc_scratch_window() -> u32`: Fixed byte address of the 8-byte record `scratch`, which shows where the scratch buffer is and how long it is (see [Section 5.4](exports.md#54-scratch-buffer)). Stable until `gc_init` or `gc_reset`.
  - `gc_scratch_reserve(len) -> u32`: Byte address of a reusable host/Wasm scratch buffer for passing raw UTF-8 bytes into `gc_string_from_scratch` / `gc_intern_from_scratch`. Pointer may move on subsequent `gc_scratch_reserve` calls that grow the buffer.
