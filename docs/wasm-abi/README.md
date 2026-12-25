# `ragwort_wasm_gc` Wasm ABI

This document specifies the `extern "C"` ABI exported by `ragwort-wasm-gc` (`ragwort_wasm_gc.wasm`, built for `wasm32-unknown-unknown`).

The module is a standalone, single-threaded WebAssembly GC and runtime core. Compiled user Wasm modules (and the host) import its functions and share its exported linear `memory` to allocate, read, mutate, and collect Ragwort values.

The ABI is split into one file per part of the system. Each section keeps its number, so a reference such as
"section 4.15" finds its text through the table below.

| File | Sections | What it covers |
| --- | --- | --- |
| [Module exports and memory model](module-and-memory.md) | 1 | The exports, the Wasm baseline, and the fixed addresses in `memory`. |
| [Values, errors and object identity](values-and-errors.md) | 2, 3 | Value encoding, return conventions, status codes, and the objects shared with the bytecode VM. |
| [Collection and fuel](collection-and-fuel.md) | 4.1–4.3 | When objects move, collections while code runs, and the work allowance. |
| [Layout facts, the write barrier and inline reads](layout-barrier-and-inline-reads.md) | 4.6, 4.7, 4.12, 4.22 | The layout constants and stamp, the inline write barrier, and inline reads of tables and strings. |
| [Coroutines, records and calls](coroutines-records-and-calls.md) | 4.4, 4.8, 4.15–4.17 | Segmented stacks, intrinsic calls, continuation records and the calling convention, arguments, and closing coroutines. |
| [Host calls, externals, the scope and direct reads](host-calls-objects-scope-and-direct-reads.md) | 4.5, 4.9–4.11, 4.13, 4.14 | Externals, host calls, root slots, and host direct reads. 4.10 only says what replaces host objects, and 4.13 only points to 4.4. |
| [Compiled programs and loading](compiled-programs-and-loading.md) | 4.18–4.21, 4.23 | Compiled programs, compiled code inside an export, loading source in the runtime, source places, and freeing programs. |
| [Export reference](exports.md) | 5.1–5.21 | Every export, by group. |
| [Intrinsics](intrinsics.md) | — | The export of every intrinsic, with the arguments that it takes. |

Reading order: the module and memory model, then values and errors, then collection and fuel. A host that
runs no compiled code needs those, the export reference and the direct reads (4.14). Compiled code adds the layout facts, then coroutines, records and
calls, then compiled programs and loading. A host with host calls or externals adds that file.

Every layout fact and the stamp are in `assets/ragwort_wasm_gc.layout.json` (section 4.6, in
[Layout facts, the write barrier and inline reads](layout-barrier-and-inline-reads.md)).

## Host conformance

What a host must do, and what it may do for speed. Every fact comes from `assets/ragwort_wasm_gc.layout.json` (4.6). Reading `memory` by those facts is a normal part of the ABI for any host, one in JavaScript included: some reads, such as the kind of a value, have no export.

**Required of every host:**

- the imports: `ragwort.host_code` for the runtime (4.19); `ragwort.host_call` for compiled code (4.9); and, if a module imports `ragwort.host` / `<name>`, that import. A module decides which imports it uses, and an instance needs every one. A JavaScript host can define the typed imports generically, one function per host-call name in the import object: its `i64` parameters arrive as `BigInt`, and it returns its three results as an array, which the JS API takes for multi-value. That costs a `BigInt` per argument and an array per call. A later compile option could emit only `ragwort.host_call`, whose arguments are on the segment and read as two `u32` halves without `BigInt`; it is not built.
- the exports that it needs (section 5), the statuses and the last-error word (section 2);
- the stack window: arguments at `Window.sp`, and segments that move when they grow (4.4, 4.8, 4.9);
- the root window, for values kept from one run to the next (4.11);
- the current stack and its rules (4.2, 4.4): there is always a current stack, and outside any coroutine it is the main stack. Any allocating call may collect, so every object that the host holds is on the current stack below `sp`, or in a root slot, at each export call. After a call that may move objects (4.1), the host reads its values again from there. Compiled code keeps its live values below `sp` at each call that may collect (4.18).
- entering and driving compiled code (4.15): one shared `funcref` table, imported by every module as `env.table` with its own `env.table_base`; the support module, whose bytes the runtime gives (`gc_support_module`), instantiated first and its `init` called; runs entered through its `enter_n` exports; and the loop over a run's result:
  - a value: the run returned it;
  - `ERROR_SENTINEL` with `STATUS_PAUSED`: compiled code paused at a charge. The host calls `gc_maybe_collect`, sets the next slice with `gc_set_pause`, and calls `continue_run`. A host that wants the run to end instead calls `gc_unwind_run`;
  - `ERROR_SENTINEL` with `STATUS_RAISED`: a raise found no guard. The run's records are gone, and the raised value is at `Window.value` until the next control call;
  - `ERROR_SENTINEL` with any other status: a fatal fault. The host calls `gc_unwind_run` before it enters again.
  - an engine trap, such as a fuel or epoch limit of the engine: the trap may have stopped compiled code or the runtime part way, with its state half changed, and the host cannot tell. The host makes no more calls of that instance, not even `gc_unwind_run`, and starts a new one. The same holds for a trap of any export call, inside a run or not. `ragwort-wasm-wasmtime` records the first trap and refuses every call after it, so a Rust host needs no check of its own.
- loading compiled code (4.18–4.20): the host compiles nothing. It loads source through `gc_load_module` (4.20), which needs `ragwort.host_code`, and runs the procedure that it returns with `gc_run_procedure` or, on a coroutine, `gc_run_coroutine` (4.19). Such a host declares its host calls first with `gc_set_hosts` (4.9), so that the source can call them by name. Its forms share a few modules, which the host links once each and numbers with `gc_program_linked` (4.20).
- callbacks, for a host whose host calls call procedures (4.9): running the procedure in a coroutine above the host's values, calling `gc_maybe_collect` at its pauses, and refusing nesting deeper than a limit of its own.

**Optional speedups**, each with the exports that give the same answer:

| Speedup | Section | Export equivalent |
| --- | --- | --- |
| Host direct reads that have an export | 4.14 | `gc_car`, `gc_cdr`, `gc_vector_len`, `gc_vector_ref`, `gc_string_len`, `gc_string_byte_len`, `gc_string_to_scratch`, `gc_flonum` (for an inline flonum), `gc_as_flonum`, `gc_table_get` |
| Lazy stack writes | 4.4 | Writing each value to the current stack when the host gets it |
| Lazy stack drops | 4.4 | Lowering `sp` when the host drops values |
| Inline table-read cells, for compiled code | 4.12 | `gc_table_get` |
| Barrier fast path | 4.7 | `gc_write_barrier` |
| Records and windows written in place, for compiled code | 4.15 | None: the convention is the protocol. The control exports are the normative part, and every window field and record word is a layout fact |
| Not built: host direct writes, inline allocation | — | The allocating and storing exports |
