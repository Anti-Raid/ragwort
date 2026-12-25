# Collection and fuel

Part of the [`ragwort_wasm_gc` Wasm ABI](README.md). Section numbers are those of the index.

### 4.1 When objects move

The GC is a **moving** collector (nursery + old generation). Objects move only while no compiled code runs. A collection during a run (4.2) frees objects, but moves nothing.

These calls may move objects and stack segments:

- `gc_run_procedure`, `gc_run_coroutine`, `gc_run_coroutine_error`, `gc_run_close`, `gc_call`, `gc_load_module`: when they start, they do the collector's work that is due. If an argument moves, the code that they run gets the moved one.
- `gc_maybe_collect`: does the work that is due, and usually has nothing to do.
- `gc_collect`, `gc_collect_minor`, `gc_collect_slice`, `gc_collect_evacuating`, `gc_trim`.

While compiled code runs, for example inside a host call:

- the calls that run code or load a module move nothing;
- `gc_maybe_collect` does its work without moving anything;
- the other calls of the last group fail with `-ERR_BUSY`.

**Rule for a host:** after one of these calls, raw `Value` bits and addresses that it read before are stale. Read them again from:

- the current stack below `Window.sp` (4.4), or
- a root slot (4.11).

**Out of memory.** If live data nearly fills the arena also after a full collection, a run or a load fails with `ERR_OUT_OF_MEMORY` before it starts, and `gc_maybe_collect` returns `-ERR_OUT_OF_MEMORY`. The host drops some of its values and tries again.

### 4.2 Collections while code runs

A long run frees its garbage: any call that allocates may collect. So every object that the host or compiled code still needs at an allocating call must be in a root, in an object, or in a segment slot below `sp`, where the host keeps its own values too (4.4).

An allocating call checks whether the arena has allocated at least `1/8` of its limit since the last collection and whether the requested size would draw on the collector's reserve. If so, it runs a full collection that **moves nothing** before it allocates, then goes on. It keeps its own value arguments alive. Calls that only read never collect.

A call that runs out of memory in spite of that check runs the same collection and tries once more, so garbage alone does not make it fail. These calls fail without a second try:

- `gc_stack_grow` and the calls that change the running stack (calls through `Apply`, continuations, coroutines, winders and marks), which never collect;
- `gc_load_module`, which collects only between its own operations.

The host's calls collect the same way: it keeps the values that it holds on the current stack (4.4), so an allocation inside a host call may collect.

The caller promises that, at every allocating call, each value it still needs is in a root slot, in the active segment below `Window.sp` (which holds the host's values too, 4.4), or in an object that one of those reaches. A value held only in a Wasm local or global is freed, and its memory is reused. Compiled code keeps values in Wasm locals, so before each call that may collect it stores the live ones below `sp` (4.18). Raw bits stay valid after the call, because nothing moved.

### 4.3 Work / fuel metering (`ERR_OUT_OF_WORK`)

`gc_set_work(limit)` sets the shared `u64` work allowance (also readable via `gc_work_left()` and directly in linear memory at `gc_work_addr()`).

- Runtime operations whose cost scales with input size (vector/bytevector allocation & freeze, `gc_table_keys`, `gc_grow_roots`, `gc_grow_external_marks`, `gc_string_from_scratch`, `gch_strings_from_scratch`, `gch_shape_from_scratch`, `gc_intern_from_scratch`, intrinsics (`gc_i_<name>`) such as `equal?`, numeric tower & string/table ops) charge the same counter.
- The collection that a call runs for its second try (4.2) charges the bytes it traced.
- When the counter runs out, the call returns `ERR_OUT_OF_WORK` (leaving the counter at `0`).
- `gc_set_work(limit)` resets the counter for the next slice; if `gc_set_work` is never called, the arena starts with its default unlimited/initial allowance.
- Compiled code charges the same counter, and pauses at `Window.pause_at` instead of running it out (4.15). So the counter can stay the whole allowance of a run while `gc_set_pause` sets each slice, and a runtime operation fails only when the allowance itself runs out.

**Cancelling.** A host stops a run of compiled code at a pause: instead of `continue_run`, it calls `gc_unwind_run`, which drops the run's records. Compiled code pauses at least every slice of work that the host sets with `gc_set_pause`, so that is how long a cancel waits. A host can keep a flag that other threads set, look at it at each pause, and end the run with the `cancelled` fault. A cancelled run inside an export, such as a load's forms (4.20) or a callback (4.9), stops that export with `ERR_OUT_OF_WORK`, as the end of the allowance does; the host tells the two apart by its flag.
