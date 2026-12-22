# Steps, collection and fuel

Part of the [`ragwort_wasm_gc` Wasm ABI](README.md). Section numbers are those of the index.

### 4.1 Step lifecycle & GC

The GC is a **moving** collector (nursery + old generation). Any collection (`gc_collect`, `gc_collect_minor`, `gc_collect_slice`) can relocate live objects and invalidate raw `Value` bits held in Wasm locals or globals.

1. Call `gc_begin_step()` before running compiled Wasm.
2. While inside a step, raw `Value` bits remain valid because objects only move outside a step (`gc_collect*` and `gc_trim` return `-ERR_INVALID_ARG` if a step is active). A collection inside a step (4.2) can free objects, but it never moves them.
3. Save any live `Value`s across a step boundary in:
   - host root slots (4.11), or
   - the active coroutine's segmented stack below `Window.sp`.
4. Call `gc_end_step()`, then optionally `gc_collect()` / `gc_collect_minor()` / `gc_collect_slice(work)` / `gc_trim()`.
5. Call `gc_begin_step()` again and **re-read** roots and `Window` (because moving GC may have relocated segments and objects).

### 4.2 Collections inside a step

A long step frees its garbage: collections inside a step are always on. So every object that the host or compiled code still needs at an allocating call must be in a root, in an object, or in a segment slot below `sp`, where the host keeps its own values too (4.4).

An allocating call checks whether the arena has allocated at least `1/8` of its limit since the last collection and whether the requested size would draw on the collector's reserve. If so, it runs a full collection that **moves nothing** before it allocates, then goes on. It keeps its own value arguments alive. Calls that only read never collect.

A call that runs out of memory in spite of that check runs the same collection and tries once more, so garbage alone does not make it fail. These calls fail without a second try:

- a call that already asked the host to change an object (4.10), because the host would see the change twice;
- a call that already gave a host's handle to the object it makes (4.10); it checks for room before that;
- `gc_stack_grow` and the calls that change the running stack (calls through `Apply`, continuations, coroutines, winders and marks), which never collect;
- `gc_load_module`, which collects only between its own operations.

The host's calls collect the same way: it keeps the values that it holds inside a step on the current stack (4.4), so an allocation inside a host call may collect.

The caller promises that, at every allocating call, each value it still needs is in a root slot, in the active segment below `Window.sp` (which holds the host's values too, 4.4), or in an object that one of those reaches. A value held only in a Wasm local or global is freed, and its memory is reused. Compiled code keeps values in Wasm locals, so before each call that may collect it stores the live ones below `sp` (4.18). Raw bits stay valid after the call, because nothing moved.

### 4.3 Work / fuel metering (`ERR_OUT_OF_WORK`)

`gc_set_work(limit)` sets the shared `u64` work allowance (also readable via `gc_work_left()` and directly in linear memory at `gc_work_addr()`).

- Runtime operations whose cost scales with input size (vector/bytevector allocation & freeze, `gc_table_keys`, `gc_grow_roots`, `gc_string_from_scratch`, `gc_intern_from_scratch`, `gc_intrinsic` calls such as `equal?`, numeric tower & string/table ops) charge the same counter.
- The collection that a call runs for its second try (4.2) charges the bytes it traced.
- When the counter runs out, the call returns `ERR_OUT_OF_WORK` (leaving the counter at `0`).
- `gc_set_work(limit)` resets the counter for the next slice; if `gc_set_work` is never called, the arena starts with its default unlimited/initial allowance.
- Compiled code charges the same counter, and pauses at `Window.pause_at` instead of running it out (4.15). So the counter can stay the whole allowance of a run while `gc_set_pause` sets each slice, and a runtime operation fails only when the allowance itself runs out.

**Cancelling.** A host stops a run of compiled code at a pause: instead of `continue_run`, it calls `gc_unwind_run`, which drops the run's records. Compiled code pauses at least every slice of work that the host sets with `gc_set_pause`, so that is how long a cancel waits. `ragwort-wasm-host-old` does this when the token of `WasmRuntime::set_cancel_token` is cancelled, and ends the run with the `cancelled` fault, as the VM ends a run at its next slice. A cancelled run inside an export, such as a load's forms (4.20) or a callback (4.9), stops that export with `ERR_OUT_OF_WORK`, as the end of the allowance does; the host tells the two apart by its token.
