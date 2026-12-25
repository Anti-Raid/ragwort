# Coroutines, records and calls

Part of the [`ragwort_wasm_gc` Wasm ABI](README.md). Section numbers are those of the index.

### 4.4 Coroutine segmented stacks

Coroutines run on Ragwort GC-managed `Segment`s exposed to compiled Wasm through a single 64-byte `#[repr(C)]` `Window` at `gc_stack_window()`:

| Byte offset | Field | Wasm type | Meaning |
| --- | --- | --- | --- |
| `+0` | `base` | `u32` | Linear-memory byte address of slot `0` of the active segment. |
| `+4` | `end` | `u32` | Byte address one past the last slot (`base + capacity * 8`). |
| `+8` | `sp` | `u32` | Current stack-top byte address (`base <= sp <= end`, 8-byte aligned). |
| `+12` | `frame` | `u32` | Byte offset from `base` of the top continuation record (4.15). |
| `+16` | `marks` | `u64` value | The running program's continuation marks: a list of `(key . value)` pairs, innermost first. |
| `+24` | `winders` | `u64` value | The running program's winders: a chain of `WasmWinder`s, innermost first, or `()`. |
| `+32` | `count` | `u64` | How many values go with a returned `VALUES`. They are on the stack (4.15, Values). |
| `+40` | `value` | `u64` value | The value that a control call leaves for compiled code to return into the record whose offset it returns. |
| `+48` | `pause_at` | `u64` | Compiled code pauses at a charge that would leave less work than this (4.15). |
| `+56` | `delimiter` | `u32` | Byte offset from `base` of the delimiter, the record where a capture stops (4.15). Bit `record.delimiter_linked` (2) says that a link record lies right above it. |

Compiled code writes the three values with no barrier: the runtime keeps them in root slots during a collection. A switch saves and restores `frame`, `marks`, `winders` and `delimiter` for each coroutine.

**Coroutine states:**

| Constant | Value | Meaning |
| --- | --- | --- |
| `CORO_NEW` | `0` | Created, never resumed yet. |
| `CORO_RUNNING` | `1` | Currently running (or on the active resume chain). |
| `CORO_SUSPENDED` | `2` | Yielded via `gc_coroutine_suspend`. |
| `CORO_DEAD` | `3` | Its body returned normally (or was stopped by a fatal status). |
| `CORO_FAILED` | `4` | An uncaught raise left it. |
| `CORO_CLOSING` | `5` | Closing: it runs its `after` thunks (4.17). |
| `CORO_WAITING` | `6` | Waits with its chain for the host, after a host yield (4.17). |

The state is the field `wasm_coroutine.state` of the coroutine object, and the layout JSON (4.6) has the values as `coroutine_state.<name>`, such as `coroutine_state.suspended`.

**Compiled-code contract:**
- Each slot is 8 bytes (`u64` `Value`). Check `sp + needed > end` before writing and call `gc_stack_grow(slots)` if needed. `gc_stack_grow` never collects, so values held in Wasm locals survive it.
- Every word in `[base, sp)` **must** be either a valid Ragwort `Value` or an even `u64` (fixnum / non-pointer) so the GC can trace it safely. A record's header words are even (4.15).
- Store record links as **byte offsets from `base`**, never raw linear-memory addresses: both `gc_stack_grow` and moving GC relocate the segment.
- Before a call that may move objects (4.1), `Window.sp` is current.
- Before any call that may allocate, store the live values below `sp` and write `Window.sp`: the call may collect (see 4.2).
- Re-read `base` and `end` after a call that may move objects (4.1), `gc_stack_grow`, every control call (4.15), every `gc_i_<name>` and `ragwort.host_call`: the segment may have moved or switched. Offsets from `base` stay valid.
- `gc_i_<name>` (4.8) and `ragwort.host_call` (4.9) take their arguments from the top of the segment and leave their results there.
- Main program starts with a 2048-slot segment. New coroutines default to 32 slots (`slots == 0`, minimum 8 slots). A coroutine that has ended has no segment: its field `wasm_coroutine.segment` is `#f`.

**Host values.** There is always a current stack: the running coroutine's segment, or the main stack when no coroutine runs. The window shows it. The host keeps the values that it holds on it, as Lua and Luau keep a C function's values on the current thread's stack:

- To keep a value, the host writes it at `sp` and raises `sp` past it, calling `gc_stack_grow(slots)` first if it would pass `end`. A value that is not an object (its tag is not `OBJECT_TAG`) needs no slot. Every collection keeps every slot below `sp` (4.2), and one that moves objects writes the new bits there.
- To drop values, it lowers `sp` by as many slots, last kept first. Values are dropped in the order opposite to the one they were kept in.
- A host call (4.9) keeps its values above the `sp` that compiled code left, and lowers `sp` back to it before it returns, so compiled code finds `sp` where it left it. One that asks for a call (`HOST_TAIL_CALL`) leaves the procedure and the arguments there, and one that yields leaves the yielded values.
- A run that the host starts goes on above the values that the host held before it: its entry record and frames are above them, and a capture stops at the innermost entry or start record (4.15), so no continuation holds a host value. When the run ends, its frames are gone and the host's values are on top again.
- The values that the host held before a run stay below the run's frames until it ends.
- The values stay until the host drops them. `ragwort` drops what is left each time that the embedder asks for a new `Host`.

**Lazy writes (optional).** Only an export call collects, so a value needs its slot only from the host's next export call on. So a host may keep the values of a host call in a list of its own and write them, and `sp`, right before each export call; a call that makes no export call then writes nothing. Outside a host call it must write each value at once, since compiled code may run next. A host may also write each value when it gets it, as `ragwort::host` does.

**Lazy drops (optional).** Dropping values may wait too: slots above the values still held but below `sp` only keep their values a little longer. So a host may drop by counting, and write nothing until the next write of values, which reuses the slots, or until code that reads `sp` comes next: the compiled code that a host call returns to, a run that the host starts, and the export that a `ragwort.host_link` call returns to (4.19). Then it must lower `sp` past them.

### 4.8 Intrinsics

The runtime runs the intrinsics of `ragwort-common-intrinsics` for compiled code. Each has an export of its own, `gc_i_<name>(count) -> value`, where `<name>` is its Scheme name: `gc_i_quotient`, `gc_i_string-append`, `gc_i_table-set!`. [Intrinsics](intrinsics.md) lists them.

**Call.** Compiled code stores the arguments in order at `Window.sp` (4.4), raises `sp` past them, and calls `gc_i_<name>(count)`, with no call for the stores. If `sp + count * 8 > end`, it calls `gc_stack_grow(count)` first and reads `Window` again. The call lowers `sp` by `count` whether it succeeds or fails, and the segment keeps the arguments through a collection in the call. `ragwort-wasm-inline` emits the sequence (`FastPaths::intrinsic_call`).

**Refusals.** Nothing runs when:

- fewer than `count` slots are in use below `sp`: `ERR_OUT_OF_BOUNDS`, and `sp` stays;
- the arity refuses `count`: fault `arity`.

**Faults.** A failed operation returns `ERROR_SENTINEL` with its status in the last-error word. If `gc_stack_grow` fails, `FastPaths::intrinsic_call` returns `ERROR_SENTINEL`, and the word holds the status of the growth. `gc_last_fault()` returns its fault as an index into `ragwort_common_core::Fault::KINDS`, or `-1` when the call did not fail with a fault.

**Work.** The operation pays from the shared allowance (4.3): whole units of `PER_FUEL` as fuel, and the rest as work, as in a run of the VM. If the operation spends more than is left, its result stands and the allowance becomes `0`. An operation that runs out fails with `ERR_OUT_OF_WORK`.

**Collections.** The call asks for room for a small allocation before it runs, and collects first when the arena needs it. The operation itself never asks, so one call that allocates a lot can draw on the reserve; the next call asks for what it took.

**Imports.** A module imports only the intrinsics that it calls, so no call goes through a number or a table. A module that names an intrinsic the runtime lacks does not link.

**Arities.** The layout JSON (4.6) gives the arity of each intrinsic: `intrinsic.<name>.args_min` and `intrinsic.<name>.args_max` (`-1` for no maximum), and `intrinsic.<name>.args_even` (`1`) if the count must be even. The layout stamp covers them.

### 4.15 Continuation records and the calling convention

Compiled code keeps its continuation in **records** on the running segment, not on the Wasm stack. A call that may switch, capture, raise, pause or set a mark is a **continuation call**: the caller writes a record of its live values at `sp` and makes a tail call. A return is a tail call into the function that the top record names. So the Wasm stack never grows with the depth of the program, and a switch or a capture costs the same at any depth. `ragwort-compiler` emits every sequence below (`Convention`) and the support module. Every name in this section is a fact of the layout JSON (4.6).

**Record layout.** A record starts at an 8-byte-aligned offset `R` from `base` and holds `record.header_slots` (3) header words, then its values from slot `record.header_slots`:

| Word | Contents |
| --- | --- |
| `record.link` (`+0`) | `parent \| marked \| resume << record.resume_shift`. `parent` (masked by `record.parent_mask`) is the offset of the record below; `marked` is `record.marked` (2); `resume` is the funcref-table index of the record's resume function. |
| `record.size` (`+8`) | `slots << record.slots_shift \| kind << record.kind_shift`: the record's slots, header included, and its kind (`record_kind.call` 0, `record_kind.entry` 1, `record_kind.start` 2, `record_kind.host_entry` 3, `record_kind.form` 4, `record_kind.link` 5). |
| `record.marks` (`+16`) | The marks that a return into the record restores. Read only when `marked` is set. |

**Tail calls.** Bit `record.tail` (4) of a link word says that calls in tail position replaced frames above the record. Compiled
code sets it on the top record (`Window.frame`) before each tail call of a procedure, a host call, `apply`, `with-mark` or a
continuation request; a record that a call writes starts without it. Tracebacks and `debug-info` show a gap there (4.21). The bit
lies below the parent offset and above the fixnum bit, so a collection still reads the word as a fixnum.

Both header words are even, so a collection reads them as fixnums. The window's `frame` is the offset of the top record. Every record below `frame` is reachable by following `parent`. 

**Delimiter.** Captures and throws stop at the **delimiter**: the record of the running form of a load (4.20), the run's entry record or the running coroutine's start record, whichever is innermost. `Window.delimiter` holds its offset, so no search is needed. Code that writes an entry or a form record saves the window's `delimiter` in it (`record.entry_delimiter`, `record.form_delimiter`), stores the new record's offset in the window, and restores the saved word when the record returns. A start record lies at offset `0` and saves nothing. A raise and a traceback go on below a form record, down to the entry or start record.

**Function types.** A procedure of `n` arguments has type `(this: i64, args: i64 × n) -> i64`, for `n` up to `params_max` (6); a call of more arguments goes through `Apply` (4.16). A resume function has type `(record: i32, value: i64) -> i64`. Every function that a record or a closure names is in the shared table.

**Shared table.** The runtime exports its function table as `__indirect_function_table`, so that it can call compiled code. Every other module imports that table as `env.table`, and the `i32` global `env.table_base`, the index of its first function. The runtime's own functions take the slots that the table has at first, so the host grows the table and gives out the slots above them. An active element segment at `table_base` places its functions. The host instantiates the support module first, from the `gc_support_module_len()` bytes at `gc_support_module()`, with its functions in the `support.count` slots from its `table_base`, and calls its `init`, which loads the runtime's addresses and calls `gc_set_support(table_base)`; the runtime then writes records that return into the support functions at `table_base + support.<name>`. Each compiled module's own `init` loads its addresses and registers its guards.

**Continuation call.** If `sp + slots * 8 > end`, call `gc_stack_grow(slots)` (a failure returns `ERROR_SENTINEL`). Write the record at `sp` with `parent = frame`, set `frame = sp - base` and `sp += slots * 8`, then `return_call` the callee. A **native call**, a plain Wasm `call`, writes nothing; it is only for callees that never switch, capture, pause or set a mark. A native callee that raises returns `ERROR_SENTINEL` instead, and its caller raises in its own place (4.18).

**Return.** To return `v`: read the record `R = frame`, set `frame = parent`, and when `marked` is set copy `record.marks` to `Window.marks`; then `return_call_indirect` the record's resume function with `(R, v)`. The **resume function** reads its values from the record, then lowers `sp` to `base + R`. It must lower `sp` before it writes a record or makes a control call; until then the record stays below `sp`, so a collection inside the step keeps its values.

**Control calls.** `gc_coroutine_resume`, `gc_coroutine_suspend`, `gc_coroutine_finish`, `gc_throw`, `gc_raise`, `gc_raise_again`, `gc_raise_fault` and `gc_jump` return the offset of a record that they made the top record, with the value to deliver at `Window.value`. Compiled code returns that value into the record, as for an ordinary return. A Scheme error inside the call, such as resuming a dead coroutine, becomes a raise, so the record is then a guard's. A negative result is a fatal status: compiled code returns `ERROR_SENTINEL`, and the runtime ends the run.

**Entry.** The runtime enters compiled code through functions of the support module in the table, all `(a: i64, b: i64) -> i64`: `support.enter_apply`, `enter_resume`, `enter_raise_in` and `enter_close`. Each writes an entry record of kind `entry` or `host_entry` (`record.entry_slots`; slot `record.entry_winders` holds `Window.winders`, slot `record.entry_delimiter` holds `Window.delimiter`), marked with the current marks, whose resume is `ReturnToHost`; makes it the delimiter; sets `marks` and `winders` to `()`; and starts the code. `ReturnToHost` restores the winders and the delimiter, lowers `sp` and returns the value to the runtime. A run inside a host call nests: its entry record sits above the outer run's records.

**Coroutines.** `gc_make_coroutine(body, slots)` writes a start record (`record.start_slots`, the body at slot `record.start_body`) at offset `0` of the new segment, whose resume is `Start`. The first resume moves the body there from the field `proc`, since a collection before it may move the body, and returns its value into it: `Start` rewrites the record's resume to `Finish`, keeps the record, and calls the body with the value. When the body returns, `Finish` calls `gc_coroutine_finish` with the value. `gc_coroutine_resume(co, v)`, `gc_coroutine_suspend(v)` and `gc_coroutine_finish(v)` save the leaving program's `sp`, `frame`, marks, winders and delimiter, show the other's, and return its `frame` with `v` at `Window.value`. A resume of a coroutine that is running or dead raises `not-pending`; a suspend in the main program raises `no-coroutine`.

**Captures.** `gc_capture(kind)` makes a continuation of the code that returns into the top record, which the caller wrote first; the caller then calls the procedure with it as a tail call. The call never collects. It may move the top record away, lower `sp` and change the segment, so the caller takes the procedure from a Wasm local.

| `continuation_kind` | Scheme | What `gc_capture` does |
| --- | --- | --- |
| `full` (0) | `call/cc` | Makes a continuation that holds the records above the delimiter, the marks and the winders. |
| `escape` (1) | `call/ec` | Copies nothing, and writes an escape record (`record.escape_slots`, the continuation at `record.escape_continuation`) whose resume, `EscapeExit`, marks the continuation used when `call/ec` returns. |

`gc_throw(k, v)` runs the winders between here and `k`, then:

- for `full`, replaces the records above the **running** program's delimiter with those of `k`, shows `k`'s marks, and returns `v` into `k`'s top record. A continuation captured in coroutine A and thrown while coroutine B (or the main program) runs replaces B's records up to B's base: it does not switch to A, and A stays as it was. When `k`'s records have all returned, the last one returns into B's start record, which finishes B with the value, into the run's entry record, which returns it to the host, or into a form record, which goes on with the next form. The bytecode VM does the same (its `go_to` clears the current task's chain to its base and installs the continuation there);
- for `escape`, looks for its escape record from the top record down to the entry or start record, for one unit of work a record, cuts the stack to it, and returns `v` into it. If there is none, `call/ec` has returned.

**Records in a continuation.** A capture costs the same at any depth, because records are not copied again and again:

- Up to 32 slots of records are copied into the continuation, and stay on the stack too.
- More slots **move** into the continuation, and a **link record** takes their place right above the delimiter. The next capture takes only the records above the link, and its continuation points to the earlier one (`WasmContinuation.next`) for the rest.
- If there are over 512 slots more to move than there are below them, the continuation takes over the whole segment (its `kind` is then `continuation_kind.segment`, which `gc_capture` does not take). The program goes on in a new, small segment, which gets a copy of the slots below the moved records.

A link record is of kind `link` and has `record.link_slots` slots:

| Slot | Contents |
| --- | --- |
| `record.link_continuation` | The continuation that holds the records. |
| `record.link_at` | The byte offset of the record that the link stands for. Records in a continuation keep the offsets that they had on their segment. |
| `record.link_run` | How many bytes of records the next return through the link may copy back. |

The resume of a link record is `Underflow`. A return into it calls `gc_underflow(record)`, which copies the record that the link stands for back above the delimiter, along with as many below it as the link allows, and puts a new link below them for the rest. The first return copies one record, and each one after it up to twice as much, up to 2 KB. So a return costs little, however many records are left, and a continuation can be thrown any number of times. `gc_throw` puts back the top record in the same way.

A raise, a traceback and an escape follow a link to the records behind it. Compiled code never reads a record other than its own, so only the runtime knows about links. If a program has returned through most of a continuation's records, the next capture copies the rest to a smaller one, so the others can be freed.

An escape continuation that was used or whose `call/ec` returned, and a throw to something that is no procedure raise (`continuation-used`, `not-procedure`). With `v` `VALUES`, the values on top of the stack go along: a throw cuts the stack, so it carries them in a list and pushes them again where it lands. A continuation called with one argument throws it; called with none or several, it throws them as `VALUES` through `Apply`, so `(k 1 2)` delivers two values, as in the VM. There are no prompts: a continuation is delimited only by its form, its run or its coroutine.

**Winders.** `Window.winders` is the running program's chain: either linked `WasmWinder` nodes or a Scheme list of `(WasmWinder . parent)` pairs (as `prelude/dynamic-wind.rg` builds with `make-winder` and `cons`). `gc_set_winders(winders)` validates the chain and installs it in `Window.winders`. A jump (a throw or a raise) runs the thunks between the current chain and the target's: the `after`s of the winders that the target lacks, innermost first, then the `before`s of the winders that the current chain lacks, outermost first. Each thunk runs on top of the stack, with the winders outside its winder: the runtime writes a wind record (`record.wind_slots`: the jump at `record.wind_jump`, the winders after the thunk at `record.wind_winders`), and above it an apply record (`record.apply_slots`: the thunk at `record.apply_procedure`, the arguments at `record.apply_arguments`), and returns the apply record's offset. `Apply` calls the thunk; when it returns into the wind record, `Wind` sets the winders and calls `gc_jump`, which takes the next step. The jump finds its target again at each step, so a thunk that escapes or raises abandons it.

**Raises and guards.** Compiled code registers each guard once with `gc_add_guard(resume, handler, winders_slot)`: a raise that reaches a record whose resume is `resume` calls `handler` in its place. `winders_slot`, when not `0`, is the record slot that holds the winders at the guard's start. `gc_raise(v)` walks the records from the top and takes the first guard whose winders are the current chain or a tail of it; a guard inside a winder that the raise is leaving is passed over, as in the VM. It runs the winders down to the guard's, rewrites the guard record's resume to `handler`, cuts the stack to it, and returns `v` into it. With no guard before the entry or start record:

- an entry record: its resume becomes `RaiseToHost`, which restores the winders and returns `ERROR_SENTINEL` with `STATUS_RAISED`, the value at `Window.value`;
- a start record: the coroutine dies, and the raise goes on in its resumer.

**Faults.** A runtime call that fails returns `ERROR_SENTINEL` and a status. Compiled code raises it with `gc_raise_fault(status)`, which makes the error object that the VM raises for the same fault: the intrinsic's own fault after `gc_i_<name>`, or `wrong-type`, `out-of-range`, `immutable`... for a status. `gc_raise_fault(-(kind + 2))` raises the fault of index `kind` in `Fault::KINDS` (for `value-count`, `arity`...), and `gc_raise_fault(-1)` the fault of the last refused `gc_call_target`. A fault that no guard may catch (`out-of-memory`, `out-of-fuel`) is fatal instead.

**Marks.** `Window.marks` holds the running program's marks. A frame's own marks lie above the marks saved in its top record, or above `()` when the top record is an entry, start or form record. `gc_set_mark(key, value)` replaces the frame's own mark for `key` (by identity) or adds one, so a loop that sets a mark in tail position runs in constant space; the first mark that a frame sets saves the old marks in its top call record and sets `marked`. A return restores them, so a callee's marks end with it. `gc_mark_value(key, default)` returns the nearest mark. A capture keeps the marks and a throw restores them; each coroutine has its own, and a run starts with none.

**Values.** A function that returns one value returns the value itself. One that returns none, or several, returns `VALUES` (`value.values`) and leaves them on the stack: they are the top `n` slots below `sp`, the last one on top, and `n` is in `Window.count`. The count is only good until the next return, so the place that a `VALUES` reaches uses it at once:

- A place that reads one value raises `value-count`.
- A place that reads exactly `n` values checks the count and reads the slots. It raises `arity` for any other count.
- `collect`, and a place with a rest list, calls `gc_values_list(v)`, which pops the values and returns their list; for one value it returns `(v)`. The call may collect, so the resume function makes it before it lowers `sp` past its record.
- `receive` calls its consumer with the values. A closure of exactly `n` parameters, up to `params_max`, gets them straight from the slots. Any other consumer gets the list, through `Apply` (4.16).
- A function that returns all the results of a call moves the slots down onto its own record, sets `sp` past them, and returns `VALUES` on.

A coroutine switch that carries `VALUES` moves the slots to the other segment, which grows if it has no room, and charges one unit of work for each.

When a run returns to the host with `VALUES`, the runtime lowers `sp` to where it was before the run. The values then start **at** `sp`, first to last, with their number in `Window.count`. Nothing keeps them there: the host reads them before its next call into the runtime, and holds the ones it needs as any other value (4.4).

**Pauses.** Compiled code charges its work at `gc_work_addr`. A charge that would leave less than `Window.pause_at` writes a record of the live values, sets the last-error word to `STATUS_PAUSED` and returns `ERROR_SENTINEL` to the runtime. The runtime does the collector's work that is due, sets the pause point of the next slice, and calls `support.continue_run`, which returns `#<void>` into the record. The resume functions read their values from records, so a collection at a pause finds every value on the segment. A fatal status, such as the end of the allowance, ends the run instead: the runtime kills the coroutines that the run entered and did not leave, and lowers `sp` and `frame` below its entry record, restoring the marks and winders of the code that entered.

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
| `YieldToHost` | 7 | A `HostEntry` record that `co/yield` reached: returns `ERROR_SENTINEL` with `STATUS_YIELDED` (`12`) and the yielded value at `Window.value`, or `VALUES` there with the values at `sp`. |
| `HostYieldToHost` | 8 | A `HostEntry` record that a host yield (`HOST_YIELD`) reached: returns `ERROR_SENTINEL` with `STATUS_HOST_YIELDED` (`13`) and the yielded values as `YieldToHost` does. |
| `NextForm` | 9 | A form record: runs the next form of a load, or returns the value if there is none (4.20). |
| `Underflow` | 10 | A link record: calls `gc_underflow`, which copies back the records that come next, and returns the value into the top one. |
| `RunForms` | 11 | None. It is the function of the procedure that runs the forms of a load, of type `(this: i64) -> i64` (4.20). |

`gc_call_target(procedure, count)` gives the table index of a closure that takes `count` arguments as parameters, `-1` for a continuation called with one argument (the call is a throw), `-3` for a call that goes through `Apply` (4.16), or `-2` when the call cannot happen (`gc_raise_fault(-1)` raises why).

### 4.16 Arguments: optional parameters, rest lists, `case-lambda` and `apply`

A closure's `arity` holds `required | (optional << arity.optional_shift) | (rest ? arity.rest : 0)`. Its function has `params = min(required + optional + rest, params_max)` parameters after `this`, of type `calls[params]`. A closure is **listed** when it has a rest list or more than `params_max` positional (`required + optional`) parameters: its last parameter takes the arguments after the first `params - 1` as a list. Omitted trailing optional parameters receive `Value::UNSUPPLIED`.

- A call site that knows its callee calls it directly (4.18). One that does not first reads the procedure in place: a `WasmClosure` whose `wasm_closure.arity` word equals `count` takes exactly `count` parameters, so the call is a `return_call_indirect` of its `wasm_closure.func_idx`. Any other procedure goes through `gc_call_target(procedure, count)`. A fixed-arity non-listed closure (or matching clause of a `WasmCaseClosure`) gives its table index. A listed closure, an optional-parameter closure, or a continuation called with a count other than one gives `-3`. The caller then calls `gc_apply(procedure, list)` with the list of its arguments (`gc_cons`, from the last), which writes an apply record and returns it with `#<void>` at `Window.value`, and returns into it.
- A call of more than `params_max` arguments does the same without `gc_call_target`.
- `Apply` calls `gc_apply_target(procedure, list)` in a loop:
  - `>= 0`: `index | positional << 32 | listed << 40` for a closure or matching `WasmCaseClosure` clause (`Apply` pads omitted optional parameters with `Value::UNSUPPLIED`, and passes the remaining list when `listed` is set).
  - `-1`: continuation throw (`Apply` throws the single item, or puts the items on the stack and throws `VALUES`).
  - `-2`: refused fault (`gc_raise_fault(-1)`).
- `WasmCaseClosure` stores `(table_base, clauses: Member<WasmClauses>)` plus captured upvalues (`items Value`). `table_base` is the first table slot of the form that made the closure, so it also names that form (4.23). `WasmClauses` is a position-independent constant holding packed `(rel_func_idx, arity)` entries in declaration order; `gc_call_target` and `gc_apply_target` pick the first clause that fits `count` and add `table_base`.

### 4.17 Closing, resetting, finalizers, `co/resume-error` and host yields

- `co/close`: `gc_coroutine_close(co, #f)` closes a coroutine. If it is `CORO_NEW` or `CORO_SUSPENDED` with active winders, it enters `co` in state `CORO_CLOSING` (`5`), cuts its suspended body frames down to its `Start` record, and runs a `JumpKind::Close` jump to unwind all `after` winders innermost-first, then marks `co` `CORO_DEAD` and returns `#<void>` to the closer. `co/yield` raises `not-pending` while `CORO_CLOSING`.
- `co/reset`: `gc_coroutine_close(co, thunk)` validates `thunk` is a procedure first, closes `co` as above, then re-initializes `co` as `CORO_NEW` with `thunk` on a new segment of the default size and returns `co` (even if an `after` thunk raises an uncaught error, which still propagates to the caller).
- `co/resume-error`: `gc_coroutine_resume_error(co, err)` switches onto pending `co` and raises `err` there, so `co`'s guards see it (an unstarted coroutine fails immediately without running its body).
- `co/finally`: `gc_coroutine_finally(co, f)` puts `f` at the front of the list `WasmCoroutine.finalizers`. When `co` has ended, the runtime takes the list and calls each procedure in it, the last one added first, in the program that resumed or closed `co`. That program is current again by then, so `co/running`, the marks, the winders and the guards are its own. Only then does it get the outcome of the resume or the close.

  | `co` ended because | Each finalizer gets | Then |
  | --- | --- | --- |
  | its body returned | `'finished` and the returned values | the values are returned |
  | nothing in it caught a raised value | `'error` and the value | the value is raised |
  | `co/close` or `co/reset` ended it | `'cancelled` | `#<void>` or `co` is returned |

  The calls are steps of a jump, as the thunks of winders are: the jump of kind `Finalize` or `FinalizeRaise` holds the finalizers that are left, their arguments and the outcome, and the support function `Wind` goes on with it. A finalizer that raises replaces the outcome, and the ones after it do not run. One may yield if the program that it runs in may. A reset gives `co` its new body before the finalizers run. Closing a coroutine that waits for the host ends the coroutines inside it too: their finalizers run first, the innermost coroutine's before the others, and get `'cancelled`. No finalizer runs for a coroutine that is collected, or after a fatal status.
- Host yields and `Wasm` coroutine control: `support.enter_resume` takes `(co, values)` and resumes `co` with the items of the list `values`, and `support.enter_raise_in` takes `(co, err)`; both push a `RecordKind::HostEntry` record. `support.enter_close` takes `(co, renew)`, pushes a `RecordKind::Entry`, and closes `co`, or resets it to the procedure `renew` unless that is `#f`. `support.enter_apply`, also an `Entry`, takes `(procedure, arguments)` and calls `procedure` with the items of a list on the running stack. When a host call returns `HOST_YIELD` (4.9), compiled code calls `gc_coroutine_host_yield(HOST_YIELD)`. It goes from the running coroutine to its resumer and on, up to the first one whose top record is a `HostEntry`. That one is the main program, or a coroutine whose host call runs code of its own. The coroutines on the way get the state `CORO_WAITING` (`6`), linked via `WasmCoroutine.waiting`, and the `HostEntry` record is rewritten to `HostYieldToHost`. A `co/yield` reaching `HostEntry` rewrites it to `YieldToHost`. `gc_coroutine_host_resume` and `gc_coroutine_host_resume_error` accept `CORO_WAITING` for the outermost coroutine of the chain, and go on in the innermost one. Scheme's `co/resume` refuses `CORO_WAITING` with `not-pending`, and `coroutine-state` reports `5` (`waiting`). `co/close` and `co/reset` end the whole chain from its outermost coroutine, and refuse one inside it with `not-pending`.
