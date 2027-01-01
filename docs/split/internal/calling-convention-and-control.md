# Calling Convention, Continuations & Coroutines

Part of the [Ragwort Internal / Compiled-Code ABI](README.md).

This page explains how compiled Scheme code manages its heap stack, calls and returns from functions, handles multiple return values, implements O(1) `call/cc`, `call/ec`, `dynamic-wind`, exception guards, continuation marks, fuel pauses, variable-arity calls, and coroutines.

Every constant name like `record.link_at` or `record.link_run` comes from `ragwort_wasm_layout` / `assets/ragwort_wasm_gc.layout.json`.

---

## 1. The Stack `Window`

Every coroutine (and the main program) executes on a GC-managed `Segment` — a growable array of 64-bit slots in linear memory. The runtime exposes the **currently active** segment to compiled code through a single fixed-address 64-byte `#[repr(C)]` struct at `gc_stack_window()`:

| Byte offset | Field | Type | Meaning |
| --- | --- | --- | --- |
| `+0` | `base` | `u32` | Linear-memory byte address of slot `0` of the active segment. |
| `+4` | `end` | `u32` | Byte address one past the last slot (`base + capacity * 8`). |
| `+8` | `sp` | `u32` | Current stack-top byte address (`base <= sp <= end`, 8-byte aligned). |
| `+12` | `frame` | `u32` | Byte offset from `base` of the top continuation record. |
| `+16` | `marks` | `u64` value | Active continuation marks: a chain of `WasmMark`s, innermost first, or `()`. Compiled code only saves and restores it. |
| `+24` | `winders` | `u64` value | Active `dynamic-wind` chain: linked `WasmWinder`s (or `(WasmWinder . parent)` pairs), innermost first, or `()`. |
| `+32` | `count` | `u64` | Number of values on the stack accompanying a `VALUES` return, `HOST_TAIL_CALL`, or host yield. |
| `+40` | `value` | `u64` value | Payload value left by a control call (`gcc_raise`, `gcc_throw`, `gcc_coroutine_resume`, etc.) for compiled code to deliver to the returned record. |
| `+48` | `pause_at` | `u64` | Work threshold at which compiled code pauses instead of continuing. |
| `+56` | `delimiter` | `u32` | Byte offset from `base` of the innermost delimiter record (where `call/cc` stops). Bit `record.delimiter_linked` (`2`) indicates a `Link` record sits right above it. |
| `+60` | `natives` | `u32` | Address of a list of `u32`s, one for each slot of `env.table` that a closure can have: the slot of the function's [native variant](modules-and-codegen.md#known-callees--native-leaf-calls), or `0`. |

### Segment & Window Invariants

- Compiled code writes `marks`, `winders`, and `value` **without a write barrier** — the runtime roots them automatically during GC. Switching coroutines saves and restores `sp`, `frame`, `marks`, `winders`, and `delimiter` per coroutine.
- **Every 64-bit word in `[base, sp)` must be GC-safe:** either a valid Ragwort `Value` or an even `u64` (fixnum / non-pointer). All record header words are intentionally even.
- **Never store raw linear-memory addresses inside stack records.** Always store links as **byte offsets from `base`**, because both `gc_stack_grow` and moving GC relocate the segment.
- **Growth check:** Before pushing `needed` bytes, check `sp + needed > end`; if so, call `gc_stack_grow(slots)`. `gc_stack_grow` **never triggers GC**, so Wasm locals stay valid across it — just re-read `base`, `end`, and `sp`.
- **Re-reading `base` / `end`:** Always re-read `base` and `end` after `gc_stack_grow`, any control call, any `gci_<name>`, `ragwort.host_call`, or any call that may move objects. Offsets from `base` stay valid.
- **Default segment sizes:** Main stack starts at 2,048 slots. New coroutines default to 32 slots (`slots == 0`, minimum 8). Ended coroutines drop their segment (`wasm_coroutine.segment = #f`).

---

## 2. Continuation Records & Tail-Call Convention

Because compiled code uses Wasm tail calls (`return_call` / `return_call_indirect`) for every Scheme call and return, it saves whatever values it will need *after* a call in a **continuation record** pushed onto the active segment.

### Record Layout

A record begins at an 8-byte-aligned byte offset `R` from `Window.base`. It has `record.header_slots` (**3**) header words, followed by its saved `Value` slots starting at slot `3` (`+24` bytes):

| Word offset | Field | Contents |
| --- | --- | --- |
| `+0` | `record.link` | `parent \| marked \| tail \| (resume << record.resume_shift)` — `parent` (masked by `record.parent_mask`) is the byte offset of the record below; `marked` is bit `record.marked` (`2`); `tail` is bit `record.tail` (`4`); `resume` is the `env.table` index of this record's resume function. |
| `+8` | `record.size` | `(slots << record.slots_shift) \| (kind << record.kind_shift)` — total slot count (including the 3 header words) and record kind: `call` (`0`), `entry` (`1`), `start` (`2`), `host_entry` (`3`), `form` (`4`), or `link` (`5`). |
| `+16` | `record.marks` | Saved `Window.marks` to restore when returning into this record (valid only when `marked` is set). |

Both `record.link` and `record.size` always have bit 0 = `0` (even), so the GC treats them as fixnums while tracing the saved values from slot 3 onward. `Window.frame` is the offset of the top record; walking `parent` reaches every live record below it.

**Tail-call marker (`record.tail`, bit 2, value `4`):** Before any tail call (procedure call, host call, `apply`, `with-mark`, or continuation request), compiled code sets `record.tail` on the current top record (`Window.frame`). Newly pushed records start with it cleared. Tracebacks and `debug-info` display `(...tail calls...)` wherever this bit is set.

### Shared Function Signatures & Table

Every function invoked via a closure or record lives in the shared `env.table` (with each module populating slots starting at its immutable `env.table_base` global):

- **Procedures** of `n` arguments (`0 <= n <= params_max = 6`): `(this: i64, arg0: i64, ..., arg{n-1}: i64) -> i64`. Calls with more than 6 arguments go through `Apply`.
- **Resume functions:** `(record: i32, value: i64) -> i64`, where `record` is the byte offset `R` of the record being returned into.

### Making a Continuation Call & Returning

1. **Calling:**
   - Ensure `sp + slots * 8 <= end` (calling `gc_stack_grow(slots)` if needed; return `ERROR_SENTINEL` on failure).
   - Write the record at `sp` with `parent = Window.frame` and `resume = table_base + resume_idx`.
   - Set `Window.frame = sp - base` and `Window.sp = sp + slots * 8`.
   - `return_call` (or `return_call_indirect`) the callee.
2. **Returning value `v`:**
   - Read `R = Window.frame` and the record's `link` word.
   - Set `Window.frame = parent`.
   - If `marked` is set, copy `record.marks` into `Window.marks`.
   - `return_call_indirect` the record's `resume` function with `(R, v)`.
3. **Inside the resume function:**
   - Read saved live values from `base + R + 24 ...`.
   - Lower `Window.sp = base + R` **before** writing a new record or making a control call. *(Keeping `sp` above the record until you finish reading it guarantees that any GC triggered during the step keeps its slots alive.)*
4. **Control calls:**
   Runtime control exports (`gcc_coroutine_resume`, `gcc_coroutine_suspend`, `gcc_coroutine_finish`, `gcc_throw`, `gcc_raise`, `gcc_raise_again`, `gcc_raise_fault`, `gcc_jump`, `gcc_coroutine_resume_error`, `gcc_coroutine_close`, `gcc_coroutine_finally`, `gcc_coroutine_host_resume`, `gcc_coroutine_host_resume_error`, `gcc_coroutine_host_yield`, `gcc_apply`) return either:
   - a non-negative record offset `R` (having updated `Window.frame` and placed the value to deliver in `Window.value`), which compiled code immediately returns into; or
   - a negative fatal status, in which case compiled code returns `ERROR_SENTINEL` to the runtime, which ends the run.
   *(Recoverable Scheme errors inside a control call — such as resuming a dead coroutine — are automatically converted into a raise, so the returned record is a guard handler.)*

### Delimiters

A **delimiter** is the boundary where `call/cc` captures and throws stop (Ragwort does not have user-defined prompts). It is whichever of these three records is innermost:
- a `form` record (one top-level form of a loaded module),
- an `entry` / `host_entry` record (where the host entered a run), or
- a `start` record (the bottom of a coroutine, always at offset `0`).

`Window.delimiter` caches the current delimiter's byte offset so no stack walk is needed. Pushing an `entry` or `form` record saves the old `Window.delimiter` inside it (`record.entry_delimiter` / `record.form_delimiter`) and restores it on return. Note that **raises and tracebacks cross `form` records** and continue down to `entry` or `start`.

---

## 3. O(1) Continuations (`call/cc` and `call/ec`)

To capture a continuation, compiled code first pushes a record for the resumption point, then calls `gcc_capture(kind) -> u64`, and tail-calls the user's procedure with the resulting continuation object. `gcc_capture` **never triggers GC**, though it may move records off the stack and swap segments, so the caller keeps the procedure in a Wasm local.

| `continuation_kind` | Scheme | Behavior of `gcc_capture` |
| --- | --- | --- |
| `full` (`0`) | `call/cc` | Captures all records above `Window.delimiter`, plus current `marks` and `winders`. |
| `escape` (`1`) | `call/ec` | Copies nothing. Pushes an `escape` record (`record.escape_slots`, holding the continuation at `record.escape_continuation`) with resume function `EscapeExit` (which marks the continuation used via `gcc_escape_done` when `call/ec` returns normally). |

### How `call/cc` Stays O(1) at Any Stack Depth

Copying the entire stack on every `call/cc` would be O(depth) and slow in deep recursion. Instead, `gcc_capture(full)` uses a **three-tier segmented strategy**:

1. **Small capture (<= 32 slots above delimiter):**
   Copies those slots directly into the `WasmContinuation` object and leaves them on the stack too.
2. **Medium capture (> 32 slots):**
   **Moves** the records above the delimiter into the `WasmContinuation`, and replaces them on the active stack with a tiny **`Link` record** (`record_kind.link`, `record.link_slots`) sitting right above the delimiter (setting bit `record.delimiter_linked` on `Window.delimiter`). A subsequent `call/cc` only captures records *above* the `Link` and points `WasmContinuation.next` at the earlier continuation!
3. **Huge capture (> 512 more slots to move than exist below the delimiter):**
   Instead of copying the stack out, the `WasmContinuation` **takes ownership of the entire segment** directly (marked as `continuation_kind.segment`, an internal kind) and gives the running program a brand-new small segment containing only a copy of the slots below the delimiter.

**`Link` record layout** (resume function: `Underflow`):

| Slot | Meaning |
| --- | --- |
| `record.link_continuation` | The `WasmContinuation` holding the moved records. |
| `record.link_at` | Original byte offset of the record this link stands for (records inside a continuation keep their original offsets). |
| `record.link_run` | Byte budget for how many records the next return through this link should restore at once. |

**Gradual restoration (`Underflow` / `gcc_underflow`):**
When execution eventually returns into a `Link` record, `Underflow` calls `gcc_underflow(record)`:
- It copies back the target record plus as many records below it as `link_run` allows, placing a new `Link` underneath for anything still remaining.
- The first underflow restores 1 record; each consecutive underflow doubles `link_run` up to **2 KiB**.
- Because records inside a continuation are immutable, a captured continuation can be invoked any number of times.
- Raises, tracebacks, and `call/ec` escapes transparently follow `Link` records. Compiled code only ever accesses its own top record, so it never needs to know about links. If most of a continuation's records have already been returned through, the next capture copies only the small remainder so the old continuation can be garbage-collected.

### Throwing (`gcc_throw(k, val)`)

`gcc_throw` first runs all `dynamic-wind` thunks between the current winder chain and `k`'s winder chain, then:
- **`full` continuation:** Replaces everything above the **currently running** program's delimiter with `k`'s records (installing the top record via a `Link` if needed), restores `k`'s marks, and delivers `val` to `k`'s top record.
  - *Cross-coroutine note:* Throwing a continuation captured in coroutine A while running in coroutine B replaces B's records up to B's delimiter — it does **not** switch execution to coroutine A. When `k`'s records finish returning, the last one returns into B's `start` / `entry` / `form` record.
- **`escape` continuation:** Walks down from `Window.frame` to the `entry` or `start` record (charging 1 work unit per record) looking for `k`'s escape record, cuts the stack to it, and delivers `val`. If not found, raises `continuation-used`. The record decides, so a stack that was entered again or copied can still use its own.
- **Multiple values:** If `val == VALUES`, `gcc_throw` packs the stack's `Window.count` values into a temporary list before cutting the stack (which may collect), then pushes them back onto the destination stack. Calling a continuation with 0 or 2+ arguments goes through `Apply` and throws `VALUES`.

---

## 4. Winders, Guards, Marks & Multiple Values

### `dynamic-wind` Winders

`Window.winders` holds the active chain of `WasmWinder` nodes (allocated via `gcc_make_winder(before, after, parent)` or built as `(WasmWinder . parent)` pairs in Scheme; installed and validated via `gcc_set_winders(winders)`).

When a jump (a throw, raise, or coroutine close) moves from winder chain `A` to `B`:
1. The runtime finds the common tail of `A` and `B`.
2. It runs the `after` thunks of `A \ B` (innermost first), then the `before` thunks of `B \ A` (outermost first).
3. Each thunk executes on top of the stack with the outer winders active: the runtime pushes a `wind` record (`record.wind_slots`: `record.wind_jump` = the `WasmJump` state, `record.wind_winders` = winders to restore after the thunk; resume = `Wind`), followed by an `apply` record (`record.apply_procedure` = thunk, `record.apply_arguments` = `()`; resume = `Apply`).
4. When the thunk returns into `Wind`, `Wind` restores the winders and calls `gcc_jump(jump)` to take the next step. Because each step re-validates the destination, if a thunk escapes or raises, the old jump is cleanly abandoned.

### Exception Guards & Raises

- **Registering guards:** A module's `init` registers each `guard` / exception handler once with `gcc_add_guard(resume, handler, winders_slot)`:
  - `resume`: the table index of the guarded call's normal resume function.
  - `handler`: the table index to jump to when a raise reaches that record. All calls in the body of one guard share it, since each of their records starts with the values that the handler reads.
  - `winders_slot` (low 30 bits): record slot holding the winders active at the guard's entry (or `0` if none).
  - **Bit 31:** opt out of recording a traceback (`#:no-traceback`).
  - **Bit 30:** tells the runtime to save the caught trace so the handler can call `gcc_caught_trace()` and re-raise with `gcc_raise_again(val, trace)` (used for guards without an `else` clause and `call-with-exception-handler`).
- **Raising (`gcc_raise(v)` / `gcc_raise_again(v, trace)`):** Walks records downward (following `Link`s) to find the first registered guard whose saved winders are the current winder chain or a tail of it (skipping guards inside winders that the raise is leaving). Runs intermediate `after` winders, rewrites the guard record's resume to `handler`, cuts the stack to it, and delivers `v`.
- **Uncaught raises:**
  - Reaching an `entry` / `host_entry` record rewrites its resume to `RaiseToHost` (restores winders and returns `ERROR_SENTINEL` with `STATUS_RAISED` and `Window.value = v`).
  - Reaching a coroutine's `start` record marks the coroutine `CORO_FAILED` and continues raising in its resumer.
- **Faults (`gcc_raise_fault(code)`):**
  - `code >= 0`: converts an ABI status (or the last failed `gci_<name>`'s saved fault) into a Scheme error object and raises it.
  - `code == -1`: raises the error object for the last refused `gcc_call_target` / `gcc_apply_target` / `gcc_stack_spread` / `gcc_host_spread`.
  - `code <= -2`: raises `fault_kind` index `-(code + 2)` (e.g., `value-count`, `arity`).
  - Uncatchable fatal faults (`out-of-memory`, `out-of-fuel`, `malformed`) return a negative fatal status instead of raising.

### Continuation Marks

- `Window.marks` holds the active mark list. A frame's own marks sit ahead of the marks saved in its top call record (or ahead of `()` for `entry`, `start`, or `form` records).
- `gcc_set_mark(key, val)` updates an existing mark for `key` (by `eq?`) in the current frame or prepends one — so setting a mark in tail position runs in O(1) space. The first mark set in a frame saves the previous `Window.marks` into `record.marks` and sets `record.marked` so returning restores them automatically.
- `gcc_mark_value(key, default)` returns the nearest mark for `key` or `default`.
- **Inherited marks:** a key made by `(make-inherited-mark-key name)` is an uninterned symbol that the runtime recognizes. A new coroutine starts with the marks for such keys that are in effect where `gc_make_coroutine` makes it, or where `gcc_coroutine_close` resets it. Marks for all other keys stay behind.
- Each `WasmMark` holds its `key`, its `value`, the `next` mark outward, and `inherited`: the inherited marks in effect at that point, one for each key, as a chain of their own (`#f` if they are this mark and the ones below it). So making a coroutine copies one field, however many marks are active, and reading an inherited key skips all other marks.

### Multiple Return Values (`VALUES`)

- Returning **1 value** passes that value directly as the Wasm `i64` return value.
- Returning **0 or 2+ values** pushes them onto the stack below `Window.sp` (first deepest, last on top), sets `Window.count = n`, and returns the sentinel `VALUES` (`value.values`).
- `Window.count` is ephemeral and consumed immediately by the receiver:
  - Single-value site: raises `value-count`.
  - Fixed `n`-value site: checks `Window.count == n` (else raises `arity`) and reads the slots.
  - Rest-list / `collect` site: calls `gcc_values_list(v)` (before lowering `sp` past its own record, since it may allocate/collect).
  - `receive`: if the consumer is a closure taking exactly `n <= params_max` positional args, passes them directly from the stack; otherwise builds a list and goes through `Apply`.
  - Pass-through return (`ReturnAll`): shifts the `n` slots down over its own record, updates `sp`, and returns `VALUES`.
  - Coroutine switch carrying `VALUES`: copies the `n` slots to the target segment (growing if needed, charging 1 work unit per value).
  - Returning `VALUES` to the host: the runtime lowers `sp` to the pre-run position, leaving the `n` values sitting **starting at `sp`** (first to last) with `Window.count = n`.

---

## 5. Pauses & the Support Functions

### Fuel Charges & Pausing

Compiled code decrements the `u64` counter at `gc_work_addr()` by `work_per_fuel` (**1,024**) on each region entry and loop back-edge. If subtracting would drop below `Window.pause_at`:
1. Compiled code writes a record holding its live region parameters,
2. stores `STATUS_PAUSED` (`10`) in the last-error word, and
3. returns `ERROR_SENTINEL` straight to the runtime function that entered the code (`drive` in `calls.rs`).

*(Allocating exports that notice the GC threshold has been reached also force a prompt pause by setting `Window.pause_at = pause_now`, i.e., `u64::MAX >> 1`. The GC work at the pause clears `pause_now` back to `0`.)*

The runtime then does the GC work that is due, sets the next pause point, and calls `ContinueRun`, which delivers `#<void>` into the paused record. If the budget is spent (`pause_at` was `0`) or another fatal status comes up, it ends the run instead: `unwind_run` kills any coroutines entered during the run, pops everything down to the innermost `entry` record, and restores the outer `marks` and `winders`.

### The 31 Support Functions

These functions are generated and merged into the runtime when it is built. Each has a slot in the runtime's function table, which the linker picks, and `gcc_support_slot(number)` returns it:

| Number | Name | Role |
| --- | --- | --- |
| `0` | `ReturnToHost` | Resume of an `entry` / `host_entry` record: restores saved winders & delimiter, lowers `sp`, returns value to host. |
| `1` | `RaiseToHost` | Resume of an `entry` / `host_entry` record hit by an uncaught raise: restores winders & delimiter, returns `ERROR_SENTINEL` with `STATUS_RAISED` and `Window.value`. |
| `2` | `Start` | Resume of a `CORO_NEW` coroutine's `start` record: rewrites its resume to `Finish`, keeps the record, and invokes the coroutine body with the initial value(s). |
| `3` | `Finish` | Resume of a running coroutine's `start` record: calls `gcc_coroutine_finish(val)`. |
| `4` | `EscapeExit` | Resume of an `escape` record: calls `gcc_escape_done(k)` and returns `val` to the caller of `call/ec`. |
| `5` | `Wind` | Resume of a `wind` record: restores `record.wind_winders` and calls `gcc_jump(jump)`. |
| `6` | `Apply` | Resume of an `apply` record: calls `record.apply_procedure` with list `record.apply_arguments`. |
| `7` | `YieldToHost` | Resume of a `HostEntry` record hit by `co/yield`: returns `ERROR_SENTINEL` with `STATUS_YIELDED` (`12`) and `Window.value`. |
| `8` | `HostYieldToHost` | Resume of a `HostEntry` record hit by `HOST_YIELD`: returns `ERROR_SENTINEL` with `STATUS_HOST_YIELDED` (`13`) and `Window.value`. |
| `9` | `NextForm` | Resume of a `form` record (`record.form_slots`): discards non-final form results, runs the next form in `record.form_rest`, or restores winders/delimiter and returns the final form's result. |
| `10` | `Underflow` | Resume of a `link` record: calls `gcc_underflow(record)` to copy back saved continuation records and delivers `val` into the restored top record. |
| `11` | `RunForms` | Procedure `(this: i64) -> i64` used as the body of `gch_load_module`'s startup closure (1 upvalue: list of form closures); pushes a `form` record before each form. |
| `12` | `EnterResume` | `(co, value)`: calls `gcc_coroutine_host_resume`. With `VALUES`, the values are on top of the stack. |
| `13` | `EnterRaiseIn` | `(co, err)`: calls `gcc_coroutine_host_resume_error`. |
| `14` | `EnterClose` | `(co, renew)`: calls `gcc_coroutine_close`. |
| `15` | `EnterCall` | `(proc, VALUES)`: calls `proc` with the `Window.count` values on top of the stack. `proc` is also in the slot below them. A closure with exactly that many parameters is called directly, and any other procedure through `Apply`. |
| `16` | `ContinueRun` | Goes on after `STATUS_PAUSED`: returns `#<void>` into the paused record. |
| `17` | `Interpret` | Resume of the record of a [bytecode function](#8-bytecode-functions): calls `gcc_interpret(record, val)`. |
| `18`–`24` | `Call0`..`Call6` | The function in the slot of a bytecode function with that many parameters: calls `gcc_call_bytecode`. |
| `25`–`30` | `CallRest1`..`CallRest6` | The same for a listed closure, whose last parameter is a list. |

`EnterResume` to `ContinueRun` are the five that the runtime itself calls, all as `(i64, i64) -> i64`. Before it calls one of the first four, the runtime writes an entry record below the values of the run: a `HostEntry` record for `EnterResume` and `EnterRaiseIn`, and an `entry` record for the others. The record saves the winders and the delimiter, and the runtime then resets marks and winders to `()`. Each of these five first reads the runtime's addresses, such as `gc_stack_window()`, into globals that all support functions use. So there is nothing to initialize, and a copy of the runtime's memory works in a new instance.

---

## 6. Closures, Optional/Rest Args, `case-lambda` & `Apply`

A `WasmClosure`'s `arity` field packs:

```text
arity = required | (optional << arity.optional_shift) | (has_rest ? arity.rest : 0)
```

Its underlying Wasm function has `params = min(required + optional + has_rest, params_max)` parameters after `this` (where `params_max = 6`).
- A closure is **listed** if `has_rest` is true or `required + optional > params_max`: its final parameter receives all arguments after the first `params - 1` as a Scheme list.
- Omitted trailing optional parameters receive `Value::UNSUPPLIED`.

### Dynamic Call Dispatch

1. **Fast inline check** (when `count <= params_max`):
   Inspect `procedure` directly in memory. If it is a `WasmClosure` whose `wasm_closure.arity == count` (meaning fixed-arity, no optionals, no rest, `<= 6` args), `return_call_indirect` `wasm_closure.func_idx` immediately!

   If it is a `WasmCaseClosure`, a shared helper looks at its first 8 clauses, in order. A clause with `arity == count` gives the table index `table_base + rel_func_idx`. The helper leaves the call to the slow path at the first clause that has optional or rest parameters and may take `count` arguments, since the first clause that fits must win.

   In non-tail position, the caller first reads the item with this table index in the list at `Window.natives`. If that item is not `0`, the caller needs no continuation record: it spills its live values, invokes the native variant with `call_indirect`, and goes on with the result. If the variant raises, the caller writes its record then and raises into it, so guards and tracebacks see the same frame as for any other call.
2. **Optional and rest parameters** (when `count <= params_max`): the module's shared call helper reads the arity of the closure, or of the clause that ended the search in step 1, and calls the function itself in two cases:

   | Arity | If | Passed after `this` |
   | --- | --- | --- |
   | optional parameters, no rest list | `required <= count <= required + optional <= params_max` | the arguments, then `Value::UNSUPPLIED` for each missing one |
   | rest list, no optional parameters | `required <= count` and `required < params_max` | the first `required` arguments, then a list of the others |

   While it makes the list, the procedure and the arguments are on the stack, where a collection finds them.
3. **Slow path (`gcc_call_target(procedure, count) -> i32`), for everything else:**
   - `>= 0`: table index of a fixed-arity non-listed closure (or matching `WasmCaseClosure` clause).
   - `-1`: continuation called with 1 argument -> call `gcc_throw`.
   - `-3`: needs `Apply` (optional params, listed closure, or continuation called with != 1 arg) -> cons arguments into a list, call `gcc_apply(procedure, list)`, and return into the resulting apply record.
   - `-2`: call refused (not a procedure / wrong arity) -> call `gcc_raise_fault(-1)`.
4. **Calls with `count > params_max`:** Skip `gcc_call_target` and go straight to `gcc_apply`.
5. **Inside `Apply`:** Calls `gcc_apply_target(procedure, list) -> i64` in a loop:
   - `>= 0`: `func_idx | (positional << 32) | (listed << 40)` (`Apply` unpacks positional args, pads missing optionals with `Value::UNSUPPLIED`, passes the remaining list if `listed`, and tail-calls `func_idx`).
   - `-1`: throws to continuation (single element directly, or 0/2+ elements as `VALUES`).
   - `-2`: raises refused fault via `gcc_raise_fault(-1)`.
6. **`WasmCaseClosure`:** Stores `(table_base, clauses: Member<WasmClauses>)` plus upvalues. `WasmClauses` is a constant holding `(rel_func_idx, arity)` entries in declaration order; the inline check, `gcc_call_target` and `gcc_apply_target` pick the first matching clause and add `table_base`. (`table_base` also identifies which compiled form owns the closure for form GC.)

---

## 7. Coroutine Internals, `co/finally` & Host Yields

- **Creation & Start:** `gc_make_coroutine(body, slots)` creates a `CORO_NEW` coroutine with a `start` record (`record.start_slots`, resume = `Start`) at offset `0` and the [inherited marks](#continuation-marks) of the caller. On first resume, the runtime copies `proc` into `record.start_body` (in case a GC moved it before first resume), switches segments, and returns the initial value(s) into `Start`.
- **Closing & Resetting (`gcc_coroutine_close(co, renew)`):**
  - For `co/close` (`renew == #f`): if `co` is `CORO_SUSPENDED` (or `CORO_NEW`) with active winders, transitions to `CORO_CLOSING` (`5`), cuts its suspended body frames down to its `start` record, runs a `JumpKind::Close` jump to unwind all `after` winders innermost-first (raising `not-pending` if any thunk tries `co/yield`), marks `co` `CORO_DEAD`, and returns `#<void>`.
  - For `co/reset` (`renew` is a procedure): validates `renew` first, runs the same close sequence, then reinitializes `co` as `CORO_NEW` with `renew` on a fresh default-size segment and returns `co` (even if an `after` thunk raised an uncaught exception, which still propagates).
- **Finalizers (`co/finally` / `gcc_coroutine_finally(co, f)`):**
  Prepends `f` to `WasmCoroutine.finalizers` (raises `not-pending` on dead, failed, closing, or main coroutines). When `co` finishes, fails, or is closed/reset, the runtime pops the list and runs each finalizer (LIFO) **on the caller/closer's coroutine** (using the caller's marks, winders, and guards) via a `JumpKind::Finalize` or `JumpKind::FinalizeRaise` jump driven by `Wind`:

  | How `co` ended | Finalizer arguments | Outcome after finalizers |
  | --- | --- | --- |
  | Returned normally | `'finished`, followed by the returned value(s) | Returns those values |
  | Uncaught raise `v` | `'error`, `v` | Raises `v` |
  | `co/close` or `co/reset` | `'cancelled` | Returns `#<void>` or `co` (new body installed *before* finalizers run) |

  If a finalizer raises, it replaces the outcome and skips remaining finalizers; a finalizer may yield if the caller's coroutine may. Closing a `CORO_WAITING` chain ends the innermost coroutine first: its `after` thunks, then its finalizers, which the coroutine that waited for it runs while it is `CORO_CLOSING` itself (so they cannot yield). If one of them raises, the next coroutine out ends with that error. Finalizers do **not** run when a coroutine is garbage-collected or after a fatal status.
- **Host-yield chaining (`HOST_YIELD` -> `CORO_WAITING`):**
  When a host function replies `HOST_YIELD`, compiled code calls `gcc_coroutine_host_yield(HOST_YIELD)`. The runtime walks up the active resumer chain until it hits the first coroutine whose top record is a `HostEntry`, marks every coroutine along the way as `CORO_WAITING` (`6`, linked through `WasmCoroutine.waiting`), and rewrites that `HostEntry` record's resume to `HostYieldToHost`.
  - Scheme `co/resume` refuses `CORO_WAITING` (`not-pending`); `coroutine-state` reports `6` (`waiting`), as it returns the `CORO_*` number.
  - Host `gcc_coroutine_host_resume` / `gcc_coroutine_host_resume_error` accept the **outermost** `CORO_WAITING` coroutine, restore the whole chain back to `CORO_RUNNING`, and resume execution in the **innermost** coroutine.
  - `co/close` / `co/reset` accept the outermost `CORO_WAITING` coroutine (closing the entire chain) and refuse inner ones with `not-pending`.

### Yields that pass through coroutines (`co/yield-to`)

`(make-coroutine f tags)` makes a coroutine that *catches* each value in the list `tags` (`WasmCoroutine.tags`). `(co/yield-to tag x)` stops at the nearest coroutine around it that has `tag`, however many coroutines are in between. `scheme/effect` builds `handle` and `perform` on it.

```scheme
(define outer (make-coroutine (lambda () (+ 1 (co/resume (make-coroutine (lambda () (co/yield-to 'ask "how many?")))))) '(ask)))
(let-values (((resumption tag x) (co/resume outer)))   ; tag is ask, x is "how many?"
  (co/resume resumption 41))                           ; 42
```

1. **Yield (`gcc_coroutine_yield_to`):** the runtime walks from the running coroutine outward along `resumer`, for one unit of work per coroutine and per tag it looks at. It parks the chain up to the one that has the tag as a host yield does: each coroutine is `CORO_WAITING`, and `waiting` names the next one inward. The resume of the outermost one returns three values: a `WasmResumption`, `tag` and `x`.
2. **Resumption:** the outermost coroutine's `resumer` field holds the `WasmResumption`, and the resumption's `coroutine` field holds that coroutine. Only this object can wake the chain. `co/resume` on it goes on in the innermost coroutine, `co/resume-error` raises there, and `co/close` ends the chain, the innermost coroutine first. Each of them clears `coroutine`, so a second use raises `continuation-used`. Closing the chain through its outermost coroutine has the same effect, since `resumer` no longer names the resumption then.
3. **Refused yields:** no coroutine with the tag → `unhandled-effect`, raised at the yield. A host function that runs code in between → `no-coroutine`. A coroutine in between that is being closed → `not-pending`.

`gcc_copy_resumption` makes a second resumption for the same chain. It copies each coroutine with the slots it has in use, and the copies share every object that those slots refer to. All coroutines of the chain must have tags (else `cannot-copy`), because a program can hold one without tags and would then see two.

The originals and the copies are two **branches**, and both may hold the same unused resumption of another chain. Each branch can use it once:

- Copies are numbered. `WasmResumption.made` is the number of the last copy when the resumption was made. `WasmCoroutine.branch` is a pair of the number of the copy that made the branch, and the list of the older resumptions that the branch has used.
- `gcc_own_resumption` looks for a branch around the running code that is newer than the resumption. If there is one, it copies the resumption's chain, adds the resumption to the list, and returns the copy. A copy of a branch starts with the same list.
- A chain that cannot be copied goes to the first branch that asks: that one gets a new resumption for the chain, and `coroutine` of the shared one becomes `#t`. The other branches then get `cannot-copy`.
- `co/resume` itself knows nothing of branches. `scheme/effect` calls `gcc_own_resumption` first, once a program has used `effect/copy`.

A coroutine with tags counts as part of the program that resumes it:

- `co/yield` inside it (`gcc_coroutine_suspend`) yields from the nearest coroutine *without* tags. That one is `CORO_SUSPENDED`, and `waiting` names the coroutine inside it. The next `co/resume` of it wakes the whole chain, and `co/close` ends it.
- `co/running` returns the nearest coroutine without tags.

---

## 8. Bytecode Functions

A load with `compiler_options.lite` compiles to bytecode, which a loop inside the runtime runs (`runtime/wasm/gc/src/lite/`). Bytecode functions follow the same convention as compiled ones, so the two call each other without knowing it, and `call/cc`, marks, guards, winders and coroutines work across both.

**Closures.** A bytecode function has a slot in the function table for each of its clauses, one after the other. Its closure is an ordinary `WasmClosure` or `WasmCaseClosure` with that slot. It has one more item than it has upvalues: the last one is the function's `LiteCode`, which owns the bytecode. The slot holds the support function `Call<n>` or `CallRest<n>` that fits the parameters. When the code is freed, its slots are used for other functions.

**Records.** The frame of a bytecode function is a `call` record whose resume function is `Interpret`:

| Slot | Contents |
| --- | --- |
| `0`–`2` | The record header. |
| `3` | The closure. It keeps the code alive. |
| `4`... | The registers. |

The size word has three things more, above the kind:

| Bits | Contents |
| --- | --- |
| `35` | The call in progress wants exactly one value. |
| `36` | The record goes on without the returned value. The runtime sets this for the handler of a guard. |
| `37`–`63` | The operation to go on with. |

The size of the record is written when the function calls another one. It then ends where the record of the called function starts, which is also where the results go.

**Leaving the loop.** Calls between bytecode functions stay inside the loop. Everything else goes back to the support function that entered it:

- A return into a record of compiled code: the result is that record's offset, with the value in `Window.value`.
- A call of a compiled procedure: the result is `1`. The procedure is in `Window.value`, and its arguments are on top of the stack, with their number in `Window.count`. Four free slots are below them, so that the call can write a record there.
- A pause or a fatal status: the result is that status, negated.

Host calls and collections don't leave the support function. The loop closes the heap, does the work, and starts again.

**Going on in compiled code.** Each time the loop looks at the collector, once in 251 calls and rounds, it counts the function that runs. After a few counts the function is hot, and `gch_hot_code` compiles its *chunk*: the functions of the module's forms in the order of the source, up to 500 operations. The chunks of the functions that it calls come along. The compiler makes L5 from the bytecode (`runtime/compiler/src/lite/lift.rs`), and the rest is the ordinary code generator. `gch_install_code` then puts the entries of the compiled functions into the slots of the bytecode ones, so no closure changes. Top-level code is in a chunk only if it has a loop. The chunk holds a closure of the compiled form, which keeps the compiled code alive for as long as something can call one of the functions.

**Waiting frames.** The compiler also makes a table for each function (`runtime/compiler/src/lite/handover.rs`). For each call of the bytecode it has the resume function of the same call in compiled code, and where the frame has the values that this function reads: in a register, in a captured variable of the closure, or nowhere, for a constant. When something returns into a frame whose function has been replaced, the loop turns the frame into a call record in the same slots and returns into that record. So the frames of a coroutine move one by one, as each is returned into. A call that needs any other value is not in the table, and its frame goes on in the loop. To keep such calls rare, `merge` and `licm` reuse no computed value across a call in a function that was made from bytecode.

**Guards.** The guards of a bytecode function are in a table beside its operations, by ranges of operations, and not in `gcc_add_guard`'s map. To land in one, the runtime writes the handler's operation into the size word and the raised value into the handler's register. A guard whose body makes calls first saves the winders in a register, so a raise can skip a guard inside a winder that it leaves, as in compiled code. The search costs one unit of work for each record and one for each guard in the table of a bytecode function.
