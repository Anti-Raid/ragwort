# Values, Stack, Roots & Scratch Buffer

Part of the [Ragwort Host ABI](README.md).

This page explains how Scheme values cross the ABI, how to check for errors, where to store temporary and long-lived values so the garbage collector keeps them alive, and how to pass strings and binary data through the scratch buffer.

---

## 1. Values (`u64`)

Every Ragwort value — whether a number, boolean, string, list, table, closure, or coroutine — crosses the ABI as a single **64-bit unsigned integer** (`u64`, passed as Wasm `i64`):

- **Fixnums (small integers):** Even bit patterns (lowest bit is `0`).
- **Heap object references:** Lowest 4 bits are `0b0001` (`OBJECT_TAG`), followed by a 16-bit type number and a non-zero 32-bit word index into the arena.
- **Other immediates:** Booleans (`#t`, `#f`), `()`, `#<void>`, `#nil`, `#none`, characters, inline flonums, and short inline strings (up to 7 UTF-8 bytes) also fit directly in 64 bits with distinct tags. Their exact bit constants live in `assets/ragwort_wasm_gc.layout.json` (see [Optional Direct-Memory Fast Paths](optional-fast-paths.md)).
- **`ERROR_SENTINEL = 1` (`0x0000_0000_0000_0001`):** An impossible `Value` (object tag with word index `0`). Functions returning `-> u64` return `1` to signal an error.

Every `u64` parameter in the ABI is a Ragwort `Value` *except* `gc_set_work(limit)` and `gc_set_pause(at)`, which take plain `u64` counts.

---

## 2. Return Conventions & Error Checking

### How Exports Signal Failure

| Export return type | On success | On failure |
| --- | --- | --- |
| `-> i32` | `0` (`OK`), a non-negative integer/length, or boolean (`0` / `1`) | Negative status code (`-code`); last-error word is set to `code`. |
| `-> u64` | Valid `Value` bits (or count) | `ERROR_SENTINEL` (`1`); last-error word is set to `code`. *(Exception: `gc_majors`, `gc_minors`, and `gc_work_left` return `0` when uninitialized.)* |
| `-> u32` | Byte address or count | `0` if uninitialized or failed (check the last-error word). |
| `-> f64` | Decoded IEEE-754 float (`gc_as_flonum`) | `NaN` with a **nonzero** last-error word (`ERR_TYPE` or `ERR_NOT_INITIALIZED`). *(A valid Scheme `NaN` flonum returns `NaN` with the last-error word set to `0`.)* |

### The Last-Error Word

Every runtime export resets the little-endian `i32` at `gc_last_error_addr()` to `0` (`OK`) on entry, and writes the status code there if it fails.

- **Fast check:** Only read the last-error word when a return value looks like an error (`1` for `-> u64`, negative for `-> i32`, `0` for `-> u32`, or `NaN` for `-> f64`). On success you never need to touch it.
- **Cache the address once** at startup. Do *not* call `gc_last_error_addr()` after a failed call — calling *any* export clears the last-error word back to `0`!

### Status Codes

| Name | Code | Meaning |
| --- | --- | --- |
| `OK` | `0` | Success. |
| `ERR_NOT_INITIALIZED` | `1` | `gc_init` has not been called yet (or `gc_reset` was called). |
| `ERR_OUT_OF_MEMORY` | `2` | Arena memory limit reached. |
| `ERR_TYPE` | `3` | Wrong Ragwort value type for the operation. |
| `ERR_OUT_OF_BOUNDS` | `4` | Index/slice out of bounds, capacity exceeded, or length overflows `i32`. |
| `ERR_IMMUTABLE` | `5` | Attempted to mutate an immutable or frozen object. |
| `ERR_INVALID_ARG` | `6` | Invalid argument (e.g., invalid UTF-8, duplicate key/host name, invalid coroutine state transition, unknown compiler option bit). |
| `ERR_NOT_FOUND` | `7` | Key not found (e.g., `gc_table_get`, `gc_host_clash`). |
| `ERR_OUT_OF_WORK` | `8` | Shared work/fuel allowance ran out. |
| *(reserved)* | `9` | Internal use only; never returned by the ABI. |
| `STATUS_PAUSED` | `10` | Compiled code paused at a work checkpoint (seen in last-error word with `ERROR_SENTINEL` from `enter_*` / `continue_run`). |
| `STATUS_RAISED` | `11` | Compiled code raised an uncaught exception (value is in `Window.value`). |
| `STATUS_YIELDED` | `12` | A coroutine yielded to the host via `co/yield` (value or `VALUES` in `Window.value`). |
| `STATUS_HOST_YIELDED` | `13` | A host call yielded to the host via `HOST_YIELD` (value or `VALUES` in `Window.value`). |
| `ERR_BUSY` | `14` | Compiled code is currently running, so `gc_collect*`, `gc_trim`, `gc_init`, or `gc_reset` cannot run yet. |

---

## 3. The Current Stack (Temporary Host Values)

There is always an active stack segment — either the currently running coroutine's stack, or the main program's stack when no coroutine is running. Its current bounds live in the 64-byte `Window` struct at `gc_stack_window()`.

As a host, these are the fields of `Window` you interact with (all little-endian):

| Byte offset | Field | Type | Host usage |
| --- | --- | --- | --- |
| `+0` | `base` | `u32` | Linear-memory byte address of slot `0` of the active stack segment. |
| `+4` | `end` | `u32` | Byte address one past the end of the segment (`base + capacity * 8`). |
| `+8` | `sp` | `u32` | Current stack-top byte address (`base <= sp <= end`, always a multiple of 8). Everything in `[base, sp)` is rooted by the GC. |
| `+32` | `count` | `u64` | Number of values on the stack for multiple return values (`VALUES`), `HOST_TAIL_CALL`, or `HOST_YIELD` / `HOST_CO_YIELD`. |
| `+40` | `value` | `u64` | Value delivered on uncaught raise (`STATUS_RAISED`) or yield (`STATUS_YIELDED` / `STATUS_HOST_YIELDED`). |
| `+48` | `pause_at` | `u64` | Work threshold at which compiled code pauses (also writable via `gc_set_pause`). |

*(Other fields — `frame`, `marks`, `winders`, `delimiter` — belong to compiled code; see the [Internal ABI](../internal/calling-convention-and-control.md#1-the-stack-window).)*

### Pushing and Popping Host Values (Lua-Style)

Just like Lua's C API stack, the host holds temporary heap objects right on top of the active stack:

1. **To keep a value:**
   - If the value is not a heap object (`(bits & 0xF) != 1`), it doesn't need a slot at all.
   - Otherwise, check whether `sp + 8 > end`. If so, call `gc_stack_grow(slots)` first (this never triggers GC, so any value you are about to push stays safe, though you must re-read `base`, `end`, and `sp` afterwards because the segment moved).
   - Write the little-endian `u64` at byte address `sp`, and write `sp + 8` back into `Window.sp`.
   - Every slot in `[base, sp)` **must** hold either a valid Ragwort `Value` or an even `u64` (never uninitialized garbage).
2. **To read a kept value back:**
   - Remember its **slot index** relative to `Window.base` (not its raw byte address!), because `gc_stack_grow` and moving GCs can relocate the segment. Read it back at `Window.base + slot_index * 8`.
3. **To drop values:**
   - Lower `Window.sp` by `8 * n` bytes (last-in, first-out).

### Rules Around Runs, Host Calls, and Pauses

- **Inside a host call (`ragwort.host_call` / `ragwort.host/<name>`):**
  Keep your temporary values above the `sp` that compiled code left, and lower `sp` back before returning — except when returning `HOST_TAIL_CALL`, `HOST_YIELD`, or `HOST_CO_YIELD`, which intentionally leave their arguments/yielded values on the stack (see [Host Functions & Externals](host-functions-and-externals.md)).
- **Across a run (`gc_run_*`):**
  A new run pushes its own frames *above* whatever values your host already had on the stack. Continuations (`call/cc`) stop at the run's entry record, so Scheme code can never capture or overwrite your host values. When the run finishes, its frames are gone and your host values are right back on top.
- **At a pause (`STATUS_PAUSED`):**
  A paused run still has its live frames sitting on the stack. If your host pushes any temporary values while handling a pause, **drop them before calling `continue_run()`**, or the resumed run will overwrite them. (Values you held *before* the run started are safely underneath the run's frames and stay untouched.)

### Optional Stack Optimizations

- **Lazy writes (inside host calls only):** Since GC only runs during export calls, a host call can buffer its temporary values in host memory and flush them to `[sp, ...)` right before calling an export. If a host call never calls any runtime export, it writes nothing to the stack. *(Outside a host call, write values to the stack immediately so compiled code sees the updated `sp`.)*
- **Lazy drops:** Leaving dead values below `sp` for a short time is harmless (they just stay alive a little longer). A host can track pending drops with a counter and only lower `Window.sp` right before reusing those slots, returning from a host call, starting a run, or returning from `ragwort.host_code`.

---

## 4. Host Root Slots (Long-Lived Values)

Values you want to keep across many separate runs — such as loaded `Module` objects, `libraries` tables, table shapes, or registered callbacks — belong in **host root slots** rather than on the stack.

Root slots are a flat array of `u64` words stored outside the GC arena. Call `gc_root_window()` to get the fixed address of the 8-byte `RootWindow`:

| Byte offset | Field | Type | Meaning |
| --- | --- | --- | --- |
| `+0` | `base` | `u32` | Linear-memory byte address of slot `0`. Slot `n` is the little-endian `u64` at `base + n * 8`. |
| `+4` | `len` | `u32` | Total number of available slots. |

### How to Use Root Slots

- `gc_init(limit_bytes, initial_roots)` allocates `initial_roots` slots, all initialized to `()` (empty list).
- You read and write slots directly in linear memory — **no export call and no write barrier are needed**.
- Every GC cycle (minor and major) scans every root slot, keeps its value alive, and automatically updates the slot if the object moves.
- To release a rooted value, overwrite its slot with `()` (or another non-object constant).
- Need more slots? Call `gc_grow_roots(min_len) -> i32`. It expands the array to at least `min_len` and at least `2 * old_len`, initializes new slots to `()`, and updates `RootWindow`. Because the backing array moves when it grows, **re-read `base` and `len` from `RootWindow`** afterwards. Growing costs 8 bytes per slot against the arena budget and 1 work unit per old slot.

> **Special case — program vector root slots:** When your host links a compiled Scheme form and calls its `init(root_slot)` function, the runtime converts that specific root slot into a **weak** slot so unused code can be garbage-collected later. Never overwrite a form's root slot while it is live, and wait until the GC zeroes it (`0`) before reusing it. See [Freeing Dead Modules](loading-and-coroutines.md#4-freeing-dead-modules).

---

## 5. The Scratch Buffer (Passing Strings, Symbols & Bytes)

Because WebAssembly functions only accept numbers (not variable-length byte arrays), text and binary payloads move between the host and the runtime through a single reusable byte buffer called the **scratch buffer**.

Call `gc_scratch_window()` to get the fixed address of the 8-byte `scratch` record (read-only for the host):

| Byte offset | Field | Type | Meaning |
| --- | --- | --- | --- |
| `+0` | `base` | `u32` | Current linear-memory byte address of the scratch buffer. |
| `+4` | `len` | `u32` | Current capacity of the scratch buffer in bytes. |

### Sending Text or Bytes *To* the Runtime

1. If your payload is larger than `scratch.len`, call `gc_scratch_reserve(needed_len) -> u32`.
   - **Always check for `0`!** If the heap is out of memory, `gc_scratch_reserve` returns `0` (with `ERR_OUT_OF_MEMORY` in the last-error word). Writing to address `0` would corrupt the runtime's own memory.
   - Growing the scratch buffer may relocate it, so use the returned address (or re-read `scratch.base`).
2. Copy your UTF-8 bytes into `memory[base .. base + byte_len]`.
3. Call one of:
   - `gc_string_from_scratch(len) -> u64` — creates a Ragwort string (validates UTF-8; spends `len` work units).
   - `gc_intern_from_scratch(len) -> u64` — interns a Ragwort symbol (spends `len` work units).
   - `gc_bytevector_from_scratch(len, immutable) -> u64` — creates a bytevector (immutable if `immutable != 0`).

*(Tip: Strings up to 7 UTF-8 bytes can be packed directly into a 64-bit inline string without touching the scratch buffer at all — see [Optional Direct-Memory Fast Paths](optional-fast-paths.md#3-creating-inline-values-without-calls).)*

### Reading Text *From* the Runtime

1. Call `gc_string_to_scratch(s) -> i32` (for strings) or `gc_symbol_to_scratch(sym) -> i32` (for symbols).
2. If the return value `len` is non-negative, re-read `scratch.base` (the buffer may have grown) and copy `memory[base .. base + len]`. Both calls spend `len` work units.

### Batch Packing: Multiple Strings or Table Shapes in One Call

To avoid making many Wasm calls when transferring multiple strings or defining a table shape, two exports accept a packed list of strings in the scratch buffer:

- `gch_strings_from_scratch(count, total_len) -> i32` — creates `count` strings, pushes them onto the active stack in order (growing the stack if needed), and returns the slot index (from `Window.base`) of the first string.
- `gch_shape_from_scratch(count, total_len) -> u64` — creates a reusable table `Shape` whose keys are the `count` symbol names in that exact order (max 64 keys, no duplicates). Combine this with `gch_shaped_table(shape, count)` to build structured objects/records quickly.

**Packed wire format:** First write `count` little-endian `u32` byte lengths, immediately followed by the raw UTF-8 bytes of each string concatenated back-to-back. `total_len` is `4 * count + sum(lengths)`.

Example for `"id"` (2 bytes) and `"name"` (4 bytes) — `count = 2`, `total_len = 14`:

```text
02 00 00 00   04 00 00 00   69 64   6e 61 6d 65
[len = 2]     [len = 4]     "id"    "name"
```
