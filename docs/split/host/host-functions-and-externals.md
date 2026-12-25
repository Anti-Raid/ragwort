# Host Functions & Externals

Part of the [Ragwort Host ABI](README.md).

This page covers the two ways your host extends Ragwort with native capabilities:
1. **Host functions** — letting Scheme scripts call back into Rust, JavaScript, or any other host language via `(rg/host ...)` and `(rg/host/apply ...)`.
2. **Externals** — handing opaque host handles (files, sockets, DOM nodes, database connections, game entities) to Scheme scripts, with optional automatic garbage collection notifications.

---

## 1. Host Functions

Scheme code invokes a host function with a fixed name:

```scheme
(rg/host log "hello" 42)
(rg/host/apply log "hello" '(42))   ; unpacks the final list as trailing arguments
```

Host functions live in their own namespace separate from Scheme primitives (`rg/intr`). Calling an undeclared host function name or passing a statically invalid argument count is a compile-time error; for `rg/host/apply`, the runtime checks the unpacked count before calling your host, so **your host function will never receive an argument count it did not declare.**

### Step 1: Declare Host Functions Once (`gc_set_hosts`)

After `gc_init` and before your first `gc_load_module`, declare all host functions once using:

```text
gc_set_hosts(decls: u64) -> i32
```

`decls` is a vector of **libraries** (each library is a vector of declarations), ordered the same way your host assigns integer indices `0, 1, 2, ...` across all libraries combined. Each declaration is a vector of `host_decl.items` (**5**) elements:

| Index | Value | Meaning |
| --- | --- | --- |
| `0` | String | Function name (max 4,096 characters). Must be unique across all libraries. |
| `1` | Fixnum | Arity kind (`host_arity.*` in `layout.json`): `exactly`, `range`, `at_least`, `even`, or `one_of`. |
| `2`, `3` | Fixnums | Arity parameters: `(n, 0)` for `exactly`; `(min, max)` for `range`; `(min, 0)` for `at_least`; `(0, 0)` for `even`; `(bitset, open_min_or_minus_1)` for `one_of`. |
| `4` | Fixnum | Optimizer flags (bitwise OR): `host_flag.discard` (compiler may omit the call if its result is unused) and `host_flag.reorder` (compiler may reorder calls that both have this flag). |

**Rules & errors:**
- `gc_set_hosts` can only be called **once** per instance (a second call fails with `-ERR_INVALID_ARG`).
- Maximum 65,536 host functions total.
- Duplicate names fail with `-ERR_INVALID_ARG`; call `gc_host_clash() -> i32` right after to get the flat index of the offending entry so you can report a clear error message.
- Malformed vector structure fails with `-ERR_TYPE`.

### Step 2: Provide the Host-Call Imports to Compiled Modules

When instantiating compiled Scheme modules (in `host_code.link`), provide two kinds of imports:

| Import | Wasm Signature | When compiled code uses it |
| --- | --- | --- |
| `ragwort.host` / `<name>` | `(a1: i64, ..., an: i64) -> (i32, i64)` | **Fast typed import** for host functions with a fixed arity `n <= MAX_FLAT_HOST` (`8`). Arguments arrive directly as Wasm parameters, and `(status, word)` comes back as two Wasm return values — no stack loads or stores needed! |
| `ragwort.host_call` | `(index: i32, base: i32, count: i32) -> i32` | **General stack import** used for variadic/optional arities, `n > 8` arguments, or `rg/host/apply` spread calls. The `count` arguments sit on the active stack in slots `base .. base + count` (each at `Window.base + slot * 8`, with `sp` right after `base + count`). |

- If a compiled module imports a `ragwort.host/<name>` that you do not have (or whose fixed arity does not match), refuse to link it.
- For `ragwort.host_call`, write your single-word reply (`HOST_VALUE`, `HOST_RAISE`, or `HOST_TAIL_CALL`'s procedure) into slot `base` and set `Window.sp` past it. *(Edge case: if `count == 0` and slot `base` is at `Window.end`, call `gc_stack_grow(1)` first before writing slot `base`.)*
- For a typed import with `HOST_VALUE`, you do not even have to restore `Window.sp` if you pushed temporary values — compiled code resets `sp` to its own frame.
- **Work accounting:** Consider decrementing the `u64` at `gc_work_addr()` by `1` on each host call (as the Rust host does), so a script looping over a fast host call still respects its fuel budget.
- **Rooting during a host call:** Objects do **not** move while compiled code is running, but allocating exports *can* still trigger non-moving GC. If your host call allocates or calls runtime exports, push any typed-import arguments and newly created heap values onto the active stack below `Window.sp` so they aren't freed!

### Step 3: Reply Status Codes

Both `ragwort.host/<name>` and `ragwort.host_call` return one of six status codes (`host_status.*` in `layout.json`):

| Status | Constant | Reply word (slot `base` or 2nd return value) | Behavior |
| --- | --- | --- | --- |
| `0` | `HOST_VALUE` | Return value | Normal return to the Scheme caller. |
| `1` | `HOST_RAISE` | Value to raise | Raises that value at the host-call site (Scheme guards can catch it). |
| `2` | `HOST_TAIL_CALL` | Procedure to call | Tail-calls a Scheme procedure in place of the host call (see below). |
| `3` | `HOST_YIELD` | *(ignored / `0`)* | Yields directly out to the **host** that resumed the outermost coroutine (see below). |
| `4` | `HOST_CO_YIELD` | *(ignored / `0`)* | Yields to whoever resumed the current coroutine, just like Scheme's `co/yield`. |
| `-1` | `HOST_FAULT` | *(unchanged / `0`)* | Fatal fault. Write `-(kind + 2)` to the last-error word (see below). |

#### Returning Errors Safely (`HOST_RAISE` vs. `HOST_FAULT`)

- For **normal recoverable errors** (wrong argument type, index out of range, I/O error):
  Call `gch_host_fault(index, fault_kind)` to build a proper error object that blames your host function by name (e.g., `send: wrong type of argument`), or build a custom error object with `gc_make_error_object`, and reply with **`HOST_RAISE`**.
- Reserve **`HOST_FAULT`** for **uncatchable fatal conditions** (`out-of-memory`, `out-of-fuel`, `malformed`) that must immediately abort the entire run. Write `-(kind + 2)` into the `i32` at `gc_last_error_addr()` and return `-1` without modifying `sp`.

#### Tail-Calling a Scheme Procedure (`HOST_TAIL_CALL`)

Instead of calling back into Scheme recursively (which eats native stack space), a host function can hand control directly to a Scheme procedure as a tail call:

1. Write the procedure into slot `base`, and its `n` arguments into slots `base + 1 .. base + n` (growing the stack first if needed).
   - For a typed import, `base` is whatever slot `Window.sp` points to on entry, and you *also* return the procedure as the second return value.
2. Set `Window.sp` to `Window.base + (base + 1 + n) * 8` (do **not** leave extra temporary slots above them, or a loop of tail calls will leak stack space!).
3. Write `n` into `Window.count`.
4. Return `HOST_TAIL_CALL` (`2`).

Example — tail-calling `(handler "hello" 3)`:
- slot `base`: `handler`
- slot `base + 1`: `"hello"`
- slot `base + 2`: `3`
- `Window.count = 2`, `Window.sp` right after slot `base + 2`.

#### Yielding from a Host Function (`HOST_YIELD` and `HOST_CO_YIELD`)

A host function can suspend the running coroutine — for example, to perform async I/O in your host event loop and resume later with the result:

1. Write `0` or more yielded values into slots `base .. base + n` on the stack, set `Window.sp` right past them, and write `n` into `Window.count`.
2. Return `HOST_YIELD` (`3`) or `HOST_CO_YIELD` (`4`).
3. Later, whatever values the coroutine is resumed with become the return value of `(rg/host ...)`; resuming with an error (`gc_run_coroutine_error`) raises that error at the `(rg/host ...)` site.

How the two yield modes differ:

| | `HOST_CO_YIELD` (`4`) | `HOST_YIELD` (`3`) |
| --- | --- | --- |
| **Who receives the values** | Whoever resumed this coroutine (a Scheme caller or the host). | The host that resumed the **outermost** coroutine — bypasses intermediate Scheme `co/resume` callers! |
| **Which coroutines pause** | Just the current coroutine (`CORO_SUSPENDED`). | The current coroutine *and* every parent coroutine waiting on it up to the host entry (`CORO_WAITING`). |
| **Outcome from `gc_run_coroutine`** | `(#nil val ...)` | `(#none val ...)` |
| **How to resume** | Scheme `co/resume` or host `gc_run_coroutine`. | Host `gc_run_coroutine` on the **outermost** coroutine in the chain. |

Both raise `no-coroutine` if called on the main stack, and `not-pending` if any coroutine that would pause is currently closing (`CORO_CLOSING`).

### Calling Back Into Scheme from Inside a Host Call

A host function can load modules (`gc_load_module`) or run Scheme code on any **non-running** coroutine (`gc_run_coroutine`, `gc_make_coroutine`, `gc_run_close`), much like a Lua C function resuming another thread:

1. Root any values you still need on the active stack (below `Window.sp`) or in host root slots.
2. **Save `Window.pause_at` before the nested call and restore it afterwards**, because the inner run manages its own pause slice. Both runs share the same work counter.
3. Call `gc_run_coroutine(co, args)` (or create/reset a coroutine to run a procedure). The result comes back as the standard outcome list: `(#t ...)`, `(#nil ...)`, `(#none ...)`, or `(#f raised trace)`.
4. **Watch out for these rules:**
   - You cannot run code on the currently running coroutine or any coroutine waiting on it (including the main stack). Use `HOST_TAIL_CALL` to run a procedure on the current coroutine instead.
   - Compile-time code inside `gc_load_module` and `co/finally` finalizers during `gc_run_close` execute on the caller's stack and cannot yield (`no-coroutine`).
   - If the inner run hits a fatal error (out of memory / out of work), unwind the inner run with `gc_unwind_run()` (which unwinds only the innermost run) and return `HOST_FAULT` from your host function so the outer run also stops cleanly.
   - **Enforce a recursion depth limit** (the Rust host caps nesting at 16 and raises `out-of-range` beyond that), because each nested call consumes native host + Wasm engine stack frames.
   - Make sure your host state is re-entrant / borrowable across nested host calls.

---

## 2. Externals (Opaque Host Handles)

An **External** is a compact, 1-word (8-byte) heap object that your host hands to Scheme scripts. It stores two plain integers packed directly into its header:
- **`kind`**: a 15-bit integer (`0..=32767`) whose meaning is entirely up to your host. Scheme code can inspect it with `(external-kind x)` and check `(external? x)`, but **cannot forge** an external.
- **`number`**: a `u32` payload.

Two externals with the exact same `(kind, number)` are `equal?` and hash to the same table key.

Create one with:

```text
gc_make_external(kind: u32, number: u32) -> u64
```

*(Fails with `ERR_OUT_OF_BOUNDS` if `kind` exceeds 15 bits, or if it is an indexed external whose index exceeds the mark bitset capacity.)*

### Plain vs. GC-Tracked ("Indexed") Externals

Bit 14 of `kind` (`external.indexed` in `layout.json`, i.e., `1 << 14 = 16384`) chooses between two modes:

1. **Plain data (`kind & external.indexed == 0`):**
   `number` is just an inert ID or handle. The GC does nothing special when the external dies.
2. **GC-tracked index (`kind & external.indexed != 0`):**
   `number` is an index into a host-side table/array (for example, a slot table of open files or JavaScript objects). The runtime maintains a **mark bitset** telling your host which indices are still reachable by Scheme so you can free the rest!

### Sweeping Dead Indexed Externals (`external_marks`)

Call `gc_external_marks()` to get the fixed address of the 12-byte `external_marks` record:

| Byte offset | Field | Type | Meaning |
| --- | --- | --- | --- |
| `+0` | `base` | `u32` | Linear-memory byte address of the mark bitset. Index `n` lives at bit `n % 8` of byte `base + (n / 8)`. |
| `+4` | `len` | `u32` | Number of indices currently covered by the bitset. |
| `+8` | `cycles` | `u32` | Wrapping counter incremented after every collection (both minor and full) that updated the bitset. |

**Setup & growth:**
- A fresh arena starts with `len == 0`. Before creating indexed externals, call `gc_grow_external_marks(min_len) -> i32` to grow the bitset to at least `min_len` (and at least double its old size). Re-read `base` and `len` afterwards. *(The bitset counts twice against the arena budget because the runtime keeps a shadow copy for minor collections.)*
- `gc_make_external` automatically sets bit `number` to `1`.

**How minor and full collections update the bits:**
- A **full collection** clears all bits when marking begins and sets the bit for every live indexed external.
- A **minor (nursery) collection** does the same only for indexed externals created since the last collection — so short-lived externals are reclaimed quickly after a minor GC, and older ones after a full GC.

**How your host sweeps dead indices (zero export calls required):**
1. Compare `external_marks.cycles` against the last value you saw. If unchanged, nothing new was collected — stop.
2. Check the `u64` marking flag at `gc_marking_addr()`. If it is **non-zero**, an incremental major GC is still in progress and `0` bits aren't final yet — try again later.
3. Otherwise, for every index `n` your host currently considers in use: check bit `n % 8` of byte `memory[base + (n >> 3)]`. If it is **`0`**, no live Scheme object references index `n` anymore — drop the host resource and recycle index `n`!

### Reporting Off-Heap Memory Pressure (`gch_charge`)

To the GC, an external looks tiny (just 8 bytes), even if it owns a 10 MiB image buffer or file handle on the host side. Use `gch_charge` to tell the GC about off-heap memory attached to externals:

```text
gch_charge(bytes: i64, against_heap: u32) -> i32
```

Pass a **positive** `bytes` when allocating host resources, and the matching **negative** `bytes` (with the same `against_heap` flag) when you drop them during a sweep:

- **`against_heap = 0` (GC pacing only):**
  Tells the collector to trigger minor and full collections sooner so dead externals get swept promptly. Never fails with out-of-memory.
- **`against_heap = 1` (hard arena budget):**
  Also counts `bytes` directly against `gc_init`'s arena limit. If it doesn't fit, the runtime runs a full collection and returns `-ERR_OUT_OF_MEMORY` — your host should then sweep any newly freed externals, refund their bytes with a negative `gch_charge`, and retry.

> **Tip:** Even if your host objects are small, charge a nominal amount per external (for instance, the Rust host charges 128 bytes per external, batched in 8 KiB chunks). Otherwise a script allocating millions of externals in a loop won't trigger GC often enough to keep your host slot table from growing unboundedly.

> **Note on "host objects":** Older designs had host-backed virtual tables, vectors, and strings. Those are gone. For small data that Scheme reads frequently, copy it into regular Ragwort vectors, strings, or shaped tables (`gch_shape_from_scratch` + `gch_shaped_table`); for large, mutable, or native resources, keep them on your host behind an `External` and expose host functions to operate on them.
