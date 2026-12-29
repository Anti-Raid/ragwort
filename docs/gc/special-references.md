# Special References & Subsystems (ELI5)

Part of the [Collector Design](DESIGN.md).

Regular heap objects (pairs, vectors, strings, tables) are simple: if something points to them, they stay alive; otherwise they die.

But a real language runtime has **six special kinds of things** that don't fit that simple rule. Each one lives in its own small file under `runtime/common/types/src/gc/`. Here's how every single one works in plain English.

---

## 1. Weak references & Ephemerons (`gc/mod.rs`, `gc/table.rs`)

### Weak references ("look, don't hold")
A **weak reference** lets you point at an object *without* keeping it alive (useful for caches or parent→child shape trees like `ShapeChildren`).
- During marking, the collector **does not mark** the target of a weak slot — instead it adds the holder to `work.weaks`.
- During the atomic pause (after marking is done), the collector visits `work.weaks`. If a target wasn't marked, it **clears the slot to `0`** (so the program can never see a dead object).

### Ephemerons ("keep the value alive *only if* the key is alive")
Suppose you want a side-table attaching metadata to arbitrary objects (like JavaScript's `WeakMap`):
```text
ephemeron-table[ key_obj ] = value_obj
```
You want `value_obj` to stay alive **only as long as `key_obj` is alive** — even if `value_obj` itself holds a pointer back to `key_obj`!
- A plain weak key doesn't work if `value_obj` points back to `key_obj`: `value_obj` would keep `key_obj` alive forever (a memory leak!).
- **How `Heap::trace_ephemerons` solves it (the fixed-point loop):**
  1. During normal marking, when the collector sees an ephemeron holder, it adds it to `work.ephemerons` and **does not** trace its keys or values yet.
  2. Once normal marking finishes, `trace_ephemerons` loops:
     - Walk every ephemeron `(key, value)`.
     - If `key` is **already marked** (or is an immediate like a fixnum, which is always alive), mark `value`!
     - If any new values were marked in this pass, drain `work.gray` (which might mark *another* ephemeron's key!) and **repeat the loop**.
  3. Stop as soon as a full pass marks nothing new.
  4. Any ephemeron whose `key` is *still* unmarked is dead — clear it!

**Example of a chain (`k1 → k2 → k3`):**
- Pass 1: `k1` is live (held by a root) → marks `v1` → draining `v1` marks `k2`!
- Pass 2: `k2` is now live → marks `v2` → draining `v2` marks `k3`!
- Pass 3: `k3` is now live → marks `v3`!
- Pass 4: nothing new marked → done!

**Why order matters in `Heap::atomic`:**
1. Settle **ephemerons** first (they might mark more live objects!).
2. Clear **weak references** second (now we know the final truth of what's alive!).
3. **Evacuate** last (rewrite both surviving ephemerons and surviving weak pointers to their new addresses!).

---

## 2. Off-heap `Frozen<T>` values (`gc/frozen.rs`)

Some data doesn't belong in the GC's `u64`-word pages — like a `LiteBody` (compiled bytecode + jump tables), a long string's `Store` (`Box<[u8]>`), or a source file's `SyntaxText`.

You want a GC object (like `LiteCode`) to own a normal Rust value `T` and let Rust code read `&'gc T` **with zero `unsafe`**.

### How `FrozenTable` makes that safe without `unsafe`
1. **Chunked slots that never move:** `FrozenTable` is an array of chunks (`Box<[OnceCell<Box<[Slot]>>]>`). Chunk 0 has 64 slots, chunk 1 has 128, doubling up to 8,192 slots per chunk. Because chunks are never reallocated or moved, once a `Box<dyn Any>` is placed in a `Slot`'s `OnceCell`, **its address in memory never changes**!
2. **Fields hold `id + 1`:** A `Frozen<T>` field on a GC object just stores a 32-bit slot ID (0 = empty).
3. **Zero-`unsafe` lifetime safety:**
   - While a `Mutation<'gc>` is open, `FrozenTable` **never empties any slot** — it only marks live slots during collection and pushes dead IDs onto `dead: Vec<u32>`.
   - Dead slots are actually dropped later in `free_dead` (called from `Arena::finish` / `Arena::free_refunded`), which requires **`&mut Arena`** — so Rust's borrow checker proves no `&'gc T` reference can still exist when a frozen value is freed!
4. **Generational too:** `FrozenTable` keeps a `young: Vec<u32>` list of frozen values created since the last collection, so minor GCs only check those instead of scanning the entire frozen table.

---

## 3. Compiled code forms (`gc/code.rs`)

When Ragwort compiles Scheme into Wasm modules, each form has a **program vector** (holding its constants and module reference) stored in a host root slot.

Normally a host root slot keeps its object alive forever — which would leak compiled code that's no longer reachable!

### How `Forms` garbage-collects dead compiled code
1. **Weak root slots in a major:** `Forms` keeps a bitset (`slots`) of which host root slots belong to compiled forms. During a **major** collection, those root slots are skipped as strong roots.
2. **Two ways a form stays alive:**
   - **Reachable closures:** Any live object with a `slot::Function` field (like `WasmClosure` or `WasmCaseClosure`) calls `mark_function(func_idx)`, which looks up `owners[func_idx]` and marks that form's program vector!
   - **Waiting stack frames (`ReturnFinder`):** What if there's no closure left pointing to function `F`, *except* a suspended coroutine or captured `call/cc` continuation is paused halfway through `F` waiting to return into it? The GC doesn't know how to parse continuation records itself, so during `settle_code`, it calls the runtime's **`ReturnFinder`** callback on every live `#[records]` object (coroutines/continuations). `ReturnFinder` reports every return function index on those stacks, marking those forms (and draining newly marked constants) until nothing new is found!
3. **Why non-moving collections keep all forms:** When code is actively running on the native Wasm stack, frames on the native stack aren't visible in `#[records]` objects yet. So minors, non-moving collections, and `hold_code` always keep every form alive.
4. **Cleanup:** Any form still unmarked at the end of a major has its host root slot cleared to `0` and is added to `dead`, so the host (`Linker::free_dead`) can later drop the Wasm instance and recycle its table slots!

---

## 4. Stacks & Lingering Segments (`gc/stack.rs`)

Each coroutine's call stack lives in a GC-allocated `Segment` object (a contiguous slice of `u64` value slots).

### Why `SEGMENTS` pages are special
Stack segments tend to be large, long-lived, and frequently written to without write barriers while a coroutine runs. Putting them on dedicated `SEGMENTS` pages keeps them out of normal object allocation holes (`next_hole` skips `SEGMENTS` pages) and prevents them from mixing with short-lived young objects.

### The "Lingering Segment" trick (why coroutine switches are fast)
While a coroutine is **actively running**, compiled code writes values straight into its `Segment` **without running write barriers** (way too expensive on every stack push!).
- Normally, when a coroutine yields or switches to another coroutine, you'd have to **retire** its segment:
  1. Run a write barrier over every live slot (`0..top`), and
  2. Zero/void out any dead slots written above `top` (`top..written`) so old garbage doesn't accidentally stay alive.
- Doing that on **every** `co/resume` ↔ `co/yield` ping-pong was slow!
- **The trick:** Instead of retiring immediately, leaving a segment marks it **`LINGERING`** (packing the `LIVE` and `DEAD` slot counts right into bits of `Segment`'s field 0!) and adds it to `Meta::lingering` (up to `MAX_LINGERING = 256`).
  - If that coroutine **resumes again before the next GC**, it simply re-attaches the lingering segment as-is — **zero barrier cost, zero slot clearing!**
  - Right before **any** GC starts (`minor`, `start`, `evacuate`), **`Heap::settle_stacks()`** runs and retires all lingering segments at once!

---

## 5. External Host Marks (`gc/host_marks.rs`)

Hosts (Rust or JS) can store their own native objects (file handles, DOM nodes, Rust `Rc`s) in a host-side array and hand Scheme a tiny 1-word `External` token holding an index `n`.

How does the host know when Scheme dropped the last `External(n)` so the host can free slot `n`?

### How `HostMarks` works (a shared bitset with sticky bits)
- `HostMarks` keeps **two** bitsets in linear memory:
  - **`words`** (exposed to the host at `MarkWindow.base`): 1 bit per external index `n`.
  - **`old`**: a snapshot of `words` as the last collection left it (the indices referenced by **old** objects).
- **When an `External(n)` is created:** bit `n` in `words` is set immediately (so it's born alive).
- **During a Major GC:** `clear()` zeros all of `words`, tracing sets bit `n` for every live `External(n)` it reaches, and `finish()` copies `words → old` and bumps `MarkWindow.cycles`.
- **During a Minor GC:** `clear_young()` copies **`old → words`** (keeping all old externals marked, clearing only young ones!), tracing marks every surviving young `External(n)`, and `finish()` copies `words → old` and bumps `MarkWindow.cycles`.
- **On the host:** whenever `MarkWindow.cycles` changes, the host sweeps its array — any index whose bit in `words` is `0` is dead and can be freed!

---

## 6. Quick tour of the remaining helper files

| File | Plain-English job |
|---|---|
| [gc/slot.rs](file:///Users/lunaxwillow/ragwort/runtime/common/types/src/gc/slot.rs) & [gc/raw.rs](file:///Users/lunaxwillow/ragwort/runtime/common/types/src/gc/raw.rs) | Typed wrappers (`Member<T>`, `Weak<T>`, `Frozen<T>`, `Slots<'gc, S>`) used by `#[derive(Object)]`. They make it impossible to write a GC field without firing the right write barrier, and brand every pointer with `'gc` so it can't escape a `Mutation<'gc>`. |
| [gc/table.rs](file:///Users/lunaxwillow/ragwort/runtime/common/types/src/gc/table.rs) | Internal GC-aware hash tables (including identity-hashed tables that check `Mutation::moves` and rehash themselves automatically after evacuation). |
| [gc/root.rs](file:///Users/lunaxwillow/ragwort/runtime/common/types/src/gc/root.rs) | Long-lived Rust roots (`Root`, `ForeignRoot`) and `Kept` temporary root slots that survive across moving collections (`Heap::evacuate` updates them automatically). |
| [gc/scratch.rs](file:///Users/lunaxwillow/ragwort/runtime/common/types/src/gc/scratch.rs) | `ScratchVec<'gc, T>` — a temporary growable vector charged against the arena's memory `Budget` (so hostile inputs can't blow up native Rust heap memory outside the tenant's byte limit!). |
| [gc/freed.rs](file:///Users/lunaxwillow/ragwort/runtime/common/types/src/gc/freed.rs) | Tracks runs of empty pages so `give_back` can hand unused memory back to the OS on native builds. |
