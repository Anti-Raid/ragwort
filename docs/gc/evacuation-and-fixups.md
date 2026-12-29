# Evacuation & Fixups (ELI5)

Part of the [Collector Design](DESIGN.md).

This guide explains **how Ragwort moves objects to clean up fragmentation without breaking pointers**, in plain English with concrete examples.

---

## 1. The problem: Swiss-cheese memory

Imagine a notebook where each page has 32 lines. You write lots of short notes, then erase most of them — except **one tiny sticky note left on every page**:

```text
Page 4:  . . . ■ . . . . . . . . . . . . ...   (only 1 live object left!)
Page 5:  . . . . . . ■ . . . . . . . . . ...   (only 1 live object left!)
Page 6:  . ■ . . . . . . . . . . . . . . ...   (only 1 live object left!)
```

Even though Pages 4, 5, and 6 are 95% empty, **none of them is completely empty**, so the collector can't hand any of them back as a clean whole page (and a big object can't fit across them).

**Evacuation** fixes this by copying those few lonely survivors onto another page and freeing Pages 4, 5, and 6 completely.

The hard question is: **if you move an object from word `4100` to word `9020`, how do you update *every* pointer in the entire heap that still says `4100` — without scanning the entire heap all over again?**

---

## 2. How Ragwort solves it in 3 steps

Ragwort only evacuates during the **atomic pause at the end of a major cycle** (never during a minor, and never during a non-moving collection inside a mutation).

### Step A: Pick the "moving out" pages *before* marking starts (`Heap::start`)

Before major marking even begins, the collector looks at how full each page was after the *previous* cycle.

- Pages that are **mostly empty** (live words ≤ half a page) and **not** `LARGE` or `SEGMENTS` pages get flagged **`EVACUATING`** in their page record.
- Once a page is flagged `EVACUATING`, the allocator stays off it (`next_hole` skips it) so no new objects move into a house that's about to be demolished.
- It only bothers evacuating if it picks at least **2 candidate pages** (or 1 when `evacuate_all` is forced in tests).

> **Why decide *before* marking?** Because marking is about to walk every live pointer in the heap anyway! Deciding early lets marking build a "change-of-address" list for free while it walks.

### Step B: Record every pointer into an `EVACUATING` page (`work.fixups`)

While marking walks through every live object `owner` (in `Heap::trace_parts` → `Heap::note`), whenever it sees a slot at word `owner + at` pointing to a `target`:

```text
Is `target` sitting on a page flagged EVACUATING?
  ├─ No  → do nothing extra.
  └─ Yes → write `(owner, at)` into `work.fixups`!
```

**What if the program mutates a pointer *between* incremental marking slices?**
Suppose the program is running between two marking slices and writes a pointer to an `EVACUATING` object into an already-marked object `owner`. The write barrier (`Heap::shade_marked` in `gc/mod.rs`) catches it immediately:
1. Marks `target` so it won't be lost.
2. Sees `self.m.evacuating && self.in_evacuation(target)` → appends `(owner, slot - owner)` to `work.fixups`!

So by the time marking finishes, `work.fixups` contains **every heap slot that points into any `EVACUATING` page**.

### Step C: Copy survivors, leave forwarding addresses, then rewrite (`Heap::evacuate`)

Now comes the atomic phase (`Heap::evacuate` in `gc/mod.rs`). Everything happens in two clean passes:

#### Pass 1 — Move live objects & leave a forwarding note
For every `EVACUATING` page, the collector scans `Starts & Marks` (only the live objects on that page) and calls `move_object(old_index)`:

1. Try to allocate space on a non-evacuating page (respecting the safety caps below).
2. Copy the object's header + fields + items to `new_index`.
3. Mark `new_index` in its destination page's `Starts`, `Marks`, and `Lines` bitmaps.
4. Overwrite the **old** header word at `old_index` with a **forwarding address**:
   ```text
   old_header = FORWARDED_BIT | (new_index << 32)
   ```
   Think of this like a mail-forwarding sticker on your old mailbox: *"I moved to `new_index`!"*

#### Pass 2 — Rewrite every pointer
Now the collector fixes pointers in **all** known places:
1. Arena roots (`m.roots`), host roots (`m.host_roots`), Rust `Root` handles (`m.handles`), `Kept` slots (`m.kept`), and every stack (`StackRecord::fix`).
2. **Weak and ephemeron holders** (`work.weaks`, `work.ephemerons`).
3. **Every `(owner, at)` in `work.fixups`!**

Here's the clever part of Pass 2 for `work.fixups`:
**What if `owner` ITSELF was also on an `EVACUATING` page and moved too?!**

```text
Before evacuation:
  Object A (at word 4100, EVACUATING) ──field 0──▶ Object B (at word 5200, EVACUATING)
  work.fixups recorded: (owner = 4100, at = 1)

After Pass 1 (both moved!):
  Word 4100 now says: FORWARDED → 9000   (A's new home)
  Word 5200 now says: FORWARDED → 9040   (B's new home)
  At word 9000, A's copy still has field 0 = 5200 (stale!)

During Pass 2 for fixup (4100, 1):
  1. `let object = self.resolve(4100)` → follows forwarding sticker → 9000!
  2. Look at slot `9000 + 1` → sees 5200.
  3. `fix_value` / `fix_index` calls `resolve(5200)` → follows forwarding sticker → 9040!
  4. Writes 9040 into slot `9000 + 1`!
```

Because `fixups` stored `(owner, offset)` instead of a raw slot address, **it works even when both the source AND the target moved in the same pause!**

---

## 3. What if evacuation runs out of space? ("Opportunistic" evacuation)

Moving objects needs empty destination space. What if the heap is already pretty full and there isn't enough free room to move *every* object off the `EVACUATING` pages?

Ragwort doesn't crash or OOM! Before Pass 1 starts, it sets two caps:
- **`to_room` = half of free room** (`m.room() / 2`, or unlimited if `evacuate_all` is set for tests).
- **`to_fresh` = half of remaining budget before reserve** (`budget.room_past(used) / 2`), so evacuation doesn't burn the whole budget on fresh pages that frozen values might need.

If `move_object` can't find room within those caps:
- **It simply leaves that object where it is!** (No `FORWARDED` header is written.)
- Any pointer to it still resolves to its old address (`resolve()` sees no `FORWARDED` bit and returns the same index).
- At the end, the collector rebuilds the line map of any `EVACUATING` page where some objects stayed behind, so those lines remain marked in-use while everything that *did* move becomes free!

---

## 4. What happens to caches that remember object addresses?

Some tables hash keys by their **object address** (identity hashing — e.g. hashing a mutable vector or procedure by its word index), and inline caches (`LiteCell` / `table_reads` hint cells) remember a `TableShape`'s address.

When an object moves during evacuation, its index changes! Two counters tell caches to refresh:
- **`Mutation::moves`** increments every time an evacuation actually moved objects. Identity-hashed tables (`gc/table.rs` and `table.rs`'s `epoch` field) compare their stored epoch against `moves` and rehash themselves on next lookup.
- **`Arena::hint_changes`** increments on moves *and* whenever a `TableShape` or `Symbol` dies (`note_death`), invalidating inline-cache hint cells so a newly allocated shape at the same old address can never fool a stale cache!

---

## 5. Why `nonmoving` collections are different

Whenever compiled Scheme code or a host export is inside an active `Mutation<'gc>`, Rust or Wasm locals on the native stack might hold raw heap indices that the collector cannot rewrite.

So:
- `Arena::maybe_collect(&mut self)` (between runs) **can evacuate**.
- `Mutation::maybe_collect_nonmoving(&self)` / `Mutation::collect_nonmoving(&self)` (during a run) **never evacuates** — `Heap::start` skips picking `EVACUATING` pages, and if a major cycle was already in progress with `EVACUATING` pages picked, `collect_nonmoving` cancels evacuation for that cycle before running `atomic()`.
