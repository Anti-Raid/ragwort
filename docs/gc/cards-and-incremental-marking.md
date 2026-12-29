# Dirty Cards & Incremental Marking (ELI5)

Part of the [Collector Design](DESIGN.md).

This guide walks through two of the trickiest parts of the collector:
1. **How dirty cards find pointers inside huge objects without rescanning the whole object.**
2. **What happens when the program mutates the heap *in the middle* of a major GC cycle** (step-by-step traces of the 4 classic races).

---

## Part 1: Dirty cards & giant objects

### The problem with giant vectors and tables
Remember from [DESIGN.md](DESIGN.md): a minor collection only traces **young** objects, plus any **old** object on a **dirty card** (a 512-byte / 64-word slice of memory that was written to).

Now suppose you have an old **10,000-element vector** (`80 KiB`, spanning **20 pages** and **160 cards**), and your program sets **one single slot**:

```scheme
(vector-set! big-vec 7500 (string-append "a" "b"))
```

That sets **1 dirty card bit** (say, card 3 on page 14). Now the minor collector arrives at card 3 of page 14 and faces two problems:
1. **Where does the object even start?** Page 14 doesn't have the vector's header — the header is way back on page 0!
2. **Do we have to scan all 10,000 elements?** If we did, changing 1 slot in a huge vector would make minor GC super slow!

### How Ragwort solves both (`start_at_or_before` + `trace_card`)

#### 1. Finding the header fast (`Heap::start_at_or_before`)
Every page record has a `Starts` bitmap (1 bit per word where an object header begins).
To find what object covers the start of the dirty card (`from`), the collector walks backwards in `Starts`:
- On a normal page, it scans backwards a few words and immediately hits the header bit.
- On a **`LARGE` page** (part of an object bigger than a page), the page record stores **`record.large()` = the first page of that large object**! So instead of walking backwards through 14 empty pages one by one, `start_at_or_before` **teleports straight to page 0 in one jump**!

```text
Page 0  [LARGE -> 0]:  header of big-vec (Starts bit set!) ... items 0..510
Page 1  [LARGE -> 0]:  items 511..1022
  ...
Page 14 [LARGE -> 0]:  items ... [DIRTY CARD: items 7488..7551] ...
                                      │
                       start_at_or_before jumps straight back to Page 0!
```

#### 2. Scanning *only* the dirty card's 64 words (`Heap::trace_card`)
Once it finds `big-vec`'s header at `index`, `trace_card` checks if `big-vec` has reference-holding items (`Values`, `Members`, or `Weaks`):
- **Fixed fields** (if any) are traced at most once (`if first`).
- **Items** are clamped to the intersection of the object and the dirty card:
  ```rust
  let from = card.start.max(items_start);
  let to   = card.end.min(items_start + traced_items);
  ```
- Only those **≤ 64 words** get scanned! The other 9,936 elements of `big-vec` aren't even touched!

*(Extra trick for stack `Segment`s: `traced_items` reads the active stack top in field 0, so unused slots above the stack pointer are skipped too!)*

#### 3. What about weak items on a dirty card? (`work.weak_runs`)
Suppose an old object holds `Items::Weaks` (like a table's weak child list `ShapeChildren`), and a young object was stored into slot 5 of it, dirtying that card.
- A weak slot should **not** keep the young object alive — instead, if the young object dies in this minor GC, the weak slot must be **cleared to `0`**!
- So when `trace_card` sees `Refs::Weaks`, instead of marking those slots, it pushes `(from, to)` onto **`work.weak_runs`**.
- After the minor finishes marking all live young objects, it loops over `work.weak_runs` and zeros out any slot pointing to a young object that didn't survive!

---

## Part 2: Incremental marking — the 4 tricky interleavings

In a **major cycle**, the collector doesn't mark the whole heap in one giant pause. It runs in small slices (`Phase::Marking`), letting Scheme code run in between.

Think of objects as having three colors during a major cycle:
- **White** (unmarked): the collector hasn't seen it yet. If it's still white at the end, it's garbage!
- **Gray** (marked, sitting in `work.gray`): the collector knows it's alive, but hasn't looked at its fields yet.
- **Black** (marked, already popped from `work.gray`): the collector already scanned all its fields and won't look at it again!

The **Golden Rule** of incremental marking:
> **A Black object must NEVER be left pointing to a White object** (unless something else marks that White object), otherwise the White object would be freed while still in use!

Here's how Ragwort handles all 4 things the program can do between slices:

### Race 1: Program stores a White object into a Black object
```text
Slice 1:  Collector marks Table T (now Black). String S is still White.
Program:  (table-set! T 'k S)   <-- Black T now points to White S!
```
**How Ragwort prevents losing `S`:**
Ragwort uses a **Dijkstra-style insertion write barrier** (`Heap::barrier_ref` → `Heap::shade`):
- When writing `target` into `owner`: if `owner` is **marked** (`Bits::Marks` is set), AND `phase == Phase::Marking`, the barrier immediately calls `self.mark(target)`!
- `S` instantly turns **Gray** (marked + pushed to `work.gray`). Black → White is impossible!

*(Note: Why is a weak-reference write exempt from shading? Because a weak ref must NOT keep its target alive! `barrier_ref` is only called for strong references; weak writes dirty the card for `weak_runs` without marking the target.)*

### Race 2: Program allocates a brand-new object during `Phase::Marking`
```text
Slice 1:  Collector is halfway through marking.
Program:  Allocates a brand-new Pair P and puts it in a local variable or Black table.
```
If `P` were allocated **White** (unmarked), and got stored into a Black object (or held in a stack slot already scanned), `P` could be freed at the end of the cycle!

**How Ragwort prevents losing `P`:**
During `Phase::Marking`, new objects are **allocated already marked (Black)**!
- Wait: what if `P` is created holding a White child `W`? Any constructor that stores a reference into an already-marked object (or writes its fields at allocation) shades/marks it — or the barrier marks `W` if stored later.
- Downside? If `P` becomes garbage before the major finishes, it survives this cycle ("floating garbage") and gets freed in the next cycle — a tiny, standard trade-off for fast incremental GC.

### Race 3: Program allocates into a page that hasn't been swept yet (`Phase::Sweeping`)
After the atomic phase finishes, the collector switches to **`Phase::Sweeping`**, which sweeps pages lazily (a few per slice) instead of all at once.

```text
Atomic finished:  Page 7 has old dead objects, hasn't been swept yet.
Program:          Needs a new hole -> allocator picks Page 7!
```
If the allocator handed out memory on Page 7 *before* sweeping it, it wouldn't know which lines are free — and worse, a later sweep pass would wipe out the brand-new object!

**How Ragwort prevents that:**
- Before the allocator touches any unswept page (`sweep_before_use`), it sweeps that **one page** on the spot, clearing dead start bits and computing its free lines.
- Whenever the allocator claims free lines for a new hole, it immediately marks those lines **in-use** so no later sweep can touch them.

### Race 4: A non-moving collection runs *inside* an active major cycle
Suppose a major cycle is halfway through `Phase::Marking` (and had planned to evacuate Pages 4 and 5), when compiled Scheme code runs out of nursery/heap room mid-execution and calls `collect_nonmoving()`.
- Remember: **we cannot move objects while compiled code is on the native stack!**
- So `collect_nonmoving()`:
  1. **Cancels evacuation** for this cycle (`evacuating = false`, clears `EVACUATING` page flags and `work.fixups`).
  2. Finishes the rest of marking, runs `atomic()` **without moving anything**, and sweeps to free dead lines/pages right away.
  3. Keeps all compiled code forms alive (`code.rs` never drops forms during a non-moving collection, because the native stack might be running inside one!).

---

## Quick cheat sheet: Who does what during a write?

When you write `owner.slot = target` (for a strong pointer):

| Is `owner` marked? | Current GC phase | What `barrier_ref` does |
|---|---|---|
| **No** (young, outside Marking) | `Idle` / `Sweeping` | **Nothing!** (Fast path — young objects are always traced in a minor.) |
| **Yes** (old) | `Idle` / `Sweeping` | Sets the **dirty card** bit for `slot` (so the next minor scans it). |
| **Yes** (Black/Gray) | `Marking` | Sets the **dirty card** bit **AND** calls `shade`: marks `target` Gray, and if `target` is on an `EVACUATING` page, records `(owner, offset)` in `work.fixups`. |
