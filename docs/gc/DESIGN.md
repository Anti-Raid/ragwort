# Collector design

This document lays out exactly how Ragworts GC code works.

Note that all bits up to misc have been human reviewed.

### Deep-dive guides (plain-English / ELI5)
- [Evacuation & Fixups](evacuation-and-fixups.md) — how moving objects works without losing pointers (`EVACUATING` pages, `fixups`, `FORWARDED` headers, opportunistic fallback, and cache invalidation).
- [Dirty Cards & Incremental Marking](cards-and-incremental-marking.md) — how dirty cards scan giant objects without rescanning everything (`start_at_or_before`, `trace_card`, `weak_runs`), plus step-by-step walkthroughs of the 4 incremental marking & lazy-sweeping races.
- [Special References & Subsystems](special-references.md) — weak references, ephemeron fixed-point chains, off-heap `Frozen<T>`, compiled `Forms` + `ReturnFinder`, lingering stack `Segment`s, `HostMarks`, and the helper modules (`slot.rs`, `table.rs`, `root.rs`, `scratch.rs`).
- [Budget, Reserve & Pacing](budget-and-pacing.md) — how the memory budget, emergency reserve, nursery/major pacing math, cramped cycles, starvation (`STARVED_FREE`), and OOM retry work.

## Basic Knowledge

The heap is structured as a region of `Cell<u64>` words, and a reference is a word index.

A *page* is 4 KiB and is split into 32 lines (128 bytes per line) which yields a total of 16 words per line. These lines exist purely for bookkeeping purposes and an object may straddle several lines if needed. When marking, each page tracks if any lines (32 lines per page as stated above) touch a live object. Lines which do not touch a live object are considered free (hence enabling for no per-object metadata). See below picture for illustration:

one page, 32 lines:   ■ ■ . . . ■ . . . . ■ ■ ■ . . ■ …
                          └hole┘  └─hole─┘       └hole┘
                          
■ = line touched by a live object     
. = free line

This design means that allocating an object requires the allocator to merely find the next hole (consecutive free lines) from the free lines within a page. Once found, the allocator can just do a quick bump allocation (as a reminder, a bump allocator works by moving a pointer fowards to hand out the next free stretch of memory). As the allocator already keeps track of `cursor` (first free word of current hole) and `end` (last free word of said hole + 1), the bump allocator can merely do (as a fast path):

```rust
let at = cursor;          // the new object starts here
if at + size <= end {     // does it fit in what's left of the hole?
    cursor = at + size;   // "bump" the cursor past it
    // write the header at `at`followed by the fields
}
```

For example, assume the allocator just found a hole from word 1000 to word 1032, which is two free lines.

| Step | Allocates | `at` | `cursor` after |
| -----| --------- | ---- | -------------- |
| start	| –	| –	| 1000 |
| pair (3 words) | 1000–1002 | 1000 | 1003 |
| pair (3 words) | 1003–1005 | 1003 | 1006 |
| vector, 20 items (21 words) | 1006–1026 | 1006 | 1027 |
| another 21-word vector | doesn't fit: 1027 + 21 > 1032 | – | – |

On that last allocation the fast path fails, so ``reserve_slow`` takes over. It finds the next hole and sets ``cursor`` and ``end`` to it. If no hole is left, it may run a collection first or take a fresh page. Then the allocation bumps from the new hole. Words 1027–1031 stay empty until the next collection.

**Why it matters for Ragwort**: Compiled Scheme code can avoid calling into the runtime to allocate in the fast path. ``cursor`` and ``end`` live in the repr-C ``Bump`` struct at a fixed address (``Arena::alloc_window``). Generated wasm loads them, compares, stores the new cursor and writes the object directly (see ``FastPaths::alloc_object`` in ``ragwort-wasm-inline``). A call to the runtime only happens when the holes run out.

### Generations

Every object has a mark bit. Outside a major collection, a set bit means "this object has already survived a collection", which makes it old. A clear bit means "allocated since the last collection", which makes it young. Most garbage is young (see the generational hypothesis), so the cheap collection only looks at young objects.

### Minor collection (cheap, frequent)

The goal is to free dead young objects without looking at the old heap at all.

1. **Start from the roots**. Roots are the places that hold values from outside the heap: the arena's root slots, host handles, and the live frames of each stack. Every object reachable from them is alive.
2. **Follow references, but stop at old objects**. Marking an object means setting its bit and then following its fields. An old object's bit is already set, so the collector stops there. This observation is what keeps a minor cheap as it never walks the old heap.
3. **The problem**: an old object can point to a young one, for example when you store a new string into an old table. The collector stopped at the old table, so it would never find the string and would hence free it.
4. **The fix is dirty cards**. The heap is divided into 512-byte *cards*. Whenever code stores a reference into an old object, the write barrier sets a bit for that card ("something on this card changed"). During a minor, **the collector also visits the old objects on dirty cards** and follows their fields (that's how it finds the new string).
5. **Free the dead young objects**. Any young object still unmarked is dead. The collector only needs to check the pages it handed out for new allocations since the last collection, because young objects can only be there.
6. **Survivors keep their mark bit**, so they're old from now on. That's what "sticky" mark bits means: the bit from this collection stays set.

A minor never frees old objects. An old object that has died stays until the next major.

### Major collection (rare, whole heap)

The goal is to find every dead object, old ones included.

1. **Clear every mark bit in the heap**, so that "marked" means "reached in this collection".
2. **Mark everything reachable from the roots** in slices (so the work is split into small chunks spread out over time) a.k.a incremental marking.
3. **Atomic phase**. This is one uninterrupted pause at the end of marking. It catches anything the program changed between slices, clears weak references to dead objects, and optionally evacuates (it copies the few live objects off mostly-empty pages so those pages become free hence avoiding fragmentation)
4. **Sweep lazily**. Sweeping means going through each page and turning lines with no live objects back into free space. "Lazily" means pages aren't swept all at once: each one is swept either in a later slice or just before the allocator wants to use it.


## The details

The sections above explain the ideas. This part shows where everything lives and which rules the code keeps so that the ideas
work. Names in backticks are the Rust items, so you can jump straight to the code.

### Sizes at a glance

| Unit | Words | Bytes | Constant |
|---|---|---|---|
| Page | 512 (2048 with the `pages-16k` feature) | 4 KiB | `PAGE` |
| Line | 16 | 128 | `LINE` |
| Card | 64 | 512 | `CARD` |

So, with the default page size, a page has 32 lines and 8 cards.

### Page 0 is never used

No object is ever put on page 0. That frees up the index `0` to mean "no object", which is handy for fields that may point at nothing (member and weak fields). This is why `Meta::used` starts at 1 (`Arena::try_new`).

### Page records: the collector's notebook

Each page has a small record of `PAGE_WORDS` words kept in a separate region (`RecordWords`) rather than next to its objects. The record is where the collector notes what it knows about the page: which words start an object, which objects are marked, which lines are in use etc. Keeping collector notes and objects apart means object memory holds nothing but objects, and compiled code can find a page's record by plain arithmetic.

What's in a page's record, in order:

| Words | What it holds | Who writes it |
|---|---|---|
| `0..PAGE/64` | **start bits**: one bit per word, set where an object begins (`Bits::Starts`) | allocation and `move_object`; `sweep_page` clears the bits of dead objects |
| `PAGE/64..2*PAGE/64` | **mark bits**: one bit per word, set on the start of each marked object (`Bits::Marks`) | `Heap::mark`; `Heap::start` clears them |
| `2*PAGE/64` | **dirty cards**: one bit per card | `Heap::dirty`, `barrier_range` |
| next 2 | **marked lines**: lines that hold a marked object (`Lines::Marked`) | `Heap::mark`, through `cover_lines` |
| next 2 | **used lines**: lines the allocator must skip (`Lines::Used`) | `next_hole`; `sweep_page` resets it to the marked lines |
| next 1 | **live words**: how many words were marked on this page this cycle (`Page::live`) | `Heap::mark`, `move_object` |
| last | **flags**, plus, for a large object, the index of its first page in the upper 32 bits | see below |

A record that is all zeros is simply an empty page. Whether a page has been handed back to the operating system is tracked separately, in `Meta::released`.

The flags:

| Flag | Meaning |
|---|---|
| `EVACUATING` | This page was picked this cycle to have its objects moved away, so the allocator stays off it (`next_hole`). |
| `SWEPT` | Swept since the last cycle finished marking. Brand-new pages start out swept (`fresh_pages`). |
| `COUNTED` | Had at least one object at its last sweep. `Meta::occupied` counts these pages. |
| `LARGE` | Holds part of a large object (see Allocation below). Such pages are never evacuated. |
| `SEGMENTS` | Holds stack segments. Cleared when a sweep finds the page empty (`sweep_page`). |

### What an object looks like

Every object starts with a one-word header, followed by its fixed fields, then its items (for example a vector's elements):

```text
word 0 (header):  [ item count or payload: bits 32–63 | bits: bits 17–31 | FORWARDED: bit 16 | type number: bits 0–15 ]
words 1 ...    :  fixed fields, then items
```

The `FORWARDED` bit is set only on an object that has been moved; see "What moves, and when". Types without items can store a
32-bit `header` field (`Count` or `Index`) in bits 32–63, and any type can store a 15-bit `Bits` field in bits 17–31 (used by
`Pair`, `External`, `Bytevector`, `Table`, and `TableRecord`). `Desc::size` gives an object's size in words (`TYPE_BITS` and
`FORWARDED` are the constants for these bits).

### What a value looks like

A `Value` is a 64-bit word with a tag that says what it is: a small number, a character, `#t`, a reference to an object, and so on
(see `Value` and its tag constants).

An object reference packs two things into one word: the object's **index** in the upper 32 bits, and its **type number** in bits
16–31 (`Value::object`). Because the type travels with the reference, asking "is this a pair?" needs no memory read at all
(`Value::downcast_tag`). And when the collector moves an object, it only has to rewrite the index half (`Heap::fix_value`).

Some fields store just a bare 32-bit index instead of a full `Value`: member fields and weak fields. A weak slot may also keep a
tag in its upper 32 bits, and clearing the slot keeps that tag (`Heap::clear_dead`).

## Types and descriptors

Every type of object has a **descriptor**, a `Desc`, that tells the collector which of its fields point at other objects: the
ones it follows while marking.

- A `Desc` says which fields hold values, members, weak references, host references, frozen values and ephemerons, and what
  kind of thing the items are. Only the first 64 fields can hold references (`Desc::layout` checks this).
- It also says which fields hold the number of a function of compiled code, and whether the type holds call records. Both keep code
  alive (see "Forms of compiled programs" below).
- If a type holds no references at all, there is nothing to follow. Such an object is marked but never queued for tracing
  (`Desc::traces` is cached for this, see `Heap::mark`).
- Types declared with a fixed number (through an object group) get exactly that number. Every other type gets a number counting down
  from `TYPES - 1`. Two types asking for the same fixed number is a bug and panics when they are registered
  (`type_index_slow`). The boxed flonum is always type 0.
- Compiled code can allocate objects itself, without going through Rust. Before it does, it must register the type with
  `Arena::register`, so the collector knows how to trace objects that Rust never made.

## Allocation, in detail

The first half showed the bump allocator. These are the rules that keep it safe.

- **Every object has its start bit set.** `Heap::reserve` and `Heap::reserve_segment` set it, `move_object` sets it on the copy,
  and compiled code's inline allocation sets it too (`FastPaths::alloc_object` in `ragwort-wasm-inline`).

  *Why it matters:* `Heap::mark` ignores any index whose start bit is clear. So an index that points into the middle of an
  object, or a made-up index, can never be marked. Card scanning also uses the start bits to find objects (`start_at_or_before`,
  `next_start`), and `Heap::resolve` only follows a forwarding header where a start bit is set.

- **The allocator only hands out free lines of pages that are already swept.** `next_hole` sweeps a page before reading its line
  maps (`sweep_before_use`) and marks the lines it claims as used straight away. It also skips `SEGMENTS` pages and `EVACUATING`
  pages.

  *Why it matters:* with lazy sweeping, a page might be swept after the program has started allocating into it again. Because the
  allocator always sweeps first, a fresh object can never be freed by the late sweep of its own page.

- **Large objects get pages to themselves.** An object of more than `PAGE - LINE` words gets its own run of pages, flagged
  `LARGE` together with the index of its first page (`reserve_slow`). These pages are never evacuated (`Heap::start`). The last
  page of a large object can still hold small objects in its leftover space, so `LARGE` is only cleared once the large object is
  dead (`sweep_page`).

- **Stack segments get pages of their own too** (`reserve_segment`, `next_segment_hole`). When a coroutine dies, its stack frees
  whole pages instead of leaving holes between live objects.

- **The bump window sits at a fixed address.** `Bump { cursor, end, young }` is a `#[repr(C)]` struct in a box, so compiled code
  can bump it directly (`Arena::alloc_window`). `young` counts the bytes allocated since the last collection.

- **`young_pages` lists every page allocated into since the allocator was last reset.** Those are the only pages that can hold
  young objects, which is why a minor only needs to sweep them (`next_hole`, `next_segment_hole`, `free_run`, `fresh_pages`).

- **While a major collection is marking, new objects are born marked** (`Heap::alloc` → `color_marked`). Otherwise an object made halfway through marking would look dead. Compiled code checks the `marking` word and,
  while it is set, calls the runtime instead of allocating inline (`FastPaths::alloc_object`).

## Old and young: sticky mark bits

The "Generations" section above gave the idea. Here are the exact rules.

- **Outside a major cycle, a set mark bit means "old".** Any object that survives a collection stays marked (`Heap::minor`:
  "Survivors stay marked, which makes them old"). An object allocated since the last collection is unmarked, so it is young.
- **A minor starts only from the roots and the dirty cards** (`mark_roots`, `scan_cards`). `Heap::mark` stops at any object that
  is already marked, so a minor never walks through old objects, except the ones on dirty cards. This means every reference
  from an old object to a young one *must* be on a dirty card, or the young object would be missed. Making sure of that is the
  write barrier's job (next section).
- **A minor only frees unmarked objects on young pages** (`sweep_young` → `sweep_page`, which keeps exactly the objects that are
  both started and marked). Old garbage waits for the next major.
- **Old frozen values are only reclaimed by majors.** A minor sweeps only young frozen values
  (`frozen.sweep_young`). Because minors can't free the old ones, the pacing
  counts them separately (`Meta::paced_bytes`).
- **Indexes of externals are freed by both.** The bits in `HostMarks` are sticky too: a minor first puts back the bits that the last
  collection left, and then marks the indexes of the young externals that it reaches.
- **During a major cycle, a mark means "reached in this cycle", not "old".** `Heap::start` clears every mark bit, line map, live
  count and card before marking begins.
- **No minor runs while a major cycle is in progress.** `Heap::minor` does nothing unless the collector is idle, so the young
  objects aren't collected separately while a major is marking or lazily sweeping.

## The write barrier

A **write barrier** is a small piece of code that runs every time the program stores a reference into an object. The collector
uses it to stay informed about changes it would otherwise miss.

- **Every store of a reference into an object goes through the barrier.** Generated setters in Rust apply it. A writer outside
  Rust, such as compiled wasm code, calls `Mutation::write_barrier` or applies the same rule inline.

  The rule itself is short. If the object being written into is **marked** (old), `Heap::barrier_ref` dirties the card of the slot
  and lists the page in `dirty_pages`. If it is **unmarked** (young), nothing needs to happen: a young object that is reachable
  gets traced by the next minor anyway. Compiled code reads the mark bits straight from the page records to skip the barrier for
  young objects (`Arena::records_addr`).

  *Example:* the program stores a brand-new string into an old table. The table is marked, so its card is dirtied. At the next
  minor, the collector visits that card, follows the table's fields and finds the string. Without the barrier, the string would
  be freed while the table still points at it.

- **While a major is marking, storing into a marked object also marks the new target** (`Heap::shade_marked`). This is called an
  *insertion barrier*. It guarantees a marked object never ends up pointing at an unmarked one, which would otherwise happen if the
  program moved a reference into an object the collector had already finished with.
- **During a cycle that will evacuate, a store also records a "fixup"** when its target sits on a page that is being evacuated
  (`Heap::shade_marked`). The collector already traced that slot before the store happened, so it needs this note to update the
  slot when the target moves.
- **Roots and active stack frames take no barrier.** They are cheap to rescan, so instead of tracking stores into them, every
  collection scans them all: `roots`, `host_roots`, and each stack's live frames (`mark_roots`, `StackRecord::trace`). The atomic phase scans them once more (`Heap::atomic`). See also
  [host root slots](../split/host/values-stack-and-memory.md#4-host-root-slots-long-lived-values).
- **A stack that moves off a segment owes a barrier for its live slots.** The segment it left is "lingering", and
  `settle_stacks` pays what is owed before the collector does anything else. `minor`, `start` and `work` call it first; `drain`,
  `mark_roots`, `sweep_young`, `evacuate` and `scan_cards` check in debug builds that nothing is still lingering.
- **Storing into an ephemeron dirties both of its cards but marks neither word** (`set_ephemeron_at`). An ephemeron's value may
  only be traced once its key is known to be alive (see "Weak references, ephemerons..." below), so the barrier mustn't mark it
  early.

## A major cycle from start to finish

A major goes through these phases:

```text
Idle ──start──▶ Marking ──work…──▶ (nothing left to trace) ──atomic──▶ Sweeping ──work… / sweep_before_use──▶ finish_cycle ──▶ Idle
```

1. **Start (`Heap::start`).** Settle the stacks, pick the pages to evacuate, clear the marks, line maps, live counts and cards,
   unmark frozen values, mark the roots, and switch to `Marking`.
2. **Mark in slices (`Heap::work(budget)`).** Each slice traces roughly `budget` bytes' worth of objects from the gray list (the
   objects that are marked but whose fields haven't been followed yet). When the gray list is empty, the slice runs the atomic
   phase, then spends the rest of its budget sweeping pages (`SWEEP_COST` per page).
3. **The atomic phase (`Heap::atomic`).** One uninterrupted pause that:
   - marks the roots again, since they have no barrier;
   - traces whatever that found;
   - settles ephemerons until nothing changes (`trace_ephemerons`);
   - settles which forms of compiled programs stay, and drops the others (`settle_code`);
   - clears weak references to dead objects (`clear_weaks`);
   - evacuates, if this cycle chose to;
   - sweeps frozen values;
   - clears every card, empties `young_pages`, resets the allocator, and switches to `Sweeping`.
4. **Sweep lazily.** Pages are swept in later slices, or just before the allocator wants one (`sweep_before_use`).
5. **Finish (`finish_cycle`).** Recount the occupied pages, set the threshold for the next cycle and the nursery size, switch back
   to `Idle`, and set `settle` so that `Arena::finish` gives free pages back (or refunds them; see "Giving memory back").

`Arena::collect` is the "do it all now" version: it finishes any cycle in progress, then runs a whole new one.

### When does a collection happen?

The host asks with `Arena::maybe_collect` when no compiled code runs, and with `Mutation::maybe_collect_nonmoving` while it does.
Both decide the same way (`Arena::pace`, `Heap::pace_nonmoving`):

- a **minor** runs when the young bytes, plus the bytes that the host reported for its externals since the last collection, reach
  the nursery size;
- a **new major cycle** starts when `paced_bytes` reaches the threshold, or when the arena is running short of room
  (`short_of_room`). Right after a minor, the bytes that the host reported before it do not count yet: the host first has to see
  which externals the minor freed;
- while a major is under way, a **slice** of its work runs whenever the debt (bytes allocated × pace) reaches `MIN_SLICE`. That
  is how the work gets spread over many short pauses instead of one long one.

## What moves, and when

Moving objects (evacuation) fights fragmentation, but it is dangerous: anything that remembers an object's old index is now wrong.
So moving is kept to a few safe moments.

- **Only the atomic phase of a major cycle moves objects** (`Heap::evacuate`), and only if `Heap::start` picked at least two
  pages to evacuate (or one, with `evacuate_all`). Minors never move anything.
- **A collection that runs inside a mutation never moves anything.** `Heap::start` won't plan an evacuation while `nonmoving` is
  set, and `collect_nonmoving` turns evacuation off for a cycle that is already running.
- **Nothing moves while a mutation runs, and the compiler enforces it.** Every entry point that may move needs `&mut Arena`, while
  running code (`Arena::mutate`) only holds `&self`, so the two can't overlap. Raw values held in Rust locals are tied to their
  mutation by the `'gc` lifetime, so they can't be kept past it.
- **A moved object leaves a forwarding address behind.** Its old header gets the `FORWARDED` bit and the new index in its upper
  32 bits (`move_object`). The copy is marked and the original unmarked, so the sweep frees the original.
- **Evacuation is opportunistic.** If an object finds no room to move to, it just stays where it is (`to_reserve`), and the line
  maps of the evacuated pages are rebuilt from whatever stayed. Copies may use at most half of the free room (`to_room`). Where
  memory can't be handed back to the system (wasm), new pages for copies may use at most half of the budget's room (`to_fresh`).
- **After moving, every reference the collector knows about is fixed up** (`Heap::evacuate`): roots, host roots, stacks
  (`StackRecord::fix`), the recorded fixups, weak holders and ephemeron holders. A reference kept anywhere else is stale after a collection, which is why hosts must keep values on the stack or in host root slots ([when objects move](../split/host/setup-and-gc.md#4-garbage-collection-rules-plain-english); [host root slots](../split/host/values-stack-and-memory.md#4-host-root-slots-long-lived-values)).
- **Caches keyed by object index must watch for moves.** `Mutation::moves` counts the collections that evacuated, and identity
  tables rehash after one (`gc/table.rs`). `Arena::hint_changes` also counts deaths of table shapes and symbols (`note_death`).
- **A stack segment moves when the runtime grows it.** Growing allocates a bigger segment and copies the frames across
  (`wasm/gc/src/coroutines.rs`, `grow`). This happens outside the collector, so compiled code re-reads the stack window after any
  call that may grow it ([the stack window](../split/internal/calling-convention-and-control.md#1-the-stack-window)).

## Mutations, the budget and the reserve

A **mutation** (`Arena::mutate`) is one stretch of Rust code that reads and writes objects. The arena also has a **budget**: a limit
on how much memory it may use in total.

There are four ways to collect:

| | may move objects | moves nothing |
|---|---|---|
| **everything** | `Arena::collect` | `Mutation::collect_nonmoving` |
| **only what is due** | `Arena::maybe_collect` | `Mutation::maybe_collect_nonmoving` |

- **Work is due** once the allowance is used up: the bytes that may be allocated before the next minor, major cycle or slice
  (`Meta::allowance`). Each collection sets a new one. `should_collect` tells whether work is due.

- **The budget counts everything the arena keeps:** committed pages together with their records (`PAGE_COST`), roots, stacks,
  frozen values, the collector's own tables and work lists (`charge_tables`), and explicit `Charge`s (`budget.rs`).
- **The last sixteenth of the limit is a reserve** (`limit / 16` at start, `Budget::new`). Think of it as a safety margin: an
  allocation that dips into the reserve still succeeds, but it makes a full collection due. An allocation
  that would go past the whole limit fails, and makes one due too (see the `budget.rs` doc comment).
- **A starved arena.** If less than `1 / STARVED_FREE` of the limit is free even after such a full collection,
  `Arena::maybe_collect` fails with `OutOfMemory`, and so does every later call until the host drops enough values.
- **Collecting in the middle of a mutation needs a promise from the caller** that every value it still needs is reachable from a root
  (`Kept`, `Mutation::collect_nonmoving`, `Mutation::maybe_collect_nonmoving`). It only happens:
  - in a mutation that isn't nested inside another (`may_collect`),
  - while no collector table is borrowed (`Meta::tables_free`).
- **Rust-owned memory of dead values is freed only after the mutation ends**, so `&'gc` references stay valid for all of it.
  Dead frozen values wait in their table and are dropped in `Arena::finish` or
  `Arena::free_refunded` (`refunded_dead`).

## Weak references, ephemerons and frozen values

These are the special kinds of references, and each needs a little extra care.

- **Weak references** point at an object without keeping it alive. Weak fields and items hold a bare index, and the collector
  notes who holds them while tracing. In the atomic phase (or at the end of a minor), `clear_weaks` clears every weak index whose
  target died. A minor finds weak items on dirty cards through `weak_runs` (`trace_card`).
- **Ephemerons** are key/value pairs where the value is only kept alive as long as the key is. So the collector traces a value
  only once it knows the key is live (`trace_parts`, then `trace_ephemerons`, repeated until nothing changes). A key that isn't an
  object (a number, say) is always live (`key_live`). When the key dies, both words of the pair become `Value::BROKEN`.
  Ephemerons are settled before weak references are cleared, and both happen before any evacuation (`Heap::atomic`).
- **Forms of compiled programs** (`code.rs`). The program vector of a form is in a host root slot, but that slot is weak in a major:
  `mark_roots` skips it. Tracing a procedure marks the form that its function belongs to, and the form's slot with it
  (`mark_function`). When everything else is marked, `settle_code` asks the runtime which functions the records of live coroutines and
  continuations return into (`ReturnFinder`), and marks those forms too, until nothing changes. The slots of the forms that are left
  are set to 0. While a run is open, or in a collection that moves nothing, every form stays, because code on the native stack may
  belong to a form that nothing else names. A minor treats the slots as ordinary roots.
- **Frozen values** live outside the region. They are freed only in `Arena::finish`, which needs `&mut Arena`, so no frozen
  value is ever freed in the middle of a mutation (`frozen.rs`).

## Giving memory back

- **Where the system can take memory back** (native builds), `give_back` releases runs of free pages, keeping one nursery's worth
  around for quick reuse (`Arena::settle`). `Arena::trim` releases everything after a minor.
- **On wasm**, linear memory can never shrink, so `Region::releases()` is false and nothing is released. `give_back` still
  **refunds** the free pages to the budget, so that charges outside the pages (a compile's tables, for example) can use the room a
  collection freed. When an arena is dropped, its region goes onto a free list, and when it is reused, only the part below its
  high-water mark is zeroed (`impl Drop for Arena`, `gc-region/src/wasm.rs`).

## Tuning constants

These numbers were picked, not derived, and the reasoning behind each one hasn't been written down yet.

| Constant | Value | What it controls |
|---|---|---|
| `MIN_NURSERY` | 256 KiB | The smallest nursery. The nursery cap is `limit / 8`, kept between 64 KiB and 4 MiB (`Arena::try_new`). |
| nursery size | `paced_bytes`, clamped to the floor and the cap | Recomputed after each collection (`size_nursery`). |
| `MIN_THRESHOLD` | 64 KiB | The smallest threshold for starting a major. After a cycle it becomes `min(max(2 × size, MIN_THRESHOLD), size + (limit − size) / 2)` (`finish_cycle`). |
| `MIN_SLICE` | 64 KiB | The smallest slice of incremental work. |
| `STEP_MUL` | 2 | The smallest pace for incremental work. |
| `MAX_PACE` | 16 | The largest pace assumed when deciding whether to start a cycle (`short_of_room`). |
| `STARVED_FREE` | 8 | The arena counts as starved when less than 1/8 of the limit is free after a full collection. |
| `CRAMPED_CYCLES` | 8 | How many cycles in a row may end short of room before a full collection is forced (`Arena::pace`). |
| reserve | `limit / 16` | The safety margin at the top of the budget (`Budget::new`). |
| `FREE_BATCH` | 1024 | How many dead frozen values one `Arena::maybe_collect` drops. |
| evacuation rule | live words ≤ half a page, within half the free room | Which pages `Heap::start` picks to evacuate. |

## Sharp edges

Things that are easy to get wrong:

- `Arena::collections()` returns `(majors, minors)`, not `(all collections, minors)`.
- `Arena::objects` and `Arena::live_bytes` count *marked* objects. Those are exactly the live ones only right after
  `Arena::collect`; at any other time they can be off.
- `Heap::minor` does nothing while a major cycle is running, so a caller that forces a minor during a cycle gets no collection.
