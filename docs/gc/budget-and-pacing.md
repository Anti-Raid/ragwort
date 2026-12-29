# Budget, Reserve & Pacing (ELI5)

Part of the [Collector Design](DESIGN.md).

This guide explains **how Ragwort enforces a strict per-tenant memory limit without crashing on garbage, and how it decides *when* and *how hard* to run GC** (`gc/budget.rs` and `Arena::pace` in `gc/mod.rs`).

---

## 1. The Budget: one strict checkbook (`gc/budget.rs`)

Every arena is created with a hard byte limit (`limit`, e.g. `16 MiB`). **Everything** the arena allocates is charged to one `Budget`:
- Committed heap pages **plus** their `RecordWords` page records (`PAGE_COST`).
- Roots, host roots, stack records, and collector work lists (`gray`, `fixups`, `weak_runs`, `weaks`, `ephemerons`).
- Off-heap `Frozen<T>` values (`LiteBody`, long strings, syntax text) and compiled `Forms`.
- Explicit off-heap `Charge`s (e.g. `ScratchVec`, host externals charged with `against_heap = 1`).

```text
0                                          limit - reserve         limit
├──────────────────────────────────────────┼───────────────┼───────┤
│         Normal allocation zone           │    Reserve    │ HARD  │
│  (allocations succeed silently)          │  (default 1/16│ WALL  │
│                                          │   of limit)   │ (OOM) │
└──────────────────────────────────────────┴───────────────┴───────┘
```

### The Emergency Reserve (why garbage doesn't cause surprise OOMs)
Suppose your 16 MiB arena is at 15.1 MiB, and 10 MiB of that is garbage waiting to be collected. You allocate one more small pair.
- **Without a reserve:** the allocation would fail immediately with `OutOfMemory`, forcing an expensive retry!
- **With the reserve (default: `limit / 16` = 1 MiB):**
  - `Budget::ensure(bytes)` sees you crossed into the reserve (`bytes > room - reserve`, but `bytes <= room`).
  - It **lets the allocation succeed**, and flips **`budget.due = true`** ("hey, run a full collection at the next safe point!").
- **Optional allocations (`in_optional`):** speculative allocations (like optional caches or compiler trials) are **never** allowed to touch the reserve — they just fail cleanly without setting `failed` or `due`.
- **Outside limit (`outside_limit`):** on Wasm, Rust's own allocator heap (for off-page things like `Frozen<T>` and `Charge`s) can be smaller than the arena's limit. `outside_limit` caps off-page charges separately so they return a clean `OutOfMemory` before Wasm's native allocator runs dry.

---

## 2. Pacing: deciding *when* to do GC work (`Arena::pace`)

Whenever the host or runtime calls `maybe_collect()`, the collector looks at `allocated` = how many bytes were allocated since the last check (`made - paced_at`).

It checks **three things in order**:

### Step 1 — Is the nursery full? (Trigger a Minor GC)
- Only runs when `phase == Phase::Idle` (minors don't run while a major cycle is already in progress).
- If `nursery_bytes >= nursery` (young bytes + host-reported external bytes hit the nursery target):
  - Run a **minor collection** (`heap.minor()`), sweeping dead young objects and promoting survivors to old.

### Step 2 — Should we start a Major GC?
- Still `Phase::Idle`? Check two triggers:
  1. **Growth threshold:** `paced_bytes >= threshold` (live + allocated bytes grew enough since the last major), **OR**
  2. **Low room:** `short_of_room()` (the heap is getting tight).
- Before starting the major:
  - If there are any young objects left (`young_bytes > 0`), run one quick **minor** first so we don't waste major-marking work on short-lived young garbage!
  - Call `heap.start()` (enters `Phase::Marking`).
  - **Compute the slice pace (`meta.pace`):**
    ```text
    pace = ceil(estimated_cycle_work / remaining_room)   (at least STEP_MUL)
    ```
    **ELI5:** Think of it like walking to catch a train. If the heap has *lots* of free room left, the collector takes small, relaxed marking slices (`STEP_MUL`). If the heap is almost full, `remaining_room` is small, so `pace` automatically ramps up to finish the cycle *before* hitting the wall!

### Step 3 — Pay down marking/sweeping debt (`Phase::Marking` / `Phase::Sweeping`)
- Every time the program allocates `allocated` bytes during an active major cycle, it adds `allocated * pace` to **`debt`**.
- Once `debt >= MIN_SLICE`, the collector resets `debt = 0` and does `debt` units of work (`heap.work(debt)` — marking gray objects, running `atomic()` when marking ends, or lazily sweeping pages).
- Finally, `finish(FREE_BATCH)` drops one small batch of dead off-heap `Frozen<T>` values so freeing thousands of strings or bytecode bodies doesn't cause a latency spike.

---

## 3. Hard cases: Cramped cycles, Starvation, and OOM Retry

What if a tenant allocates 15 MiB of **genuinely live** data in a 16 MiB arena (almost nothing is garbage)?

### Cramped cycles (`CRAMPED_CYCLES`)
If a major cycle finishes and *still* leaves the heap `short_of_room()`, the collector increments `cramped`. Without a guard, the collector would keep starting back-to-back major cycles that free almost nothing while burning CPU forever.
- Once `cramped > CRAMPED_CYCLES`, the collector escalates directly to **`collect_starving()`**.

### Starvation (`STARVED_FREE = 8`)
When `budget.failed()` (an allocation actually failed), `budget.due()` (the reserve was touched), or `cramped > CRAMPED_CYCLES` triggers, `maybe_collect()` runs **`collect_starving()`**:
1. Runs a **full collection** (`self.collect()`, finishing any in-progress cycle + running a fresh complete cycle + freeing all dead frozen values).
2. Checks `short_of_free()`: **is less than 1/8th (`1 / STARVED_FREE`) of `limit` free even after a full collection?**
   - If **yes**, it sets **`starved = true`** and returns **`Err(OutOfMemory)`**!
   - While `starved` is true, future `maybe_collect()` calls keep running full collections and failing until the program/host actually drops enough live data to get back above 1/8th free!

**Why require 1/8th free?** Without that floor, a tenant sitting at 99.9% live memory would run a full major GC on *every single 16-byte allocation* (GC thrashing — spending 99% of CPU in the collector instead of failing cleanly).

### OOM Retry inside a run (`collect_for_retry`)
When an operation inside Scheme (like `cons` or `Op::Add` allocating a flonum) hits `OutOfMemory`:
1. The operation leaves the heap untouched and returns `OutOfMemory` (setting `budget.failed = true`).
2. The runtime exits the `Mutation`, calls `collect_for_retry()` (a **non-moving** full collection, charged to the tenant's work/fuel counter so a tenant can't trigger infinite free collections!).
3. If `collect_for_retry()` freed enough room, the VM **retries the exact same operation once**.
4. If the operation hits `OutOfMemory` **a second time in a row** right after a collection, the runtime gives up and reports `ERR_OUT_OF_MEMORY` cleanly to the host!
