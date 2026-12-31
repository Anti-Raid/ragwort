# Layout JSON, Write Barriers & Inline Fast Paths

Part of the [Ragwort Internal / Compiled-Code ABI](README.md).

Compiled Scheme code (via `ragwort-wasm-inline`) performs common heap reads, writes, allocations, table lookups, and string operations **directly in WebAssembly** without calling runtime exports. This page explains the shared layout metadata that keeps everything in sync, plus the exact rules for every inline fast path.

---

## 1. Layout Constants, JSON Schema & Stamp

The runtime (`ragwort-wasm-gc`), inline emitter (`ragwort-wasm-inline`), and hosts all share one source of truth: `ragwort_wasm_layout`. During `scripts/build-wasm-gc.sh`, all constants are also dumped to **`assets/ragwort_wasm_gc.layout.json`** (`format: 4`) for non-Rust hosts and compilers.

### The Layout Stamp

`ragwort_wasm_layout::stamp()` computes an FNV-1a 64-bit hash over every fact in `facts()` (each fact's name, a `0` byte, and its value as a little-endian `i128`): value tags, constants, kind tables, object/record layout hashes, page-record geometry, status codes, host-call codes, hint-cell limits, compiler option bits, `work_per_fuel`, and all intrinsic names/arities.

- **No versioning:** Any change to any layout detail changes `gc_layout_stamp()`.
- Both hosts (on runtime load) and compiled modules (in `init`) reject a mismatched stamp.

### JSON Structure (`format: 4`)

Top-level keys: `format`, `stamp`, `objects`, `records`, and one key per scalar fact.

- **`objects`:** Derived from `#[derive(Object)]`. Each entry gives:
  - `number`: 16-bit type number in object references and headers.
  - `fields`: named 64-bit fixed fields with byte `offset` from header and `type` (`value`, `ref` with target `to` — raw word index or `0`, `weak`, `u32`/`u64`/`i64`/`f64`/`bool`, or `private`).
  - `items` *(optional)*: variable-length 64-bit array starting at `items.offset` (item `i` at `items.offset + 8 * i`).
  - `header` *(optional)*: bitfields packed into unused bits of the 64-bit object header (`(header >> shift) & ((1 << bits) - 1)`):
    - Bits `0–15`: type number.
    - Bit `16`: GC forwarding bit (`0` whenever host or compiled code runs).
    - Bits `17–31`: small header field (e.g., `external.kind`, `table.props`, `table_record.live`), or `0`.
    - Bits `32–63`: item count for variable-length types, otherwise a header field (e.g., `pair.length`, `external.number`, `table.live`), or `0`.
- **`records`:** Non-heap C-layout structs in linear memory (`window`, `alloc`, `roots`, `external_marks`, `scratch`, `unused_memory`, `record`, `hint_cell`, `program_code`, `compiler_options`, `table_reads`), with total `bytes` and field `offset`/`type` (here `u32` = 4 bytes, `u64`/`value` = 8 bytes, little-endian).
- **Facts:** `{ "type": "u64" | "i32" | ..., "value": <number or hex string> }`. Large `u64` values and `stamp` use hex strings for JavaScript `BigInt(fact.value)`. Intrinsic arities (`intrinsic.<name>.args_min`, `args_max`, `args_even`) appear at the end.

---

## 2. Inline GC Write Barrier

### Why a Write Barrier Exists (Plain English)

Ragwort's GC is both **generational** (separating newly allocated "young" objects from older surviving "marked" objects) and **incremental** (a major GC can mark objects in small slices interleaved with running code).

Whenever compiled code **mutates a field or slot** inside an existing heap object (`owner`), two subtle GC hazards can happen:
1. **Old-to-young pointer:** If an old object is modified to point to a brand-new young object, a minor GC (which only scans the nursery) wouldn't know about that pointer unless the modified region ("card") is flagged dirty.
2. **Incremental marking:** If a major GC is currently in the middle of marking (`marking_flag == 1`), storing an unmarked object into an already-marked object could cause the GC to miss it and free it prematurely!

The **write barrier** handles both cases. After storing `value` into word `owner_index + slot_offset` of `owner`, compiled code either calls `gcc_write_barrier(owner, slot_offset, value)` or proves it is safe to skip.

### Exact Fast-Path Rules

Using constants from `ragwort_wasm_layout` (`PAGE`, `RECORD_WORDS`, `MARKS_OFFSET`, `CARDS_OFFSET`, `CARD`, `CARD_SHIFT = log2(CARD)`, `INDEX_MASK`) and cached addresses `gc_records_base()` and `gc_marking_addr()`:

- `owner_index = (owner >> 32) & INDEX_MASK`
- `slot = owner_index + slot_offset` (field `f` has `slot_offset = 1 + f`; item `i` after `n` fields has `slot_offset = 1 + n + i`)
- Each page of `PAGE` words has a metadata record starting at `records_base + page * RECORD_WORDS * 8`.
- **Owner's mark bit:** bit `owner_index % 64` of `u64` word `MARKS_OFFSET + (owner_index % PAGE) / 64` in page `owner_index / PAGE`.
- **Slot's card bit:** bit `(slot % PAGE) >> CARD_SHIFT` of `u64` word `CARDS_OFFSET` in page `slot / PAGE`.
- **Marking flag:** `u64` at `gc_marking_addr()` (`1` while major GC is marking, `0` otherwise).

**Compiled code may skip calling `gcc_write_barrier` if ANY of these hold:**
1. `value` is not a heap object (`(value & TAG_MASK) != OBJECT_TAG`).
2. `owner`'s mark bit is **`0`** (the owner is young/unmarked, so the collector will trace it anyway).
3. `marking_flag == 0` **and** `slot`'s card bit is already **`1`**.

Otherwise, it calls `gcc_write_barrier(owner, slot_offset, value)`, which sets the card bit and (if marking) marks `value`.

---

## 3. Inline Bump-Pointer Allocation

Compiled code (and hosts) can allocate **9 pre-registered object types** directly out of the nursery bump pointer without calling a runtime export:

- `Pair`, `Box`, `External`, `WasmWinder`
- `WasmClosure` with up to `MAX_INLINE_UPVALUES` (**8**) upvalues
- Mutable `Vector` or `TableRecord` with up to `MAX_INLINE_ITEMS` (**16**) items
- `Table` without keys, and the first `TableEntries` of a table with a shape (**4** items)

### Conditions & Sequence

Allowed only when:
1. `marking_flag == 0` at `gc_marking_addr()`, **and**
2. `cursor + size <= end` in the 12-byte `alloc` window at `gc_alloc_window()` (`ALLOC_CURSOR`, `ALLOC_END`, `ALLOC_YOUNG` — three little-endian `u32`s), where `size = 1 + fields + items` words.

**Fast path:**
1. `at = cursor`; write `cursor = at + size` and `young += size * 8`.
2. Set the object's **start bit** in its page record: bit `at % 64` of word `STARTS_OFFSET + (at % PAGE) / 64` on page `at / PAGE`.
3. Write the header (`type | (items << LENGTH_SHIFT)` + any header fields) and every field/item word at `heap_base + at * 8`.
4. Return `(at << INDEX_SHIFT) | (type << TYPE_SHIFT) | OBJECT_TAG`.

**Type-specific requirements & fallbacks:**
- **`Pair`:** Compute header field `pair.length` (`1` if `tail == ()`, `tail.length + 1` if `tail` is a pair with `length != 0`, else `0`). Fallback: `gc_cons`.
- **`TableRecord`:** `table_record.shape` = shape word index, `table_record.own = 0`, header `table_record.live` = key count, items = values in key order. A table of a type is made the same way: the type is its shape. Fallback: `gch_shaped_table` for hosts, `gci_make-typed-table` for compiled code.
- **`Table`:** `{}` and `(make-table)` make one with `table.shape` = the word index of the root shape, which is a constant of the program, `table.meta = #f`, `table.epoch = u64::MAX` and every other field `0`. Fallback: `gci_make-typed-table`.
- **`External`:** Also set its bit in `external_marks` if `kind & external.indexed != 0`. Fallback: `gch_make_external`.
- Other fallbacks: `gc_make_box`, `gcc_make_winder`, `gcc_make_closure`, `gci_vector` (or `gch_vector` for hosts).

*(Because inline bump allocations bypass the runtime, an allocating export that later discovers the GC pacing threshold was crossed sets `Window.pause_at = pause_now` so the next fuel check pauses for `gch_maybe_collect`.)*

---

## 4. Inline Table Reads and Writes

Hash table accesses are compiled into two fast paths: **hinted cells** for constant keys (like inline caches in JS engines), and **inline hash probing** for dynamic/computed keys.

### A. Constant-Key Reads (Hint Cells)

Each constant-key `table-ref` site gets its own 24-byte **hint cell** allocated in `init` via `gc_hint_cells(count)` (up to `HINT_CELLS_MAX = 1 << 20` total cells across the instance; counted against the arena budget; freed when the form is GC'd).

| Cell offset | Field | Type | Meaning |
| --- | --- | --- | --- |
| `+0` | `HINT_CELL_KEY` | `u64` | Cached key bits. |
| `+8` | `HINT_CELL_SHAPE` | `u64` | `(epoch << HINT_EPOCH_SHIFT) \| shape_word_index` (`0` for unshaped tables). |
| `+16` | `HINT_CELL_POSITION` | `u32` | Slot index of value, or `HINT_ABSENT` (`u32::MAX`) if absent from that shape. |
| `+20` | `HINT_CELL_DEPTH` | `u32` | How often the site met a table that the cell doesn't match. |

Because hint cells live outside the arena, the GC does not trace them. Instead, the runtime maintains a 16-byte `table_reads` record at `gc_hint_epoch_addr()` holding `(epoch << HINT_EPOCH_SHIFT)` and the arena's `seed`:
- `epoch` starts at `1` (so freshly zeroed cells never match) and increments whenever a collection moves objects or frees a `Shape` or `Symbol` (and on `gch_init`/`gch_reset`). On `u32::MAX` wraparound, all cells are zeroed and `epoch` resets to `1`.
- The runtime only caches keys that are immediates or interned symbols (never ephemeral heap objects).

**Inline read check:**
1. `cell.key == key`.
2. `table` is a `TABLE` or `TABLE_RECORD`.
3. `(epoch_word | table_shape_field) == cell.shape` (a `TABLE_RECORD` with `shape == 0` has migrated: read its `own` table in its place, or fall back if `own == 0`).
4. Load value:
   - `TABLE_RECORD`: item `position` (must be `< item_count`).
   - Shaped `TABLE`: item `position` of its `TABLE_PAIRS` (`TABLE_ENTRIES`) array.
   - Unshaped `TABLE`: verify `entries[2 * position] == key`, read `entries[2 * position + 1]`.
5. Value `BROKEN` means absent.
6. For a shaped table/record, `position == HINT_ABSENT` means absent (returns the read's default; or for a host direct read, sets `ERR_NOT_FOUND` and returns `ERROR_SENTINEL`).
7. If the cell knows this key for another shape of the current epoch, search the table's index inline, as for a [computed key](#c-computed--dynamic-keys). So a site that sees several shapes, such as events with optional fields, seldom calls the runtime. Each such miss is counted in the cell. Every 64th empties the cell and goes on to step 8, so a site that has moved on to another shape gets a cell for it.
8. Otherwise, fall back to `gc_table_get_hinted(table, key, cell)` (which populates the cell).

### B. Constant-Key Writes (Hint Cells)

Constant-key `table-set!` sites also get a hint cell, populated **only** by `gc_table_set_hinted(cell)` (which pops `(table, key, value)` from the stack and updates the cell only after a successful write).

**Inline write check:**
1. Steps 1–3 of the inline read pass, and `shape != 0`.
2. `position < item_count`, and the existing slot is **not** `BROKEN` (otherwise the key was deleted -> runtime fallback).
3. Store the new value and run the [write barrier](#2-inline-gc-write-barrier) against the `TABLE_RECORD` or `TABLE_ENTRIES` owner.
4. If the cell knows this key for another shape, search the index inline, as in step 7 of the read. Only an existing key is written this way.

**Adding a key inline:** a write that added its key fills the cell with the shape that the table has *after* it. So if step 1 fails only because the shapes differ, compiled code checks whether the table gets the cell's shape by this write:
1. The cell is of the current epoch, and the table is a `TABLE` with a shape (or the `own` table of a `TABLE_RECORD`).
2. `cell.shape.parent` is the table's shape, and `position + 1 == cell.shape.count`, so the key is the last one of the cell's shape.
3. The cell's shape has no rules: its fields `thawed` and `plain` and its header field `props` are `0`. So the table is not frozen, sealed, strict or of a type either.
4. `TABLE_PAIRS` has room at `position`. If the table has no `TABLE_PAIRS` yet, allocate 4 items inline.

Then it stores the value at `position`, the cell's shape in `table.shape`, and `table.live + 1`, with a write barrier for each stored reference. Anything else goes to the runtime, such as the fifth key, which needs a larger array.

Frozen tables use a distinct frozen shape twin, so a write cell never matches a frozen table. A shape with read-only keys is a shape of its own too (`table_shape.locked` has bit `n` set for the key at position `n`), and the runtime never fills a write cell for such a key. Existing cells for another shape are only overwritten occasionally to avoid thrashing.

**One check for several fields:** code that reads or writes several fields of a table checks the table only at the first one. That access computes a *view* of the table, which stays in four Wasm locals: `(epoch_word | shape)`, the object that holds the values, the address of the first value, and the number of values. Every access with a constant key then compares its cell's shape with the view, checks the position, and loads or stores the value. Each cell belongs to one site and one key, so this path does not compare keys. If any test fails, the access goes on with the read or write helper, as described above.

- The view of anything but a compact table or a table with a shape has the shape `-1`, which no cell has.
- A call, or an operation that can change tables in other ways, ends all views. So does a point where the function can pause, since objects can move then.
- A write that the helper or the runtime made may have added a key. The view of its table then gets the shape `-1`. Other views can be of the same table, so they are kept only if they are of a compact table that still has their shape.
- A function keeps at most four views at a time.

Before that, the compiler removes reads of fields that it knows already (`runtime/compiler/src/passes/fields.rs`): a second read of `t.x`, or a read after `(set! t.x v)`, uses the value from before, if nothing in between can have changed the field.

**Dots:** `v.x` is `(table-ref v 'x)`, and `(set! v.x new)` is `(table-set! v 'x new)`, so both use these cells.

### C. Computed / Dynamic Keys

For non-constant fixnum, string, or symbol keys, compiled code performs `table-ref`, `table-has?`, and in-place `table-set!` inline without hint cells:

1. **Consecutive-integer shortcut (unshaped `TABLE` with fixnum key):**
   - If `TABLE_SHAPE == 0` and `TABLE_PAIRS != 0`: compute unsigned `at = key_bits - entries[0]_bits`.
   - Since fixnums are `n << 1` and unshaped entries take 2 slots `(key, val)`, `at` is directly the key slot! If `at < entries.len` and `entries[at] == key`, the value is at `entries[at + 1]`.
2. **Inline hash probe (up to 8 buckets):**
   - Compute `word`:
     - `flat_string`: `(flat_string.chars >> 32) ^ table_hash.string`
     - `symbol`: `symbol.hash ^ table_hash.symbol`
     - fixnum or `inline_string`: `key_bits ^ table_reads.seed`
   - 128-bit multiply `word * table_hash.multiplier` -> `high:low`; `tag = upper_32_bits(low ^ high)`.
   - Locate backing `index`, `pairs`, and `count` (from shape for shaped tables; from table itself for unshaped; follow `own` if `TABLE_RECORD` has `shape == 0`; fall back if `epoch == table_unlinked`).
   - Probe up to **8 buckets** starting at `tag % index_len`:
     - `0` -> absent.
     - Upper 32 bits match `tag` and `entry = (bucket & table_index.entry) - 1 < count`: check `keys[2 * entry]`:
       - equals `key` -> hit! (Value is at `items[entry]` for shaped/`TABLE_RECORD`, or `pairs[2 * entry + 1]` for unshaped; `BROKEN` means absent.)
       - equals `BROKEN` -> tombstone, keep probing.
       - anything else -> value-equality hash collision, fall back to runtime.
   - After 8 probes, fall back to the runtime (which charges work for long probes).
   - For `table-set!`, verify the table is not frozen and has no read-only key (`table.props == 0`, and the shape's `thawed == 0` and `locked == 0`), slot is not `BROKEN`, write value, and apply the write barrier.

### D. Table Length

`table-length` reads header field `live` directly from a `TABLE` or from a `TABLE_RECORD` with `shape != 0`.

### E. Meta Table

`table-meta` reads:
- from a `TABLE`: field `meta`;
- from a `TABLE_RECORD` with `shape != 0`: field `meta` of the shape, or of the shape in its field `thawed` if that is not 0;
- from a `TABLE_RECORD` with `shape == 0`: field `meta` of the table in `own`, or `#f` if `own == 0`.

`table-meta-ref` is a library procedure that reads the key from that table with `table-ref`, so a constant key has a hint cell there.

`table-set-meta!` stores the meta table, or `#f`, in field `meta` of a `TABLE` and runs the write barrier. It goes to the runtime for a `TABLE_RECORD`, for a table or shape with `props != 0`, for a frozen shape, and if the new meta table is not a table.

---

## 5. Inline String, Arithmetic & Other Fast Paths

### Inline String & Cursor Operations

Strings longer than 512 bytes live outside the arena (only their cached length is read inline). For shorter strings, compiled code handles common ops directly:

- **`string-length`:** Byte count of an all-ASCII inline string, character count of a `flat_string`, or cached count of a counted `extern_string` view.
- **`string-ref` (by index):** All-ASCII strings where `char_count == byte_count` (index == byte offset).
- **`string-ref` (by cursor):** `flat_string` where the byte at the cursor's offset is ASCII (other bytes may be non-ASCII).
- **`string-cursor=?`:** Direct 64-bit word equality.
- **`string-cursor-after`:** Advances the cursor's byte offset by the UTF-8 character width without decoding.

**Cursor bit layout:** `cursor_tag` in low bits, byte offset in `cursor.offset_shift .. cursor.text_shift`, and 32-bit text hash above `cursor.text_shift`. A `flat_string` caches its text hash at `flat_string.hash_shift` inside `flat_string.chars` (`0` if unhashed). Cursor fast paths verify matching hashes and in-bounds offsets; anything else falls back to the intrinsic.

### Type Tests

`(table-of-type? v type)`, and so the `point?` of a `define-table-type` form, reads the shape of the table: `table_record.shape`, or `table.shape` of a table that isn't compact. `v` has the type if its shape is one of these:

- the type itself,
- the shape's `shape.thawed`, for a frozen table,
- the `shape.plain` of either, for a table with keys that were made read-only later,
- the `shape.parent` of the type found this way, if `type` is an enum. The types of its variants have it as their parent.

A value without a shape is of no type. If `type` is not a type, the intrinsic raises the error.

`(variant-index v enum)` gives the position of `v`'s type among the variants of an enum, or `#f`. `match` jumps to a clause by it. Every shape of a variant's tables, also a frozen one, has `shape.parent` and `shape.variant` of the type, so one comparison of the parent and one read answer it. The inline form needs a constant `enum`. Any other call goes to the intrinsic, which raises the error if `enum` is no enum.

### Other Inline Operations

Beyond `+`, `-`, comparisons, `eq?`, `car`, `cdr`, `not`, and `null?`, compiled code also handles these inline (falling back to `gci_<name>` on slow cases):
- **`*`, `max`, `min`, `abs`, `bitwise-and`, `bitwise-ior`, `bitwise-xor`, `bitwise-not`** on fixnums with a fixnum result;
- **`quotient`, `remainder`, `modulo`, `floor-quotient`, `arithmetic-shift`** on fixnums with a fixnum result: inline if the second operand is a constant, otherwise through a helper that the module shares. A division by 0 goes to the runtime;
- **`sqrt`, `floor`, `ceiling`, `truncate`, `round`, `exact`, `inexact`**, and `abs`, `max` and `min` of flonums, via shared flonum helpers. The root of a negative number goes to the runtime;
- **Flonum arithmetic/comparisons** via shared flonum helpers (handling inline flonums and mixed fixnum+flonum operands);
- **Arithmetic and comparisons of numbers whose kind the compiler knows** on plain `i64` and `f64` locals, without tags, checks or helpers. Fixnums need a range that rules out an overflow. A small loop on numbers of unknown kind can get a copy for fixnums or flonums: their kinds are tested once, before the loop, and the loop itself stays for all other values;
- **`vector-ref`, `vector-set!`, `vector-length`** on vectors with in-bounds fixnum indices (`vector-set!` checks mutability and runs the write barrier);
- **Kind-only type predicates** (`pair?`, `vector?`, `string?`, `symbol?`, `procedure?`, `table?`, `fixnum?`, etc.) with zero memory reads.
