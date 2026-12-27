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

Compiled code (and hosts) can allocate **8 pre-registered object types** directly out of the nursery bump pointer without calling a runtime export:

- `Pair`, `Box`, `External`, `WasmWinder`
- `WasmClosure` with up to `MAX_INLINE_UPVALUES` (**8**) upvalues
- Mutable `Vector`, `Struct`, or `TableRecord` with up to `MAX_INLINE_ITEMS` (**16**) items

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
- **`Struct`:** Inline only if the type argument is a `StructType` whose `struct_type.fields` matches the provided field count; store `(type_bits >> INDEX_SHIFT) & INDEX_MASK` in `struct.kind`. Fallback: `gci_make-struct` (which also handles error raising).
- **`TableRecord`:** `table_record.shape` = shape word index, `table_record.own = 0`, header `table_record.live` = key count, items = values in key order. Fallback: `gch_shaped_table` for hosts, `gci_make-shaped-table` for compiled code.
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
| `+20` | `HINT_CELL_DEPTH` | `u32` | For a field of a struct: how many ancestors the type that declares the field has. For a table: how often the site met a table that the cell doesn't match. |

Because hint cells live outside the arena, the GC does not trace them. Instead, the runtime maintains a 16-byte `table_reads` record at `gc_hint_epoch_addr()` holding `(epoch << HINT_EPOCH_SHIFT)` and the arena's `seed`:
- `epoch` starts at `1` (so freshly zeroed cells never match) and increments whenever a collection moves objects or frees a `Shape` or `Symbol` (and on `gch_init`/`gch_reset`). On `u32::MAX` wraparound, all cells are zeroed and `epoch` resets to `1`.
- The runtime only caches keys that are immediates or interned symbols (never ephemeral heap objects).

**Inline read check:**
1. `cell.key == key`.
2. `table` is a `TABLE` or `TABLE_RECORD`.
3. `(epoch_word | table_shape_field) == cell.shape` (a `TABLE_RECORD` with `shape == 0` has migrated to its `own` table and falls back).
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

**Inline write check (in-place update of an existing key in a shaped table):**
1. Steps 1–3 of the inline read pass, and `shape != 0`.
2. `position < item_count`, and the existing slot is **not** `BROKEN` (inserting a new key changes shape/count -> runtime fallback).
3. Store the new value and run the [write barrier](#2-inline-gc-write-barrier) against the `TABLE_RECORD` or `TABLE_ENTRIES` owner.
4. If the cell knows this key for another shape, search the index inline, as in step 7 of the read. Only an existing key is written this way.

Frozen tables use a distinct frozen shape twin, so a write cell never matches a frozen table. A shape with read-only keys is a shape of its own too (`table_shape.locked` has bit `n` set for the key at position `n`), and the runtime never fills a write cell for such a key. Inserting a new key leaves the cell unchanged, and existing cells for another shape are only overwritten occasionally to avoid thrashing.

**Dots:** `v.x` and `(set! v.x new)` have a cell of their own, which works for tables and for structs:

- **Table:** the same checks as above. An absent key reads as `#nil`.
- **Struct:** `cell.key == name`, and `cell.shape` is the `struct_type.number` of the type that declares the field. That can be the struct's own type, or its ancestor at `items[cell.depth]` of its type. The field is then item `position` of the struct: a field has the same position in every subtype, and a subtype can't declare the name again. Every struct type has its own number, which is never used again, so these cells stay valid through collections. Numbers are below `2^32` and an epoch is never `0`, so a type can't be mistaken for a table shape.

Anything else goes to `gcc_dot_ref_hinted(cell)` / `gcc_dot_set_hinted(cell)`. They find the field, check that this module may use it, and fill the cell. A private field that the module can't see never gets into a cell, and neither does a write to an immutable field or one with a predicate.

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

### Struct Fields

- **`struct-ref` (accessors such as `point-x`):** The struct's type must be the accessor's type, or list it as an ancestor. A type's items are its ancestors, outermost first, so only one item has to be compared: the one at the position `item_count(accessor_type)`. The field is then item `field_index` of the struct.
- **`struct-field` / `struct-fixed-field`:** The compiler already knows the type here, for example in a `match`. The code only checks that the value is a `Struct` with that many fields.

- **`struct-set!` (mutators such as `set-point-x!`):** The same type check as `struct-ref`, then a store and the write barrier. It doesn't check that the field is mutable: only the compiler makes this operation, and only for mutable fields.

Anything else goes to the intrinsic, which raises the error.

### Other Inline Operations

Beyond `+`, `-`, comparisons, `eq?`, `car`, `cdr`, `not`, and `null?`, compiled code also handles these inline (falling back to `gci_<name>` on slow cases):
- **`*`** on two fixnums that each fit in 32 bits with a fixnum product;
- **Flonum arithmetic/comparisons** via shared flonum helpers (handling inline flonums and mixed fixnum+flonum operands);
- **`vector-ref`, `vector-set!`, `vector-length`** on vectors with in-bounds fixnum indices (`vector-set!` checks mutability and runs the write barrier);
- **Kind-only type predicates** (`pair?`, `vector?`, `string?`, `symbol?`, `procedure?`, `table?`, `fixnum?`, etc.) with zero memory reads.
