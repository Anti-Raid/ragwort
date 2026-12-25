# Layout facts, the write barrier and inline reads

Part of the [`ragwort_wasm_gc` Wasm ABI](README.md). Section numbers are those of the index.

### 4.6 Layout constants and stamp

Compiled code and the host read objects without calling the runtime by constants that all three share: the module `ragwort_wasm_layout`, which the runtime and `ragwort-wasm-inline` are built with, and the layout JSON below, from which `ragwort-wasm-engine` generates its constants at build time. The constants come from the declarations they describe (object layouts, the value encoding, the page records, the windows), and the runtime asserts the window offsets against its own structs when it is built for wasm32. Nothing reads a layout fact at run time and no fact is optional, so a fast path always reads memory.

**Stamp.** `ragwort_wasm_layout::stamp()` is the FNV-1a hash of every fact in `ragwort_wasm_layout::facts()`: each fact's name, a zero byte, and its value as a little-endian `i128`. The facts are the value encoding and the constant values, the kind numbers and the kind of every immediate class, type number and constant id, the header layout, one hash over the described objects and one over the records (names, positions and types of every field), the flat string counts, the page-record facts of the barrier (4.7), the statuses and the last-error word (section 2), the host-call statuses (4.9), the limits of the cells of the inline table reads (4.12), the bits of the compiler options (4.20), the support module's functions and their count (4.15), the units of work in a unit of fuel (`work_per_fuel`), and the hash of the intrinsics' names, numbers and other traits (4.8). `gc_layout_stamp()` returns the runtime's. There is one stamp and no versioning: any changed fact changes it, and the ABI is not stable across builds.

- The host compares `gc_layout_stamp()` with the stamp of the JSON it was built from when it loads the runtime, and refuses another with `EngineError::Stamp`.
- A compiled module embeds the stamp it was built with and compares it with `gc_layout_stamp()` before its first direct read (`FastPaths::stamp_matches`). On a mismatch the module must be rebuilt.

**JSON.** `scripts/build-wasm-gc.sh` also writes every fact to `assets/ragwort_wasm_gc.layout.json`, for a host or compiler that cannot use the Rust crates, such as one in JavaScript. It is one object: `format` (`4`, the shape of the file), `stamp`, `objects`, `records`, and then one key per fact.

**Objects.** `objects` describes every type of heap object that a host or compiled code reads, with all of its fields. The descriptions come from the `#[derive(Object)]` declarations.

```json
"struct": {
  "number": 46,
  "fields": {
    "kind": { "offset": 8, "type": "ref", "to": "struct_type" }
  },
  "items": { "offset": 16, "type": "value" }
}
```

- `number` is the type number in references and headers (4.14). Take it from the file: the 46 is only an example.
- `offset` counts bytes from the object's header. Item `i` is at `items.offset + 8 * i`. A type without `items` has none.
- Every field and item takes one 64-bit word, whatever its type.

| Type | The word holds |
| --- | --- |
| `value` | A value |
| `ref` | The word index of an object of the type `to`, or 0 for none. It is no value: a host does not pass it to an export |
| `weak` | As `ref`, but the object may have died. Only the runtime reads it |
| `u32`, `u64`, `i64`, `f64`, `bool` | Plain data. A `bool` is 0 or 1 |
| `private` | Data that only the runtime can use, such as the owner of a long string's text |

**Header fields.** A type can also keep small fields in the part of its header that the type number and the collector do not use. `header` lists them:

```json
"pair": {
  "number": 15,
  "fields": {
    "head": { "offset": 8, "type": "value" },
    "tail": { "offset": 16, "type": "value" }
  },
  "header": {
    "length": { "shift": 32, "bits": 32 }
  }
}
```

A header field is the plain number `(header >> shift) & ((1 << bits) - 1)`. This is the whole header, from its lowest bit:

| Bits | Hold |
| --- | --- |
| 0–15 | The type number |
| 16 | A bit of the collector's, 0 whenever a host or compiled code runs |
| 17–31 | A header field, such as `external.kind`, or 0 |
| 32–63 | The item count of a type with items. Otherwise a header field, such as `pair.length` or `external.number`, or 0 |

**Records.** `records` describes the areas outside the heap that a host or compiled code reads or writes in place: the stack window `window` (4.4), the bump window `alloc` (4.7), the root window `roots` (4.11), the marks of the host's externals `external_marks` (4.5), the scratch buffer's window `scratch` (5.4), the parts of the arena that were never written `unused_memory` (4.23), the header of a continuation record `record` (4.15), an inline table read's cell `hint_cell` (4.12), the header before a program's code `program_code` (4.20), and `compiler_options` (4.20).

```json
"roots": {
  "bytes": 8,
  "fields": {
    "base": { "offset": 0, "type": "u32" },
    "len": { "offset": 4, "type": "u32" }
  }
}
```

`bytes` is the record's size, and `offset` counts bytes from its start. Here a `u32` takes 4 bytes and a `u64` or a `value` takes 8, all little-endian. A field of type `record` is the record `to` in place.

These documents write `pair.head` for the field `head` of the object `pair`, and `window.sp` for the field `sp` of the record `window`.

**Facts.** Every other key is one fact on a line of its own, with its type and its value, named and ordered as in `facts()`. The numbers and arities of the intrinsics (4.8) come last.

```json
"tag_mask": { "type": "u64", "value": 15 },
"status.type": { "type": "i32", "value": 3 },
"char_bit": { "type": "u64", "value": "0x8000000000000000" },
```

- `type` is the type of the runtime's own constant: `bool`, `u8`, `u16`, `u32`, `u64`, `i32` or `i64`. A host in a typed language can declare its constants from it. A `bool` is 0 or 1. The stamp does not cover the type of a fact.
- `value` is a number if JavaScript's numbers hold it exactly. A larger one, and the stamp, are strings of their 64 bits in hex, for `BigInt`. A host in JavaScript that computes with `u64` words turns every `u64` fact into a `BigInt`; `BigInt(fact.value)` takes both forms.

`scripts/build-wasm-gc.sh --check` checks that it is up to date, and the tests of `ragwort-wasm-inline` that its values are the constants and its stamp the asset's.

### 4.7 Inline write barrier

After compiled code writes a value into a slot of an object, it either calls `gc_write_barrier(owner, slot_offset, value)` or skips the call by the rules below. Skipping gives the same result as the call. The names are constants of `ragwort_wasm_layout` (4.6): `PAGE`, `RECORD_WORDS`, `MARKS_OFFSET`, `CARDS_OFFSET`, `CARD` and `INDEX_MASK`. All words are little-endian `u64`, and `CARD_SHIFT = log2(CARD)`.

- `index = (owner >> 32) & INDEX_MASK` is the owner's header word. The slot is word `index + slot_offset`: a field `f` is at `1 + f`, and item `i` of an object with `n` fields is at `1 + n + i`.
- Each page of `PAGE` words has a record of `RECORD_WORDS` words at `gc_records_base()`. The record of page `p` starts at byte `records_base + p * RECORD_WORDS * 8`.
- **Mark bit** of the owner: bit `index % 64` of record word `MARKS_OFFSET + (index % PAGE) / 64`, on page `index / PAGE`.
- **Card bit** of the slot: bit `(slot % PAGE) >> CARD_SHIFT` of record word `CARDS_OFFSET`, on page `slot / PAGE`.
- **Marking flag:** the `u64` at `gc_marking_addr()` is 1 while a major collection marks and 0 otherwise.

The call may be skipped when:

1. the value is not an object (`value & TAG_MASK != OBJECT_TAG`);
2. the owner's mark bit is 0, because an unmarked owner is young and a collection traces it anyway; or
3. the marking flag is 0 and the slot's card bit is already 1.

Otherwise the call is needed: it sets the card bit and, while a major collection marks, marks the value. Their addresses stay the same until `gc_init` or `gc_reset`, so code loads them once after either. `ragwort-wasm-inline` emits this sequence (`FastPaths::write_barrier`).

**Inline bump-pointer allocation.** Compiled code and hosts may allocate these pre-registered objects without calling the runtime: `Pair`, `Box`, `External`, `WasmWinder`, `WasmClosure` with up to `MAX_INLINE_UPVALUES` (8) slots, and a mutable `Vector`, a `Struct` or a `TableRecord` with up to `MAX_INLINE_ITEMS` (16) items. It may do so when:

1. the marking flag at `gc_marking_addr()` is 0 (during `Phase::Marking`, new objects must be colored marked by the runtime); and
2. `cursor + size <= end` in the 12-byte bump window at `gc_alloc_window()` (`ALLOC_CURSOR`, `ALLOC_END`, `ALLOC_YOUNG`, all little-endian `u32`s), where `size = 1 + fields + items` words.

The fast path advances `cursor` by `size`, adds `size * 8` to `young`, sets bit `at % 64` of page record word `STARTS_OFFSET + (at % PAGE) / 64` on page `at / PAGE`, writes the header (`type | (items << LENGTH_SHIFT)`, with the header fields that the type has, 4.6) and every field and item word at `heap_base + at * 8`, and returns `(at << INDEX_SHIFT) | (type << TYPE_SHIFT) | OBJECT_TAG`. Otherwise it falls back to the corresponding runtime export (`gc_cons`, `gc_make_box`, `gc_make_winder`, `gc_make_closure`), or for a vector or a struct to `gc_i_vector` or `gc_i_make-struct`. A host calls `gch_vector` for a vector, `gc_make_external` for an external and `gch_shaped_table` for a table. A pair needs its `length`: 1 if the tail is `()`, one more than the tail's if that is a pair whose length is not 0, and else 0. An external that names an index also needs the bit of its index set (4.5). `gc_init` pre-registers those eight descriptors so the collector traces inline-allocated objects even before Rust allocates one. `ragwort-wasm-inline` emits these sequences (`FastPaths::cons`, `make_box`, `make_winder`, `make_closure`, `make_vector`, `make_struct`), and `ragwort` does the same for a pair, a box, a vector, an external and a table (`Host::cons`, `make_box`, `make_vector`, `BaseHost::make_external`, `Host::make_shaped_table`).

A struct is made inline only if its type is a struct type object whose `struct_type.fields` word is the number of field values given. Its `struct.kind` word is the word index of the type. In any other case `make-struct` runs, and raises.

A table that is written this way is a `table_record`. A host makes its shape once with `gch_shape_from_scratch`, and keeps the shape in a root slot (4.11). Then:

- `table_record.shape` is the word index of the shape, which is `(bits >> index_shift) & index_mask` of its reference. It is read again in each run, since a collection between runs may move the shape.
- `table_record.own` is `0`.
- `table_record.live` is the number of keys of the shape. It is in the header (4.6).
- The items are the values, one for each key, in the order of the keys.

### 4.12 Inline table reads and writes

Compiled code reads a table's value with no call when a cell of its read site remembers where the value was last time (`FastPaths::table_ref_hinted`), or that the key was absent. The cells live outside the arena, so the collector does not see them; instead, an epoch makes every cell stale when a collection could have freed or moved what a cell names.

- `gc_hint_cells(count) -> u32` returns the address of `count` zeroed cells of `HINT_CELL_BYTES` (24) bytes each, or `0` with `ERR_INVALID_ARG` for `0` or more than `HINT_CELLS_MAX` (`1 << 20`) cells, or `ERR_OUT_OF_MEMORY`. They stay for the life of the module, through `gc_init` and `gc_reset`, so a host asks once. The cells of a form go with the form (4.23). The arena's budget counts them: a call whose cells do not fit fails with `ERR_OUT_OF_MEMORY`, and `gc_init` counts the cells already given against the new arena's budget and fails with `ERR_OUT_OF_MEMORY` if they do not fit. A call before `gc_init` has no budget to count against. All calls together give at most `HINT_CELLS_MAX` cells, and a call past that fails with `ERR_OUT_OF_MEMORY`.
- A cell holds the key's bits at `HINT_CELL_KEY` (`+0`), the shape word at `HINT_CELL_SHAPE` (`+8`) and the position, a `u32`, at `HINT_CELL_POSITION` (`+16`). The shape word is `epoch << HINT_EPOCH_SHIFT | shape`: `shape` is the word index of the table's shape, or `0` if it has none. A position of `HINT_ABSENT` (`u32::MAX`) means the shape lacks the key.
- `gc_hint_epoch_addr() -> u32` is the fixed address of the record `table_reads`. Its first field is a `u64` that holds `epoch << HINT_EPOCH_SHIFT`, and its second is the seed of the arena's hashes, which `gc_init` sets. The epoch starts at `1`, so a zeroed cell matches nothing. It changes after a collection, minor or major, that moves objects or frees a table shape or a symbol, including one during a run (4.2) and the one of `gc_trim`, and at `gc_init` and `gc_reset`. A collection that frees only other objects keeps it. The runtime fills a cell only with a shape that the shape tree holds weakly, with its keys or an absent key that is not an object or is an interned symbol, so a cell filled in the current epoch names a live shape and a live key. When the epoch would pass `u32::MAX`, every cell is zeroed and it starts again at `1`.
- `gc_table_get_hinted(table, key, cell) -> u64` answers as `gc_table_get`, and fills the cell at address `cell` when the read below would find the value, or with `HINT_ABSENT` when the key is absent from a table or record that has a shape. A `cell` that is not the start of a cell from `gc_hint_cells` fails with `ERR_INVALID_ARG`.

The read, with names from `ragwort_wasm_layout` (4.6):

1. The cell's key must be `key`.
2. The table is a `TABLE` or a `TABLE_RECORD`.
3. Its shape field (`TABLE_RECORD_SHAPE` or `TABLE_SHAPE`), joined with the epoch word, must be the cell's shape word. A record whose shape field is `0` grew past its shape, and its values are elsewhere.
4. A record holds the value at item `position`. A table with a shape holds it at item `position` of its entries array, a `TABLE_ENTRIES` in field `TABLE_PAIRS`. A table without a shape holds `(key, value)` pairs there: item `2 * position` must be `key`, and item `2 * position + 1` is the value. The position must be below the item count.
5. A value of `BROKEN` is absent.
6. With a shape, a position of `HINT_ABSENT`, which is past every item count, means the key is absent. The read then stores `ERR_NOT_FOUND` in the last-error word and answers `ERROR_SENTINEL`, as `gc_table_get` does.

Any other failed check calls `gc_table_get_hinted`. Table reads have no meta-table fallback, so a shape that lacks a key answers absent.

A host may read tables the same way, with cells of its own (4.14).

**Writes.** A `table-set!` with a constant key also gets a hint cell, populated only by `gc_table_set_hinted(cell)`. The write runs inline when updating an existing key in a shaped table:

1. Checks 1–3 of the inline read pass, and the shape field is non-zero.
2. `position` is below the item count, and the existing item is not `BROKEN` (inserting a new key changes the shape or count, so the runtime handles it).
3. The code stores the value and applies the write barrier (4.7), with the record or the table's entries array as the owner.

Frozen tables use a distinct frozen shape twin, and `gc_table_set_hinted` only populates a cell after a write succeeds, so a write cell never matches a frozen shape. Inserting a new key leaves the cell unchanged, and a cell that already names another shape is only overwritten occasionally to avoid thrashing. Any failed check pushes the table, key, and value and calls `gc_table_set_hinted`.

**Computed keys.** Dynamic keys (non-constants) do not get a hint cell. Instead, for fixnum, string, and symbol keys, compiled code performs `table-ref`, `table-has?`, and in-place `table-set!` (updating an existing key) inline in Wasm, falling back to the runtime for everything else. This is purely an optimization with no observable difference.

For fixnum keys, compiled code tries a direct position shortcut first. An unshaped table stores entries in insertion order, so a table populated with consecutive integers maps directly from its first key:

1. `key` is a fixnum, and the table is an unshaped `TABLE` (`TABLE_SHAPE == 0`, `TABLE_PAIRS != 0`).
2. `at = key.bits - entries[0].bits` (unsigned). Because a fixnum is `n << 1` and each entry occupies two slots `(key, value)`, `at` is the entry's key-slot index. It must be below the entries array's item count.
3. `entries[at] == key` (this also rejects a deleted or non-fixnum first key). The value is at `entries[at + 1]`.

Otherwise, compiled code probes the hash index directly:

1. **Hash.** Compute `word` from the key:
   - flat string (interned / unique text): upper 32 bits of `flat_string.chars` XOR `table_hash.string`;
   - symbol: `symbol.hash` XOR `table_hash.symbol`;
   - fixnum or inline string: the value's word XOR the `seed` field of `table_reads` at `gc_hint_epoch_addr()`.

   Multiply `word` by `table_hash.multiplier` (128-bit product `high:low`); `tag` is the upper 32 bits of `low ^ high`.
2. **Backing arrays.** Shaped tables use their shape's `index`, `pairs`, and `count`; unshaped tables use their own `index`, `pairs`, and `pairs.len / 2`. A `TABLE_RECORD` with `shape == 0` has migrated to the `TABLE` in its `own` field. If `epoch == table_unlinked`, the index is stale and the runtime takes over.
3. **Probe.** Starting at `tag % n` (wrapping modulo the power-of-two index length `n`), scan up to 8 buckets:
   - `0` → key is absent.
   - Upper 32 bits equal `tag` and `entry = (word & table_index.entry) - 1 < count` → inspect `keys[2 * entry]`:
     - equals `key` → hit;
     - equals `BROKEN` → tombstone, keep probing;
     - anything else → hash collision where keys may still be equal by value; fall back to the runtime.
4. **Value.** Stored at `items[entry]` for a `TABLE_RECORD` or shaped `TABLE`, or `pairs[2 * entry + 1]` for an unshaped `TABLE` (`BROKEN` means absent).

After 8 probes, the lookup falls back to the runtime (which charges work for long probes). `table-set!` writes the value and runs the write barrier (4.7) against the record or entries array, falling back to the runtime for absent keys and frozen tables (`frozen != 0` in the table header, or `thawed != 0` on its shape).

**Lengths.** `table-length` reads the header field `live` directly from a `TABLE` or from a `TABLE_RECORD` with a non-zero `shape`.

### 4.22 Inline string operations

Compiled code handles common string operations inline without a runtime call, using the string layouts in 4.14. Strings longer than 512 bytes live outside the arena, so only their cached length is read inline.

- `string-length`: byte count of an all-ASCII inline string, character count of a flat string, or cached count of a counted view.
- `string-ref` (by index): all-ASCII strings where character index equals byte offset (for a flat string, `char_count == byte_count`).
- `string-ref` (by cursor): flat strings where the byte at the cursor's offset is ASCII (other bytes in the string may be non-ASCII).
- `string-cursor=?`: direct word equality.
- `string-cursor-after`: advances the cursor's byte offset by the UTF-8 character width without decoding the text.

A cursor word packs `cursor_tag`, a byte offset in bits `cursor.offset_shift..cursor.text_shift`, and the 32-bit text hash above `cursor.text_shift`. A flat string caches its text hash at `flat_string.hash_shift` in `flat_string.chars` (or `0` if not yet hashed). Cursor operations require the hashes to match and the offset to be in bounds; everything else falls back to the intrinsic.
