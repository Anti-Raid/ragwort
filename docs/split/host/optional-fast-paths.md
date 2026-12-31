# Optional Direct-Memory Fast Paths

Part of the [Ragwort Host ABI](README.md).

**Everything on this page is optional.** You can build a complete, full-featured Ragwort host using only the runtime exports in [Host Export & Import Reference](exports.md) (plus the `Window`, `RootWindow`, `scratch`, and `external_marks` records covered in earlier pages).

Read this page if you want to reduce Wasm call overhead by inspecting or creating common values directly inside linear `memory`.

---

## 1. Using `assets/ragwort_wasm_gc.layout.json`

Every constant, bitmask, field offset, and record layout needed for direct memory access is exported to **`assets/ragwort_wasm_gc.layout.json`** (format `4`) whenever `ragwort_wasm_gc.wasm` is built.

- **Always verify `gc_layout_stamp() == layout.stamp`** at startup. Any ABI change alters the stamp.
- In JavaScript, `u64` values that don't fit safely in IEEE-754 `Number` are encoded as hex strings (e.g. `"0x8000000000000000"`). Convert any `u64` fact uniformly with `BigInt(fact.value)`.
- Throughout this page, `object.field` refers to `layout.objects.<object>.fields.<field>` (or `.header.<field>`), and `record.field` refers to `layout.records.<record>.fields.<field>`.
- **Validity rule:** Every raw address or `Value` bit pattern you read from memory stays valid only until your next call that may move objects (see [Setup, Memory & GC](setup-and-gc.md#4-garbage-collection-rules-plain-english)). Any heap object you read out of another object must still be rooted on the stack or in a root slot if you keep it across an allocating call.
- **Safety check:** Before dereferencing any heap object reference, verify its header's low 16 bits equal the expected `L.number` and that all bytes read lie within linear `memory`.

### Reading Any Heap Object

Given a 64-bit value `bits` and an object description `L` from `layout.objects`:

1. **Type check:** `(bits & (tag_mask | (type_mask << type_shift))) == ((L.number << type_shift) | object_tag)`.
2. **Header address:** `word_index = (bits >> index_shift) & index_mask`; byte address is `heap_base + word_index * 8`.
3. **Header layout (`u64` at header address):**
   - Bits `0–15`: type number (`header & type_mask`).
   - Bit `16`: GC forwarding flag (always `0` when host/compiled code runs).
   - Bits `17–31`: small packed header field (if any, e.g., `external.kind`).
   - Bits `32–63`: item count (`header >> length_shift`) for variable-length types, or a packed header field (e.g., `pair.length`, `external.number`).
   - Any header field `h` in `L.header` is `(header >> h.shift) & ((1 << h.bits) - 1)`.
4. **Fixed fields & variable items:**
   - Field `f`: little-endian 64-bit word at `header_addr + L.fields.f.offset`.
   - Item `i` (0-based, up to item count): little-endian 64-bit word at `header_addr + L.items.offset + 8 * i`.

---

## 2. Direct Memory Reads

Where an export exists, reading memory directly returns the exact same answer without crossing the Wasm boundary. Most reads (like value kind, pairs, vector items, floats, external fields, and coroutine state) have no export and are always done this way.

| What to read | How to read it from `bits` / linear `memory` | Equivalent export (if any) |
| --- | --- | --- |
| **Kind of any value** | Check the 6-step bit dispatch below (`kind.*` constants). | None |
| **Object type number** | `(bits >> type_shift) & type_mask`, compared against `layout.objects.<type>.number`. | None |
| **Is a table `Shape`?** | Object type equals `shape.number`. | None |
| **External `kind` & `number`** | Header fields `external.kind` and `external.number` on an `external` object. | None |
| **Coroutine state** | Field `wasm_coroutine.state` on a `wasm_coroutine` object (`coroutine_state.*`). | None |
| **Closure details** | Fields `wasm_closure.func_idx` and `wasm_closure.arity`; upvalues are its variable items `0..count`. (`wasm_case_closure` stores upvalues the same way.) | None |
| **Inline flonum (`f64`)** | Decode directly from `bits` using `flonum.*` constants (formula below). | None |
| **Boxed flonum (`f64`)** | Field `boxed_flonum.value` holds the raw IEEE-754 `f64` bits. | None |
| **Pair (`car` / `cdr`)** | Fields `pair.head` and `pair.tail`. | None |
| **Proper list length** | Header field `pair.length` of the first pair (`0` if the list is improper / doesn't end in `()`). | None |
| **Vector length & item** | On `vector` or `immutable_vector`: header item count is the length; item `i` is element `i`. | None |
| **Inline string (<= 7 B)** | Tag is `inline_string_tag`; byte length is `(bits >> inline_string.len_shift) & 0xF`; UTF-8 bytes start at `inline_string.bytes_shift` (little-endian). | `gch_string_len`, `gch_string_byte_len`, `gch_string_to_scratch` |
| **Flat string (<= 512 B)** | Field `flat_string.chars`: low `flat_string.chars_bits` bits = Unicode char count; 3 bits at `flat_string.unused_shift` = trailing unused bytes in the last 64-bit item. UTF-8 bytes are the first `8 * item_count - unused` bytes of its items array. | Same as above |
| **Counted string view** | On `extern_string`: if low `extern_string.counted_bits` of `extern_string.hash` are non-zero, char count is `(that value - 1)`. Field `extern_string.range` is `(start << 32) \| byte_len`. *(Its backing text lives outside the arena; use `gch_string_to_scratch` to copy bytes.)* | `gch_string_len`, `gch_string_byte_len` |
| **Table lookup (hinted)** | Use a 24-byte hint cell from `gc_hint_cells(count)` and check `table_reads` at `gc_hint_epoch_addr()` (same algorithm as compiled code; fall back to `gc_table_get_hinted` on miss). See [Inline Table Reads](../internal/layout-barriers-and-inline.md#4-inline-table-reads-and-writes). | `gch_table_get` |

### Decoding a Value's Kind (6 Steps)

Test in order; the first matching rule gives the `kind.*` number:

1. `(bits & fixnum_mask) == 0` -> `kind_of_class.fixnum`
2. `(bits & flonum_mask) == flonum_mask` -> `kind_of_class.flonum`
3. `(bits & tag_mask) == object_tag` -> `kind_of_type.<n>` where `n = (bits >> type_shift) & type_mask` (clamped to `kind_types`)
4. `(bits & tag_mask)` is `inline_string_tag` or `cursor_tag` -> `kind_of_class.inline_string` or `kind_of_class.cursor`
5. `(bits & char_bit) != 0` -> `kind_of_class.char`
6. Otherwise -> `kind_of_constant.<n>` where `n = bits >> constant_shift` (clamped to `kind_constants`)

---

## 3. Creating Inline Values Without Calls

### Short Strings (0–7 UTF-8 Bytes)

Every valid UTF-8 string of 7 bytes or fewer is **always** represented as an inline string (never heap-allocated):

```text
bits = inline_string_tag
     | (byte_len << inline_string.len_shift)
     | (utf8_bytes_as_little_endian_u64 << inline_string.bytes_shift)
```

Leave all unused high bytes as `0`. For strings longer than 7 bytes, use `gch_string_from_scratch` or `gch_strings_from_scratch` (the runtime deduplicates strings up to 512 bytes in the arena and stores longer strings outside the arena).

### Inline Flonums (`f64`)

Most `f64` values fit directly inside a 64-bit `Value` without allocating a `boxed_flonum`. Using constants from `layout.json` (`r = flonum.rotate`, `base = flonum.special_base`, `step = flonum.special_step`, `last = step * (flonum.specials - 1)`, with wrapping 64-bit subtraction):

- **Decoding** (when `(bits & flonum_mask) == flonum_mask`):
  - If `(bits - base) <= last`: special double `n = (bits - base) / step`, whose IEEE-754 bits are `flonum.special.<n>`.
  - Otherwise: `rotr((bits & ~flonum_mask) | (2 - (bits >> 63)), r)`.
- **Encoding** an `f64` with raw bits `d`:
  - If `d` matches a special double `flonum.special.<n>`: result is `base + n * step`.
  - Else if `((d >> (64 - r)) & 3) == 2 - ((d >> (63 - r)) & 1)`: let `w = rotl(d, r) | flonum_mask`. If `(w - base) > last`, `w` is the inline flonum!
  - In all other cases (out-of-range exponents or collision with special slots): call `gc_flonum(f)`.

---

## 4. Inline Bump-Pointer Allocation (Advanced)

Instead of calling `gc_cons`, `gc_make_box`, `gch_vector`, `gch_make_external`, or `gch_shaped_table`, a host can allocate five small object types directly inside the nursery bump window:

- `Pair`
- `Box`
- `External`
- Mutable `Vector` with up to `MAX_INLINE_ITEMS` (**16**) items
- Shaped `TableRecord` with up to `MAX_INLINE_ITEMS` (**16**) items, unless `shape.props` has the bit `shape.checked`

### Preconditions

You may allocate inline **only** when both conditions hold:
1. The `u64` marking flag at `gc_marking_addr()` is **`0`** (while a major GC is marking, newly allocated objects must be marked by the runtime).
2. In the 12-byte `alloc` window at `gc_alloc_window()` (three little-endian `u32`s: `cursor`, `end`, `young`):
   `cursor + size <= end`, where `size = 1 + num_fields + num_items` (in 64-bit words).

If either check fails, simply fall back to the normal runtime export (`gc_cons`, `gc_make_box`, `gch_vector`, `gch_make_external`, or `gch_shaped_table`).

### Steps

1. Let `at = cursor`.
2. Update the `alloc` window: `cursor = at + size`, and `young += size * 8`.
3. Set the object's **start bit** in the page record so the GC can find object boundaries:
   - Page `p = at / PAGE`; page record starts at `records_base + p * RECORD_WORDS * 8`.
   - Set bit `at % 64` of the `u64` word at `STARTS_OFFSET + (at % PAGE) / 64` within page `p`'s record.
4. Write the 64-bit header word at `heap_base + at * 8` (`type_num | (num_items << LENGTH_SHIFT)` plus any type-specific header fields) and write all field/item words immediately after it:
   - **`Pair`:** set header field `pair.length` to `1` if `tail == ()`, to `tail_length + 1` if `tail` is a pair with `tail_length != 0`, or to `0` otherwise.
   - **`External`:** pack `external.kind` and `external.number` into the header. If `kind & external.indexed != 0`, verify `number < external_marks.len` and **set bit `number % 8` of byte `external_marks.base + (number / 8)` to `1`**!
   - **`TableRecord`** (using a `shape` created once with `gch_shape_from_scratch` and kept in a root slot):
     - `table_record.shape` = `(shape_bits >> index_shift) & index_mask` (re-read the shape's bits from your root slot in each run in case it moved!).
     - `table_record.own = 0`.
     - Header field `table_record.live` = number of keys in the shape.
     - Variable items `0..count` = the values, in the shape's exact key order.
5. Return the tagged reference: `(at << INDEX_SHIFT) | (type_num << TYPE_SHIFT) | OBJECT_TAG`.

*(Note: `gch_init` pre-registers the type descriptors for all inline-allocatable types, so the GC can trace them even before the runtime has ever allocated one itself.)*
