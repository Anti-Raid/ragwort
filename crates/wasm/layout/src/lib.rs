//! The layout facts that the wasm runtime (`ragwort-wasm-gc`), the fast paths of compiled code (`ragwort-wasm-inline`)
//! and the host (`ragwort-wasm-host`) share: the runtime's own object types, the kind of every object type, the windows
//! that the host and compiled code read in place, and one [`stamp`] over all of them.
//!
//! Every fact is a constant of this build, taken from the declaration it describes. The three crates are built from the
//! same sources, and the host refuses a runtime whose stamp differs from its own, so nothing reads a fact at run time
//! and no fact is optional. The ABI is not stable across builds: a changed fact only changes the stamp.

pub use ragwort_common_core::layout::*;

use std::sync::OnceLock;

use ragwort_common_core::kind::Kind;
use ragwort_common_core::objects::Common;
use ragwort_common_types::gc::Value;

#[cfg(test)]
#[path = "tests/layout.rs"]
mod tests;

#[allow(clippy::enum_variant_names)]
pub mod objects {
    use ragwort_common_types::gc::objects;

    objects! {
    // Numbered after the VM's objects. The runtime uses the common ones for boxes, structs and conditions. The shared
    // intrinsics still make some bytecode objects, such as winders, so these numbers must not overlap theirs.
    pub kind WasmObj after ragwort_bytecode_core::objects::Vm;

    /// AOT-compiled Wasm closure: `func_idx` indexes the shared Wasm `funcref` table, `arity`
    /// carries encoded parameter arity, and `items` holds captured upvalues.
    pub struct WasmClosure {
        func_idx: u32,
        arity: u32,
    } items Value

    /// Heap-materialized activation frame for Direct+Resume (`call/cc`, coroutines, fuel pauses).
    pub struct WasmFrame {
        func_idx: u32,
        resume_pc: u32,
        parent: Value,
        marks: Value,
    } items Value

    /// `dynamic-wind` entry linking `before`/`after` thunks to the enclosing winder chain.
    pub struct WasmWinder {
        before: Value,
        after: Value,
        parent: Value,
    }

    /// Captured continuation (`call/cc`, `call/1cc`, `call/ec`).
    pub struct WasmContinuation {
        frame: Value,
        winders: Value,
        one_shot: bool,
        used: bool,
    }

    /// Coroutine whose frames live on its own segment. See `ragwort_wasm_gc::coroutines`.
    pub struct WasmCoroutine {
        proc: Value,
        /// The coroutine's segment, replaced when it grows.
        segment: Value,
        /// The coroutine that resumed it while it runs, `#f` for the main program or while it is away.
        resumer: Value,
        winders: Value,
        /// Slots of the segment in use while it is away.
        top: u32,
        /// Byte offset of its innermost frame while it is suspended.
        frame: u32,
        state: u32,
        /// The settle in which it was last entered. See `ragwort_wasm_gc::coroutines::Stacks`.
        seen: u64,
    }
    }
}

/// The kinds of the runtime's object types, from [`Common::BASE`] up. The bytecode back end's own types in between are objects.
pub static KINDS: [Kind; (objects::WasmObj::END - Common::BASE) as usize] = wasm_kinds();

const fn wasm_kinds<const N: usize>() -> [Kind; N] {
    let mut table = Kind::object_table::<N>();
    table = Kind::set_object::<objects::WasmClosure, N>(table, Kind::Procedure);
    table = Kind::set_object::<objects::WasmContinuation, N>(table, Kind::Procedure);
    table = Kind::set_object::<objects::WasmCoroutine, N>(table, Kind::Coroutine);
    table
}

// The fields that code reads by number exist.
const _: () = {
    assert!(PAIR_HEAD < PAIR.fields as usize);
    assert!(PAIR_TAIL < PAIR.fields as usize);
    assert!(BOX_VALUE < BOX.fields as usize);
    assert!(STRUCT_KIND < STRUCT.fields as usize && STRUCT.items);
    assert!(VECTOR.items && IMMUTABLE_VECTOR.items && VECTOR.fields == IMMUTABLE_VECTOR.fields);
    assert!(FLAT_STRING_CHARS < FLAT_STRING.fields as usize && FLAT_STRING.items);
    assert!(FLAT_CHARS_BITS < 64 && FLAT_UNUSED_SHIFT < 61);
    assert!(EXTERN_STRING_HASH < EXTERN_STRING.fields as usize && EXTERN_COUNTED_BITS < 32);
    assert!(EXTERN_STRING_RANGE < EXTERN_STRING.fields as usize);
    assert!(EXTERN_STRING_HOST < EXTERN_STRING.fields as usize);
    assert!(ROPE_LEFT < ROPE.fields as usize);
    assert!(ROPE_RIGHT < ROPE.fields as usize);
    assert!(BOXED_FLONUM.fields == 1);
};

// The fields that the inline table read takes exist, and a shape's word index fits below the epoch in a cell.
const _: () = {
    assert!(TABLE_SHAPE < TABLE.fields as usize);
    assert!(TABLE_PAIRS < TABLE.fields as usize);
    assert!(TABLE_RECORD_SHAPE < TABLE_RECORD.fields as usize);
    assert!(TABLE_RECORD.items && TABLE_ENTRIES.items);
    assert!(EXTERN_TABLE_MEMO < EXTERN_TABLE.fields as usize);
    assert!(EXTERN_TABLE_FIELDS < EXTERN_TABLE.fields as usize);
    assert!(INDEX_MASK < 1 << HINT_EPOCH_SHIFT);
    assert!(HINT_CELL_KEY + 8 <= HINT_CELL_SHAPE);
    assert!(HINT_CELL_SHAPE + 8 <= HINT_CELL_POSITION);
    assert!(HINT_CELL_POSITION + 4 <= HINT_CELL_BYTES);
    assert!(HINT_CELL_BYTES.is_multiple_of(8));
    assert!(HOST_TEXT_START + 4 <= HOST_TEXT_LEN && HOST_TEXT_LEN + 4 <= HOST_TEXT_BYTES);
};

// The header and barrier facts fit the emitted arithmetic.
const _: () = {
    // Byte addresses of headers and records are computed in `i32`, and item counts are `i32`s.
    assert!(INDEX_MASK <= (i32::MAX >> 3) as u64);
    assert!(LENGTH_SHIFT >= 32 && LENGTH_SHIFT < 64);
    let page_shift = PAGE.trailing_zeros();
    let card_shift = CARD.trailing_zeros();
    assert!(page_shift >= 6 && page_shift <= 30);
    // A page has at least one bitmap word and at most 64 cards, and both fit in its record.
    assert!(MARKS_OFFSET + PAGE / 64 <= RECORD_WORDS);
    assert!(page_shift >= card_shift && page_shift - card_shift <= 6);
    assert!(CARDS_OFFSET < RECORD_WORDS);
    assert!(((INDEX_MASK >> page_shift) + 1) * RECORD_WORDS * 8 <= i32::MAX as u64);
};

/// Byte offsets in the stack window, the four `u32`s at `gc_stack_window()`. See `ABI.md`, section 4.4. The runtime
/// asserts them against its `Window` when it is built for wasm32.
pub const WINDOW_BASE: u32 = 0;
/// Address past the running segment's last slot.
pub const WINDOW_END: u32 = 4;
/// Address of the first free slot.
pub const WINDOW_SP: u32 = 8;
pub const WINDOW_FRAME: u32 = 12;

/// Byte offsets in the root window, the two `u32`s at `gc_root_window()`. See `ABI.md`, section 4.11. The runtime asserts
/// them against its `RootWindow` when it is built for wasm32.
pub const ROOTS_BASE: u32 = 0;
pub const ROOTS_LEN: u32 = 4;

/// Byte offsets in the scope window, the three `u32`s at `gc_scope_window()`: the slots' address, their number, and `top`,
/// the number in use. See `ABI.md`, section 4.13. The runtime asserts them against its `ScopeWindow` when it is built for
/// wasm32.
pub const SCOPE_BASE: u32 = 0;
pub const SCOPE_LEN: u32 = 4;
pub const SCOPE_TOP: u32 = 8;

/// Bytes of one cell of the inline table read: the key at [`HINT_CELL_KEY`], the shape word at [`HINT_CELL_SHAPE`] and
/// the position, a `u32`, at [`HINT_CELL_POSITION`]. `gc_hint_cells` gives them, zeroed. See `ABI.md`, section 4.12.
pub const HINT_CELL_BYTES: u32 = 24;
/// Byte offset of a cell's key: the value bits of the key that the cell was filled for.
pub const HINT_CELL_KEY: u32 = 0;
/// Byte offset of a cell's shape word: `epoch << HINT_EPOCH_SHIFT | shape`, where `shape` is the word index of the shape
/// of the object that holds the values, or 0 for one without a shape. A zeroed cell matches nothing, since the epoch is
/// never 0.
pub const HINT_CELL_SHAPE: u32 = 8;
/// Byte offset of a cell's position: the value's item in a shaped object, or the entry in one without a shape.
pub const HINT_CELL_POSITION: u32 = 16;
/// Shift of the epoch in a cell's shape word, and in the `u64` at `gc_hint_epoch_addr()`. A collection that moves objects or
/// frees a shape or a symbol changes the epoch.
pub const HINT_EPOCH_SHIFT: u32 = 32;
/// The position of a cell that remembers its key as absent from its shape. It is past every object's items, so a read that
/// checks the bounds only never takes it for a value.
pub const HINT_ABSENT: u32 = u32::MAX;
/// The most cells that one `gc_hint_cells` call gives.
pub const HINT_CELLS_MAX: u32 = 1 << 20;

/// Bytes of the area at `gc_host_text_addr()`, where `gc_string_host_text` leaves the byte range of a part of a host's text:
/// the start at [`HOST_TEXT_START`] and the length at [`HOST_TEXT_LEN`], both `u32`. See `ABI.md`, section 4.10.
pub const HOST_TEXT_BYTES: u32 = 8;
pub const HOST_TEXT_START: u32 = 0;
pub const HOST_TEXT_LEN: u32 = 4;

/// Success status code returned by `i32`-returning ABI functions.
pub const OK: i32 = 0;
/// Error: `gc_init` has not been called yet.
pub const ERR_NOT_INITIALIZED: i32 = 1;
/// Error: allocation or step failed with out-of-memory.
pub const ERR_OUT_OF_MEMORY: i32 = 2;
/// Error: argument had the wrong Ragwort value type.
pub const ERR_TYPE: i32 = 3;
/// Error: index out of bounds.
pub const ERR_OUT_OF_BOUNDS: i32 = 4;
/// Error: attempted to mutate an immutable/frozen/sealed object or field.
pub const ERR_IMMUTABLE: i32 = 5;
/// Error: invalid numeric or structural argument (e.g. byte > 255, division by zero, bad UTF-8).
pub const ERR_INVALID_ARG: i32 = 6;
/// Error: key not found in table.
pub const ERR_NOT_FOUND: i32 = 7;
/// Error: the work allowance that `gc_set_work` started is spent.
pub const ERR_OUT_OF_WORK: i32 = 8;

/// Impossible `Value` bit pattern (object tag `0b0001` with word index `0`, which page 0 never
/// allocates) returned by `u64`-returning ABI functions on error.
pub const ERROR_SENTINEL: u64 = 1;

/// Bytes of the last-error word at `gc_last_error_addr()`: a little-endian `i32`, since statuses can be negative.
pub const LAST_ERROR_BYTES: u32 = 4;

/// The status of a host call that returned a value. The value is in slot `base`. See `ABI.md`, section 4.9.
pub const HOST_VALUE: i32 = 0;
/// The status of a host call that raises. The raised value is in slot `base`.
pub const HOST_RAISE: i32 = 1;
/// The status of a host call that tail-calls a procedure. The procedure is in slot `base`, and the list of its arguments in
/// slot `base + 1`.
pub const HOST_CALL: i32 = 2;
/// The status of a host call that failed. The host keeps the fault.
pub const HOST_FAULT: i32 = -1;

/// The format of [`layout_json`]. It changes only if the file's shape changes, not when a fact does.
pub const JSON_FORMAT: u32 = 1;

/// A named fact of the layout.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Fact {
    /// A stable name, the fact's key in [`layout_json`].
    pub name: String,
    pub value: i128,
}

/// Returns the stamp of this build's layout: the FNV-1a hash of every fact in [`facts`], names included. The runtime returns
/// its own from `gc_layout_stamp()`, and a host or a compiled module refuses a runtime whose stamp differs.
pub fn stamp() -> u64 {
    static STAMP: OnceLock<u64> = OnceLock::new();
    *STAMP.get_or_init(compute_stamp)
}

fn compute_stamp() -> u64 {
    hash(&stamp_bytes(&facts()))
}

/// Returns the bytes that the stamp hashes: each fact's name, a zero byte, and its value as 16 little-endian bytes.
pub fn stamp_bytes(facts: &[Fact]) -> Vec<u8> {
    let mut bytes = Vec::new();
    for fact in facts {
        bytes.extend(fact.name.as_bytes());
        bytes.push(0);
        bytes.extend(fact.value.to_le_bytes());
    }
    bytes
}

/// The facts as [`facts`] collects them.
#[derive(Default)]
struct Facts(Vec<Fact>);

impl Facts {
    fn add(&mut self, name: &str, value: impl Into<i128>) {
        self.0.push(Fact { name: name.to_string(), value: value.into() });
    }

    /// Adds `<name>.number`, `<name>.fields` and `<name>.items`.
    fn object(&mut self, name: &str, layout: ObjectLayout) {
        self.add(&format!("{name}.number"), layout.number);
        self.add(&format!("{name}.fields"), layout.fields);
        self.add(&format!("{name}.items"), u8::from(layout.items));
    }
}

/// Returns every fact that the stamp covers, in a fixed order: everything a host or a compiler needs to read the runtime's
/// memory and call it.
pub fn facts() -> Vec<Fact> {
    let mut facts = Facts::default();
    // The value encoding.
    facts.add("tag_mask", TAG_MASK);
    facts.add("object_tag", OBJECT_TAG);
    facts.add("type_shift", TYPE_SHIFT);
    facts.add("type_mask", TYPE_MASK);
    facts.add("index_shift", INDEX_SHIFT);
    facts.add("fixnum_mask", FIXNUM_MASK);
    facts.add("flonum_mask", FLONUM_MASK);
    facts.add("inline_string_tag", INLINE_STRING_TAG);
    facts.add("inline_string.len_shift", INLINE_LEN_SHIFT);
    facts.add("inline_string.bytes_shift", INLINE_BYTES_SHIFT);
    facts.add("cursor_tag", CURSOR_TAG);
    facts.add("constant_tag", CONSTANT_TAG);
    facts.add("constant_shift", CONSTANT_SHIFT);
    facts.add("char_bit", CHAR_BIT);
    facts.add("false_ids", FALSE_IDS);
    facts.add("value.false", FALSE);
    facts.add("value.true", Value::TRUE.to_bits());
    facts.add("value.null", Value::NULL.to_bits());
    facts.add("value.void", Value::VOID.to_bits());
    facts.add("value.nil", Value::NIL.to_bits());
    facts.add("value.none", Value::NONE.to_bits());
    // Headers and the region.
    facts.add("index_mask", INDEX_MASK);
    facts.add("length_shift", LENGTH_SHIFT);
    // Object layouts and the fields that code reads by number.
    facts.object("pair", PAIR);
    facts.add("pair.head", PAIR_HEAD as u64);
    facts.add("pair.tail", PAIR_TAIL as u64);
    facts.object("vector", VECTOR);
    facts.object("immutable_vector", IMMUTABLE_VECTOR);
    facts.object("box", BOX);
    facts.add("box.value", BOX_VALUE as u64);
    facts.object("struct", STRUCT);
    facts.add("struct.kind", STRUCT_KIND as u64);
    facts.object("struct_type", STRUCT_TYPE);
    facts.object("flat_string", FLAT_STRING);
    facts.add("flat_string.chars", FLAT_STRING_CHARS as u64);
    facts.add("flat_string.chars_bits", FLAT_CHARS_BITS);
    facts.add("flat_string.unused_shift", FLAT_UNUSED_SHIFT);
    facts.object("extern_string", EXTERN_STRING);
    facts.add("extern_string.hash", EXTERN_STRING_HASH as u64);
    facts.add("extern_string.counted_bits", EXTERN_COUNTED_BITS);
    facts.add("extern_string.range", EXTERN_STRING_RANGE as u64);
    facts.add("extern_string.host", EXTERN_STRING_HOST as u64);
    facts.object("rope", ROPE);
    facts.add("rope.left", ROPE_LEFT as u64);
    facts.add("rope.right", ROPE_RIGHT as u64);
    facts.object("boxed_flonum", BOXED_FLONUM);
    facts.object("table", TABLE);
    facts.add("table.shape", TABLE_SHAPE as u64);
    facts.add("table.pairs", TABLE_PAIRS as u64);
    facts.object("table_record", TABLE_RECORD);
    facts.add("table_record.shape", TABLE_RECORD_SHAPE as u64);
    facts.object("table_entries", TABLE_ENTRIES);
    facts.object("shape", SHAPE);
    facts.object("extern_table", EXTERN_TABLE);
    facts.add("extern_table.memo", EXTERN_TABLE_MEMO as u64);
    facts.add("extern_table.fields_field", EXTERN_TABLE_FIELDS as u64);
    facts.add("value.broken", BROKEN);
    facts.object("wasm_closure", ObjectLayout::of::<objects::WasmClosure>());
    facts.object("wasm_frame", ObjectLayout::of::<objects::WasmFrame>());
    facts.object("wasm_winder", ObjectLayout::of::<objects::WasmWinder>());
    facts.object("wasm_continuation", ObjectLayout::of::<objects::WasmContinuation>());
    facts.object("wasm_coroutine", ObjectLayout::of::<objects::WasmCoroutine>());
    // The page records that the write barrier reads.
    facts.add("page", PAGE);
    facts.add("record_words", RECORD_WORDS);
    facts.add("marks_offset", MARKS_OFFSET);
    facts.add("cards_offset", CARDS_OFFSET);
    facts.add("card", CARD);
    // The windows.
    facts.add("window.base", WINDOW_BASE);
    facts.add("window.end", WINDOW_END);
    facts.add("window.sp", WINDOW_SP);
    facts.add("window.frame", WINDOW_FRAME);
    facts.add("roots.base", ROOTS_BASE);
    facts.add("roots.len", ROOTS_LEN);
    facts.add("scope.base", SCOPE_BASE);
    facts.add("scope.len", SCOPE_LEN);
    facts.add("scope.top", SCOPE_TOP);
    // The cells of the inline table read.
    facts.add("hint_cell.bytes", HINT_CELL_BYTES);
    facts.add("hint_cell.key", HINT_CELL_KEY);
    facts.add("hint_cell.shape", HINT_CELL_SHAPE);
    facts.add("hint_cell.position", HINT_CELL_POSITION);
    facts.add("hint_epoch_shift", HINT_EPOCH_SHIFT);
    facts.add("hint_cells_max", HINT_CELLS_MAX);
    facts.add("hint_absent", HINT_ABSENT);
    // The area of `gc_string_host_text`.
    facts.add("host_text.bytes", HOST_TEXT_BYTES);
    facts.add("host_text.start", HOST_TEXT_START);
    facts.add("host_text.len", HOST_TEXT_LEN);
    // Results, statuses and the last-error word.
    facts.add("error_sentinel", ERROR_SENTINEL);
    facts.add("last_error_bytes", LAST_ERROR_BYTES);
    facts.add("status.ok", OK);
    facts.add("status.not_initialized", ERR_NOT_INITIALIZED);
    facts.add("status.out_of_memory", ERR_OUT_OF_MEMORY);
    facts.add("status.type", ERR_TYPE);
    facts.add("status.out_of_bounds", ERR_OUT_OF_BOUNDS);
    facts.add("status.immutable", ERR_IMMUTABLE);
    facts.add("status.invalid_arg", ERR_INVALID_ARG);
    facts.add("status.not_found", ERR_NOT_FOUND);
    facts.add("status.out_of_work", ERR_OUT_OF_WORK);
    facts.add("host_status.value", HOST_VALUE);
    facts.add("host_status.raise", HOST_RAISE);
    facts.add("host_status.call", HOST_CALL);
    facts.add("host_status.fault", HOST_FAULT);
    // Code names intrinsics by number.
    facts.add("intrinsics", ragwort_common_intrinsics::index().hash());
    // The kinds: their numbers, and the kind of each value as `Kind::of_in` gives it, so a change to it changes the stamp.
    facts.add("kind_names", kind_names());
    for &kind in Kind::ALL {
        facts.add(&format!("kind.{}", kind.name()), kind.number());
    }
    for class in Class::ALL {
        facts.add(&format!("kind_of_class.{}", snake_case(&format!("{class:?}"))), class.kind().number());
    }
    let kind_types = kind_types_in(&KINDS);
    facts.add("kind_types", kind_types);
    for number in 0..=kind_types {
        facts.add(&format!("kind_of_type.{number}"), kind_of_type_in(number, &KINDS).number());
    }
    facts.add("kind_constants", KIND_CONSTANTS);
    for id in 0..=KIND_CONSTANTS {
        facts.add(&format!("kind_of_constant.{id}"), kind_of_constant(id).number());
    }
    facts.0
}

/// Returns `name`, a Rust type name such as `InlineString`, in snake case: `inline_string`.
fn snake_case(name: &str) -> String {
    let mut snake = String::new();
    for character in name.chars() {
        if character.is_ascii_uppercase() {
            if !snake.is_empty() {
                snake.push('_');
            }
            snake.push(character.to_ascii_lowercase());
        } else {
            snake.push(character);
        }
    }
    snake
}

/// The largest integer that JavaScript's numbers hold exactly.
const JSON_SAFE: i128 = (1 << 53) - 1;

/// Returns the layout as JSON, for a host or compiler that cannot use this crate: a flat object with `format`
/// ([`JSON_FORMAT`]), `stamp`, and one key per fact in [`facts`] order. A value that JavaScript's numbers hold exactly is a
/// number; a larger one, and the stamp, are strings of their 64 bits in hex, for `BigInt`. See `ABI.md`, section 4.6.
pub fn layout_json() -> String {
    let mut json = format!("{{\n  \"format\": {JSON_FORMAT},\n  \"stamp\": \"{:#018x}\"", stamp());
    for fact in facts() {
        if (-JSON_SAFE..=JSON_SAFE).contains(&fact.value) {
            json.push_str(&format!(",\n  \"{}\": {}", fact.name, fact.value));
        } else {
            json.push_str(&format!(",\n  \"{}\": \"{:#018x}\"", fact.name, fact.value as u64));
        }
    }
    json.push_str("\n}\n");
    json
}
