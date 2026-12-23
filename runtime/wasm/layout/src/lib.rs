//! The layout facts that the wasm runtime (`ragwort-wasm-gc`), the fast paths of compiled code (`ragwort-wasm-inline`)
//! and the host (`ragwort-wasm-engine`) share: the runtime's own object types, the kind of every object type, the windows
//! that the host and compiled code read in place, and one [`stamp`] over all of them.
//!
//! Every fact is a constant of this build, taken from the declaration it describes. The three crates are built from the
//! same sources, and the host refuses a runtime whose stamp differs from its own, so nothing reads a fact at run time
//! and no fact is optional. The ABI is not stable across builds: a changed fact only changes the stamp.

pub use ragwort_common_core::layout::*;

use std::sync::OnceLock;

use ragwort_common_core::Fault;
use ragwort_common_core::arity::Shape;
use ragwort_common_core::host::HostFlags;
use ragwort_common_core::kind::Kind;
use ragwort_common_core::objects::Common;
use ragwort_common_intrinsics::Intrinsic;
use ragwort_common_types::gc::Value;

#[cfg(test)]
#[path = "tests/layout.rs"]
mod tests;

#[allow(clippy::enum_variant_names)]
pub mod objects {
    use ragwort_common_types::gc::objects;

    objects! {
    // Numbered after the common objects. The runtime uses the common ones for boxes, structs and conditions.
    pub kind WasmObj after ragwort_common_core::objects::Common;

    /// AOT-compiled Wasm closure: `func_idx` indexes the shared Wasm `funcref` table, `arity`
    /// carries encoded parameter arity, and `items` holds captured upvalues.
    ///
    /// `arity` encodes `required | (optional << ARITY_OPTIONAL_SHIFT) | (rest ? ARITY_REST : 0)`.
    /// See `docs/wasm-abi/coroutines-records-and-calls.md`, section 4.16.
    pub struct WasmClosure {
        func_idx: u32,
        arity: u32,
    } items Value

    /// Immutable clause table for a `case-lambda`: each `u64` item packs
    /// `u64::from(rel_func_idx) | (u64::from(arity) << 32)` in declaration order.
    pub struct WasmClauses {} items u64

    /// AOT-compiled `case-lambda` closure: `table_base` is the defining module's funcref-table base,
    /// `clauses` holds `(rel_func_idx, arity)` entries, and `items` holds captured upvalues.
    pub struct WasmCaseClosure {
        table_base: u32,
        clauses: Member<WasmClauses>,
    } items Value

    /// `dynamic-wind` entry linking `before`/`after` thunks to the enclosing winder chain.
    pub struct WasmWinder {
        before: Value,
        after: Value,
        parent: Value,
    }

    /// Captured continuation (`call/cc`, `call/1cc`, `call/ec`). A copy of the segment slots above its delimiter record,
    /// or for an escape or one-shot continuation none. See `docs/wasm-abi/coroutines-records-and-calls.md`, section 4.15.
    pub struct WasmContinuation {
        winders: Value,
        /// The continuation marks current when it was captured.
        marks: Value,
        /// For an escape continuation, the coroutine whose segment holds its escape record, `#f` for the main program.
        owner: Value,
        /// Byte offset of the top record from the first copied slot. For an escape continuation, the byte offset from
        /// `base` of its escape record.
        /// For a one-shot continuation, the byte offset from `base` of its escape record: its records stay in place.
        top: u32,
        /// Byte offset from `base` of the first copied slot when it was captured.
        start: u32,
        /// Byte offset from `base` of the delimiter record that the copied records return into.
        delimiter: u32,
        /// A [`crate::ContinuationKind`].
        kind: u32,
        used: bool,
        /// For a one-shot continuation whose records a jump cut from the stack before it was used: a full continuation
        /// holding a copy of them. `#f` while its records are in place.
        copy: Value,
        /// For a one-shot continuation, the escape record of the next one-shot continuation below it whose records are in
        /// place on the same stack, `0` for none. See [`crate::ContinuationKind::OneShot`].
        below: u32,
    } items Value

    /// A jump in progress: what a jump does once the winders it crosses have run. See `docs/wasm-abi/coroutines-records-and-calls.md`, section 4.15.
    pub struct WasmJump {
        /// A [`crate::JumpKind`].
        kind: u32,
        /// The continuation to throw to, the raised value, or the finalizers that have not run yet.
        target: Value,
        /// The value that the jump delivers: one value, or `VALUES` with the list in `list`.
        delivered: Value,
        /// For finalizers, the list of their arguments. The delivered `VALUES` are those after the first.
        list: Value,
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
        /// Byte offset of its top record while it is away.
        frame: u32,
        state: u32,
        /// The settle in which it was last entered. See `ragwort_wasm_gc::coroutines::Stacks`.
        seen: u64,
        /// Its continuation marks while it is away.
        marks: Value,
        /// The escape record of its innermost one-shot continuation whose records are in place, `0` for none, while it is
        /// away.
        one_shot: u32,
        /// While waiting for a host call in a nested coroutine, the direct child coroutine in the waiting chain, or `#f`.
        waiting: Value,
        /// The list of the procedures of `co/finally`, the last one added first. For a coroutine that ended with this one, an
        /// item is a pair of the procedure and the list of its arguments.
        finalizers: Value,
    }
    }
}

/// The kinds of the runtime's object types, from [`Common::BASE`] up.
pub static KINDS: [Kind; (objects::WasmObj::END - Common::BASE) as usize] = wasm_kinds();

const fn wasm_kinds<const N: usize>() -> [Kind; N] {
    let mut table = Kind::object_table::<N>();
    table = Kind::set_object::<objects::WasmClosure, N>(table, Kind::Procedure);
    table = Kind::set_object::<objects::WasmCaseClosure, N>(table, Kind::Procedure);
    table = Kind::set_object::<objects::WasmContinuation, N>(table, Kind::Procedure);
    table = Kind::set_object::<objects::WasmCoroutine, N>(table, Kind::Coroutine);
    table
}

/// Layout of a [`objects::WasmClosure`].
pub const WASM_CLOSURE: ObjectLayout = ObjectLayout::of::<objects::WasmClosure>();
/// Field index of [`objects::WasmClosure`]'s `func_idx` word.
pub const WASM_CLOSURE_FUNC: usize = objects::WasmClosure::FUNC_IDX.index();
/// Field index of [`objects::WasmClosure`]'s `arity` word.
pub const WASM_CLOSURE_ARITY: usize = objects::WasmClosure::ARITY.index();
/// Layout of a [`objects::WasmClauses`].
pub const WASM_CLAUSES: ObjectLayout = ObjectLayout::of::<objects::WasmClauses>();
/// Layout of a [`objects::WasmCaseClosure`].
pub const WASM_CASE_CLOSURE: ObjectLayout = ObjectLayout::of::<objects::WasmCaseClosure>();
/// Layout of a [`objects::WasmWinder`].
pub const WASM_WINDER: ObjectLayout = ObjectLayout::of::<objects::WasmWinder>();
/// Field index of [`objects::WasmWinder`]'s `before` thunk.
pub const WASM_WINDER_BEFORE: usize = objects::WasmWinder::BEFORE.index();
/// Field index of [`objects::WasmWinder`]'s `after` thunk.
pub const WASM_WINDER_AFTER: usize = objects::WasmWinder::AFTER.index();
/// Field index of [`objects::WasmWinder`]'s `parent` winder.
pub const WASM_WINDER_PARENT: usize = objects::WasmWinder::PARENT.index();
/// Layout of a [`objects::WasmCoroutine`].
pub const WASM_COROUTINE: ObjectLayout = ObjectLayout::of::<objects::WasmCoroutine>();
/// Field index of [`objects::WasmCoroutine`]'s `state` word (`CORO_NEW`..=`CORO_FAILED`).
pub const WASM_COROUTINE_STATE: usize = objects::WasmCoroutine::STATE.index();
/// Coroutine states for `WasmCoroutine`.
pub const CORO_NEW: u32 = 0;
pub const CORO_RUNNING: u32 = 1;
pub const CORO_SUSPENDED: u32 = 2;
pub const CORO_DEAD: u32 = 3;
pub const CORO_FAILED: u32 = 4;
pub const CORO_CLOSING: u32 = 5;
pub const CORO_WAITING: u32 = 6;

// The fields that code reads by number exist.
const _: () = {
    assert!(PAIR_HEAD < PAIR.fields as usize);
    assert!(PAIR_TAIL < PAIR.fields as usize);
    assert!(PAIR_LENGTH < PAIR.fields as usize);
    assert!(BOX_VALUE < BOX.fields as usize);
    assert!(WASM_CLOSURE_FUNC < WASM_CLOSURE.fields as usize);
    assert!(WASM_CLOSURE_ARITY < WASM_CLOSURE.fields as usize && WASM_CLOSURE.items);
    assert!(WASM_WINDER_BEFORE < WASM_WINDER.fields as usize);
    assert!(WASM_WINDER_AFTER < WASM_WINDER.fields as usize);
    assert!(WASM_WINDER_PARENT < WASM_WINDER.fields as usize);
    assert!(WASM_COROUTINE_STATE < WASM_COROUTINE.fields as usize);
    assert!(STRUCT_KIND < STRUCT.fields as usize && STRUCT.items);
    assert!(STRUCT_TYPE_FIELDS < STRUCT_TYPE.fields as usize);
    assert!(VECTOR.items && IMMUTABLE_VECTOR.items && VECTOR.fields == IMMUTABLE_VECTOR.fields);
    assert!(FLAT_STRING_CHARS < FLAT_STRING.fields as usize && FLAT_STRING.items);
    assert!(FLAT_CHARS_BITS < 64 && FLAT_UNUSED_SHIFT < 61);
    assert!(EXTERN_STRING_HASH < EXTERN_STRING.fields as usize && EXTERN_COUNTED_BITS < 32);
    assert!(EXTERN_STRING_RANGE < EXTERN_STRING.fields as usize);
    assert!(EXTERN_STRING_HOST < EXTERN_STRING.fields as usize);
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

// A record's header words are slots, and its fields fit the words they share.
const _: () = {
    assert!(size_of::<RecordHeader>().is_multiple_of(8) && RECORD_LINK.is_multiple_of(8) && RECORD_SIZE.is_multiple_of(8));
    assert!(RECORD_RESUME_SHIFT >= 32 && RECORD_KIND_SHIFT >= 32 && RECORD_SLOTS_SHIFT >= 1);
    // The marked bit lies below a slot's offset and above the fixnum bit.
    assert!(RECORD_MARKED & RECORD_PARENT_MASK == 0 && RECORD_MARKED & 1 == 0 && RECORD_MARKED < 8);
    assert!(RECORD_TAIL & RECORD_PARENT_MASK == 0 && RECORD_TAIL & (RECORD_MARKED | 1) == 0 && RECORD_TAIL < 8);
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
    assert!(STARTS_OFFSET + PAGE / 64 <= RECORD_WORDS);
    assert!(MARKS_OFFSET + PAGE / 64 <= RECORD_WORDS);
    assert!(page_shift >= card_shift && page_shift - card_shift <= 6);
    assert!(CARDS_OFFSET < RECORD_WORDS);
    assert!(((INDEX_MASK >> page_shift) + 1) * RECORD_WORDS * 8 <= i32::MAX as u64);
};

/// A `u64` of a record that holds a value.
#[repr(transparent)]
pub struct ValueWord(pub u64);

/// What a field of a record holds, as the layout JSON names it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RecordType {
    Value,
    /// A little-endian number of the named Rust type.
    Word(&'static str),
    /// The record of this name, in place.
    Record(&'static str),
}

/// A field of a record, `offset` bytes from its start.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RecordField {
    pub name: &'static str,
    pub offset: u32,
    pub ty: RecordType,
}

/// A record outside the heap that a host or compiled code reads or writes in place.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RecordDescription {
    /// Its key in the layout JSON.
    pub name: &'static str,
    pub bytes: u32,
    pub fields: &'static [RecordField],
}

impl RecordDescription {
    /// Adds everything that the layout JSON says of the record to `hash`.
    const fn hash(&self, hash: ConstHash) -> ConstHash {
        let mut hash = hash.text(self.name).number(self.bytes as u64);
        let mut position = 0;
        while position < self.fields.len() {
            let field = self.fields[position];
            hash = hash.text(field.name).number(field.offset as u64);
            hash = match field.ty {
                RecordType::Value => hash.number(0),
                RecordType::Word(name) => hash.number(1).text(name),
                RecordType::Record(name) => hash.number(2).text(name),
            };
            position += 1;
        }
        hash
    }
}

/// A type that a field of a record can have.
trait InRecord {
    const TYPE: RecordType;
}

impl InRecord for ValueWord {
    const TYPE: RecordType = RecordType::Value;
}

impl InRecord for u32 {
    const TYPE: RecordType = RecordType::Word("u32");
}

impl InRecord for u64 {
    const TYPE: RecordType = RecordType::Word("u64");
}

/// Declares the records, each with its key in the layout JSON, and [`RECORDS`], which describes them.
macro_rules! records {
    ($($(#[$doc:meta])* pub struct $record:ident as $name:literal {
        $($(#[$field_doc:meta])* pub $field:ident: $ty:ty,)*
    })*) => {
        $(
            $(#[$doc])*
            #[repr(C)]
            pub struct $record {
                $($(#[$field_doc])* pub $field: $ty,)*
            }

            impl InRecord for $record {
                const TYPE: RecordType = RecordType::Record($name);
            }
        )*

        /// Every record that the layout JSON describes.
        pub const RECORDS: &[RecordDescription] = &[$(RecordDescription {
            name: $name,
            bytes: size_of::<$record>() as u32,
            fields: &[$(RecordField {
                name: stringify!($field),
                offset: std::mem::offset_of!($record, $field) as u32,
                ty: <$ty as InRecord>::TYPE,
            }),*],
        }),*];
    };
}

records! {
    /// The stack window at `gc_stack_window()`. The constants from [`WINDOW_BASE`] on document its fields.
    pub struct StackWindow as "window" {
        pub base: u32,
        pub end: u32,
        pub sp: u32,
        pub frame: u32,
        pub marks: ValueWord,
        pub winders: ValueWord,
        pub count: u64,
        pub value: ValueWord,
        pub pause_at: u64,
    }

    /// The bump-allocation window at `gc_alloc_window()`. The constants from [`ALLOC_CURSOR`] on document its fields.
    pub struct AllocWindow as "alloc" {
        pub cursor: u32,
        pub end: u32,
        pub young: u32,
    }

    /// The root window at `gc_root_window()`: the address of the root slots and their count.
    pub struct RootsWindow as "roots" {
        pub base: u32,
        pub len: u32,
    }

    /// The record at `gc_external_marks()`: the address of the bits of the host's indexes, the number of indexes that have one, and the count of full
    /// collections that have marked. The constants from [`EXTERNAL_MARKS_BASE`] on document its fields.
    pub struct ExternalMarksWindow as "external_marks" {
        pub base: u32,
        pub len: u32,
        pub cycles: u32,
    }

    /// The record at `gc_scratch_window()`: the address of the scratch buffer and its length in bytes.
    pub struct ScratchWindow as "scratch" {
        pub base: u32,
        pub len: u32,
    }

    /// The header of a continuation record: the first slots of every record on a segment. `link` and `size` are even, so
    /// the collector reads them as fixnums. See `docs/wasm-abi/coroutines-records-and-calls.md`, section 4.15.
    pub struct RecordHeader as "record" {
        /// `parent | marked | resume << RECORD_RESUME_SHIFT`: the byte offset from `base` of the record below, the
        /// [`RECORD_MARKED`] bit, and the funcref-table index of the function that a return into this record calls.
        pub link: u64,
        /// `slots << RECORD_SLOTS_SHIFT | kind << RECORD_KIND_SHIFT`: the record's length in slots, header included, and its
        /// [`RecordKind`].
        pub size: u64,
        /// The marks that a return into the record restores, when the link word has [`RECORD_MARKED`]. Otherwise the fixnum 0,
        /// which nothing reads but collections, so it keeps no object.
        pub marks: ValueWord,
    }

    /// A cell of the inline table read. The constants from [`HINT_CELL_BYTES`] on document its fields.
    pub struct HintCell as "hint_cell" {
        pub key: ValueWord,
        pub shape: u64,
        pub position: u32,
    }

    /// The bytes before the module's code after `gc_program_code`. The constants from [`PROGRAM_CODE_HEADER`] on document its
    /// fields.
    pub struct ProgramCodeHeader as "program_code" {
        pub table_size: u32,
        pub root: u32,
        pub init: u32,
        pub link: u32,
    }

    /// The record at `gc_compiler_options_addr()`: the options with which `gc_load_module` compiles, which the host writes in place.
    /// `gc_init` writes the defaults. See `docs/wasm-abi/compiled-programs-and-loading.md`, section 4.20.
    pub struct CompilerOptionsRecord as "compiler_options" {
        /// The optional passes that run: a set of [`PASS_BITS`].
        pub passes: u32,
        /// The optional parts of cp0 that run: a set of [`CP0_BITS`].
        pub cp0: u32,
        /// [`COMPILER_OPTIONS_ABORT_TRIALS`], or no bit.
        pub flags: u32,
        /// The most template nodes that a load may expand for calls of the module's own procedures. `0` turns that inlining off, and
        /// [`OWN_INLINE_NO_LIMIT`] sets no limit.
        pub own_inline_limit: u32,
    }

    /// The area at `gc_host_text_addr()`: the byte range of a part of a host's text.
    pub struct HostTextRange as "host_text" {
        pub start: u32,
        pub len: u32,
    }

    /// An item of the exchange record of `ragwort.host_object`. See `docs/wasm-abi/host-calls-objects-scope-and-direct-reads.md`,
    /// section 4.10.
    pub struct HostObjectItem as "host_object_item" {
        pub tag: u64,
        pub bits: u64,
        /// The address of the text of a key or a value.
        pub extra: u64,
        pub text_len: u64,
    }

    /// The exchange record of `ragwort.host_object`, with the buffer that the host writes a result's text to.
    pub struct HostObjectExchange as "host_object_exchange" {
        pub key: HostObjectItem,
        pub value: HostObjectItem,
        pub result: HostObjectItem,
        pub buffer_address: u64,
        pub buffer_capacity: u64,
    }
}

/// The runtime's own object types that the layout JSON describes. See [`DATA_OBJECTS`].
pub const WASM_OBJECTS: &[ObjectDescription] = &[
    ObjectDescription::of::<objects::WasmClosure>("wasm_closure"),
    ObjectDescription::of::<objects::WasmClauses>("wasm_clauses"),
    ObjectDescription::of::<objects::WasmCaseClosure>("wasm_case_closure"),
    ObjectDescription::of::<objects::WasmWinder>("wasm_winder"),
    ObjectDescription::of::<objects::WasmContinuation>("wasm_continuation"),
    ObjectDescription::of::<objects::WasmCoroutine>("wasm_coroutine"),
    ObjectDescription::of::<objects::WasmJump>("wasm_jump"),
];

/// Every group of object types that the layout JSON describes.
const OBJECTS: [&[ObjectDescription]; 3] = [DATA_OBJECTS, COMMON_OBJECTS, WASM_OBJECTS];

// The stamp covers the objects and records by these two hashes, which are all that the runtime holds of their descriptions.
const OBJECTS_HASH: u64 = {
    let mut hash = ConstHash::START;
    let mut group = 0;
    while group < OBJECTS.len() {
        let mut position = 0;
        while position < OBJECTS[group].len() {
            hash = OBJECTS[group][position].hash(hash);
            position += 1;
        }
        group += 1;
    }
    hash.finish()
};
const RECORDS_HASH: u64 = {
    let mut hash = ConstHash::START;
    let mut position = 0;
    while position < RECORDS.len() {
        hash = RECORDS[position].hash(hash);
        position += 1;
    }
    hash.finish()
};

/// Byte offsets in the stack window, the four `u32`s and four `u64`s at `gc_stack_window()`. See `docs/wasm-abi/coroutines-records-and-calls.md`, section 4.4.
/// The runtime asserts them against its `Window` when it is built for wasm32.
pub const WINDOW_BASE: u32 = std::mem::offset_of!(StackWindow, base) as u32;
/// Address past the running segment's last slot.
pub const WINDOW_END: u32 = std::mem::offset_of!(StackWindow, end) as u32;
/// Address of the first free slot.
pub const WINDOW_SP: u32 = std::mem::offset_of!(StackWindow, sp) as u32;
/// Byte offset from `base` of the top continuation record.
pub const WINDOW_FRAME: u32 = std::mem::offset_of!(StackWindow, frame) as u32;
/// The running program's continuation marks: a list of `(key . value)` pairs, innermost first. A `u64` value.
pub const WINDOW_MARKS: u32 = std::mem::offset_of!(StackWindow, marks) as u32;
/// The running program's winders: a chain of `WasmWinder`s, innermost first, or the empty list. A `u64` value.
pub const WINDOW_WINDERS: u32 = std::mem::offset_of!(StackWindow, winders) as u32;
/// How many values go with a returned `VALUES`. They are in the top slots of the running segment. A `u64` number.
pub const WINDOW_COUNT: u32 = std::mem::offset_of!(StackWindow, count) as u32;
/// The value that a control export leaves for compiled code to return into the record whose offset it returns. A `u64`
/// value.
pub const WINDOW_VALUE: u32 = std::mem::offset_of!(StackWindow, value) as u32;
/// Compiled code pauses at a charge that would leave less work than this. The host lowers it by a slice at each step
/// boundary. A `u64` value.
pub const WINDOW_PAUSE_AT: u32 = std::mem::offset_of!(StackWindow, pause_at) as u32;
/// Bytes of the stack window.
pub const WINDOW_BYTES: u32 = size_of::<StackWindow>() as u32;

/// Byte offsets in the bump-allocation window: three `u32`s (`usize` on wasm32) at `gc_alloc_window()`.
/// Compiled code bumps `cursor` up to `end` and adds `size * 8` to `young` to allocate inline.
pub const ALLOC_CURSOR: u32 = std::mem::offset_of!(AllocWindow, cursor) as u32;
/// Fast-path upper bound on `cursor`, in words.
pub const ALLOC_END: u32 = std::mem::offset_of!(AllocWindow, end) as u32;
/// Bytes allocated since the last collection.
pub const ALLOC_YOUNG: u32 = std::mem::offset_of!(AllocWindow, young) as u32;
/// Bytes of the bump-allocation window.
pub const ALLOC_BYTES: u32 = size_of::<AllocWindow>() as u32;

/// Byte offset of a record's link word.
pub const RECORD_LINK: u32 = std::mem::offset_of!(RecordHeader, link) as u32;
/// Byte offset of a record's size word.
pub const RECORD_SIZE: u32 = std::mem::offset_of!(RecordHeader, size) as u32;
/// Byte offset of a record's marks word.
pub const RECORD_MARKS: u32 = std::mem::offset_of!(RecordHeader, marks) as u32;
/// The bit of a link word that says the record's marks word holds the marks that were current at the call. The first mark
/// set while the record is on top sets it, so records under code that sets no marks cost no write.
pub const RECORD_MARKED: u64 = 2;
/// The bit of a link word that says tail calls replaced frames above the record: a call in tail position sets it on the
/// top record. Tracebacks and `debug-info` show a gap there. A record that a call writes starts without it.
pub const RECORD_TAIL: u64 = 4;
/// The parent offset in a link word: its low half without the bits below a slot, which hold [`RECORD_MARKED`].
pub const RECORD_PARENT_MASK: u64 = (!7u32) as u64;
/// Slots of a record's header. The caller's live values follow it.
pub const RECORD_HEADER_SLOTS: u32 = (size_of::<RecordHeader>() / 8) as u32;
/// Shift of the resume function's index in the link word. The parent offset is the low half; it is a multiple of 8, so the
/// word is even.
pub const RECORD_RESUME_SHIFT: u32 = 32;
/// Shift of the slot count in the size word, which keeps the word even.
pub const RECORD_SLOTS_SHIFT: u32 = 1;
/// Shift of the [`RecordKind`] in the size word.
pub const RECORD_KIND_SHIFT: u32 = 32;

/// What a record is. Capture, reinstatement, raises and unwinding stop at the first record below the top that is not a
/// call: the delimiter.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RecordKind {
    /// Written by a continuation call: the rest of the caller.
    Call = 0,
    /// Written by an entry stub (`enter_n` / `enter_close`): a return into it ends the run and returns to the host.
    Entry = 1,
    /// The bottom record of a coroutine's segment: a return into it finishes the coroutine.
    Start = 2,
    /// Written by `enter_resume` / `enter_raise_in`: a host-entered coroutine run, so `co/yield` and
    /// [`HOST_YIELD`] end the run in the host.
    HostEntry = 3,
    /// Written before each form of a load: a return into it runs the next form. A raise and a traceback go on below it.
    Form = 4,
}

impl RecordKind {
    pub const ALL: [RecordKind; 5] = [RecordKind::Call, RecordKind::Entry, RecordKind::Start, RecordKind::HostEntry, RecordKind::Form];

    /// Returns whether this record is a host entry delimiter (`Entry` or `HostEntry`).
    pub const fn is_entry(self) -> bool {
        matches!(self, RecordKind::Entry | RecordKind::HostEntry)
    }

    /// Returns whether this record is the bottom one of a run or of a coroutine.
    pub const fn is_bottom(self) -> bool {
        matches!(self, RecordKind::Entry | RecordKind::HostEntry | RecordKind::Start)
    }

    /// Returns the kind numbered `number`, if any.
    pub fn from_number(number: u64) -> Option<RecordKind> {
        RecordKind::ALL.into_iter().find(|&kind| kind as u64 == number)
    }

    /// Returns the size word of a record of this kind and `slots` slots.
    pub const fn size_word(self, slots: u32) -> u64 {
        (slots as u64) << RECORD_SLOTS_SHIFT | (self as u64) << RECORD_KIND_SHIFT
    }
}

/// Slot of a start record that holds the coroutine's body, a closure of one parameter.
pub const START_BODY: u32 = RECORD_HEADER_SLOTS;
/// Slots of a start record.
pub const START_RECORD_SLOTS: u32 = START_BODY + 1;
/// Slot of an entry record that holds the winders of the code that entered.
pub const ENTRY_WINDERS: u32 = RECORD_HEADER_SLOTS;
/// Slots of an entry record.
pub const ENTRY_RECORD_SLOTS: u32 = ENTRY_WINDERS + 1;
/// Slot of an escape record that holds its continuation. See [`Support::EscapeExit`].
pub const ESCAPE_CONTINUATION: u32 = RECORD_HEADER_SLOTS;
/// Slots of an escape record.
pub const ESCAPE_RECORD_SLOTS: u32 = ESCAPE_CONTINUATION + 1;
/// Slot of a wind record that holds its jump. See [`Support::Wind`].
pub const WIND_JUMP: u32 = RECORD_HEADER_SLOTS;
/// Slot of a wind record that holds the winders to install when the thunk returns.
pub const WIND_WINDERS: u32 = WIND_JUMP + 1;
/// Slots of a wind record.
pub const WIND_RECORD_SLOTS: u32 = WIND_WINDERS + 1;
/// Slot of a form record that holds the list of the forms that have not run yet, as closures. See [`Support::NextForm`].
pub const FORM_REST: u32 = RECORD_HEADER_SLOTS;
/// Slot of a form record that holds the winders of the code that called the forms.
pub const FORM_WINDERS: u32 = FORM_REST + 1;
/// Slots of a form record.
pub const FORM_RECORD_SLOTS: u32 = FORM_WINDERS + 1;
/// Slot of an apply record that holds the procedure. See [`Support::Apply`].
pub const APPLY_PROCEDURE: u32 = RECORD_HEADER_SLOTS;
/// Slot of an apply record that holds the list of arguments.
pub const APPLY_ARGUMENTS: u32 = APPLY_PROCEDURE + 1;
/// Slots of an apply record.
pub const APPLY_RECORD_SLOTS: u32 = APPLY_ARGUMENTS + 1;
/// The most arguments that a procedure takes as Wasm parameters. A procedure of more, or one with a rest list, takes the
/// first arguments as parameters and the others as a list in its last parameter. See `docs/wasm-abi/coroutines-records-and-calls.md`, section 4.16.
pub const PARAMS_MAX: u32 = 6;
/// Bit mask of the required parameter count in a closure's encoded `arity` word.
pub const ARITY_REQUIRED_MASK: u32 = 0xffff;
/// Bit shift of the optional parameter count in a closure's encoded `arity` word.
pub const ARITY_OPTIONAL_SHIFT: u32 = 16;
/// Bit mask of the optional parameter count once shifted down by [`ARITY_OPTIONAL_SHIFT`].
pub const ARITY_OPTIONAL_MASK: u32 = 0x7fff;
/// The bit of a closure's `arity` that says it takes the rest of its arguments as a list.
pub const ARITY_REST: u32 = 1 << 31;
/// Item of a program vector that holds the module vector: the values of the module's variables, by slot. See `docs/wasm-abi/compiled-programs-and-loading.md`,
/// section 4.18.
pub const PROGRAM_MODULE: u32 = 0;
/// First item of a program vector that holds a constant of the compiled code.
pub const PROGRAM_CONSTANTS: u32 = 1;
/// The `pause_at` that the runtime writes into the window when a collection is due, so the next charge of compiled code
/// pauses. See `docs/wasm-abi/compiled-programs-and-loading.md`, section 4.18.
pub const PAUSE_NOW: u64 = u64::MAX >> 1;
/// The bytes before the module's code in the scratch buffer after `gc_program_code`: four little-endian `u32` words, at the
/// offsets below. See `docs/wasm-abi/compiled-programs-and-loading.md`, section 4.20.
pub const PROGRAM_CODE_HEADER: u32 = size_of::<ProgramCodeHeader>() as u32;
/// Offset in the header of the funcref-table slots that the program's module fills from its table base.
pub const PROGRAM_CODE_TABLE_SIZE: u32 = std::mem::offset_of!(ProgramCodeHeader, table_size) as u32;
/// Offset in the header of the table slot, from the module's table base, of the program's body.
pub const PROGRAM_CODE_ROOT: u32 = std::mem::offset_of!(ProgramCodeHeader, root) as u32;
/// Offset in the header of the program's `init` export: `k` names `init<k>`, and [`PROGRAM_CODE_NONE`] names `init`.
pub const PROGRAM_CODE_INIT: u32 = std::mem::offset_of!(ProgramCodeHeader, init) as u32;
/// Offset in the header of the link number that `gc_program_linked` recorded for the program's module, or
/// [`PROGRAM_CODE_NONE`] if the module is not linked yet. A linked module's code is not copied.
pub const PROGRAM_CODE_LINK: u32 = std::mem::offset_of!(ProgramCodeHeader, link) as u32;
/// A header word that says "none": the `init` export of a module of one form, or a module that is not linked yet.
pub const PROGRAM_CODE_NONE: u32 = u32::MAX;
/// The mode of `gc_print` that writes a value as `write` does. See `docs/wasm-abi/values-and-errors.md`, section 2.
pub const PRINT_WRITE: u32 = 0;
/// The mode of `gc_print` that writes a value as `display` does.
pub const PRINT_DISPLAY: u32 = 1;
/// The operation of `ragwort.host_code` that resumes a coroutine with the items of a list. See
/// `docs/wasm-abi/compiled-programs-and-loading.md`, section 4.19.
pub const HOST_CODE_RESUME: u32 = 0;
/// The operation of `ragwort.host_code` that calls a closure with no arguments, on the running stack.
pub const HOST_CODE_CALL: u32 = 1;
/// The operation of `ragwort.host_code` that links a program with its module, and gives the closure of its body.
pub const HOST_CODE_LINK: u32 = 2;
/// The operation of `ragwort.host_code` that closes a coroutine, or resets it to a procedure.
pub const HOST_CODE_CLOSE: u32 = 3;
/// The operation of `ragwort.host_code` that resumes a coroutine by raising a value inside it.
pub const HOST_CODE_RESUME_ERROR: u32 = 4;
/// What `ragwort.host_code` returns when the code returned a value.
pub const HOST_CODE_RETURNED: u32 = 0;
/// What `ragwort.host_code` returns when the code raised.
pub const HOST_CODE_RAISED: u32 = 1;
/// What `ragwort.host_code` returns when the coroutine yielded.
pub const HOST_CODE_YIELDED: u32 = 2;
/// What `ragwort.host_code` returns when a host call in the coroutine yielded to the host.
pub const HOST_CODE_HOST_YIELDED: u32 = 3;
/// The items of one host call's entry in the declarations that `gc_set_hosts` takes: its name, how its arity is given, the two
/// numbers of that arity, and its flags. See `docs/wasm-abi/host-calls-objects-scope-and-direct-reads.md`, section 4.9.
pub const HOST_DECL_ITEMS: u32 = 5;
/// The arity kind of a host call that takes exactly `a` arguments.
pub const HOST_ARITY_EXACTLY: u32 = 0;
/// The arity kind of a host call that takes `a` to `b` arguments.
pub const HOST_ARITY_RANGE: u32 = 1;
/// The arity kind of a host call that takes `a` arguments or more.
pub const HOST_ARITY_AT_LEAST: u32 = 2;
/// The arity kind of a host call that takes an even number of arguments.
pub const HOST_ARITY_EVEN: u32 = 3;
/// The arity kind of a host call that takes the counts in the bit set `a`, and also `b` or more arguments when `b` is not `-1`.
pub const HOST_ARITY_ONE_OF: u32 = 4;
/// The flag of a host call that the compiler may drop when its result is unused.
pub const HOST_FLAG_DISCARD: u32 = HostFlags::DISCARD.bits() as u32;
/// The flag of a host call that the compiler may move past other calls with this flag.
pub const HOST_FLAG_REORDER: u32 = HostFlags::REORDER.bits() as u32;
/// Bytes of the compiler options record.
pub const COMPILER_OPTIONS_BYTES: u32 = size_of::<CompilerOptionsRecord>() as u32;
/// Byte offset of the record's `passes` word.
pub const COMPILER_OPTIONS_PASSES: u32 = std::mem::offset_of!(CompilerOptionsRecord, passes) as u32;
/// Byte offset of the record's `cp0` word.
pub const COMPILER_OPTIONS_CP0: u32 = std::mem::offset_of!(CompilerOptionsRecord, cp0) as u32;
/// Byte offset of the record's `flags` word.
pub const COMPILER_OPTIONS_FLAGS: u32 = std::mem::offset_of!(CompilerOptionsRecord, flags) as u32;
/// Byte offset of the record's `own_inline_limit` word.
pub const COMPILER_OPTIONS_OWN_INLINE_LIMIT: u32 = std::mem::offset_of!(CompilerOptionsRecord, own_inline_limit) as u32;
/// The bit of the record's `flags` that aborts every inlining trial, a check of the compiler: the code must be the same as
/// without the `inline` and `wrappers` parts of cp0.
pub const COMPILER_OPTIONS_ABORT_TRIALS: u32 = 1;
/// The `own_inline_limit` that sets no limit, the default.
pub const OWN_INLINE_NO_LIMIT: u32 = u32::MAX;
/// The bits of the record's `passes`, by name: the `Passes` of `ragwort-common-compiler`, whose tests check them.
pub const PASS_BITS: &[(&str, u32)] = &[
    ("cp0", 1),
    ("escapes", 1 << 1),
    ("locals", 1 << 2),
    ("prune", 1 << 3),
    ("types", 1 << 4),
    ("contify", 1 << 5),
    ("cases", 1 << 6),
    ("merge", 1 << 7),
    ("licm", 1 << 8),
    ("split", 1 << 9),
];
/// The bits of the record's `cp0`, by name: the `Cp0Passes` of `ragwort-common-compiler`, whose tests check them.
pub const CP0_BITS: &[(&str, u32)] = &[
    ("inline", 1),
    ("wrappers", 1 << 1),
    ("fold", 1 << 2),
    ("branches", 1 << 3),
    ("propagate", 1 << 4),
    ("beta", 1 << 5),
    ("rewrite", 1 << 6),
    ("facts", 1 << 7),
    ("own", 1 << 8),
];

/// The functions of the support module, which `ragwort-wasm-compiler` emits once for a runtime, in the order they sit in
/// the funcref table from the base that `gc_set_support` records. Each but [`Support::RunForms`] is a resume function:
/// `(record: i32, value: i64) -> i64`. See `docs/wasm-abi/coroutines-records-and-calls.md`, section 4.15.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Support {
    /// Resume of an entry record: pops it and returns the value to the host.
    ReturnToHost = 0,
    /// Resume of an entry record that a raise reached: pops it and returns `ERROR_SENTINEL` with [`STATUS_RAISED`].
    RaiseToHost = 1,
    /// Resume of a new coroutine's start record: makes the record finish the coroutine, then calls the body with the value.
    Start = 2,
    /// Resume of a start record whose body returned: finishes the coroutine.
    Finish = 3,
    /// Resume of an escape record: marks its continuation used and returns the value below it.
    EscapeExit = 4,
    /// Resume of a wind record: installs its winders and goes on with its jump.
    Wind = 5,
    /// Resume of an apply record: pops it and calls its procedure with its arguments.
    Apply = 6,
    /// Resume of an entry record that a `co/yield` reached: pops it and returns `ERROR_SENTINEL` with [`STATUS_YIELDED`].
    YieldToHost = 7,
    /// Resume of an entry record that a host-call yield reached: pops it and returns `ERROR_SENTINEL` with
    /// [`STATUS_HOST_YIELDED`].
    HostYieldToHost = 8,
    /// Resume of a form record: runs the next form of a load, or returns the value if there is none.
    NextForm = 9,
    /// The function of the closure that runs the forms of a load, whose one upvalue is the list of them. It takes no arguments:
    /// `(this: i64) -> i64`.
    RunForms = 10,
}

impl Support {
    pub const ALL: [Support; 11] = [
        Support::ReturnToHost,
        Support::RaiseToHost,
        Support::Start,
        Support::Finish,
        Support::EscapeExit,
        Support::Wind,
        Support::Apply,
        Support::YieldToHost,
        Support::HostYieldToHost,
        Support::NextForm,
        Support::RunForms,
    ];
}

/// What a continuation is. See [`objects::WasmContinuation`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ContinuationKind {
    /// `call/cc`: a copy, reinstated any number of times.
    Full = 0,
    /// `call/1cc`: used once: by a throw or by the return of `call/1cc`. Its records stay where they are; a jump that cuts
    /// them from the stack first copies them, and a throw from another program copies them from the program that holds
    /// them.
    OneShot = 1,
    /// `call/ec`: no copy, usable until `call/ec` returns.
    Escape = 2,
}

/// What a jump does once its winders have run. See [`objects::WasmJump`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum JumpKind {
    /// Throws the value to a continuation.
    Throw = 0,
    /// Delivers the raised value to the nearest guard.
    Raise = 1,
    /// Finishes closing (or resetting) a coroutine once all its `after` winders have run.
    Close = 2,
    /// Calls the finalizers of a coroutine that ended, one after the other, then delivers the value.
    Finalize = 3,
    /// Calls the finalizers as [`JumpKind::Finalize`] does, then raises the value.
    FinalizeRaise = 4,
}

/// The status that a run returns with `ERROR_SENTINEL` when compiled code ran out of work and paused: its records stay,
/// and the host continues it with the support module's `continue_run`. See `docs/wasm-abi/coroutines-records-and-calls.md`, section 4.15.
pub const STATUS_PAUSED: i32 = 10;
/// The status that a run returns with `ERROR_SENTINEL` when a raise found no guard: the run's records are gone, and the
/// raised value is at [`WINDOW_VALUE`].
pub const STATUS_RAISED: i32 = 11;
/// The status that a run returns with `ERROR_SENTINEL` when a host-resumed coroutine yielded via `co/yield`: the entry
/// record is gone, and the list of yielded values is at [`WINDOW_VALUE`].
pub const STATUS_YIELDED: i32 = 12;
/// The status that a run returns with `ERROR_SENTINEL` when a coroutine paused in a host call returning [`HOST_YIELD`]:
/// the entry record is gone, the coroutine is in `CORO_WAITING`, and the list of yielded values is at [`WINDOW_VALUE`].
pub const STATUS_HOST_YIELDED: i32 = 13;

/// Byte offsets in the root window, the two `u32`s at `gc_root_window()`. See `docs/wasm-abi/host-calls-objects-scope-and-direct-reads.md`, section 4.11. The runtime asserts
/// them against its `RootWindow` when it is built for wasm32.
pub const ROOTS_BASE: u32 = std::mem::offset_of!(RootsWindow, base) as u32;
pub const ROOTS_LEN: u32 = std::mem::offset_of!(RootsWindow, len) as u32;

/// Byte offsets in the record `external_marks`, the three `u32`s at `gc_external_marks()`. See
/// `docs/wasm-abi/host-calls-objects-scope-and-direct-reads.md`, section 4.5. The runtime asserts them against its `MarkWindow` when
/// it is built for wasm32.
pub const EXTERNAL_MARKS_BASE: u32 = std::mem::offset_of!(ExternalMarksWindow, base) as u32;
pub const EXTERNAL_MARKS_LEN: u32 = std::mem::offset_of!(ExternalMarksWindow, len) as u32;
pub const EXTERNAL_MARKS_CYCLES: u32 = std::mem::offset_of!(ExternalMarksWindow, cycles) as u32;
/// The bit of an external's kind which says that its number is an index.
pub const EXTERNAL_INDEXED: u32 = ragwort_common_types::external::ExternalRef::INDEXED;

/// Byte offsets in the scratch window, the two `u32`s at `gc_scratch_window()`. See `docs/wasm-abi/exports.md`, section 5.4. The
/// runtime asserts them against its `ScratchWindow` when it is built for wasm32.
pub const SCRATCH_BASE: u32 = std::mem::offset_of!(ScratchWindow, base) as u32;
pub const SCRATCH_LEN: u32 = std::mem::offset_of!(ScratchWindow, len) as u32;

/// Bytes of one cell of the inline table read: the key at [`HINT_CELL_KEY`], the shape word at [`HINT_CELL_SHAPE`] and
/// the position, a `u32`, at [`HINT_CELL_POSITION`]. `gc_hint_cells` gives them, zeroed. See `docs/wasm-abi/layout-barrier-and-inline-reads.md`, section 4.12.
pub const HINT_CELL_BYTES: u32 = size_of::<HintCell>() as u32;
/// Byte offset of a cell's key: the value bits of the key that the cell was filled for.
pub const HINT_CELL_KEY: u32 = std::mem::offset_of!(HintCell, key) as u32;
/// Byte offset of a cell's shape word: `epoch << HINT_EPOCH_SHIFT | shape`, where `shape` is the word index of the shape
/// of the object that holds the values, or 0 for one without a shape. A zeroed cell matches nothing, since the epoch is
/// never 0.
pub const HINT_CELL_SHAPE: u32 = std::mem::offset_of!(HintCell, shape) as u32;
/// Byte offset of a cell's position: the value's item in a shaped object, or the entry in one without a shape.
pub const HINT_CELL_POSITION: u32 = std::mem::offset_of!(HintCell, position) as u32;
/// Shift of the epoch in a cell's shape word, and in the `u64` at `gc_hint_epoch_addr()`. A collection that moves objects or
/// frees a shape or a symbol changes the epoch.
pub const HINT_EPOCH_SHIFT: u32 = 32;
/// The position of a cell that remembers its key as absent from its shape. It is past every object's items, so a read that
/// checks the bounds only never takes it for a value.
pub const HINT_ABSENT: u32 = u32::MAX;
/// The most cells that one `gc_hint_cells` call gives.
pub const HINT_CELLS_MAX: u32 = 1 << 20;

/// The protocol of the import `ragwort.host_object`, through which the runtime asks the host about the tables and vectors that
/// the host keeps: the operations, the tags of the items of the exchange record, and where the items are in it. See `docs/wasm-abi/host-calls-objects-scope-and-direct-reads.md`,
/// section 4.10.
pub mod host_object {
    use super::{HostObjectExchange, HostObjectItem};

    pub const TABLE_LEN: u32 = 0;
    pub const TABLE_HAS: u32 = 1;
    pub const TABLE_GET: u32 = 2;
    pub const TABLE_SET: u32 = 3;
    pub const TABLE_DELETE: u32 = 4;
    pub const TABLE_KEYS: u32 = 5;
    pub const TABLE_GET_AT: u32 = 6;
    pub const TABLE_CLEAR: u32 = 7;
    pub const VECTOR_GET: u32 = 8;
    pub const VECTOR_SET: u32 = 9;
    pub const TAKE_TEXT: u32 = 10;
    pub const STRING_TEXT: u32 = 11;

    pub const TAG_VOID: u64 = 0;
    pub const TAG_NONE: u64 = 1;
    pub const TAG_BOOLEAN: u64 = 2;
    pub const TAG_CHAR: u64 = 3;
    pub const TAG_INTEGER: u64 = 4;
    pub const TAG_REAL: u64 = 5;
    pub const TAG_STRING: u64 = 6;
    pub const TAG_SYMBOL: u64 = 7;
    pub const TAG_TABLE: u64 = 8;
    pub const TAG_VECTOR: u64 = 9;
    /// What the runtime writes to the result before each question, so a result that the host did not write is noticed.
    pub const TAG_UNSET: u64 = 0xFF;

    /// The words of an item: its tag, its bits, and two more. A key or value has the address and length of its text there.
    pub const ITEM_WORDS: u32 = (size_of::<HostObjectItem>() / 8) as u32;
    /// The first word of each item, and of the result buffer's address and capacity.
    pub const KEY: u32 = (std::mem::offset_of!(HostObjectExchange, key) / 8) as u32;
    pub const VALUE: u32 = (std::mem::offset_of!(HostObjectExchange, value) / 8) as u32;
    pub const RESULT: u32 = (std::mem::offset_of!(HostObjectExchange, result) / 8) as u32;
    pub const BUFFER: u32 = (std::mem::offset_of!(HostObjectExchange, buffer_address) / 8) as u32;
    /// The words of the exchange record.
    pub const EXCHANGE_WORDS: u32 = (size_of::<HostObjectExchange>() / 8) as u32;

    /// The answer of [`TABLE_SET`] or [`VECTOR_SET`] when the host stored the value.
    pub const STORED: i64 = 0;
    /// The answer of [`TABLE_SET`] or [`VECTOR_SET`] when the host refused the value.
    pub const REFUSED: i64 = 1;
    /// The answer of [`TABLE_GET_AT`] for a table that reads by key only.
    pub const NO_POSITIONS: i64 = 2;

    /// The cache limit word of a host table or vector that caches every value it reads.
    pub const NO_LIMIT: u32 = u32::MAX;
}

/// Bytes of the area at `gc_host_text_addr()`, where `gc_string_host_text` leaves the byte range of a part of a host's text:
/// the start at [`HOST_TEXT_START`] and the length at [`HOST_TEXT_LEN`], both `u32`. See `docs/wasm-abi/host-calls-objects-scope-and-direct-reads.md`, section 4.10.
pub const HOST_TEXT_BYTES: u32 = size_of::<HostTextRange>() as u32;
pub const HOST_TEXT_START: u32 = std::mem::offset_of!(HostTextRange, start) as u32;
pub const HOST_TEXT_LEN: u32 = std::mem::offset_of!(HostTextRange, len) as u32;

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
/// Error: an export that calls the host shares the arena, so what needs the arena alone (a step, a collection, `gc_init`,
/// `gc_reset`) waits for it to return. The runtime uses 9 inside itself, and 10 to 13 are the statuses of runs.
pub const ERR_BUSY: i32 = 14;

/// Impossible `Value` bit pattern (object tag `0b0001` with word index `0`, which page 0 never
/// allocates) returned by `u64`-returning ABI functions on error.
pub const ERROR_SENTINEL: u64 = 1;

/// Bytes of the last-error word at `gc_last_error_addr()`: a little-endian `i32`, since statuses can be negative.
pub const LAST_ERROR_BYTES: u32 = 4;

/// The status of a host call that returned a value. The value is in slot `base`. See `docs/wasm-abi/host-calls-objects-scope-and-direct-reads.md`, section 4.9.
pub const HOST_VALUE: i32 = 0;
/// The status of a host call that raises. The raised value is in slot `base`.
pub const HOST_RAISE: i32 = 1;
/// The status of a host call that tail-calls a procedure. The procedure is in slot `base`, and its arguments are in the slots
/// after it, up to `Window.sp`. Their number is in `Window.count`.
pub const HOST_TAIL_CALL: i32 = 2;
/// The status of a host call that yields to the host. The values are in the slots from `base` up to `Window.sp`, with their number
/// in `Window.count`.
pub const HOST_YIELD: i32 = 3;
/// The status of a host call that yields to whoever resumed the coroutine, as `co/yield` does. The values are where [`HOST_YIELD`]
/// has them.
pub const HOST_CO_YIELD: i32 = 4;
/// The status of a host call that failed. The host keeps the fault.
pub const HOST_FAULT: i32 = -1;

/// The format of [`layout_json`]. It changes only if the file's shape changes, not when a fact does.
pub const JSON_FORMAT: u32 = 3;

/// A named fact of the layout.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Fact {
    /// A stable name, the fact's key in [`layout_json`].
    pub name: String,
    /// The Rust type that a host gives the fact, such as `u32`: the type of the constant that it is of.
    pub ty: &'static str,
    pub value: i128,
}

/// A constant that is a fact of the layout, with the name of its type.
trait FactValue {
    const TYPE: &'static str;

    fn value(self) -> i128;
}

macro_rules! fact_values {
    ($($ty:ty => $name:literal),* $(,)?) => {
        $(impl FactValue for $ty {
            const TYPE: &'static str = $name;

            fn value(self) -> i128 {
                self as i128
            }
        })*
    };
}

// A `usize` of the runtime has 32 bits.
fact_values!(bool => "bool", u8 => "u8", u16 => "u16", u32 => "u32", usize => "u32", u64 => "u64", i32 => "i32", i64 => "i64");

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
    fn add<T: FactValue>(&mut self, name: &str, value: T) {
        self.0.push(Fact { name: name.to_string(), ty: T::TYPE, value: value.value() });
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
    facts.add("flonum.rotate", FLONUM_ROTATE);
    facts.add("flonum.special_base", FLONUM_SPECIAL_BASE);
    facts.add("flonum.special_step", FLONUM_SPECIAL_STEP);
    facts.add("flonum.specials", FLONUM_SPECIALS.len() as u32);
    for (position, special) in FLONUM_SPECIALS.into_iter().enumerate() {
        facts.add(&format!("flonum.special.{position}"), special);
    }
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
    // The objects and records, whose fields the layout JSON describes, and the parts of their packed words.
    facts.add("object_layouts", OBJECTS_HASH);
    facts.add("record_layouts", RECORDS_HASH);
    facts.add("flat_string.chars_bits", FLAT_CHARS_BITS);
    facts.add("flat_string.unused_shift", FLAT_UNUSED_SHIFT);
    facts.add("extern_string.counted_bits", EXTERN_COUNTED_BITS);
    facts.add("value.broken", BROKEN);
    // The page records that the write barrier and inline allocator read/write.
    facts.add("page", PAGE);
    facts.add("record_words", RECORD_WORDS);
    facts.add("starts_offset", STARTS_OFFSET);
    facts.add("marks_offset", MARKS_OFFSET);
    facts.add("cards_offset", CARDS_OFFSET);
    facts.add("card", CARD);
    // Continuation records.
    facts.add("record.marked", RECORD_MARKED);
    facts.add("record.tail", RECORD_TAIL);
    facts.add("record.parent_mask", RECORD_PARENT_MASK);
    facts.add("record.header_slots", RECORD_HEADER_SLOTS);
    facts.add("record.resume_shift", RECORD_RESUME_SHIFT);
    facts.add("record.slots_shift", RECORD_SLOTS_SHIFT);
    facts.add("record.kind_shift", RECORD_KIND_SHIFT);
    for kind in RecordKind::ALL {
        facts.add(&format!("record_kind.{}", snake_case(&format!("{kind:?}"))), kind as u8);
    }
    facts.add("record.start_body", START_BODY);
    facts.add("record.start_slots", START_RECORD_SLOTS);
    facts.add("record.entry_winders", ENTRY_WINDERS);
    facts.add("record.entry_slots", ENTRY_RECORD_SLOTS);
    facts.add("record.escape_continuation", ESCAPE_CONTINUATION);
    facts.add("record.escape_slots", ESCAPE_RECORD_SLOTS);
    facts.add("record.wind_jump", WIND_JUMP);
    facts.add("record.wind_winders", WIND_WINDERS);
    facts.add("record.wind_slots", WIND_RECORD_SLOTS);
    facts.add("record.apply_procedure", APPLY_PROCEDURE);
    facts.add("record.apply_arguments", APPLY_ARGUMENTS);
    facts.add("record.apply_slots", APPLY_RECORD_SLOTS);
    facts.add("record.form_rest", FORM_REST);
    facts.add("record.form_winders", FORM_WINDERS);
    facts.add("record.form_slots", FORM_RECORD_SLOTS);
    facts.add("params_max", PARAMS_MAX);
    facts.add("arity.required_mask", ARITY_REQUIRED_MASK);
    facts.add("arity.optional_shift", ARITY_OPTIONAL_SHIFT);
    facts.add("arity.optional_mask", ARITY_OPTIONAL_MASK);
    facts.add("arity.rest", ARITY_REST);
    facts.add("program.module", PROGRAM_MODULE);
    facts.add("program.constants", PROGRAM_CONSTANTS);
    facts.add("pause_now", PAUSE_NOW);
    facts.add("program_code.none", PROGRAM_CODE_NONE);
    facts.add("print_mode.write", PRINT_WRITE);
    facts.add("print_mode.display", PRINT_DISPLAY);
    facts.add("host_code.resume", HOST_CODE_RESUME);
    facts.add("host_code.call", HOST_CODE_CALL);
    facts.add("host_code.link", HOST_CODE_LINK);
    facts.add("host_code.close", HOST_CODE_CLOSE);
    facts.add("host_code.resume_error", HOST_CODE_RESUME_ERROR);
    facts.add("host_code.returned", HOST_CODE_RETURNED);
    facts.add("host_code.raised", HOST_CODE_RAISED);
    facts.add("host_code.yielded", HOST_CODE_YIELDED);
    facts.add("host_code.host_yielded", HOST_CODE_HOST_YIELDED);
    facts.add("external.indexed", EXTERNAL_INDEXED);
    facts.add("host_decl.items", HOST_DECL_ITEMS);
    facts.add("host_arity.exactly", HOST_ARITY_EXACTLY);
    facts.add("host_arity.range", HOST_ARITY_RANGE);
    facts.add("host_arity.at_least", HOST_ARITY_AT_LEAST);
    facts.add("host_arity.even", HOST_ARITY_EVEN);
    facts.add("host_arity.one_of", HOST_ARITY_ONE_OF);
    facts.add("host_flag.discard", HOST_FLAG_DISCARD);
    facts.add("host_flag.reorder", HOST_FLAG_REORDER);
    facts.add("compiler_options.abort_trials", COMPILER_OPTIONS_ABORT_TRIALS);
    facts.add("compiler_options.no_limit", OWN_INLINE_NO_LIMIT);
    for &(name, bit) in PASS_BITS {
        facts.add(&format!("passes.{name}"), bit);
    }
    for &(name, bit) in CP0_BITS {
        facts.add(&format!("cp0.{name}"), bit);
    }
    for support in Support::ALL {
        facts.add(&format!("support.{}", snake_case(&format!("{support:?}"))), support as u8);
    }
    facts.add("support.count", Support::ALL.len() as u32);
    // The units of work in a unit of fuel, by which a host turns fuel into a work allowance (`gc_set_work`).
    facts.add("work_per_fuel", ragwort_common_core::equal::PER_FUEL);
    // The states of a coroutine, in the field `wasm_coroutine.state`.
    facts.add("coroutine_state.new", CORO_NEW);
    facts.add("coroutine_state.running", CORO_RUNNING);
    facts.add("coroutine_state.suspended", CORO_SUSPENDED);
    facts.add("coroutine_state.dead", CORO_DEAD);
    facts.add("coroutine_state.failed", CORO_FAILED);
    facts.add("coroutine_state.closing", CORO_CLOSING);
    facts.add("coroutine_state.waiting", CORO_WAITING);
    facts.add("continuation_kind.full", ContinuationKind::Full as u8);
    facts.add("continuation_kind.one_shot", ContinuationKind::OneShot as u8);
    facts.add("continuation_kind.escape", ContinuationKind::Escape as u8);
    facts.add("value.values", Value::VALUES.to_bits());
    // The cells of the inline table read.
    facts.add("hint_epoch_shift", HINT_EPOCH_SHIFT);
    facts.add("hint_cells_max", HINT_CELLS_MAX);
    facts.add("hint_absent", HINT_ABSENT);
    // The protocol of `ragwort.host_object`.
    {
        use host_object::*;
        for (name, op) in [
            ("table_len", TABLE_LEN),
            ("table_has", TABLE_HAS),
            ("table_get", TABLE_GET),
            ("table_set", TABLE_SET),
            ("table_delete", TABLE_DELETE),
            ("table_keys", TABLE_KEYS),
            ("table_get_at", TABLE_GET_AT),
            ("table_clear", TABLE_CLEAR),
            ("vector_get", VECTOR_GET),
            ("vector_set", VECTOR_SET),
            ("take_text", TAKE_TEXT),
            ("string_text", STRING_TEXT),
        ] {
            facts.add(&format!("host_object.op.{name}"), op);
        }
        for (name, tag) in [
            ("void", TAG_VOID),
            ("none", TAG_NONE),
            ("boolean", TAG_BOOLEAN),
            ("char", TAG_CHAR),
            ("integer", TAG_INTEGER),
            ("real", TAG_REAL),
            ("string", TAG_STRING),
            ("symbol", TAG_SYMBOL),
            ("table", TAG_TABLE),
            ("vector", TAG_VECTOR),
            ("unset", TAG_UNSET),
        ] {
            facts.add(&format!("host_object.tag.{name}"), tag);
        }
        facts.add("host_object.stored", STORED);
        facts.add("host_object.refused", REFUSED);
        facts.add("host_object.no_positions", NO_POSITIONS);
        facts.add("host_object.no_limit", NO_LIMIT);
    }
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
    facts.add("status.busy", ERR_BUSY);
    facts.add("status.paused", STATUS_PAUSED);
    facts.add("status.raised", STATUS_RAISED);
    facts.add("status.yielded", STATUS_YIELDED);
    facts.add("status.host_yielded", STATUS_HOST_YIELDED);
    for (number, name) in Fault::KINDS.iter().enumerate() {
        facts.add(&format!("fault_kind.{name}"), number);
    }
    facts.add("host_status.value", HOST_VALUE);
    facts.add("host_status.raise", HOST_RAISE);
    facts.add("host_status.tail_call", HOST_TAIL_CALL);
    facts.add("host_status.host_yield", HOST_YIELD);
    facts.add("host_status.co_yield", HOST_CO_YIELD);
    facts.add("host_status.fault", HOST_FAULT);
    // Code names intrinsics by number.
    facts.add("intrinsics", Intrinsic::index_hash());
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

/// Returns what a host needs to call each intrinsic through `gc_intrinsic`: `intrinsic.<name>.number`, and the numbers of
/// arguments it takes. [`layout_json`] writes these facts after those of [`facts`]. The stamp covers them through the hash in
/// the fact `intrinsics`.
///
/// `args_max` is -1 if there is no maximum. `args_even` is 1, and present, only if the count must be even.
pub fn intrinsic_facts() -> Vec<Fact> {
    let mut facts = Facts::default();
    for intrinsic in Intrinsic::ALL {
        let def = intrinsic.def();
        let shape = Shape::of(def.arity);
        facts.add(&format!("intrinsic.{}.number", def.name), intrinsic.to_u16());
        facts.add(&format!("intrinsic.{}.args_min", def.name), shape.required);
        if shape.rest {
            facts.add(&format!("intrinsic.{}.args_max", def.name), -1i32);
        } else {
            facts.add(&format!("intrinsic.{}.args_max", def.name), (shape.required + shape.optional) as i32);
        }
        if def.arity == Shape::EVEN {
            facts.add(&format!("intrinsic.{}.args_even", def.name), true);
        }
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

/// Writes [`layout_json`].
struct JsonWriter(String);

impl JsonWriter {
    /// Writes the objects of the JSON: for each type its `number`, its `fields` and, if it has any, its `items`.
    fn objects(&mut self) {
        self.0.push_str(",\n  \"objects\": {");
        let mut separator = "";
        for object in OBJECTS.into_iter().flatten() {
            self.0.push_str(&format!("{separator}\n    \"{}\": {{\n      \"number\": {}", object.name, object.layout.number));
            let mut fields = Vec::new();
            for field in object.fields {
                fields.push((field.name, 8 * (1 + field.index as u32), Self::object_type(field.ty)));
            }
            self.fields(&fields);
            if let Some(items) = object.items {
                self.0.push_str(&format!(",\n      \"items\": {}", Self::entry(object.layout.items_offset(), &Self::object_type(items))));
            }
            self.0.push_str("\n    }");
            separator = ",";
        }
        self.0.push_str("\n  }");
    }

    /// Writes the records of the JSON: for each its size in `bytes` and its `fields`.
    fn records(&mut self) {
        self.0.push_str(",\n  \"records\": {");
        let mut separator = "";
        for record in RECORDS {
            self.0.push_str(&format!("{separator}\n    \"{}\": {{\n      \"bytes\": {}", record.name, record.bytes));
            let mut fields = Vec::new();
            for field in record.fields {
                let ty = match field.ty {
                    RecordType::Value => "\"value\"".to_string(),
                    RecordType::Word(name) => format!("\"{name}\""),
                    RecordType::Record(name) => format!("\"record\", \"to\": \"{name}\""),
                };
                fields.push((field.name, field.offset, ty));
            }
            self.fields(&fields);
            self.0.push_str("\n    }");
            separator = ",";
        }
        self.0.push_str("\n  }");
    }

    /// Writes `fields`, each a name, a byte offset and a type, one to a line.
    fn fields(&mut self, fields: &[(&str, u32, String)]) {
        if fields.is_empty() {
            self.0.push_str(",\n      \"fields\": {}");
            return;
        }
        self.0.push_str(",\n      \"fields\": {");
        let mut separator = "";
        for (name, offset, ty) in fields {
            self.0.push_str(&format!("{separator}\n        \"{name}\": {}", Self::entry(*offset, ty)));
            separator = ",";
        }
        self.0.push_str("\n      }");
    }

    fn entry(offset: u32, ty: &str) -> String {
        format!("{{ \"offset\": {offset}, \"type\": {ty} }}")
    }

    /// Returns the type of an object's field, and for a reference the name of the type that it refers to.
    fn object_type(ty: FieldType) -> String {
        match ty {
            FieldType::Value => "\"value\"".to_string(),
            FieldType::Reference(target) => format!("\"ref\"{}", Self::target(target)),
            FieldType::Weak(target) => format!("\"weak\"{}", Self::target(target)),
            FieldType::Word(name) => format!("\"{name}\""),
            FieldType::Private => "\"private\"".to_string(),
        }
    }

    /// Returns the `to` of a reference to the type `number`. The tests check that every type referred to is described.
    fn target(number: Option<u16>) -> String {
        for object in OBJECTS.into_iter().flatten() {
            if Some(object.layout.number) == number {
                return format!(", \"to\": \"{}\"", object.name);
            }
        }
        String::new()
    }
}

/// Returns the layout as JSON, for a host or compiler that cannot use this crate: an object with `format` ([`JSON_FORMAT`]),
/// `stamp`, `objects`, `records`, and one key per fact in [`facts`] order, then in [`intrinsic_facts`] order. A fact is an object
/// of its `type` and its `value`; a `bool` is 0 or 1. A value that JavaScript's numbers hold exactly is a number; a larger one, and
/// the stamp, are strings of their 64 bits in hex, for `BigInt`. See `docs/wasm-abi/layout-barrier-and-inline-reads.md`, section
/// 4.6.
pub fn layout_json() -> String {
    let mut writer = JsonWriter(format!("{{\n  \"format\": {JSON_FORMAT},\n  \"stamp\": \"{:#018x}\"", stamp()));
    writer.objects();
    writer.records();
    let mut json = writer.0;
    for fact in facts().into_iter().chain(intrinsic_facts()) {
        let value = if (-JSON_SAFE..=JSON_SAFE).contains(&fact.value) {
            fact.value.to_string()
        } else {
            format!("\"{:#018x}\"", fact.value as u64)
        };
        json.push_str(&format!(",\n  \"{}\": {{ \"type\": \"{}\", \"value\": {value} }}", fact.name, fact.ty));
    }
    json.push_str("\n}\n");
    json
}
