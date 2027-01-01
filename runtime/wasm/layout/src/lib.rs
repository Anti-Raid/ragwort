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

pub mod lite;

#[allow(clippy::enum_variant_names)]
pub mod objects {
    use ragwort_common_types::gc::slot::{Frozen, Function, Member, Value};
    use ragwort_common_types::gc::{Gc, Object, ObjectGroup};

    // Numbered after the common objects. The runtime uses the common ones for boxes and conditions.
    #[derive(ObjectGroup, Clone, Copy, PartialEq, Debug)]
    #[group(base = ragwort_common_core::objects::Common::END)]
    pub enum WasmObj<'gc> {
        WasmClosure(Gc<'gc, WasmClosure>),
        WasmClauses(Gc<'gc, WasmClauses>),
        WasmCaseClosure(Gc<'gc, WasmCaseClosure>),
        WasmWinder(Gc<'gc, WasmWinder>),
        WasmContinuation(Gc<'gc, WasmContinuation>),
        WasmJump(Gc<'gc, WasmJump>),
        WasmCoroutine(Gc<'gc, WasmCoroutine>),
        WasmMark(Gc<'gc, WasmMark>),
        LiteCode(Gc<'gc, LiteCode>),
        WasmResumption(Gc<'gc, WasmResumption>),
    }

    /// Closure of compiled code or of a bytecode function: `func_idx` indexes the shared Wasm `funcref` table, `arity`
    /// carries encoded parameter arity, and `items` holds captured upvalues. In a closure of a bytecode function, the last item after them is
    /// its [`LiteCode`].
    ///
    /// `arity` encodes `required | (optional << ARITY_OPTIONAL_SHIFT) | (rest ? ARITY_REST : 0)`.
    /// See `docs/wasm-abi/coroutines-records-and-calls.md`, section 4.16.
    #[derive(Object)]
    #[items(Value)]
    pub struct WasmClosure {
        func_idx: Function,
        arity: u32,
    }

    /// Immutable clause table for a `case-lambda`: each `u64` item packs
    /// `u64::from(rel_func_idx) | (u64::from(arity) << 32)` in declaration order.
    #[derive(Object)]
    #[items(u64)]
    pub struct WasmClauses;

    /// `case-lambda` closure: `table_base` is the first funcref-table slot of the defining form, or of the bytecode function,
    /// `clauses` holds `(rel_func_idx, arity)` entries, and `items` holds what those of a [`WasmClosure`] are.
    #[derive(Object)]
    #[items(Value)]
    pub struct WasmCaseClosure {
        table_base: Function,
        clauses: Member<WasmClauses>,
    }

    /// `dynamic-wind` entry linking `before`/`after` thunks to the enclosing winder chain.
    #[derive(Object)]
    pub struct WasmWinder {
        before: Value,
        after: Value,
        parent: Value,
    }

    /// Continuation mark. See `ragwort_wasm_gc::marks`.
    #[derive(Object)]
    pub struct WasmMark {
        key: Value,
        value: Value,
        /// The next mark outward, or the empty list.
        next: Value,
        /// The inherited marks in effect here: a chain of marks, or the empty list. `#f` if they are this mark and the ones below it.
        inherited: Value,
    }

    /// Captured continuation (`call/cc`, `call/ec`). It holds the records that were on the stack above its delimiter, or for an
    /// escape continuation none. Records keep the byte offsets that they had on their segment. The records of an earlier
    /// capture stay in that continuation, which `next` names. See `docs/wasm-abi/coroutines-records-and-calls.md`, section 4.15.
    #[derive(Object)]
    #[items(Value)]
    #[records]
    pub struct WasmContinuation {
        winders: Value,
        /// The continuation marks that a return into its top record restores.
        marks: Value,
        /// The continuation that holds the record below the ones that this one holds, `#f` if that is the delimiter.
        next: Value,
        /// The marks that a return into that record restores, if `next_at` has [`crate::RECORD_MARKED`].
        next_marks: Value,
        /// Byte offset of the top record.
        top: u32,
        /// Byte offset of the first slot that it holds. A record whose parent lies below it is the bottom one.
        start: u32,
        /// Byte offset of the record in `next`, with [`crate::RECORD_MARKED`] and [`crate::RECORD_TAIL`] in its low bits.
        next_at: u32,
        /// A [`crate::ContinuationKind`].
        kind: u32,
        used: bool,
    }

    /// A jump in progress: what a jump does once the winders it crosses have run. See `docs/wasm-abi/coroutines-records-and-calls.md`, section 4.15.
    #[derive(Object)]
    pub struct WasmJump {
        /// A [`crate::JumpKind`].
        kind: u32,
        /// The continuation to throw to, the raised value, or the finalizers that have not run yet.
        target: Value,
        /// The value that the jump delivers: one value, or `VALUES` with the list in `list`.
        delivered: Value,
        /// For finalizers, the list of their arguments. The delivered `VALUES` are those after the first.
        list: Value,
        /// The calls that led to a raise of a value that is no error object and that its coroutine or run did not catch, else `#f`. An
        /// error object holds its own.
        trace: Value,
    }

    /// Coroutine whose frames live on its own segment. See `ragwort_wasm_gc::coroutines`.
    #[derive(Object)]
    #[records]
    pub struct WasmCoroutine {
        /// Its body until the first resume, `#f` after that. While a reset closes it, the new body.
        proc: Value,
        /// The coroutine's segment, replaced when it grows. `#f` once the coroutine has ended.
        segment: Value,
        /// The coroutine that resumed it while it runs, `#f` for the main program or while it is away. While it waits for the handler of a
        /// `co/yield-to`, the [`WasmResumption`] that can wake it.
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
        /// Byte offset of its delimiter record while it is away.
        delimiter: u32,
        /// While a yield that passed through this coroutine is unanswered, the direct child coroutine in the waiting chain. `#f` otherwise,
        /// always so while it runs.
        waiting: Value,
        /// The list of the procedures of `co/finally`, the last one added first. For a coroutine that ended with this one, an
        /// item is a pair of the procedure and the list of its arguments.
        finalizers: Value,
        /// The list of the tags that `co/yield-to` finds this coroutine by. An ordinary `co/yield` passes through a coroutine that has some.
        tags: Value,
        /// Once `copy-resumption` has copied it, or made it as a copy: a pair of the number of that copy and the list of the older
        /// resumptions that this branch has used. `()` before that.
        branch: Value,
    }

    /// The right to answer one `co/yield-to`, once. See `ragwort_wasm_gc::coroutines::records::resumptions`.
    #[derive(Object)]
    pub struct WasmResumption {
        /// The coroutine that caught the tag, the outermost one of the chain that waits. `#f` once this has been used, and
        /// `#t` once one of several branches has taken the chain because it cannot be copied.
        coroutine: Value,
        /// The number of the last copy when this was made. Branches that were copied later share it.
        made: u64,
    }

    /// The code of a function of the lite tier. Its items are the function's constants.
    #[derive(Object)]
    #[items(Value)]
    pub struct LiteCode {
        /// The module whose variables the function uses.
        module: Member<ragwort_common_core::objects::Module>,
        /// A vector of the constants of the form's inline templates, or `#f` if they have none.
        templates: Value,
        /// The clauses for the closures of a function that has more than one, else none.
        clauses: Member<WasmClauses>,
        /// The chunk that the function is compiled with once it runs often, or `#f`. See `ragwort_compiler::lite::Chunk`.
        chunk: Value,
        /// How frames that wait for a call go on once the function runs as compiled code, or `#f`. See `ragwort_compiler::lite::Handovers`.
        handovers: Value,
        body: Frozen<crate::lite::LiteBody>,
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
/// Field index of [`objects::WasmCaseClosure`]'s `table_base` word.
pub const WASM_CASE_CLOSURE_BASE: usize = objects::WasmCaseClosure::TABLE_BASE.index();
/// Field index of [`objects::WasmCaseClosure`]'s `clauses` word.
pub const WASM_CASE_CLOSURE_CLAUSES: usize = objects::WasmCaseClosure::CLAUSES.index();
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
    assert!(BOX_VALUE < BOX.fields as usize);
    assert!(WASM_CLOSURE_FUNC < WASM_CLOSURE.fields as usize);
    assert!(WASM_CLOSURE_ARITY < WASM_CLOSURE.fields as usize && WASM_CLOSURE.items);
    assert!(WASM_CASE_CLOSURE_BASE < WASM_CASE_CLOSURE.fields as usize);
    assert!(WASM_CASE_CLOSURE_CLAUSES < WASM_CASE_CLOSURE.fields as usize && WASM_CLAUSES.items);
    assert!(WASM_WINDER_BEFORE < WASM_WINDER.fields as usize);
    assert!(WASM_WINDER_AFTER < WASM_WINDER.fields as usize);
    assert!(WASM_WINDER_PARENT < WASM_WINDER.fields as usize);
    assert!(WASM_COROUTINE_STATE < WASM_COROUTINE.fields as usize);
    assert!(VECTOR.items && IMMUTABLE_VECTOR.items && VECTOR.fields == IMMUTABLE_VECTOR.fields);
    assert!(FLAT_STRING_CHARS < FLAT_STRING.fields as usize && FLAT_STRING.items);
    assert!(FLAT_CHARS_BITS < 64 && FLAT_UNUSED_SHIFT < 61);
    assert!(EXTERN_STRING_HASH < EXTERN_STRING.fields as usize && EXTERN_COUNTED_BITS < 32);
    assert!(EXTERN_STRING_RANGE < EXTERN_STRING.fields as usize);
    assert!(BOXED_FLONUM.fields == 1);
};

// The fields that the inline table read takes exist, and a shape's word index fits below the epoch in a cell.
const _: () = {
    assert!(TABLE_SHAPE < TABLE.fields as usize);
    assert!(TABLE_PAIRS < TABLE.fields as usize);
    assert!(TABLE_RECORD_SHAPE < TABLE_RECORD.fields as usize);
    assert!(TABLE_RECORD.items && TABLE_ENTRIES.items);
    assert!(INDEX_MASK < 1 << HINT_EPOCH_SHIFT);
    assert!(HINT_CELL_KEY + 8 <= HINT_CELL_SHAPE);
    assert!(HINT_CELL_SHAPE + 8 <= HINT_CELL_POSITION);
    assert!(HINT_CELL_POSITION + 4 <= HINT_CELL_DEPTH && HINT_CELL_DEPTH + 4 <= HINT_CELL_BYTES);
    assert!(HINT_CELL_BYTES.is_multiple_of(8));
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
        pub delimiter: u32,
        pub natives: u32,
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

    /// The record at `gch_external_marks()`: the address of the bits of the host's indexes, the number of indexes that have one, and the count of
    /// collections that have marked. The constants from [`EXTERNAL_MARKS_BASE`] on document its fields.
    pub struct ExternalMarksWindow as "external_marks" {
        pub base: u32,
        pub len: u32,
        pub cycles: u32,
    }

    /// The record at `gch_scratch_window()`: the address of the scratch buffer and its length in bytes.
    pub struct ScratchWindow as "scratch" {
        pub base: u32,
        pub len: u32,
    }

    /// The record at `gch_unused_memory()`: the addresses where the arena's words and page records that were never written start and end.
    /// See `docs/wasm-abi/compiled-programs-and-loading.md`, section 4.23.
    pub struct UnusedMemory as "unused_memory" {
        pub heap: u32,
        pub heap_end: u32,
        pub records: u32,
        pub records_end: u32,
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
        pub depth: u32,
    }

    /// The record at `gc_hint_epoch_addr()`, which the inline table reads and writes use: the epoch of the cells, shifted by
    /// [`HINT_EPOCH_SHIFT`], and the seed of the arena's hashes. See `docs/wasm-abi/layout-barrier-and-inline-reads.md`, section 4.12.
    pub struct TableReads as "table_reads" {
        pub epoch: u64,
        pub seed: u64,
    }

    /// The bytes before the module's code after `gch_program_code`. The constants from [`PROGRAM_CODE_HEADER`] on document its
    /// fields.
    pub struct ProgramCodeHeader as "program_code" {
        pub table_size: u32,
        pub root: u32,
        pub init: u32,
        pub link: u32,
    }

    /// The record at `gch_compiler_options_addr()`: the options with which `gch_load_module` compiles, which the host writes in place.
    /// `gch_init` writes the defaults. See `docs/wasm-abi/compiled-programs-and-loading.md`, section 4.20.
    pub struct CompilerOptionsRecord as "compiler_options" {
        /// The optional passes that run: a set of [`PASS_BITS`].
        pub passes: u32,
        /// The optional parts of cp0 that run: a set of [`CP0_BITS`].
        pub cp0: u32,
        /// A set of the `COMPILER_OPTIONS_*` flags from [`COMPILER_OPTIONS_ABORT_TRIALS`] on.
        pub flags: u32,
        /// The most template nodes that a load may expand for calls of the module's own procedures. `0` turns that inlining off, and
        /// [`OWN_INLINE_NO_LIMIT`] sets no limit.
        pub own_inline_limit: u32,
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
    ObjectDescription::of::<objects::WasmMark>("wasm_mark"),
    ObjectDescription::of::<objects::WasmResumption>("wasm_resumption"),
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

/// Byte offsets in the stack window at `gc_stack_window()`: four `u32`s, five `u64`s and one more `u32`. See `docs/wasm-abi/coroutines-records-and-calls.md`, section 4.4.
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
/// Compiled code pauses at a charge that would leave less work than this. The host lowers it by a slice at each
/// pause. A `u64` value.
pub const WINDOW_PAUSE_AT: u32 = std::mem::offset_of!(StackWindow, pause_at) as u32;
/// Byte offset from `base` of the running program's delimiter: the nearest record at or below the top that is not a call.
pub const WINDOW_DELIMITER: u32 = std::mem::offset_of!(StackWindow, delimiter) as u32;
/// Byte offset of the window's `natives`: the address of a list of `u32`s, by table slot. For the slot of a function with a native variant, the item is the slot of
/// that variant, else 0. The list covers the slot of every closure.
pub const WINDOW_NATIVES: u32 = std::mem::offset_of!(StackWindow, natives) as u32;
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
/// The kind in a size word, once it is shifted down. The record of a bytecode function has more above it: see [`lite::FRAME_PC_SHIFT`].
pub const RECORD_KIND_MASK: u64 = 7;

/// What a record is. Capture, reinstatement, raises and unwinding stop at the first record below the top that is neither a
/// call nor a link: the delimiter.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RecordKind {
    /// Written by a continuation call: the rest of the caller.
    Call = 0,
    /// Written by [`Support::EnterCall`] and [`Support::EnterClose`]: a return into it ends the run and returns to the runtime.
    Entry = 1,
    /// The bottom record of a coroutine's segment: a return into it finishes the coroutine.
    Start = 2,
    /// Written by [`Support::EnterResume`] and [`Support::EnterRaiseIn`]: a host-entered coroutine run, so `co/yield` and
    /// [`HOST_YIELD`] end the run in the host.
    HostEntry = 3,
    /// Written before each form of a load: a return into it runs the next form. A raise and a traceback go on below it.
    Form = 4,
    /// Written by a capture right above the delimiter, in place of the records that moved into the continuation: a return into
    /// it copies the next of them back and returns into that one. See [`Support::Underflow`].
    Link = 5,
}

impl RecordKind {
    pub const ALL: [RecordKind; 6] =
        [RecordKind::Call, RecordKind::Entry, RecordKind::Start, RecordKind::HostEntry, RecordKind::Form, RecordKind::Link];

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
/// Slot of an entry record that holds the byte offset of the delimiter below it, a plain number.
pub const ENTRY_DELIMITER: u32 = ENTRY_WINDERS + 1;
/// Slots of an entry record.
pub const ENTRY_RECORD_SLOTS: u32 = ENTRY_DELIMITER + 1;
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
/// Slot of a form record that holds the byte offset of the delimiter below it, a plain number.
pub const FORM_DELIMITER: u32 = FORM_WINDERS + 1;
/// Slots of a form record.
pub const FORM_RECORD_SLOTS: u32 = FORM_DELIMITER + 1;
/// Slot of a link record that holds the continuation whose record it stands for.
pub const LINK_CONTINUATION: u32 = RECORD_HEADER_SLOTS;
/// Slot of a link record that holds the byte offset of that record, a plain number.
pub const LINK_AT: u32 = LINK_CONTINUATION + 1;
/// Slot of a link record that holds the bytes of records that the next return into it may copy back, a plain number. It
/// copies at least one record.
pub const LINK_RUN: u32 = LINK_AT + 1;
/// Slots of a link record.
pub const LINK_RECORD_SLOTS: u32 = LINK_RUN + 1;
/// The bit of a delimiter's byte offset, in the stack window and in the records that save it, that says a link record lies
/// right above the delimiter.
pub const DELIMITER_LINKED: u32 = 2;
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
/// The bytes before the module's code in the scratch buffer after `gch_program_code`: four little-endian `u32` words, at the
/// offsets below. See `docs/wasm-abi/compiled-programs-and-loading.md`, section 4.20.
pub const PROGRAM_CODE_HEADER: u32 = size_of::<ProgramCodeHeader>() as u32;
/// Offset in the header of the funcref-table slots that the program's module fills from its table base.
pub const PROGRAM_CODE_TABLE_SIZE: u32 = std::mem::offset_of!(ProgramCodeHeader, table_size) as u32;
/// Offset in the header of the table slot, from the module's table base, of the program's body.
pub const PROGRAM_CODE_ROOT: u32 = std::mem::offset_of!(ProgramCodeHeader, root) as u32;
/// Offset in the header of the program's `init` export: `k` names `init<k>`, and [`PROGRAM_CODE_NONE`] names `init`.
pub const PROGRAM_CODE_INIT: u32 = std::mem::offset_of!(ProgramCodeHeader, init) as u32;
/// Offset in the header of the link number that `gch_program_linked` recorded for the program's module, or
/// [`PROGRAM_CODE_NONE`] if the module is not linked yet. A linked module's code is not copied.
pub const PROGRAM_CODE_LINK: u32 = std::mem::offset_of!(ProgramCodeHeader, link) as u32;
/// A header word that says "none": the `init` export of a module of one form, or a module that is not linked yet.
pub const PROGRAM_CODE_NONE: u32 = u32::MAX;
/// The mode of `gch_print` that writes a value as `write` does. See `docs/wasm-abi/values-and-errors.md`, section 2.
pub const PRINT_WRITE: u32 = 0;
/// The mode of `gch_print` that writes a value as `display` does.
pub const PRINT_DISPLAY: u32 = 1;
/// The items of one host call's entry in the declarations that `gch_set_hosts` takes: its name, how its arity is given, the two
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
/// The flag that makes a load compile for the lite tier.
pub const COMPILER_OPTIONS_LITE: u32 = 2;
/// The flag, only with [`COMPILER_OPTIONS_LITE`], that lets `gch_hot_code` compile the functions of a load once they run often.
pub const COMPILER_OPTIONS_AUTO: u32 = 4;
/// The flag that makes a load compile the safe version of each `(rg/unsafe fast safe)`.
pub const COMPILER_OPTIONS_NO_UNSAFE: u32 = 8;
/// The `own_inline_limit` that sets no limit, the default.
pub const OWN_INLINE_NO_LIMIT: u32 = u32::MAX;
/// The bits of the record's `passes`, by name: the `Passes` of `ragwort-compiler`, whose tests check them.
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
/// The bits of the record's `cp0`, by name: the `Cp0Passes` of `ragwort-compiler`, whose tests check them.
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
    ("export", 1 << 9),
];

/// The support functions, which `ragwort-compiler` generates and `scripts/build-wasm-gc.sh` merges into the runtime. Those before
/// [`Support::RunForms`] are resume functions: `(record: i32, value: i64) -> i64`. `gcc_support_slot` returns the slot of each in the
/// function table.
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
    /// Resume of a link record: copies the next records of its continuation back onto the stack and returns the value into the
    /// top one.
    Underflow = 10,
    /// The function of the closure that runs the forms of a load, whose one upvalue is the list of them. It takes no arguments:
    /// `(this: i64) -> i64`.
    RunForms = 11,
    /// Resumes a coroutine from the runtime with values. See [`Support::ENTRIES`].
    EnterResume = 12,
    /// Resumes a coroutine from the runtime by raising a value inside it.
    EnterRaiseIn = 13,
    /// Closes a coroutine from the runtime, or resets it to a procedure.
    EnterClose = 14,
    /// Calls a procedure from the runtime with the values on top of the running stack.
    EnterCall = 15,
    /// Goes on with paused code. Ignores its arguments.
    ContinueRun = 16,
    /// Resume of the frame of a bytecode function: goes on with it in the loop of the lite tier.
    Interpret = 17,
    /// Calls a bytecode function with no parameters. See [`Support::call`].
    Call0 = 18,
    /// Calls a bytecode function with one parameter. See [`Support::call`].
    Call1 = 19,
    /// Calls a bytecode function with 2 parameters. See [`Support::call`].
    Call2 = 20,
    /// Calls a bytecode function with 3 parameters. See [`Support::call`].
    Call3 = 21,
    /// Calls a bytecode function with 4 parameters. See [`Support::call`].
    Call4 = 22,
    /// Calls a bytecode function with 5 parameters. See [`Support::call`].
    Call5 = 23,
    /// Calls a bytecode function with 6 parameters. See [`Support::call`].
    Call6 = 24,
    /// Calls a bytecode function with one parameter, which is a list. See [`Support::call`].
    CallRest1 = 25,
    /// Calls a bytecode function with 2 parameters, the last of which is a list. See [`Support::call`].
    CallRest2 = 26,
    /// Calls a bytecode function with 3 parameters, the last of which is a list. See [`Support::call`].
    CallRest3 = 27,
    /// Calls a bytecode function with 4 parameters, the last of which is a list. See [`Support::call`].
    CallRest4 = 28,
    /// Calls a bytecode function with 5 parameters, the last of which is a list. See [`Support::call`].
    CallRest5 = 29,
    /// Calls a bytecode function with 6 parameters, the last of which is a list. See [`Support::call`].
    CallRest6 = 30,
}

impl Support {
    /// Returns the name that the generated function has while it is merged into the runtime.
    pub fn name(self) -> String {
        format!("support_{}", snake_case(&format!("{self:?}")))
    }

    /// The functions that the runtime enters compiled code through: `(i64, i64) -> i64`. They return what the code returned, or
    /// `ERROR_SENTINEL` with a status.
    pub const ENTRIES: [Support; 5] =
        [Support::EnterResume, Support::EnterRaiseIn, Support::EnterClose, Support::EnterCall, Support::ContinueRun];

    /// Returns the function in the table slot of a bytecode function that has `params` parameters. With `rest`, the last parameter takes the
    /// other arguments as a list. Returns `None` for more than [`PARAMS_MAX`] parameters, or for `rest` without one.
    ///
    /// Its type is that of a compiled function with as many parameters.
    pub fn call(params: u32, rest: bool) -> Option<Support> {
        Support::ALL.into_iter().find(|which| which.shape() == Some((params, rest)))
    }

    /// Returns `params` and `rest` of a function of [`Support::call`], or `None` for any other function.
    pub const fn shape(self) -> Option<(u32, bool)> {
        let number = self as u32;
        if number >= Support::CallRest1 as u32 {
            return Some((number - Support::CallRest1 as u32 + 1, true));
        }
        if number >= Support::Call0 as u32 {
            return Some((number - Support::Call0 as u32, false));
        }
        None
    }

    pub const ALL: [Support; 31] = [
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
        Support::Underflow,
        Support::RunForms,
        Support::EnterResume,
        Support::EnterRaiseIn,
        Support::EnterClose,
        Support::EnterCall,
        Support::ContinueRun,
        Support::Interpret,
        Support::Call0,
        Support::Call1,
        Support::Call2,
        Support::Call3,
        Support::Call4,
        Support::Call5,
        Support::Call6,
        Support::CallRest1,
        Support::CallRest2,
        Support::CallRest3,
        Support::CallRest4,
        Support::CallRest5,
        Support::CallRest6,
    ];
}

/// What a continuation is. See [`objects::WasmContinuation`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ContinuationKind {
    /// `call/cc`: holds its records, and can be reinstated any number of times.
    Full = 0,
    /// `call/ec`: holds no records, and is usable until `call/ec` returns.
    Escape = 1,
    /// Made by `call/cc` over many records: its only item is the segment that holds them where they were. `gcc_capture` does not take it.
    Segment = 2,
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

/// What a `gch_run_*` / `gch_resume_*` export returns when the code returned. Its values are on the stack, and `Window.count` says how many.
pub const RUN_RETURNED: i32 = 0;
/// What a `gch_run_*` / `gch_resume_*` export returns when a raise found no guard. The raised value and its trace are on the stack.
pub const RUN_RAISED: i32 = 1;
/// What a `gch_run_*` / `gch_resume_*` export returns when the coroutine yielded with `co/yield`. The values are on the stack.
pub const RUN_YIELDED: i32 = 2;
/// What a `gch_run_*` / `gch_resume_*` export returns when a host function yielded to the host. The values are on the stack.
pub const RUN_HOST_YIELDED: i32 = 3;

/// The status that a run returns with `ERROR_SENTINEL` when compiled code ran out of work and paused: its records stay,
/// and the runtime goes on with it through [`Support::ContinueRun`]. See `docs/wasm-abi/coroutines-records-and-calls.md`, section 4.15.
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

/// What `gcc_interpret` and `gcc_call_bytecode` return when a bytecode function calls a procedure of compiled code. The procedure is at the
/// window's `value`, and its arguments are on top of the stack, with their number at `count` and [`RECORD_HEADER_SLOTS`] `+ 1` free slots
/// below them. Every other result is the byte offset of a record, a multiple of 8, or a status negated.
pub const INTERPRET_CALLS: i32 = 1;

/// Byte offsets in the root window, the two `u32`s at `gc_root_window()`. See `docs/wasm-abi/host-calls-objects-scope-and-direct-reads.md`, section 4.11. The runtime asserts
/// them against its `RootWindow` when it is built for wasm32.
pub const ROOTS_BASE: u32 = std::mem::offset_of!(RootsWindow, base) as u32;
pub const ROOTS_LEN: u32 = std::mem::offset_of!(RootsWindow, len) as u32;

/// Byte offsets in the record `external_marks`, the three `u32`s at `gch_external_marks()`. See
/// `docs/wasm-abi/host-calls-objects-scope-and-direct-reads.md`, section 4.5. The runtime asserts them against its `MarkWindow` when
/// it is built for wasm32.
pub const EXTERNAL_MARKS_BASE: u32 = std::mem::offset_of!(ExternalMarksWindow, base) as u32;
pub const EXTERNAL_MARKS_LEN: u32 = std::mem::offset_of!(ExternalMarksWindow, len) as u32;
pub const EXTERNAL_MARKS_CYCLES: u32 = std::mem::offset_of!(ExternalMarksWindow, cycles) as u32;
/// The bit of an external's kind which says that its number is an index.
pub const EXTERNAL_INDEXED: u32 = ragwort_common_types::external::ExternalRef::INDEXED;

/// Byte offsets in the scratch window, the two `u32`s at `gch_scratch_window()`. See `docs/wasm-abi/exports.md`, section 5.4. The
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
/// Byte offset of a cell's depth, a `u32`: the number of ancestors of the struct type that the cell knows. In a cell that knows a shape,
/// compiled code counts there how often the site met another one.
pub const HINT_CELL_DEPTH: u32 = std::mem::offset_of!(HintCell, depth) as u32;
/// Shift of the epoch in a cell's shape word, and in the `u64` at `gc_hint_epoch_addr()`. A collection that moves objects or
/// frees a shape or a symbol changes the epoch.
pub const HINT_EPOCH_SHIFT: u32 = 32;
/// Byte offset of the hash seed from `gc_hint_epoch_addr()`.
pub const TABLE_READS_SEED: u32 = std::mem::offset_of!(TableReads, seed) as u32;
/// The position of a cell that remembers its key as absent from its shape. It is past every object's items, so a read that
/// checks the bounds only never takes it for a value.
pub const HINT_ABSENT: u32 = u32::MAX;
/// The most cells that one `gc_hint_cells` call gives.
pub const HINT_CELLS_MAX: u32 = 1 << 20;

/// Success status code returned by `i32`-returning ABI functions.
pub const OK: i32 = 0;
/// Error: `gch_init` has not been called yet.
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
/// Error: the work allowance that `gch_set_work` started is spent.
pub const ERR_OUT_OF_WORK: i32 = 8;
/// Error: an export runs compiled code, so what needs the arena alone (a collection that moves objects, `gch_init`, `gch_reset`)
/// waits for it to return. The runtime uses 9 inside itself, and 10 to 13 are the statuses of runs.
pub const ERR_BUSY: i32 = 14;
/// Error: a strict table lacks the key that was read, or a sealed one the key that was set.
pub const ERR_NO_FIELD: i32 = 15;
/// Error: two keys of a shape or a table type, or two names that a module of table types would define, are the same.
pub const ERR_DUPLICATE: i32 = 16;
/// Error: the host cannot link another module of compiled code. Only a host returns it, from `ragwort.host_link`, and the runtime passes it on.
pub const ERR_TOO_MANY_MODULES: i32 = 17;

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
pub const JSON_FORMAT: u32 = 4;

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
    facts.add("cursor.offset_shift", CURSOR_OFFSET_SHIFT);
    facts.add("cursor.text_shift", CURSOR_TEXT_SHIFT);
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
    facts.add("flat_string.hash_shift", FLAT_HASH_SHIFT);
    facts.add("flat_string.interned", FLAT_INTERNED);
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
    facts.add("record.entry_delimiter", ENTRY_DELIMITER);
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
    facts.add("record.form_delimiter", FORM_DELIMITER);
    facts.add("record.link_slots", LINK_RECORD_SLOTS);
    facts.add("record.link_continuation", LINK_CONTINUATION);
    facts.add("record.link_at", LINK_AT);
    facts.add("record.link_run", LINK_RUN);
    facts.add("record.delimiter_linked", DELIMITER_LINKED);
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
    facts.add("compiler_options.lite", COMPILER_OPTIONS_LITE);
    facts.add("compiler_options.auto", COMPILER_OPTIONS_AUTO);
    facts.add("compiler_options.no_unsafe", COMPILER_OPTIONS_NO_UNSAFE);
    facts.add("compiler_options.no_limit", OWN_INLINE_NO_LIMIT);
    for &(name, bit) in PASS_BITS {
        facts.add(&format!("passes.{name}"), bit);
    }
    for &(name, bit) in CP0_BITS {
        facts.add(&format!("cp0.{name}"), bit);
    }
    // The units of work in a unit of fuel, by which a host turns fuel into a work allowance (`gch_set_work`).
    facts.add("work_per_fuel", ragwort_common_core::equal::PER_FUEL);
    // How a run ended, as the `gch_run_*` / `gch_resume_*` exports return it.
    facts.add("run_status.returned", RUN_RETURNED);
    facts.add("run_status.raised", RUN_RAISED);
    facts.add("run_status.yielded", RUN_YIELDED);
    facts.add("run_status.host_yielded", RUN_HOST_YIELDED);
    // The states of a coroutine, in the field `wasm_coroutine.state`.
    facts.add("coroutine_state.new", CORO_NEW);
    facts.add("coroutine_state.running", CORO_RUNNING);
    facts.add("coroutine_state.suspended", CORO_SUSPENDED);
    facts.add("coroutine_state.dead", CORO_DEAD);
    facts.add("coroutine_state.failed", CORO_FAILED);
    facts.add("coroutine_state.closing", CORO_CLOSING);
    facts.add("coroutine_state.waiting", CORO_WAITING);
    facts.add("continuation_kind.full", ContinuationKind::Full as u8);
    facts.add("continuation_kind.escape", ContinuationKind::Escape as u8);
    facts.add("continuation_kind.segment", ContinuationKind::Segment as u8);
    facts.add("value.values", Value::VALUES.to_bits());
    // The cells of the inline table read.
    facts.add("hint_epoch_shift", HINT_EPOCH_SHIFT);
    // The search for a table key that is not constant.
    facts.add("table_hash.multiplier", TABLE_HASH_MULTIPLIER);
    facts.add("shape.typed", SHAPE_TYPED);
    facts.add("shape.checked", SHAPE_CHECKED);
    facts.add("table_hash.symbol", TABLE_HASH_SYMBOL);
    facts.add("table_hash.string", TABLE_HASH_STRING);
    facts.add("table_index.entry", TABLE_INDEX_ENTRY);
    facts.add("table_unlinked", TABLE_UNLINKED);
    facts.add("hint_cells_max", HINT_CELLS_MAX);
    facts.add("hint_absent", HINT_ABSENT);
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
    facts.add("status.no_field", ERR_NO_FIELD);
    facts.add("status.duplicate", ERR_DUPLICATE);
    facts.add("status.too_many_modules", ERR_TOO_MANY_MODULES);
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
    // The names of the intrinsics, which their exports have too, and their arities.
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

/// Returns the numbers of arguments that each intrinsic takes. Its export is `gci_<name>`. [`layout_json`] writes these facts after those of [`facts`]. The stamp covers them through the hash in
/// the fact `intrinsics`.
///
/// `args_max` is -1 if there is no maximum. `args_even` is 1, and present, only if the count must be even.
pub fn intrinsic_facts() -> Vec<Fact> {
    let mut facts = Facts::default();
    for intrinsic in Intrinsic::ALL {
        let def = intrinsic.def();
        let shape = Shape::of(def.arity);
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
    /// Writes the objects of the JSON: for each type its `number`, its `fields` and, if it has any, its `header` fields and `items`.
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
            self.header(object.header);
            if let Some(items) = object.items {
                self.0.push_str(&format!(",\n      \"items\": {}", Self::entry(object.layout.items_offset(), &Self::object_type(items))));
            }
            self.0.push_str("\n    }");
            separator = ",";
        }
        self.0.push_str("\n  }");
    }

    /// Writes the fields that the header holds, each with its lowest bit and its number of bits.
    fn header(&mut self, header: &[HeaderLayout]) {
        if header.is_empty() {
            return;
        }
        self.0.push_str(",\n      \"header\": {");
        let mut separator = "";
        for HeaderLayout { name, part } in header {
            self.0.push_str(&format!("{separator}\n        \"{name}\": {{ \"shift\": {}, \"bits\": {} }}", part.shift(), part.bits()));
            separator = ",";
        }
        self.0.push_str("\n      }");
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
