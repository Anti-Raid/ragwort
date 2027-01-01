//! Inline fast paths: Wasm instruction sequences that read objects without a call into the runtime.
//!
//! The fast paths read arena memory by the constants of [`ragwort_wasm_layout`], which the runtime is built from too. When
//! the value has another type or an index is out of range, a fast path calls the runtime export it stands for, so it returns what the export
//! returns. The one difference is that a success leaves the last-error word as it was. A fast path that stands for an
//! export that returns a value pushes the value or the error sentinel, as the export does; after the sentinel, code reads
//! the status with [`FastPaths::last_error`], with no call.
//!
//! The module that uses the fast paths imports the runtime's memory and the exports in [`Import`], keeps the addresses
//! that [`FastPaths::load_bases`] loads in globals, and checks [`FastPaths::stamp_matches`] before its first read.
//! `gch_init` and `gch_reset` move the heap, so the module loads the globals again after either.

use std::sync::OnceLock;

use ragwort_common_core::gc::Value;
use ragwort_common_core::kind::{Kind, Kinds};
use ragwort_wasm_layout::{
    Class, ObjectLayout, ALLOC_CURSOR, ALLOC_END, ALLOC_YOUNG, ARITY_REQUIRED_MASK, BOX, BOX_VALUE, BOXED_FLONUM, BROKEN, CARD, CARDS_OFFSET, CHAR_BIT, CONSTANT_SHIFT,
    CONSTANT_TAG, CURSOR_OFFSET_SHIFT, CURSOR_TAG, CURSOR_TEXT_SHIFT, ERR_NOT_FOUND, EXTERN_COUNTED_BITS, EXTERN_STRING, EXTERN_STRING_HASH,
    FALSE, FALSE_IDS, FIXNUM_MASK, FLAT_CHARS_BITS, FLAT_HASH_SHIFT, FLAT_INTERNED, FLAT_STRING, FLAT_STRING_CHARS, FLAT_UNUSED_SHIFT,
    FLONUM_MASK, FLONUM_ROTATE, FLONUM_SPECIALS, FLONUM_SPECIAL_BASE, FLONUM_SPECIAL_STEP, HEADER_BITS_MASK, HEADER_BITS_SHIFT, HINT_ABSENT, HINT_EPOCH_SHIFT,
    HINT_CELL_DEPTH, HINT_CELL_KEY, HINT_CELL_POSITION, HINT_CELL_SHAPE, IMMUTABLE_VECTOR, INDEX_MASK, INDEX_SHIFT, INLINE_BYTES_SHIFT, INLINE_LEN_SHIFT,
    INLINE_STRING_TAG, KINDS, KIND_CONSTANTS, LENGTH_SHIFT, MARKS_OFFSET, MODULE, OBJECT_TAG, PAGE, PAIR, PAIR_HEAD, PAIR_TAIL,
    RECORD_WORDS, SHAPE, SHAPE_COUNT, SHAPE_INDEX, SHAPE_LOCKED, SHAPE_META, SHAPE_PAIRS, SHAPE_PARENT, SHAPE_PLAIN, SHAPE_THAWED, TABLE_STRICT, STARTS_OFFSET,
    SYMBOL, SYMBOL_HASH, TABLE, TABLE_ENTRIES, TABLE_EPOCH, TABLE_HASH_MULTIPLIER, TABLE_HASH_STRING, TABLE_HASH_SYMBOL,
    TABLE_INDEX, TABLE_INDEX_ARRAY, TABLE_INDEX_ENTRY, TABLE_META, TABLE_PAIRS, TABLE_PROBES, TABLE_READS_SEED, TABLE_RECORD, TABLE_RECORD_OWN,
    TABLE_RECORD_SHAPE, TABLE_SHAPE, TABLE_SHAPED_ROOM, TABLE_STILL, TABLE_UNLINKED, TAG_MASK, TYPE_MASK, TYPE_SHIFT, VECTOR, WASM_CASE_CLOSURE,
    WASM_CASE_CLOSURE_BASE, WASM_CASE_CLOSURE_CLAUSES, WASM_CLAUSES, WASM_CLOSURE,
    WASM_CLOSURE_ARITY, WASM_CLOSURE_FUNC, WASM_WINDER, WASM_WINDER_AFTER, WASM_WINDER_BEFORE, WASM_WINDER_PARENT, WINDOW_END, WINDOW_SP,
    kind_of_constant, kind_of_type_in, kind_types_in,
};
use wasm_encoder::{BlockType, EntityType, Function, ImportSection, InstructionSink, MemArg, MemArgTarget, TypeSection, ValType};

/// The result of a runtime call that failed: an impossible value, since object index 0 is never used. See `docs/wasm-abi/values-and-errors.md` §2.
const ERROR_SENTINEL: i64 = ragwort_wasm_layout::ERROR_SENTINEL as i64;
/// `#<void>`, the result of a write.
const VOID: i64 = Value::VOID.to_bits() as i64;
/// `#t`.
const TRUE: i64 = Value::TRUE.to_bits() as i64;
/// The distance of the last special double's word from the first one's.
const LAST_SPECIAL: i64 = (FLONUM_SPECIAL_STEP * (FLONUM_SPECIALS.len() as u64 - 1)) as i64;
/// Every integer from the negative of this one up to it is an `f64`.
const EXACT_INTEGERS: i64 = 1 << f64::MANTISSA_DIGITS;
/// How many reads and writes of tables with other shapes a site does itself before the runtime fills its cell anew. A power of two.
const MISSES_KEPT: i32 = 64;
/// The character U+0000. The code point of a character is in the bits from [`CONSTANT_SHIFT`] up, below [`CHAR_BIT`].
const CHAR: u64 = CHAR_BIT | CONSTANT_TAG;
/// The top bits of an inline string's bytes, which are clear in a text of ASCII characters.
const INLINE_NOT_ASCII: u64 = 0x8080_8080_8080_8080 >> INLINE_BYTES_SHIFT << INLINE_BYTES_SHIFT;
/// The locals of the search for a table key, besides `scratch`, `result` and `wide`.
#[derive(Clone, Copy)]
struct Search {
    /// `i32`: the address of the values, or of the `(key, value)` pairs of a table without a shape.
    values: u32,
    /// `i32`: the address of the first index word.
    index: u32,
    /// `i32`: the number of index words minus one.
    mask: u32,
    /// `i32`: the slot of the index that is read next.
    at: u32,
    /// `i32`: the index words that may still be read.
    left: u32,
    /// `i32`: the address of the keys.
    keys: u32,
    /// `i64`: the upper half of the key's hash.
    tag: u32,
    /// `i64`: the index word that was read, then the item of the value.
    word: u32,
    /// `i64`: the number of entries that belong to the table.
    limit: u32,
    /// `i64`: the number of items at `values`.
    count: u32,
    /// `i64`: the word index of the shape, or 0.
    shape: u32,
    /// `i64`: for a write, the word offset of item 0 from the header of the object that holds the values. For a read, the header of a table
    /// that is not compact.
    first: u32,
}

impl Search {
    const LOCALS: [(u32, ValType); 2] = [(6, ValType::I32), (6, ValType::I64)];

    /// Returns the locals of a helper with `params` parameters, which follow its other four.
    fn after(params: u32) -> Self {
        let at = params + 4;
        Self {
            values: at,
            index: at + 1,
            mask: at + 2,
            at: at + 3,
            left: at + 4,
            keys: at + 5,
            tag: at + 6,
            word: at + 7,
            limit: at + 8,
            count: at + 9,
            shape: at + 10,
            first: at + 11,
        }
    }
}

/// The empty list `()`.
const NULL: i64 = Value::NULL.to_bits() as i64;
/// Maximum closure upvalue count allocated inline before falling back directly to `gcc_make_closure`.
pub const MAX_INLINE_UPVALUES: u32 = 8;
/// The most items of a vector, or keys of a table, that compiled code allocates inline.
pub const MAX_INLINE_ITEMS: usize = 16;
/// The most clauses of a `case-lambda` that [`FastPaths::case_target`] looks at. The search is not charged, so a script must not be able to make it long.
pub const MAX_CASE_CLAUSES: i32 = 8;
/// The most values, kept values and arguments together, that a site passes to a [`Helper`]. A site with more does the work itself,
/// so a module holds only a few of these functions.
pub const MAX_SHARED_VALUES: usize = 32;

// Inline allocation writes every field of these layouts directly; fail to build if any layout changes.
const _: () = {
    assert!(PAIR.fields == 2 && !PAIR.items);
    assert!(BOX.fields == 1 && !BOX.items);
    assert!(WASM_WINDER.fields == 3 && !WASM_WINDER.items);
    assert!(WASM_CLOSURE.fields == 2 && WASM_CLOSURE.items);
    assert!(VECTOR.fields == 0 && VECTOR.items);
    // The flonum helpers compute the words of 0.0 and -0.0.
    // A cursor and a flat string keep the hash of their text in the same bits, and an offset that overflows runs into them.
    assert!(CURSOR_TEXT_SHIFT == 32 && FLAT_HASH_SHIFT == 32);
    assert!(FLONUM_SPECIALS[0] == 0 && FLONUM_SPECIALS[1] == 1 << 63 && FLONUM_SPECIAL_STEP.is_power_of_two());
    // `closure_item` reads the upvalues of either kind of closure at one offset.
    assert!(WASM_CASE_CLOSURE.items && WASM_CASE_CLOSURE.items_offset() == WASM_CLOSURE.items_offset());
};

mod numbers;
#[cfg(test)]
#[path = "tests/fast_paths.rs"]
mod tests;

pub use numbers::FixnumOp;

/// A runtime export that the fast paths call.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Import {
    HeapBase,
    RecordsBase,
    MarkingAddr,
    AllocWindow,
    LastErrorAddr,
    LayoutStamp,
    Cons,
    Car,
    Cdr,
    MakeBox,
    BoxGet,
    MakeWinder,
    MakeClosure,
    WriteBarrier,
    BoxSet,
    StackWindow,
    StackGrow,
    HintEpochAddr,
    HintCells,
    TableGetHinted,
    TableSetHinted,
    Flonum,
}

impl Import {
    pub const COUNT: usize = 22;
    pub const ALL: [Import; Import::COUNT] = [
        Import::HeapBase,
        Import::RecordsBase,
        Import::MarkingAddr,
        Import::AllocWindow,
        Import::LastErrorAddr,
        Import::LayoutStamp,
        Import::Cons,
        Import::Car,
        Import::Cdr,
        Import::MakeBox,
        Import::BoxGet,
        Import::MakeWinder,
        Import::MakeClosure,
        Import::WriteBarrier,
        Import::BoxSet,
        Import::StackWindow,
        Import::StackGrow,
        Import::HintEpochAddr,
        Import::HintCells,
        Import::TableGetHinted,
        Import::TableSetHinted,
        Import::Flonum,
    ];

    /// The export's name in the runtime module.
    pub const fn name(self) -> &'static str {
        match self {
            Import::HeapBase => "gc_heap_base",
            Import::RecordsBase => "gc_records_base",
            Import::MarkingAddr => "gc_marking_addr",
            Import::AllocWindow => "gc_alloc_window",
            Import::LastErrorAddr => "gc_last_error_addr",
            Import::LayoutStamp => "gc_layout_stamp",
            Import::Cons => "gc_cons",
            Import::Car => "gcc_car",
            Import::Cdr => "gcc_cdr",
            Import::MakeBox => "gc_make_box",
            Import::BoxGet => "gcc_box_get",
            Import::MakeWinder => "gcc_make_winder",
            Import::MakeClosure => "gcc_make_closure",
            Import::WriteBarrier => "gcc_write_barrier",
            Import::BoxSet => "gcc_box_set",
            Import::StackWindow => "gc_stack_window",
            Import::StackGrow => "gc_stack_grow",
            Import::HintEpochAddr => "gc_hint_epoch_addr",
            Import::HintCells => "gc_hint_cells",
            Import::TableGetHinted => "gc_table_get_hinted",
            Import::TableSetHinted => "gc_table_set_hinted",
            Import::Flonum => "gc_flonum",
        }
    }

    pub const fn params(self) -> &'static [ValType] {
        match self {
            Import::HeapBase
            | Import::RecordsBase
            | Import::MarkingAddr
            | Import::AllocWindow
            | Import::LastErrorAddr
            | Import::LayoutStamp
            | Import::StackWindow
            | Import::HintEpochAddr => &[],
            Import::Car | Import::Cdr | Import::MakeBox | Import::BoxGet => &[ValType::I64],
            Import::StackGrow | Import::HintCells | Import::TableSetHinted => &[ValType::I32],
            Import::Flonum => &[ValType::F64],
            Import::TableGetHinted => &[ValType::I64, ValType::I64, ValType::I32],
            Import::Cons | Import::BoxSet => &[ValType::I64, ValType::I64],
            Import::MakeWinder => &[ValType::I64, ValType::I64, ValType::I64],
            Import::MakeClosure => &[ValType::I32, ValType::I32, ValType::I32],
            Import::WriteBarrier => &[ValType::I64, ValType::I32, ValType::I64],
        }
    }

    pub const fn results(self) -> &'static [ValType] {
        match self {
            Import::HeapBase
            | Import::RecordsBase
            | Import::MarkingAddr
            | Import::AllocWindow
            | Import::LastErrorAddr
            | Import::WriteBarrier
            | Import::BoxSet
            | Import::StackWindow
            | Import::StackGrow
            | Import::HintEpochAddr
            | Import::HintCells => &[ValType::I32],
            Import::LayoutStamp
            | Import::Cons
            | Import::Car
            | Import::Cdr
            | Import::MakeBox
            | Import::BoxGet
            | Import::MakeWinder
            | Import::MakeClosure
            | Import::TableGetHinted
            | Import::TableSetHinted
            | Import::Flonum => &[ValType::I64],
        }
    }

    /// The number of arguments that the import takes off the stack.
    const fn on_stack(self) -> usize {
        match self {
            Import::TableSetHinted => 3,
            _ => 0,
        }
    }

    /// Declares every import as a function of `module`, each with a type of its own starting at `first_type`. Returns
    /// their function indices, in [`Import::ALL`] order, given that `first_function` is the next function index.
    pub fn declare(
        types: &mut TypeSection,
        imports: &mut ImportSection,
        module: &str,
        first_type: u32,
        first_function: u32,
    ) -> [u32; Import::COUNT] {
        let mut indices = [0; Import::COUNT];
        for (position, import) in (0..).zip(Import::ALL) {
            types.ty().function(import.params().iter().copied(), import.results().iter().copied());
            imports.import(module, import.name(), EntityType::Function(first_type + position));
            indices[position as usize] = first_function + position;
        }
        indices
    }
}

/// The kind of every immediate class, run of type numbers and run of constant ids.
#[derive(Clone, PartialEq, Eq, Debug)]
struct KindMap {
    classes: Vec<(Class, Kind)>,
    /// First type number of each run, and its kind. The last run ends past `TYPE_MASK`.
    types: Vec<(u64, Kind)>,
    /// First constant id of each run, and its kind. The last run ends at the character bit.
    constants: Vec<(u64, Kind)>,
}

impl KindMap {
    /// Returns the kind map of this build, made on first use.
    fn current() -> &'static Self {
        static MAP: OnceLock<KindMap> = OnceLock::new();
        MAP.get_or_init(Self::make)
    }

    fn make() -> Self {
        let mut classes = Vec::new();
        for class in Class::ALL {
            classes.push((class, class.kind()));
        }
        // The last number scanned stands for every number above it, so a run starts wherever the kind changes.
        let mut types: Vec<(u64, Kind)> = Vec::new();
        for number in 0..=kind_types_in(&KINDS) {
            Self::push_run(&mut types, u64::from(number), kind_of_type_in(number, &KINDS));
        }
        let mut constants: Vec<(u64, Kind)> = Vec::new();
        for id in 0..=KIND_CONSTANTS {
            Self::push_run(&mut constants, u64::from(id), kind_of_constant(id));
        }
        Self { classes, types, constants }
    }

    /// Starts a run at `first` unless the last run has `kind` already.
    fn push_run(runs: &mut Vec<(u64, Kind)>, first: u64, kind: Kind) {
        if runs.last().map(|run| run.1) != Some(kind) {
            runs.push((first, kind));
        }
    }
}

/// The word of an object that a store wrote.
#[derive(Clone, Copy, Debug)]
pub enum Slot {
    /// Field number `.1` of an object of the layout.
    Field(ObjectLayout, usize),
    /// The item whose index is in `i32` local `.1`.
    Item(ObjectLayout, u32),
    /// The word whose offset from the object's header is in `i64` local `.0`.
    Offset(u32),
}

/// A function of a module that does a seldom-run part of its fast paths out of line, so that each site holds only a call. Its
/// parameters are `i64`s, and so is its result.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Helper {
    /// Makes a [`FastPaths::intrinsic_call`] of `function` with `args` arguments that keeps `kept` values. Its parameters are the
    /// kept values, then the arguments.
    Intrinsic { function: u32, args: usize, kept: usize },
    /// Calls import `.0`, which returns an `i64`, and keeps `.1` values through the call. Its parameters are the kept values, then
    /// those of the import.
    Kept(Import, usize),
    /// Applies the write barrier after a store of an object. Its parameters are the owner, the word offset of the slot from the
    /// owner's header, and the stored object. Its result means nothing.
    WriteBarrier,
    /// Reads a table of any kind through a hint cell. Its parameters are the table, the key and the cell's address. It returns
    /// `Value::BROKEN` if only `gc_table_get_hinted` can answer.
    TableRead,
    /// Writes a value to a table through a hint cell. Its parameters are the table, the key, the value and the cell's address. It
    /// returns `Value::VOID`, or `Value::BROKEN` if it wrote nothing and only `gc_table_set_hinted` can write.
    TableWrite,
    /// Checks a [`TableView`] after a write that may have added a key to any table. Its parameters are the view's owner and shape. It returns the shape if the
    /// view is still right, and else one with which it fails.
    ViewShape,
    /// Calls import `.0`, which takes its arguments off the stack and the address of a hint cell as its parameter. The helper's
    /// parameters are `.1` values, which are the kept values and then the arguments, and then the cell's address.
    Hinted(Import, usize),
    /// Computes with two numbers of which at least one is a flonum, or with one number. Its parameters are the numbers. It returns `Value::BROKEN` for
    /// any other operands, and when the operands or the result need the runtime.
    Float(FloatOp),
    /// Computes with two fixnums. Its parameters are the numbers. It returns `Value::BROKEN` for other operands, and when the runtime must compute the result.
    Fixnums(FixnumOp),
    /// Reads the value of a key that is a fixnum, a string or a symbol from any table. Its parameters are the table, the key and the
    /// default, which it returns if the table lacks the key. It returns `Value::BROKEN` if the runtime has to search.
    KeyedRead,
    /// Writes the value of a key that [`Helper::KeyedRead`] finds. Its parameters are the table, the key and the value. It returns
    /// `Value::VOID`, or `Value::BROKEN` if it wrote nothing.
    KeyedWrite,
    /// Tests whether a value is a table of a type. Its parameters are the value and the type. It returns a boolean, or `Value::BROKEN` if the
    /// second is no type, and for a compact table that grew past its shape.
    TableOfType,
    /// Returns the number of a table's type among the variants of an enum, or `#f`. Its parameters are the value and the enum, which
    /// it does not check. It returns `Value::BROKEN` for a compact table that grew past its shape.
    VariantIndex,
    /// Returns the number of entries of a table, or `Value::BROKEN` for any other value and for a compact table that grew past its shape.
    TableLength,
    /// Returns the meta table of a table, or `#f` if it has none. It returns `Value::BROKEN` for any other value.
    TableMeta,
    /// Sets the meta table of a table that is not compact. Its parameters are the table and the meta table, or `#f`. It returns `Value::VOID`, or
    /// `Value::BROKEN` if it wrote nothing.
    SetTableMeta,
    /// Returns the number of characters of a string, or `Value::BROKEN` for any other value and if they have to be counted.
    StringLength,
    /// Reads a character of a string. Its parameters are the string and a position, an index or a cursor. It returns `Value::BROKEN`
    /// unless the character is ASCII and the text is in the arena, and for an index unless all of the text is ASCII.
    StringRef,
    /// Moves a cursor past a character. Its parameters are the cursor and the character. It returns `Value::BROKEN` for other values and
    /// when the offset would overflow.
    CursorAfter,
    /// Compares two values as `eqv?` and `equal?` do, which agree wherever this helper answers. Its parameters are the values. It returns a boolean,
    /// or `Value::BROKEN` if the runtime has to look into the objects.
    Same,
    /// Compares two strings. Its parameters are the strings. It returns a boolean, or `Value::BROKEN` for other values and for a long string that
    /// is not interned.
    SameString,
    /// Returns the table slot that a call of a procedure with `.0` arguments enters if it is a `case-lambda`, or 0. See [`FastPaths::case_target`].
    CaseTarget(u32),
}

/// The locals that [`FastPaths::case_target`] overwrites.
#[derive(Clone, Copy, Debug)]
pub struct CaseLocals {
    /// An `i32`, which gets the result.
    pub slot: u32,
    /// An `i32`.
    pub item: u32,
    /// An `i64`.
    pub clauses: u32,
    /// An `i64`.
    pub entry: u32,
}

/// An operation of [`Helper::Float`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum FloatOp {
    Add,
    Sub,
    Mul,
    Div,
    Eq,
    Lt,
    Gt,
    Le,
    Ge,
    Max,
    Min,
    Abs,
    Negate,
    Sqrt,
    Floor,
    Ceiling,
    Truncate,
    /// Rounds to the nearest integer, and to an even one from halfway.
    Round,
    /// Converts a number to a flonum.
    Inexact,
    /// Converts a flonum to the exact integer that equals it. Its result is no `f64`: see [`FastPaths::exact_integer`].
    Exact,
}

impl FloatOp {
    /// Returns the number of operands.
    pub fn operands(self) -> usize {
        match self {
            FloatOp::Add | FloatOp::Sub | FloatOp::Mul | FloatOp::Div | FloatOp::Max | FloatOp::Min => 2,
            _ if self.is_comparison() => 2,
            _ => 1,
        }
    }

    /// Returns whether the result is a boolean.
    pub fn is_comparison(self) -> bool {
        matches!(self, FloatOp::Eq | FloatOp::Lt | FloatOp::Gt | FloatOp::Le | FloatOp::Ge)
    }

    /// Emits the operation on the `f64`s on the Wasm stack. A comparison leaves an `i32`. The conversions emit nothing, and neither do `Max`
    /// and `Min`, which read their operands twice.
    pub fn emit(self, code: &mut InstructionSink<'_>) {
        match self {
            FloatOp::Add => code.f64_add(),
            FloatOp::Sub => code.f64_sub(),
            FloatOp::Mul => code.f64_mul(),
            FloatOp::Div => code.f64_div(),
            FloatOp::Eq => code.f64_eq(),
            FloatOp::Lt => code.f64_lt(),
            FloatOp::Gt => code.f64_gt(),
            FloatOp::Le => code.f64_le(),
            FloatOp::Ge => code.f64_ge(),
            FloatOp::Abs => code.f64_abs(),
            FloatOp::Negate => code.f64_neg(),
            FloatOp::Sqrt => code.f64_sqrt(),
            FloatOp::Floor => code.f64_floor(),
            FloatOp::Ceiling => code.f64_ceil(),
            FloatOp::Truncate => code.f64_trunc(),
            FloatOp::Round => code.f64_nearest(),
            FloatOp::Max | FloatOp::Min | FloatOp::Inexact | FloatOp::Exact => code,
        };
    }
}

impl Helper {
    /// The number of values that a site passes, kept values and arguments together.
    pub fn values(self) -> usize {
        match self {
            Helper::Intrinsic { args, kept, .. } => kept + args,
            Helper::Kept(import, kept) => kept + import.params().len(),
            Helper::WriteBarrier | Helper::TableRead => 3,
            Helper::TableWrite => 4,
            Helper::Hinted(_, values) => values,
            Helper::Float(op) => op.operands(),
            Helper::Fixnums(_) | Helper::ViewShape | Helper::TableOfType | Helper::VariantIndex | Helper::SetTableMeta | Helper::StringRef | Helper::CursorAfter | Helper::Same | Helper::SameString => 2,
            Helper::KeyedRead | Helper::KeyedWrite => 3,
            Helper::TableLength | Helper::TableMeta | Helper::StringLength | Helper::CaseTarget(_) => 1,
        }
    }

    /// The number of parameters.
    pub fn params(self) -> usize {
        match self {
            Helper::Hinted(_, values) => values + 1,
            _ => self.values(),
        }
    }
}

/// The functions of a module that a table read calls when its inline part does not find the value.
#[derive(Clone, Copy, Debug)]
pub struct TableHelpers {
    /// [`Helper::TableRead`].
    pub read: u32,
    /// [`Helper::Kept`] of [`Import::TableGetHinted`], for the values that the site keeps. `None` if they are too many for a helper.
    pub get: Option<u32>,
}

/// The locals that hold what [`FastPaths::view_table`] finds out about a table. They stay right until something changes the shape of the table.
#[derive(Clone, Copy, Debug)]
pub struct TableView {
    /// The table's shape word joined with the epoch, as a hint cell has it, or `NO_SHAPE`.
    pub shape: u32,
    /// A reference to the object that holds the values, for the write barrier.
    pub owner: u32,
    /// The address of the first value, an `i32`.
    pub items: u32,
    /// The number of values, an `i32`.
    pub count: u32,
}

/// The shape word of a [`TableView`] that fails. No cell has it.
const NO_SHAPE: i64 = -1;

/// The place of a hint cell of [`FastPaths::table_ref_hinted`].
#[derive(Clone, Copy)]
enum HintCell {
    /// `offset` bytes past the address in a global.
    Global { cells: u32, offset: u32 },
    /// At the address in an `i32` local.
    Local(u32),
}

impl HintCell {
    /// Pushes an address, and returns the byte offset of the cell from it.
    fn push(self, code: &mut InstructionSink<'_>) -> u32 {
        match self {
            HintCell::Global { cells, offset } => {
                code.global_get(cells);
                offset
            }
            HintCell::Local(address) => {
                code.local_get(address);
                0
            }
        }
    }
}

/// Emits the fast paths for one module. Value arguments are `i64` locals, and indexes are `i32` locals.
#[derive(Clone, Copy)]
pub struct FastPaths {
    /// Index of the runtime's memory in the module.
    pub memory: u32,
    /// Global that holds `gc_heap_base()`.
    pub heap_base: u32,
    /// Global that holds `gc_records_base()`.
    pub records_base: u32,
    /// Global that holds `gc_marking_addr()`.
    pub marking: u32,
    /// Global that holds `gc_alloc_window()`, the address of the bump-allocation window (`cursor`, `end`, `young`).
    pub alloc_window: u32,
    /// Global that holds `gc_stack_window()`, the address of the window onto the running segment.
    pub window: u32,
    /// Global that holds `gc_last_error_addr()`, the address of the last-error word.
    pub last_error: u32,
    /// Global that holds `gc_hint_epoch_addr()`, the address of the epoch of the cells of [`FastPaths::table_ref_hinted`].
    pub hint_epoch: u32,
    /// An `i32` local that a fast path may overwrite.
    pub scratch: u32,
    /// An `i64` local that a fast path may overwrite. A path with several ways to its result leaves the result here, not on the
    /// stack at the end of a block: Cranelift keeps a table of the blocks for every value that a block leaves.
    pub result: u32,
    /// Function index of each import, in [`Import::ALL`] order.
    pub imports: [u32; Import::COUNT],
}

impl FastPaths {
    fn function(&self, import: Import) -> u32 {
        self.imports[import as usize]
    }

    fn memarg(&self, offset: u32) -> MemArg {
        MemArg { offset: u64::from(offset), align: 3, target: MemArgTarget::Memory(self.memory), ordering: None }
    }

    /// Stores `gc_heap_base()`, `gc_records_base()`, `gc_marking_addr()`, `gc_alloc_window()`, `gc_stack_window()`,
    /// `gc_last_error_addr()` and `gc_hint_epoch_addr()` in their globals.
    pub fn load_bases(&self, code: &mut InstructionSink<'_>) {
        code.call(self.function(Import::HeapBase)).global_set(self.heap_base);
        code.call(self.function(Import::RecordsBase)).global_set(self.records_base);
        code.call(self.function(Import::MarkingAddr)).global_set(self.marking);
        code.call(self.function(Import::AllocWindow)).global_set(self.alloc_window);
        code.call(self.function(Import::StackWindow)).global_set(self.window);
        code.call(self.function(Import::LastErrorAddr)).global_set(self.last_error);
        code.call(self.function(Import::HintEpochAddr)).global_set(self.hint_epoch);
    }

    /// Stores the address of `count` new cells for [`FastPaths::table_ref_hinted`] in global `cells`. The address is 0 if
    /// the runtime refused them; a module must not run its table reads then. The cells stay through `gch_init` and
    /// `gch_reset`, so a module asks for them once.
    pub fn hint_cells(&self, code: &mut InstructionSink<'_>, count: u32, cells: u32) {
        code.i32_const(count as i32).call(self.function(Import::HintCells)).global_set(cells);
    }

    /// Pushes the last-error word: the status of the last runtime call, `0` after a success. Code reads it after a
    /// result that says the call failed (the error sentinel, or NaN for a real), with no call. See `docs/wasm-abi/values-and-errors.md`, section 2.
    pub fn last_error(&self, code: &mut InstructionSink<'_>) {
        code.global_get(self.last_error).i32_load(MemArg {
            offset: 0,
            align: 2,
            target: MemArgTarget::Memory(self.memory),
            ordering: None,
        });
    }

    /// Returns the `MemArg` of the `u32` field of the stack window at byte `offset`.
    fn window_field(&self, offset: u32) -> MemArg {
        MemArg { offset: u64::from(offset), align: 2, target: MemArgTarget::Memory(self.memory), ordering: None }
    }

    /// Pushes 1 if the runtime's layout stamp is the one these fast paths were built with, else 0.
    pub fn stamp_matches(&self, code: &mut InstructionSink<'_>) {
        code.call(self.function(Import::LayoutStamp)).i64_const(ragwort_wasm_layout::stamp() as i64).i64_eq();
    }

    /// Pushes 1 if `value` is a fixnum, else 0.
    pub fn is_fixnum(&self, code: &mut InstructionSink<'_>, value: u32) {
        code.local_get(value).i32_wrap_i64().i32_const(FIXNUM_MASK as i32).i32_and().i32_eqz();
    }

    /// Pushes 1 if `value` refers to an object of `layout`'s type, else 0.
    pub fn is_object(&self, code: &mut InstructionSink<'_>, value: u32, layout: ObjectLayout) {
        code.local_get(value)
            .i64_const((TAG_MASK | TYPE_MASK << TYPE_SHIFT) as i64)
            .i64_and()
            .i64_const(layout.reference_bits() as i64)
            .i64_eq();
    }

    /// Pushes 1 if the kind of `value` is pair, else 0.
    pub fn is_pair(&self, code: &mut InstructionSink<'_>, value: u32) {
        self.is_kind(code, value, Kinds::of(Kind::Pair));
    }

    /// Pushes 1 if `value` refers to an object of either type, which have the same fields, else 0.
    fn is_either(&self, code: &mut InstructionSink<'_>, value: u32, one: ObjectLayout, other: ObjectLayout) {
        let (low, high) = if one.number < other.number {
            (one, other)
        } else {
            (other, one)
        };
        if high.number != low.number + 1 {
            self.is_object(code, value, low);
            self.is_object(code, value, high);
            code.i32_or();
            return;
        }
        // After the subtraction, a reference of either type is its type offset (0 or 1) times `1 << TYPE_SHIFT`, with
        // zero low bits. Any other tag leaves low bits set, which the rotation moves to the top, so the result is large.
        code.local_get(value)
            .i64_const((TAG_MASK | TYPE_MASK << TYPE_SHIFT) as i64)
            .i64_and()
            .i64_const(low.reference_bits() as i64)
            .i64_sub()
            .i64_const(i64::from(TYPE_SHIFT))
            .i64_rotr()
            .i64_const(2)
            .i64_lt_u();
    }

    /// Pushes the byte address of the header of the object `value` refers to, masked as the collector masks it.
    fn header(&self, code: &mut InstructionSink<'_>, value: u32) {
        // Shifting by three less than the index position leaves the index times 8; the mask clears the type bits below.
        code.local_get(value)
            .i64_const(i64::from(INDEX_SHIFT - 3))
            .i64_shr_u()
            .i32_wrap_i64()
            .i32_const((INDEX_MASK << 3) as i32)
            .i32_and()
            .global_get(self.heap_base)
            .i32_add();
    }

    /// Pushes field `number` of `value`, which the caller has already checked is an object of `layout`'s type.
    pub fn object_field(&self, code: &mut InstructionSink<'_>, value: u32, layout: ObjectLayout, number: usize) {
        self.header(code, value);
        code.i64_load(self.memarg(layout.field_offset(number)));
    }

    /// Reads field `number` of an object of layout `layout`, or calls `fallback` with `value`.
    fn field(&self, code: &mut InstructionSink<'_>, value: u32, layout: ObjectLayout, number: usize, fallback: Import) {
        code.block(BlockType::Empty).block(BlockType::Empty);
        self.is_object(code, value, layout);
        code.i32_eqz().br_if(0);
        self.object_field(code, value, layout, number);
        code.local_set(self.result).br(1).end();
        code.local_get(value).call(self.function(fallback)).local_set(self.result).end();
        code.local_get(self.result);
    }

    /// Replaces the header address on the stack with the object's item count. `header` reads the header word.
    fn item_count(code: &mut InstructionSink<'_>, header: MemArg) {
        code.i64_load(header).i64_const(i64::from(LENGTH_SHIFT)).i64_shr_u().i32_wrap_i64();
    }

    /// `gcc_car`: pushes the head of the pair `value`.
    pub fn car(&self, code: &mut InstructionSink<'_>, value: u32) {
        self.field(code, value, PAIR, PAIR_HEAD, Import::Car);
    }

    /// `gcc_cdr`: pushes the tail of the pair `value`.
    pub fn cdr(&self, code: &mut InstructionSink<'_>, value: u32) {
        self.field(code, value, PAIR, PAIR_TAIL, Import::Cdr);
    }

    /// Pushes the result of an intrinsic on the values in locals `args`, or the error sentinel. `function` is the module's import of
    /// the intrinsic's export, `gci_<name>`.
    ///
    /// The arguments go at `sp` of the running segment, which keeps them through a collection in the call, and `sp` rises
    /// past them, with no call. The call lowers `sp` again. If the segment has no room, `gc_stack_grow` moves it first; if
    /// that fails, the result is the sentinel, with its error.
    ///
    /// The values in locals `kept` go below the arguments, so the collection keeps them too, and `sp` is lowered past them
    /// after the call. See [`FastPaths::keep`].
    ///
    /// `shared` is the module's [`Helper::Intrinsic`] for this call, which does all of that out of line. Without one the
    /// code is emitted here.
    pub fn intrinsic_call(&self, code: &mut InstructionSink<'_>, function: u32, args: &[u32], kept: &[u32], shared: Option<u32>) {
        if let Some(shared) = shared {
            for local in kept.iter().chain(args) {
                code.local_get(*local);
            }
            code.call(shared);
            return;
        }
        code.block(BlockType::Empty);
        let mut values = Vec::with_capacity(kept.len() + args.len());
        values.extend_from_slice(kept);
        values.extend_from_slice(args);
        self.push(code, &values);
        let count = args.len() as i32;
        code.i32_const(count).call(function).local_set(self.result);
        self.lower_past(code, kept);
        code.end().local_get(self.result);
    }

    /// Returns the function of `helper`.
    pub fn helper(&self, helper: Helper) -> Function {
        let params = helper.params() as u32;
        // The locals after the parameters: two `i32`s, then two `i64`s, then those of a `Search`.
        let (cell, wide) = (params + 1, params + 3);
        let paths = FastPaths { scratch: params, result: params + 2, ..*self };
        let mut locals = vec![(2, ValType::I32), (2, ValType::I64)];
        if matches!(helper, Helper::KeyedRead | Helper::KeyedWrite | Helper::TableRead | Helper::TableWrite) {
            locals.extend(Search::LOCALS);
        }
        let mut function = Function::new(locals);
        let mut code = function.instructions();
        match helper {
            Helper::Intrinsic { function, args, kept } => {
                let locals: Vec<u32> = (0..(kept + args) as u32).collect();
                let (kept, args) = locals.split_at(kept);
                paths.intrinsic_call(&mut code, function, args, kept, None);
            }
            Helper::Kept(import, kept) => {
                let locals: Vec<u32> = (0..kept as u32).collect();
                paths.keep(&mut code, &locals);
                for (local, ty) in (kept as u32..).zip(import.params()) {
                    code.local_get(local);
                    if *ty == ValType::I32 {
                        code.i32_wrap_i64();
                    }
                }
                code.call(paths.function(import));
                paths.release(&mut code, &locals);
            }
            Helper::WriteBarrier => {
                code.block(BlockType::Empty);
                paths.object_barrier(&mut code, 0, Slot::Offset(1), 2);
                code.end().i64_const(0);
            }
            Helper::TableRead => {
                code.local_get(2).i32_wrap_i64().local_set(cell);
                code.block(BlockType::Empty);
                paths.read_any_table(&mut code, 0, 1, HintCell::Local(cell), wide);
                paths.read_by_search(&mut code, HintCell::Local(cell), Search::after(params), wide, ERROR_SENTINEL);
                code.i64_const(BROKEN as i64).return_().end().local_get(paths.result);
            }
            Helper::TableWrite => {
                code.local_get(3).i32_wrap_i64().local_set(cell);
                paths.write_shaped_table(&mut code, HintCell::Local(cell), Search::after(params), wide);
            }
            Helper::ViewShape => {
                // The entries of a table do not tell its shape.
                paths.is_object(&mut code, 0, TABLE_RECORD);
                code.if_(BlockType::Empty);
                paths.object_field(&mut code, 0, TABLE_RECORD, TABLE_RECORD_SHAPE);
                code.global_get(paths.hint_epoch).i64_load(paths.memarg(0)).i64_or().local_get(1).i64_eq();
                code.if_(BlockType::Empty).local_get(1).return_().end().end();
                code.i64_const(NO_SHAPE);
            }
            Helper::Hinted(import, values) => {
                let locals: Vec<u32> = (0..values as u32).collect();
                code.block(BlockType::Empty);
                paths.push(&mut code, &locals);
                code.local_get(values as u32).i32_wrap_i64().call(paths.function(import)).local_set(paths.result);
                // The call took its arguments off the stack.
                paths.lower_past(&mut code, &locals[..values.saturating_sub(import.on_stack())]);
                code.end().local_get(paths.result);
            }
            Helper::Fixnums(op) => paths.fixnum_operation(&mut code, op, wide),
            Helper::Float(op) if op.operands() == 1 => paths.float_function(&mut code, op),
            Helper::Float(op) => paths.float_operation(&mut code, op, wide),
            Helper::KeyedRead => paths.read_keyed(&mut code, Search::after(params), wide),
            Helper::KeyedWrite => paths.write_keyed(&mut code, Search::after(params), wide),
            Helper::TableOfType => paths.table_of_type(&mut code, wide),
            Helper::VariantIndex => paths.variant_index(&mut code, wide),
            Helper::TableLength => paths.table_length(&mut code),
            Helper::TableMeta => paths.table_meta(&mut code, wide),
            Helper::SetTableMeta => paths.set_table_meta(&mut code, wide),
            Helper::StringLength => paths.string_length(&mut code),
            Helper::StringRef => paths.string_ref(&mut code, cell, wide),
            Helper::CursorAfter => paths.cursor_after(&mut code, wide),
            Helper::Same => paths.same(&mut code),
            Helper::SameString => paths.same_string(&mut code),
            Helper::CaseTarget(count) => {
                paths.case_target(&mut code, 0, count, CaseLocals { slot: paths.scratch, item: cell, clauses: paths.result, entry: wide });
                code.local_get(paths.scratch).i64_extend_i32_u();
            }
        }
        code.end();
        function
    }

    /// Sets `locals.slot` to the table slot of the clause that a call of `procedure` with `count` arguments runs, if `procedure` is a `case-lambda` and the
    /// clause takes exactly `count` parameters. Sets it to 0 if the runtime has to answer: for any other procedure, if the first clause that may take the
    /// arguments has optional or rest parameters, and if none of the first [`MAX_CASE_CLAUSES`] clauses takes them.
    ///
    /// If a clause with optional or rest parameters ends the search, `locals.entry` is its arity, and its item is at `locals.item` plus the offset of
    /// the items. Otherwise `locals.entry` is 0.
    pub fn case_target(&self, code: &mut InstructionSink<'_>, procedure: u32, count: u32, locals: CaseLocals) {
        let CaseLocals { slot, item, clauses, entry } = locals;
        // The clauses that are left to look at.
        let left = slot;
        code.i64_const(0).local_set(entry);
        code.block(BlockType::Empty).block(BlockType::Empty);
        self.is_object(code, procedure, WASM_CASE_CLOSURE);
        code.i32_eqz().br_if(0);
        self.object_field(code, procedure, WASM_CASE_CLOSURE, WASM_CASE_CLOSURE_CLAUSES);
        code.local_tee(clauses).i64_eqz().br_if(0);
        self.member_header(code, clauses);
        code.local_tee(item);
        Self::item_count(code, self.memarg(0));
        code.local_tee(left).i32_const(MAX_CASE_CLAUSES).local_get(left).i32_const(MAX_CASE_CLAUSES).i32_lt_u().select().local_set(left);
        code.loop_(BlockType::Empty);
        code.local_get(left).i32_eqz().if_(BlockType::Empty).i64_const(0).local_set(entry).br(2).end();
        code.local_get(item).i64_load(self.memarg(WASM_CLAUSES.items_offset())).local_tee(entry);
        code.i64_const(32).i64_shr_u().i64_const(i64::from(count)).i64_eq().if_(BlockType::Empty);
        self.object_field(code, procedure, WASM_CASE_CLOSURE, WASM_CASE_CLOSURE_BASE);
        code.local_get(entry).i64_add().i32_wrap_i64().local_set(slot).br(3).end();
        // The first clause that fits takes the call, so one with optional or rest parameters must not be passed over.
        code.local_get(entry).i64_const(32).i64_shr_u().local_tee(entry).i64_const(i64::from(ARITY_REQUIRED_MASK)).i64_gt_u();
        code.local_get(entry).i64_const(i64::from(ARITY_REQUIRED_MASK)).i64_and().i64_const(i64::from(count)).i64_le_u().i32_and().br_if(1);
        code.local_get(item).i32_const(8).i32_add().local_set(item);
        code.local_get(left).i32_const(1).i32_sub().local_set(left).br(0).end().end();
        code.i32_const(0).local_set(slot).end();
    }

    /// Emits the body of [`Helper::TableOfType`].
    fn table_of_type(&self, code: &mut InstructionSink<'_>, wide: u32) {
        let (table, kind) = (0, 1);
        code.block(BlockType::Empty);
        self.is_object(code, kind, SHAPE);
        code.i32_eqz().br_if(0);
        self.shape_of_table(code, table, wide);
        // The shape of an instance is the type. With read-only keys it is a twin of the type, and for a frozen table a twin of either.
        self.return_if_shape_is(code, wide, kind);
        self.member_header(code, wide);
        code.i64_load(self.memarg(SHAPE.field_offset(SHAPE_THAWED))).local_tee(self.result).i64_const(0).i64_ne().if_(BlockType::Empty);
        code.local_get(self.result).local_set(wide);
        self.return_if_shape_is(code, wide, kind);
        code.end();
        self.member_header(code, wide);
        code.i64_load(self.memarg(SHAPE.field_offset(SHAPE_PLAIN))).local_tee(self.result).i64_const(0).i64_ne().if_(BlockType::Empty);
        code.local_get(self.result).local_set(wide);
        self.return_if_shape_is(code, wide, kind);
        code.end();
        // The parent of a variant's type is its enum. The parent of any other shape is no type.
        self.member_header(code, wide);
        code.i64_load(self.memarg(SHAPE.field_offset(SHAPE_PARENT))).local_set(wide);
        self.return_if_shape_is(code, wide, kind);
        code.i64_const(FALSE as i64).return_().end().i64_const(BROKEN as i64);
    }

    /// Emits the body of [`Helper::VariantIndex`].
    fn variant_index(&self, code: &mut InstructionSink<'_>, wide: u32) {
        let (table, kind) = (0, 1);
        code.block(BlockType::Empty);
        self.shape_of_table(code, table, wide);
        // A twin of a variant's type has the parent and the number of the type.
        self.member_header(code, wide);
        code.i64_load(self.memarg(SHAPE.field_offset(SHAPE_PARENT))).local_set(self.result);
        self.shape_is(code, self.result, kind);
        code.i32_eqz().if_(BlockType::Empty).i64_const(FALSE as i64).return_().end();
        self.member_header(code, wide);
        code.i64_load(self.memarg(0)).i64_const(i64::from(LENGTH_SHIFT)).i64_shr_u().i64_const(1).i64_shl().return_();
        code.end().i64_const(BROKEN as i64);
    }

    /// Sets local `shape` to the shape word of the table in local `table`. The helper returns `#f` for a value that is no table and a table without a
    /// shape, and the code branches out of the innermost block for a compact table that grew past its shape.
    fn shape_of_table(&self, code: &mut InstructionSink<'_>, table: u32, shape: u32) {
        self.is_object(code, table, TABLE_RECORD);
        code.if_(BlockType::Empty);
        self.object_field(code, table, TABLE_RECORD, TABLE_RECORD_SHAPE);
        code.local_tee(shape).i64_eqz().br_if(1).else_();
        self.is_object(code, table, TABLE);
        code.i32_eqz().if_(BlockType::Empty).i64_const(FALSE as i64).return_().end();
        self.object_field(code, table, TABLE, TABLE_SHAPE);
        code.local_tee(shape).i64_eqz().if_(BlockType::Empty).i64_const(FALSE as i64).return_().end().end();
    }

    /// Pushes whether the shape word in local `shape` names the shape in local `kind`.
    fn shape_is(&self, code: &mut InstructionSink<'_>, shape: u32, kind: u32) {
        code.local_get(shape).i64_const(i64::from(INDEX_SHIFT)).i64_shl().i64_const(SHAPE.reference_bits() as i64).i64_or();
        code.local_get(kind).i64_eq();
    }

    /// Returns `#t` from the helper if the shape word in local `shape` names the type in local `kind`.
    fn return_if_shape_is(&self, code: &mut InstructionSink<'_>, shape: u32, kind: u32) {
        self.shape_is(code, shape, kind);
        code.if_(BlockType::Empty).i64_const(TRUE).return_().end();
    }

    /// Emits the body of [`Helper::TableWrite`]. It writes to a compact table or a table with a shape that has the key, and it adds the key to a table that
    /// gets the shape of the cell by that. The runtime adds any other key.
    fn write_shaped_table(&self, code: &mut InstructionSink<'_>, cell: HintCell, search: Search, wide: u32) {
        let (table, key) = (0, 1);
        let holder = self.scratch;
        code.block(BlockType::Empty);
        self.cell_key(code, cell);
        code.local_get(key).i64_ne().br_if(0);
        self.is_object(code, table, TABLE_RECORD);
        code.if_(BlockType::Empty);
        self.header(code, table);
        code.local_tee(holder).i64_load(self.memarg(TABLE_RECORD.field_offset(TABLE_RECORD_SHAPE))).local_tee(wide).i64_eqz();
        code.if_(BlockType::Empty);
        self.grown(code, wide, 2);
        code.else_();
        // A frozen table has a shape of its own, which no cell of a write names.
        self.matches_cell(code, wide, cell);
        code.i32_eqz().br_if(2);
        self.write_shaped_value(code, TABLE_RECORD, table, cell, wide, 2);
        code.end().else_();
        self.is_object(code, table, TABLE);
        code.i32_eqz().br_if(1);
        self.header(code, table);
        code.local_set(holder).end();
        code.local_get(holder).i64_load(self.memarg(TABLE.field_offset(TABLE_SHAPE))).local_tee(wide).i64_eqz().br_if(0);
        self.matches_cell(code, wide, cell);
        code.i32_eqz().if_(BlockType::Empty);
        self.add_field(code, cell, search, wide, 1);
        code.end();
        code.local_get(holder).i64_load(self.memarg(TABLE.field_offset(TABLE_PAIRS))).local_tee(wide).i64_eqz().br_if(0);
        self.member_header(code, wide);
        code.local_set(holder);
        // The write barrier takes the entries array, which holds the slot, as a reference.
        code.local_get(wide).i64_const(i64::from(INDEX_SHIFT)).i64_shl().i64_const(TABLE_ENTRIES.reference_bits() as i64).i64_or().local_set(table);
        self.write_shaped_value(code, TABLE_ENTRIES, table, cell, wide, 0);
        code.end();
        self.write_by_search(code, Some(cell), search, wide);
        code.i64_const(BROKEN as i64);
    }

    /// Branches to `slow` unless the cell knows the key in local 1 for some shape of this epoch, so that a search may answer in its place.
    /// It also branches at one miss in [`MISSES_KEPT`], with the cell emptied: the runtime then fills it, and a site that goes on with
    /// another shape gets a cell for that one.
    fn leave_unless_searched(&self, code: &mut InstructionSink<'_>, cell: HintCell, slow: u32) {
        let key = 1;
        self.cell_key(code, cell);
        code.local_get(key).i64_ne().br_if(slow);
        let at = cell.push(code);
        code.i64_load(self.memarg(at + HINT_CELL_SHAPE)).global_get(self.hint_epoch).i64_load(self.memarg(0)).i64_xor();
        code.i64_const(i64::from(HINT_EPOCH_SHIFT)).i64_shr_u().i64_const(0).i64_ne().br_if(slow);
        // The cell of a table has no depth, so the misses are counted there.
        let at = cell.push(code);
        cell.push(code);
        code.i32_load(self.memarg32(at + HINT_CELL_DEPTH)).i32_const(1).i32_add().local_tee(self.scratch);
        code.i32_store(self.memarg32(at + HINT_CELL_DEPTH));
        code.local_get(self.scratch).i32_const(MISSES_KEPT - 1).i32_and().i32_eqz().if_(BlockType::Empty);
        let at = cell.push(code);
        code.i64_const(BROKEN as i64).i64_store(self.memarg(at + HINT_CELL_KEY));
        code.br(slow + 1).end();
    }

    /// Searches the table in local 0 for the key in local 1, if the cell knows another shape, and returns the value, or `absent` if there is
    /// none. It goes on after its own code if only the runtime can answer. With the error sentinel as `absent` it also sets the last-error
    /// word.
    fn read_by_search(&self, code: &mut InstructionSink<'_>, cell: HintCell, search: Search, wide: u32, absent: i64) {
        code.block(BlockType::Empty).block(BlockType::Empty);
        self.leave_unless_searched(code, cell, 1);
        self.find_keyed(code, search, wide, None);
        code.i64_load(self.memarg(0)).local_tee(wide).i64_const(BROKEN as i64).i64_eq().br_if(0);
        code.local_get(wide).return_().end();
        self.leave_if_strict(code, search, 0);
        if absent == ERROR_SENTINEL {
            code.global_get(self.last_error).i32_const(ERR_NOT_FOUND).i32_store(self.memarg32(0));
        }
        code.i64_const(absent).return_().end();
    }

    /// Searches the table in local 0 for the key in local 1, writes local 2 as its value and returns `Value::VOID`. It goes on after its own
    /// code if the key is absent, since the runtime adds it, or if only the runtime can search. With `cell` it searches only if that
    /// knows another shape.
    fn write_by_search(&self, code: &mut InstructionSink<'_>, cell: Option<HintCell>, search: Search, wide: u32) {
        let (table, value) = (0, 2);
        code.block(BlockType::Empty).block(BlockType::Empty);
        if let Some(cell) = cell {
            self.leave_unless_searched(code, cell, 1);
        }
        self.find_keyed(code, search, wide, Some(table));
        code.local_tee(self.scratch).i64_load(self.memarg(0)).i64_const(BROKEN as i64).i64_eq().br_if(0);
        code.local_get(self.scratch).local_get(value).i64_store(self.memarg(0));
        code.local_get(search.word).local_get(search.first).i64_add().local_set(wide);
        self.write_barrier(code, table, Slot::Offset(wide), value, None);
        code.i64_const(VOID).return_();
        code.end().end();
    }

    /// Stores local 2 as the item at the cell's position of the object `owner` of `layout`, whose header is at `scratch`, applies
    /// the write barrier and returns `Value::VOID`. It branches to `slow` if the position is past the items or the value is absent.
    fn write_shaped_value(&self, code: &mut InstructionSink<'_>, layout: ObjectLayout, owner: u32, cell: HintCell, wide: u32, slow: u32) {
        let (holder, value) = (self.scratch, 2);
        self.cell_position(code, cell);
        code.local_get(holder);
        Self::item_count(code, self.memarg(0));
        code.i32_ge_u().br_if(slow);
        self.cell_position(code, cell);
        code.i64_extend_i32_u().local_set(wide);
        code.local_get(holder).local_get(wide).i32_wrap_i64().i32_const(3).i32_shl().i32_add().local_tee(holder);
        code.i64_load(self.memarg(layout.items_offset())).i64_const(BROKEN as i64).i64_eq().br_if(slow);
        code.local_get(holder).local_get(value).i64_store(self.memarg(layout.items_offset()));
        code.local_get(wide).i64_const(1 + layout.fields as i64).i64_add().local_set(wide);
        self.write_barrier(code, owner, Slot::Offset(wide), value, None);
        code.i64_const(VOID).return_();
    }

    /// Emits the body of [`Helper::KeyedRead`].
    fn read_keyed(&self, code: &mut InstructionSink<'_>, search: Search, wide: u32) {
        let (table, key, default) = (0, 1, 2);
        code.block(BlockType::Empty);
        self.is_fixnum(code, key);
        code.i32_eqz().br_if(0);
        self.entries_of(code, table, wide);
        code.drop();
        self.numbered_entry(code, key, wide);
        code.i64_load(self.memarg(TABLE_ENTRIES.items_offset() + 8)).return_().end();
        // A branch to 0 answers that the key is absent, and one to 1 leaves the read to the runtime.
        code.block(BlockType::Empty).block(BlockType::Empty);
        self.find_keyed(code, search, wide, None);
        code.i64_load(self.memarg(0)).local_tee(wide).i64_const(BROKEN as i64).i64_eq().br_if(0);
        code.local_get(wide).return_();
        code.end();
        self.leave_if_strict(code, search, 0);
        code.local_get(default).return_();
        code.end().i64_const(BROKEN as i64);
    }

    /// Emits the body of [`Helper::KeyedWrite`].
    fn write_keyed(&self, code: &mut InstructionSink<'_>, search: Search, wide: u32) {
        let (table, key, value) = (0, 1, 2);
        code.block(BlockType::Empty);
        self.is_fixnum(code, key);
        code.i32_eqz().br_if(0);
        self.entries_of(code, table, wide);
        code.i64_const((HEADER_BITS_MASK << HEADER_BITS_SHIFT) as i64).i64_and().i64_const(0).i64_ne().br_if(0);
        // `numbered_entry` needs `wide` for the item, so the array's word index waits in `result`.
        code.local_get(wide).local_set(self.result);
        self.numbered_entry(code, key, wide);
        code.local_get(value).i64_store(self.memarg(TABLE_ENTRIES.items_offset() + 8));
        self.entries_reference(code, self.result, table);
        // The value follows the key, and the items follow the header and the fields.
        code.local_get(wide).i64_const(2 + TABLE_ENTRIES.fields as i64).i64_add().local_set(wide);
        self.write_barrier(code, table, Slot::Offset(wide), value, None);
        code.i64_const(VOID).return_().end();
        self.write_by_search(code, None, search, wide);
        code.i64_const(BROKEN as i64);
    }

    /// Sets the local `into` to a reference to the entries array at word index `array`: the write barrier takes the object that holds the slot.
    fn entries_reference(&self, code: &mut InstructionSink<'_>, array: u32, into: u32) {
        code.local_get(array).i64_const(i64::from(INDEX_SHIFT)).i64_shl().i64_const(TABLE_ENTRIES.reference_bits() as i64).i64_or().local_set(into);
    }

    /// Searches the table in local 0 for the key in local 1, and pushes the address of the value, which may be `Value::BROKEN`. It branches to
    /// 0 if the key is absent, and to 1 if the runtime has to search. For a write, `owner` is a local that gets the object that holds the
    /// value, `search.word` gets the item of the value and `search.first` the word offset of item 0, and a frozen table or one with a read-only key branches to 1.
    fn find_keyed(&self, code: &mut InstructionSink<'_>, search: Search, wide: u32, owner: Option<u32>) {
        let (table, key) = (0, 1);
        let holder = self.scratch;
        code.block(BlockType::Empty).block(BlockType::Empty);
        self.is_object(code, table, TABLE);
        code.if_(BlockType::Empty);
        self.header(code, table);
        code.local_set(holder).br(1).end();
        self.is_object(code, table, TABLE_RECORD);
        code.i32_eqz().br_if(3);
        self.header(code, table);
        code.local_tee(holder).i64_load(self.memarg(TABLE_RECORD.field_offset(TABLE_RECORD_SHAPE))).local_tee(search.shape);
        code.i64_eqz().if_(BlockType::Empty);
        // The record grew into a table of its own.
        code.local_get(holder).i64_load(self.memarg(TABLE_RECORD.field_offset(TABLE_RECORD_OWN))).local_tee(wide).i64_eqz().br_if(4);
        self.member_header(code, wide);
        code.local_set(holder).br(1).end();
        self.items_of(code, search, TABLE_RECORD);
        if owner.is_some() {
            code.i64_const(1 + TABLE_RECORD.fields as i64).local_set(search.first);
        }
        code.br(1).end();

        // A table that is not compact. Its index finds a key that is hashed by its value even when it is stale for others.
        code.local_get(holder).i64_load(self.memarg(TABLE.field_offset(TABLE_EPOCH))).i64_const(TABLE_UNLINKED as i64).i64_eq().br_if(2);
        if owner.is_some() {
            code.local_get(holder).i64_load(self.memarg(0)).i64_const((HEADER_BITS_MASK << HEADER_BITS_SHIFT) as i64).i64_and();
            code.i64_const(0).i64_ne().br_if(2);
        } else {
            code.local_get(holder).i64_load(self.memarg(0)).local_set(search.first);
        }
        code.local_get(holder).i64_load(self.memarg(TABLE.field_offset(TABLE_SHAPE))).local_set(search.shape);
        code.local_get(holder).i64_load(self.memarg(TABLE.field_offset(TABLE_INDEX_ARRAY))).local_set(search.word);
        code.local_get(holder).i64_load(self.memarg(TABLE.field_offset(TABLE_PAIRS))).local_tee(wide).i64_eqz().br_if(1);
        if let Some(owner) = owner {
            self.entries_reference(code, wide, owner);
            code.i64_const(1 + TABLE_ENTRIES.fields as i64).local_set(search.first);
        }
        self.member_header(code, wide);
        code.local_set(holder);
        self.items_of(code, search, TABLE_ENTRIES);
        code.end();

        code.local_get(search.shape).i64_eqz().if_(BlockType::Empty);
        code.local_get(search.values).local_set(search.keys);
        code.local_get(search.count).i64_const(1).i64_shr_u().local_set(search.limit);
        code.else_();
        self.member_header(code, search.shape);
        code.local_set(holder);
        if owner.is_some() {
            code.local_get(holder).i64_load(self.memarg(SHAPE.field_offset(SHAPE_THAWED)));
            code.local_get(holder).i64_load(self.memarg(SHAPE.field_offset(SHAPE_LOCKED))).i64_or().i64_const(0).i64_ne().br_if(2);
        }
        code.local_get(holder).i64_load(self.memarg(SHAPE.field_offset(SHAPE_INDEX))).local_set(search.word);
        code.local_get(holder).i64_load(self.memarg(SHAPE.field_offset(SHAPE_COUNT))).local_set(search.limit);
        code.local_get(holder).i64_load(self.memarg(SHAPE.field_offset(SHAPE_PAIRS))).local_set(wide);
        self.member_header(code, wide);
        code.i32_const(TABLE_ENTRIES.items_offset() as i32).i32_add().local_set(search.keys);
        code.end();
        // Without an index there is no key.
        code.local_get(search.word).i64_eqz().br_if(0);
        self.member_header(code, search.word);
        code.local_tee(holder).i32_const(TABLE_INDEX.items_offset() as i32).i32_add().local_set(search.index);
        code.local_get(holder);
        Self::item_count(code, self.memarg(0));
        code.i32_const(1).i32_sub().local_set(search.mask);

        self.key_tag(code, key, search, wide);
        code.local_get(search.tag).i32_wrap_i64().local_get(search.mask).i32_and().local_set(search.at);
        code.i32_const(TABLE_PROBES as i32).local_set(search.left);
        code.block(BlockType::Empty).loop_(BlockType::Empty);
        code.local_get(search.index).local_get(search.at).i32_const(3).i32_shl().i32_add().i64_load(self.memarg(0));
        code.local_tee(search.word).i64_eqz().br_if(2);
        code.local_get(search.word).i64_const(32).i64_shr_u().local_get(search.tag).i64_eq().if_(BlockType::Empty);
        code.local_get(search.word).i64_const(TABLE_INDEX_ENTRY as i64).i64_and().i64_const(1).i64_sub().local_tee(search.word);
        code.local_get(search.limit).i64_lt_u().if_(BlockType::Empty);
        code.local_get(search.keys).local_get(search.word).i32_wrap_i64().i32_const(4).i32_shl().i32_add().i64_load(self.memarg(0));
        code.local_tee(wide).local_get(key).i64_eq().br_if(3);
        // A deleted entry has no key, and the search goes on. Two keys with one hash and different words are rare, and only the runtime
        // tells whether they are equal.
        code.local_get(wide).i64_const(BROKEN as i64).i64_ne().br_if(5);
        code.end().end();
        code.local_get(search.at).i32_const(1).i32_add().local_get(search.mask).i32_and().local_set(search.at);
        code.local_get(search.left).i32_const(1).i32_sub().local_tee(search.left).br_if(0);
        code.br(3).end().end();

        // A shape has one item for each key, a table without one has the key before its value.
        code.local_get(search.word).i64_const(1).i64_shl().i64_const(1).i64_or();
        code.local_get(search.word).local_get(search.shape).i64_eqz().select().local_tee(search.word);
        code.local_get(search.count).i64_ge_u().br_if(0);
        code.local_get(search.values).local_get(search.word).i32_wrap_i64().i32_const(3).i32_shl().i32_add();
    }

    /// Branches to `slow` if the table that [`FastPaths::find_keyed`] has just searched for a read is strict, since the runtime raises the error of
    /// an absent key.
    fn leave_if_strict(&self, code: &mut InstructionSink<'_>, search: Search, slow: u32) {
        code.local_get(search.shape).i64_eqz().if_(BlockType::Result(ValType::I64));
        code.local_get(search.first).else_();
        self.member_header(code, search.shape);
        code.i64_load(self.memarg(0)).end();
        code.i64_const(TABLE_STRICT as i64).i64_and().i64_const(0).i64_ne().br_if(slow);
    }

    /// Sets `search.tag` to the upper half of the hash that the runtime gives a fixnum, a string or a symbol as a table key. It branches to 1 for
    /// any other key, and for a text of more than 512 bytes.
    fn key_tag(&self, code: &mut InstructionSink<'_>, key: u32, search: Search, wide: u32) {
        let word = search.word;
        code.block(BlockType::Empty);
        self.is_object(code, key, FLAT_STRING);
        code.if_(BlockType::Empty);
        self.header(code, key);
        code.i64_load(self.memarg(FLAT_STRING.field_offset(FLAT_STRING_CHARS))).local_tee(word);
        code.i64_const(FLAT_INTERNED as i64).i64_and().i64_eqz().br_if(3);
        code.local_get(word).i64_const(i64::from(FLAT_HASH_SHIFT)).i64_shr_u().i64_const(TABLE_HASH_STRING as i64).i64_xor().local_set(word);
        code.br(1).end();
        self.is_object(code, key, SYMBOL);
        code.if_(BlockType::Empty);
        self.header(code, key);
        code.i64_load(self.memarg(SYMBOL.field_offset(SYMBOL_HASH))).i64_const(TABLE_HASH_SYMBOL as i64).i64_xor().local_set(word);
        code.br(1).end();
        self.is_fixnum(code, key);
        code.local_get(key).i64_const(TAG_MASK as i64).i64_and().i64_const(INLINE_STRING_TAG as i64).i64_eq().i32_or().i32_eqz().br_if(2);
        code.local_get(key).global_get(self.hint_epoch).i64_load(self.memarg(TABLE_READS_SEED)).i64_xor().local_set(word);
        code.end();

        // The upper half of `low ^ high`, the two halves of the 128-bit product of the word and the multiplier. Wasm has no such product, so
        // this adds up those of the 32-bit halves.
        let (low, high) = ((TABLE_HASH_MULTIPLIER & 0xFFFF_FFFF) as i64, (TABLE_HASH_MULTIPLIER >> 32) as i64);
        let (first, second) = (self.result, wide);
        code.local_get(word).i64_const(0xFFFF_FFFF).i64_and().local_tee(first).i64_const(high).i64_mul();
        code.local_get(first).i64_const(low).i64_mul().i64_const(32).i64_shr_u().i64_add().local_set(first);
        code.local_get(word).i64_const(32).i64_shr_u().local_tee(second).i64_const(low).i64_mul();
        code.local_get(first).i64_const(0xFFFF_FFFF).i64_and().i64_add().i64_const(32).i64_shr_u();
        code.local_get(first).i64_const(32).i64_shr_u().i64_add();
        code.local_get(second).i64_const(high).i64_mul().i64_add();
        code.local_get(word).i64_const(TABLE_HASH_MULTIPLIER as i64).i64_mul().i64_xor().i64_const(32).i64_shr_u().local_set(search.tag);
    }

    /// Sets `values` and `count` to the items of the object of `layout` whose header is at `scratch`.
    fn items_of(&self, code: &mut InstructionSink<'_>, search: Search, layout: ObjectLayout) {
        code.local_get(self.scratch).i32_const(layout.items_offset() as i32).i32_add().local_set(search.values);
        code.local_get(self.scratch).i64_load(self.memarg(0)).i64_const(i64::from(LENGTH_SHIFT)).i64_shr_u().local_set(search.count);
    }
    /// Pushes the header word of the table without a shape in local `table`, and sets `scratch` to the header address of its entries array and
    /// `wide` to that array's word index. It branches to 0 for any other value and for a table without entries.
    fn entries_of(&self, code: &mut InstructionSink<'_>, table: u32, wide: u32) {
        let holder = self.scratch;
        self.is_object(code, table, TABLE);
        code.i32_eqz().br_if(0);
        self.header(code, table);
        code.local_tee(holder).i64_load(self.memarg(TABLE.field_offset(TABLE_SHAPE))).i64_const(0).i64_ne().br_if(0);
        code.local_get(holder).i64_load(self.memarg(TABLE.field_offset(TABLE_PAIRS))).local_tee(wide).i64_eqz().br_if(0);
        code.local_get(holder).i64_load(self.memarg(0));
        self.member_header(code, wide);
        code.local_set(holder);
    }

    /// Pushes the address of the entry of the fixnum `key` in the entries array at `scratch`, 8 bytes per item from the array's header, and
    /// sets `wide` to the item of the key. It branches to 0 if the entry that the distance from the first key names has another key.
    fn numbered_entry(&self, code: &mut InstructionSink<'_>, key: u32, wide: u32) {
        let holder = self.scratch;
        // An entries array always has room for an entry. A fixnum is twice its number and an entry takes two items, so the distance of
        // two fixnums is the item. A key before the first gives a large unsigned distance.
        code.local_get(key).local_get(holder).i64_load(self.memarg(TABLE_ENTRIES.items_offset())).i64_sub().local_tee(wide);
        code.local_get(holder).i64_load(self.memarg(0)).i64_const(i64::from(LENGTH_SHIFT)).i64_shr_u().i64_ge_u().br_if(0);
        // The distance from a first key that is no fixnum is odd. The item there is a value, which may be the same number as the key.
        code.local_get(wide).i32_wrap_i64().i32_const(1).i32_and().br_if(0);
        code.local_get(holder).local_get(wide).i32_wrap_i64().i32_const(3).i32_shl().i32_add().local_tee(holder);
        // The key itself is compared, since the keys can have gaps.
        code.i64_load(self.memarg(TABLE_ENTRIES.items_offset())).local_get(key).i64_ne().br_if(0);
        code.local_get(holder);
    }

    /// Emits the body of [`Helper::TableLength`].
    fn table_length(&self, code: &mut InstructionSink<'_>) {
        let (table, holder) = (0, self.scratch);
        self.is_object(code, table, TABLE);
        code.if_(BlockType::Empty);
        self.header(code, table);
        code.i64_load(self.memarg(0)).i64_const(i64::from(LENGTH_SHIFT)).i64_shr_u().i64_const(1).i64_shl().return_();
        code.end();
        code.block(BlockType::Empty);
        self.is_object(code, table, TABLE_RECORD);
        code.i32_eqz().br_if(0);
        self.header(code, table);
        code.local_tee(holder).i64_load(self.memarg(TABLE_RECORD.field_offset(TABLE_RECORD_SHAPE))).i64_eqz().br_if(0);
        code.local_get(holder).i64_load(self.memarg(0)).i64_const(i64::from(HEADER_BITS_SHIFT)).i64_shr_u();
        code.i64_const(HEADER_BITS_MASK as i64).i64_and().i64_const(1).i64_shl().return_();
        code.end().i64_const(BROKEN as i64);
    }

    /// Emits the body of [`Helper::TableMeta`].
    fn table_meta(&self, code: &mut InstructionSink<'_>, wide: u32) {
        let table = 0;
        self.is_object(code, table, TABLE);
        code.if_(BlockType::Empty);
        self.object_field(code, table, TABLE, TABLE_META);
        code.return_().end();
        self.is_object(code, table, TABLE_RECORD);
        code.i32_eqz().if_(BlockType::Empty).i64_const(BROKEN as i64).return_().end();
        self.object_field(code, table, TABLE_RECORD, TABLE_RECORD_SHAPE);
        code.local_tee(wide).i64_eqz().if_(BlockType::Empty);
        // A compact table that grew past its shape is a `Table` now, which has the meta table in a field.
        self.object_field(code, table, TABLE_RECORD, TABLE_RECORD_OWN);
        code.local_tee(wide).i64_eqz().if_(BlockType::Empty).i64_const(FALSE as i64).return_().end();
        self.member_header(code, wide);
        code.i64_load(self.memarg(TABLE.field_offset(TABLE_META))).return_().end();
        // The shape of a frozen table leaves the meta table to the shape that it was made from.
        self.member_header(code, wide);
        code.i64_load(self.memarg(SHAPE.field_offset(SHAPE_THAWED))).local_tee(self.result).i64_const(0).i64_ne().if_(BlockType::Empty);
        code.local_get(self.result).local_set(wide).end();
        self.member_header(code, wide);
        code.i64_load(self.memarg(SHAPE.field_offset(SHAPE_META)));
    }

    /// Emits the body of [`Helper::SetTableMeta`]. The runtime sets the meta table of a compact table, which is in its shape, and of a table with rules.
    fn set_table_meta(&self, code: &mut InstructionSink<'_>, wide: u32) {
        let (table, meta, holder) = (0, 1, self.scratch);
        code.block(BlockType::Empty);
        self.is_object(code, table, TABLE);
        code.i32_eqz().br_if(0);
        code.local_get(meta).i64_const(FALSE as i64).i64_ne().if_(BlockType::Empty);
        self.is_object(code, meta, TABLE);
        self.is_object(code, meta, TABLE_RECORD);
        code.i32_or().i32_eqz().br_if(1).end();
        self.header(code, table);
        code.local_tee(holder).i64_load(self.memarg(TABLE.field_offset(TABLE_SHAPE))).local_tee(wide).i64_eqz().if_(BlockType::Empty);
        self.has_rules(code, holder);
        code.br_if(1).else_();
        self.member_header(code, wide);
        code.i64_load(self.memarg(SHAPE.field_offset(SHAPE_THAWED))).i64_const(0).i64_ne().br_if(1);
        self.member_header(code, wide);
        code.local_set(holder);
        self.has_rules(code, holder);
        code.br_if(1);
        self.header(code, table);
        code.local_set(holder).end();
        code.local_get(holder).local_get(meta).i64_store(self.memarg(TABLE.field_offset(TABLE_META)));
        self.write_barrier(code, table, Slot::Field(TABLE, TABLE_META), meta, None);
        code.i64_const(VOID).return_().end().i64_const(BROKEN as i64);
    }

    /// Pushes 1 if the header at the address in local `holder`, of a table or a shape, has any of the bits for its rules, else 0.
    fn has_rules(&self, code: &mut InstructionSink<'_>, holder: u32) {
        code.local_get(holder).i64_load(self.memarg(0)).i64_const((HEADER_BITS_MASK << HEADER_BITS_SHIFT) as i64).i64_and().i64_const(0).i64_ne();
    }

    /// Adds the key of the cell with the value in local 2, if the cell names the shape that the table gets by that: the shape's parent is the table's shape.
    /// The header of the table is at `scratch`, and its shape word is in `wide`. It returns `Value::VOID`, or it branches to `slow` with nothing
    /// changed.
    fn add_field(&self, code: &mut InstructionSink<'_>, cell: HintCell, search: Search, wide: u32, slow: u32) {
        let value = 2;
        let (table, shape, entries) = (search.values, search.keys, search.mask);
        let (shape_index, entries_index, owner, stored) = (search.first, search.word, search.tag, search.count);
        code.local_get(self.scratch).local_set(table);
        let at = cell.push(code);
        code.i64_load(self.memarg(at + HINT_CELL_SHAPE)).local_tee(shape_index).global_get(self.hint_epoch).i64_load(self.memarg(0)).i64_xor();
        code.i64_const(i64::from(HINT_EPOCH_SHIFT)).i64_shr_u().i64_const(0).i64_ne().br_if(slow);
        code.local_get(shape_index).i32_wrap_i64().i32_eqz().br_if(slow);
        self.member_header(code, shape_index);
        code.local_tee(shape).i64_load(self.memarg(SHAPE.field_offset(SHAPE_PARENT))).local_get(wide).i64_ne().br_if(slow);
        // A frozen shape and one with rules have the parent of the plain shape. So has a table type, which has a rule.
        code.local_get(shape).i64_load(self.memarg(SHAPE.field_offset(SHAPE_THAWED)));
        code.local_get(shape).i64_load(self.memarg(SHAPE.field_offset(SHAPE_PLAIN))).i64_or().i64_const(0).i64_ne().br_if(slow);
        self.has_rules(code, shape);
        code.br_if(slow);
        // The key is the last one of the shape.
        self.cell_position(code, cell);
        code.i32_const(1).i32_add().i64_extend_i32_u().local_get(shape).i64_load(self.memarg(SHAPE.field_offset(SHAPE_COUNT))).i64_ne().br_if(slow);

        code.local_get(table).i64_load(self.memarg(TABLE.field_offset(TABLE_PAIRS))).local_tee(entries_index).i64_eqz().if_(BlockType::Empty);
        self.first_entries(code, search, slow + 1);
        code.end();
        self.member_header(code, entries_index);
        code.local_tee(entries);
        Self::item_count(code, self.memarg(0));
        self.cell_position(code, cell);
        code.i32_le_u().br_if(slow);
        code.local_get(entries);
        self.cell_position(code, cell);
        code.i32_const(3).i32_shl().i32_add().local_get(value).i64_store(self.memarg(TABLE_ENTRIES.items_offset()));
        self.cell_position(code, cell);
        code.i32_const(1 + TABLE_ENTRIES.fields as i32).i32_add().i64_extend_i32_u().local_set(stored);
        self.entries_reference(code, entries_index, owner);
        self.write_barrier(code, owner, Slot::Offset(stored), value, None);

        code.local_get(table).local_get(shape_index).i64_const(i64::from(u32::MAX)).i64_and().i64_store(self.memarg(TABLE.field_offset(TABLE_SHAPE)));
        code.local_get(table).local_get(table).i64_load(self.memarg(0)).i64_const(1 << LENGTH_SHIFT).i64_add().i64_store(self.memarg(0));
        self.table_reference(code, table, owner);
        code.local_get(shape_index).i64_const(i64::from(INDEX_SHIFT)).i64_shl().i64_const(SHAPE.reference_bits() as i64).i64_or().local_set(stored);
        self.write_barrier(code, owner, Slot::Field(TABLE, TABLE_SHAPE), stored, None);
        code.i64_const(VOID).return_();
    }

    /// Allocates the entries array of the table whose header is at `search.values`, which has none, and sets `search.word` to its word index. It branches
    /// to `slow` with nothing changed if there is no room.
    fn first_entries(&self, code: &mut InstructionSink<'_>, search: Search, slow: u32) {
        code.block(BlockType::Empty).block(BlockType::Empty);
        self.bump(code, TABLE_ENTRIES, TABLE_SHAPED_ROOM as u32);
        code.local_set(search.count);
        for item in 0..TABLE_SHAPED_ROOM as u32 {
            code.local_get(self.scratch).i64_const(BROKEN as i64).i64_store(self.memarg(TABLE_ENTRIES.items_offset() + item * 8));
        }
        code.br(1).end().br(slow + 1).end();
        code.local_get(search.values).local_get(search.count).i64_const(i64::from(INDEX_SHIFT)).i64_shr_u().local_tee(search.word);
        code.i64_store(self.memarg(TABLE.field_offset(TABLE_PAIRS)));
        self.table_reference(code, search.values, search.tag);
        self.write_barrier(code, search.tag, Slot::Field(TABLE, TABLE_PAIRS), search.count, None);
    }

    /// Sets the local `into` to a reference to the table whose header is at the address in local `header`.
    fn table_reference(&self, code: &mut InstructionSink<'_>, header: u32, into: u32) {
        code.local_get(header).global_get(self.heap_base).i32_sub().i32_const(3).i32_shr_u().i64_extend_i32_u();
        code.i64_const(i64::from(INDEX_SHIFT)).i64_shl().i64_const(TABLE.reference_bits() as i64).i64_or().local_set(into);
    }

    /// Emits the body of [`Helper::Same`].
    fn same(&self, code: &mut InstructionSink<'_>) {
        let (first, second) = (0, 1);
        code.local_get(first).local_get(second).i64_eq().if_(BlockType::Empty).i64_const(TRUE).return_().end();
        // A value that is neither an object nor a flonum equals only itself. So does a symbol. All NaNs are equal, in several words.
        for value in [first, second] {
            code.local_get(value).i64_const(TAG_MASK as i64).i64_and().i64_const(OBJECT_TAG as i64).i64_ne();
            code.local_get(value).i64_const(FLONUM_MASK as i64).i64_and().i64_const(FLONUM_MASK as i64).i64_ne().i32_and();
            self.is_object(code, value, SYMBOL);
            code.i32_or().if_(BlockType::Empty).i64_const(FALSE as i64).return_().end();
        }
        // Strings of this type are interned, so two of them have different characters.
        self.is_object(code, first, FLAT_STRING);
        self.is_object(code, second, FLAT_STRING);
        code.i32_and().if_(BlockType::Empty).i64_const(FALSE as i64).return_().end();
        code.i64_const(BROKEN as i64);
    }

    /// Emits the body of [`Helper::SameString`].
    fn same_string(&self, code: &mut InstructionSink<'_>) {
        let (first, second) = (0, 1);
        code.block(BlockType::Empty);
        for value in [first, second] {
            self.is_object(code, value, FLAT_STRING);
            code.local_get(value).i64_const(TAG_MASK as i64).i64_and().i64_const(INLINE_STRING_TAG as i64).i64_eq();
            code.i32_or().i32_eqz().br_if(0);
        }
        // Strings of both forms are interned, so the same characters are the same word.
        code.i64_const(TRUE).i64_const(FALSE as i64).local_get(first).local_get(second).i64_eq().select().return_();
        code.end().i64_const(BROKEN as i64);
    }

    /// Emits the body of [`Helper::StringLength`].
    fn string_length(&self, code: &mut InstructionSink<'_>) {
        let string = 0;
        self.is_object(code, string, FLAT_STRING);
        code.if_(BlockType::Empty);
        self.header(code, string);
        code.i64_load(self.memarg(FLAT_STRING.field_offset(FLAT_STRING_CHARS)));
        code.i64_const((1 << FLAT_CHARS_BITS) - 1).i64_and().i64_const(1).i64_shl().return_();
        code.end();
        code.block(BlockType::Empty);
        self.is_object(code, string, EXTERN_STRING);
        code.if_(BlockType::Empty);
        self.header(code, string);
        code.i64_load(self.memarg(EXTERN_STRING.field_offset(EXTERN_STRING_HASH)));
        // The field holds one more than the count, or 0 before the characters are counted.
        code.i64_const((1 << EXTERN_COUNTED_BITS) - 1).i64_and().local_tee(self.result).i64_eqz().br_if(1);
        code.local_get(self.result).i64_const(1).i64_sub().i64_const(1).i64_shl().return_();
        code.end();
        self.is_ascii_inline(code, string);
        code.i32_eqz().br_if(0);
        Self::inline_length(code, string);
        code.i64_const(1).i64_shl().return_();
        code.end().i64_const(BROKEN as i64);
    }

    /// Emits the body of [`Helper::StringRef`].
    fn string_ref(&self, code: &mut InstructionSink<'_>, bytes: u32, wide: u32) {
        let (string, position) = (0, 1);
        let (holder, at) = (self.scratch, self.result);
        code.block(BlockType::Empty);
        self.is_object(code, string, FLAT_STRING);
        code.i32_eqz().if_(BlockType::Empty);
        // An inline string keeps no hash to compare a cursor's with. Here a branch to 1 takes the slow path.
        self.is_ascii_inline(code, string);
        code.i32_eqz().br_if(1);
        code.local_get(position).i64_const(FIXNUM_MASK as i64).i64_and().i32_wrap_i64().br_if(1);
        code.local_get(position).i64_const(1).i64_shr_u().local_tee(at);
        Self::inline_length(code, string);
        code.i64_ge_u().br_if(1);
        code.local_get(string).local_get(at).i64_const(3).i64_shl().i64_const(i64::from(INLINE_BYTES_SHIFT)).i64_add().i64_shr_u();
        code.i64_const(0xFF).i64_and();
        Self::character(code);
        code.return_().end();

        self.header(code, string);
        code.local_tee(holder).i64_load(self.memarg(FLAT_STRING.field_offset(FLAT_STRING_CHARS))).local_set(wide);
        code.local_get(holder);
        Self::item_count(code, self.memarg(0));
        code.i32_const(3).i32_shl();
        code.local_get(wide).i64_const(i64::from(FLAT_UNUSED_SHIFT)).i64_shr_u().i32_wrap_i64().i32_const(7).i32_and().i32_sub().local_set(bytes);
        code.local_get(position).i64_const(FIXNUM_MASK as i64).i64_and().i64_eqz().if_(BlockType::Empty);
        // An index is a byte offset if every character has one byte.
        code.local_get(wide).i32_wrap_i64().i32_const((1 << FLAT_CHARS_BITS) - 1).i32_and().local_get(bytes).i32_ne().br_if(1);
        code.local_get(position).i64_const(1).i64_shr_u().local_set(at);
        code.else_();
        code.local_get(position).i32_wrap_i64().i32_const(TAG_MASK as i32).i32_and().i32_const(CURSOR_TAG as i32).i32_ne().br_if(1);
        // The cursor was made for this text if both have its hash. A string that has none yet has 0, which is no text's hash.
        code.local_get(position).local_get(wide).i64_xor().i64_const(i64::from(CURSOR_TEXT_SHIFT)).i64_shr_u().i64_const(0).i64_ne().br_if(1);
        code.local_get(position).i32_wrap_i64().i32_const(CURSOR_OFFSET_SHIFT as i32).i32_shr_u().i64_extend_i32_u().local_set(at);
        code.end();
        code.local_get(at).local_get(bytes).i64_extend_i32_u().i64_ge_u().br_if(0);
        code.local_get(holder).local_get(at).i32_wrap_i64().i32_add();
        code.i64_load8_u(MemArg { align: 0, ..self.memarg(FLAT_STRING.items_offset()) }).local_tee(at);
        // An ASCII byte is a whole character wherever it stands.
        code.i64_const(0x80).i64_ge_u().br_if(0);
        code.local_get(at);
        Self::character(code);
        code.return_().end().i64_const(BROKEN as i64);
    }

    /// Emits the body of [`Helper::CursorAfter`].
    fn cursor_after(&self, code: &mut InstructionSink<'_>, wide: u32) {
        let (cursor, character) = (0, 1);
        let point = self.result;
        code.block(BlockType::Empty);
        code.local_get(cursor).i32_wrap_i64().i32_const(TAG_MASK as i32).i32_and().i32_const(CURSOR_TAG as i32).i32_ne().br_if(0);
        code.local_get(character).i64_const((CHAR_BIT | 0xFFFF_FFFF) as i64).i64_and().i64_const(CHAR as i64).i64_ne().br_if(0);
        code.local_get(character).i64_const(CHAR as i64).i64_sub().i64_const(i64::from(CONSTANT_SHIFT)).i64_shr_u().local_set(point);
        // The bytes of a character in UTF-8.
        code.i32_const(1);
        for first in [0x80, 0x800, 0x1_0000] {
            code.local_get(point).i64_const(first).i64_ge_u().i32_add();
        }
        code.i64_extend_i32_u().i64_const(i64::from(CURSOR_OFFSET_SHIFT)).i64_shl().local_get(cursor).i64_add().local_tee(wide);
        // An offset that overflows changes the hash.
        code.local_get(cursor).i64_xor().i64_const(i64::from(CURSOR_TEXT_SHIFT)).i64_shr_u().i64_const(0).i64_ne().br_if(0);
        code.local_get(wide).return_();
        code.end().i64_const(BROKEN as i64);
    }

    /// Pushes 1 if `value` is an inline string of ASCII characters, else 0.
    fn is_ascii_inline(&self, code: &mut InstructionSink<'_>, value: u32) {
        code.local_get(value).i64_const((INLINE_NOT_ASCII | TAG_MASK) as i64).i64_and().i64_const(INLINE_STRING_TAG as i64).i64_eq();
    }

    /// Pushes the number of bytes of the inline string `value` as an `i64`.
    fn inline_length(code: &mut InstructionSink<'_>, value: u32) {
        code.local_get(value).i64_const(i64::from(INLINE_LEN_SHIFT)).i64_shr_u().i64_const(0xF).i64_and();
    }

    /// Replaces the code point on the stack, an `i64`, with its character.
    fn character(code: &mut InstructionSink<'_>) {
        code.i64_const(i64::from(CONSTANT_SHIFT)).i64_shl().i64_const(CHAR as i64).i64_or();
    }

    /// Pushes 1 if both values are string cursors, else 0.
    pub fn are_cursors(&self, code: &mut InstructionSink<'_>, first: u32, second: u32) {
        code.local_get(first).i64_const(CURSOR_TAG as i64).i64_xor();
        code.local_get(second).i64_const(CURSOR_TAG as i64).i64_xor().i64_or();
        code.i64_const(TAG_MASK as i64).i64_and().i64_eqz();
    }

    /// Emits the body of [`Helper::Float`].
    fn float_operation(&self, code: &mut InstructionSink<'_>, op: FloatOp, wide: u32) {
        let (first, second) = (0, 1);
        code.block(BlockType::Empty);
        // Two exact integers are here because their result is no fixnum.
        code.local_get(first).local_get(second).i64_or().i64_const(FIXNUM_MASK as i64).i64_and().i64_eqz().br_if(0);
        self.push_float(code, first, op);
        self.push_float(code, second, op);
        op.emit(code);
        if matches!(op, FloatOp::Max | FloatOp::Min) {
            // Neither is a NaN, and the first of two equal numbers counts.
            code.i64_reinterpret_f64().local_set(wide).i64_reinterpret_f64().local_set(self.result);
            for bits in [wide, self.result, wide, self.result] {
                code.local_get(bits).f64_reinterpret_i64();
            }
            if op == FloatOp::Max {
                code.f64_gt();
            } else {
                code.f64_lt();
            }
            code.select();
            self.return_float(code);
        } else if op.is_comparison() {
            code.if_(BlockType::Empty).i64_const(TRUE).return_().end();
            code.i64_const(FALSE as i64).return_();
        } else {
            self.return_float(code);
        }
        code.end().i64_const(BROKEN as i64);
    }

    /// Pushes the number in local `value` as an `f64`, for one operand of `op`. It is emitted directly inside a block, which it
    /// leaves if the runtime must compute the result: for a value that is neither a fixnum nor a flonum in the word itself, for an
    /// infinity or a NaN, and where an exact integer follows other rules than its `f64`.
    fn push_float(&self, code: &mut InstructionSink<'_>, value: u32, op: FloatOp) {
        code.local_get(value).i64_const(FLONUM_MASK as i64).i64_and().i64_const(FLONUM_MASK as i64).i64_eq();
        code.if_(BlockType::Result(ValType::F64));
        self.unpack_flonum(code, value, 1);
        code.else_();
        code.local_get(value).i64_const(FIXNUM_MASK as i64).i64_and().i32_wrap_i64().br_if(1);
        if matches!(op, FloatOp::Mul | FloatOp::Div) {
            // The product with exact 0 is exact, and so is exact 0 divided by a flonum. A division by exact 0 is an error.
            code.local_get(value).i64_eqz().br_if(1);
        }
        if op.is_comparison() || matches!(op, FloatOp::Max | FloatOp::Min) {
            // Comparisons are exact, so the integer must be one that an `f64` holds exactly.
            code.local_get(value).i64_const(1).i64_shr_s().i64_const(EXACT_INTEGERS).i64_add();
            code.i64_const(2 * EXACT_INTEGERS).i64_gt_u().br_if(1);
        }
        code.local_get(value).i64_const(1).i64_shr_s().f64_convert_i64_s();
        code.end();
    }

    /// Pushes whether the values in `locals` are all flonums in the word itself, as an `i32`.
    pub fn are_flonums(&self, code: &mut InstructionSink<'_>, locals: &[u32]) {
        code.i64_const(FLONUM_MASK as i64);
        for local in locals {
            code.local_get(*local).i64_and();
        }
        code.i64_const(FLONUM_MASK as i64).i64_eq();
    }

    /// Pushes the `f64` of the flonum in local `value`, which must be in the word itself. Branches to the label `leave` for an infinity or a NaN.
    pub fn unpack_flonum(&self, code: &mut InstructionSink<'_>, value: u32, leave: u32) {
        Self::special_distance(code, value);
        code.i64_const(LAST_SPECIAL).i64_le_u().if_(BlockType::Result(ValType::F64));
        Self::special_distance(code, value);
        // The first two special doubles are 0.0 and -0.0, whose words differ by the step, a single bit.
        code.i64_const(FLONUM_SPECIAL_STEP as i64).i64_gt_u().br_if(leave + 1);
        Self::special_distance(code, value);
        code.i64_const(i64::from(FLONUM_SPECIAL_STEP.leading_zeros())).i64_shl().f64_reinterpret_i64();
        code.else_();
        Self::unrotate(code, value);
        code.end();
    }

    /// Replaces the `f64` on the Wasm stack by its flonum. Branches to the label `leave` if that does not fit in a word, and for an infinity or a NaN.
    pub fn pack_flonum(&self, code: &mut InstructionSink<'_>, leave: u32) {
        let bits = self.result;
        code.i64_reinterpret_f64().local_tee(bits);
        // See `return_float`.
        code.i64_const(60).i64_shr_u().i64_const(0b111).i64_and().i64_const(0b011).i64_sub().i64_const(2).i64_lt_u();
        code.if_(BlockType::Result(ValType::I64));
        code.local_get(bits).i64_const(i64::from(FLONUM_ROTATE)).i64_rotl().i64_const(FLONUM_MASK as i64).i64_or().local_tee(bits);
        code.i64_const(FLONUM_SPECIAL_BASE as i64).i64_sub().i64_const(LAST_SPECIAL).i64_le_u().br_if(leave + 1);
        code.local_get(bits).else_();
        code.local_get(bits).i64_const(1).i64_shl().i64_const(0).i64_ne().br_if(leave + 1);
        code.local_get(bits).i64_const(i64::from(FLONUM_SPECIAL_STEP.leading_zeros())).i64_shr_u();
        code.i64_const(FLONUM_SPECIAL_BASE as i64).i64_add().end();
    }

    /// Pushes whether the word of the `f64` in local `float` is its bits rotated, as an `i32`. For the few other flonums that fit in a word it is `false` too.
    pub fn is_rotated(&self, code: &mut InstructionSink<'_>, float: u32) {
        // The exponent field without the lowest one, which the special doubles share.
        code.local_get(float).i64_reinterpret_f64().i64_const(52).i64_shr_u().i64_const(0x7FF).i64_and();
        code.i64_const(0x301).i64_sub().i64_const(0x1FF).i64_lt_u();
    }

    /// Puts the flonum in the `f64` local `float` into the local `word`, if that holds [`BROKEN`]. [`FastPaths::is_rotated`] must hold for it.
    pub fn settle_flonum(&self, code: &mut InstructionSink<'_>, word: u32, float: u32) {
        code.local_get(word).i64_const(BROKEN as i64).i64_eq().if_(BlockType::Empty);
        code.local_get(float).i64_reinterpret_f64().i64_const(i64::from(FLONUM_ROTATE)).i64_rotl().i64_const(FLONUM_MASK as i64).i64_or();
        code.local_set(word).end();
    }

    /// Pushes whether the value in local `value` is a flonum whose number is in the word itself, as an `i32`.
    pub fn is_word_flonum(&self, code: &mut InstructionSink<'_>, value: u32) {
        code.local_get(value).i64_const(FLONUM_MASK as i64).i64_and().i64_const(FLONUM_MASK as i64).i64_eq();
    }

    /// Pushes the `f64` of the flonum in local `value`. `unpack` is the module's function of [`FastPaths::unpack_function`], for the special doubles
    /// and the flonums that are objects.
    pub fn unbox_flonum(&self, code: &mut InstructionSink<'_>, value: u32, unpack: u32) {
        self.is_word_flonum(code, value);
        Self::special_distance(code, value);
        code.i64_const(LAST_SPECIAL).i64_gt_u().i32_and().if_(BlockType::Result(ValType::F64));
        Self::unrotate(code, value);
        code.else_().local_get(value).call(unpack).f64_reinterpret_i64().end();
    }

    /// Returns a function that takes any flonum and returns the bits of its double.
    pub fn unpack_function(&self) -> Function {
        let paths = FastPaths { scratch: 1, result: 2, ..*self };
        let mut function = Function::new([(1, ValType::I32), (1, ValType::I64)]);
        let mut code = function.instructions();
        paths.is_word_flonum(&mut code, 0);
        code.i32_eqz().if_(BlockType::Empty);
        paths.object_address(&mut code, 0);
        code.i64_load(paths.memarg(BOXED_FLONUM.field_offset(0))).return_().end();
        for (number, bits) in (0..).zip(FLONUM_SPECIALS) {
            Self::special_distance(&mut code, 0);
            code.i64_const(number * FLONUM_SPECIAL_STEP as i64).i64_eq().if_(BlockType::Empty);
            code.i64_const(bits as i64).return_().end();
        }
        Self::unrotate(&mut code, 0);
        code.i64_reinterpret_f64().end();
        function
    }

    /// Returns a function that takes the bits of a double and returns its flonum, or [`BROKEN`] if its word cannot hold it. An infinity or a NaN gives
    /// [`BROKEN`] too.
    pub fn pack_function(&self) -> Function {
        let paths = FastPaths { scratch: 1, result: 2, ..*self };
        let mut function = Function::new([(1, ValType::I32), (1, ValType::I64)]);
        let mut code = function.instructions();
        code.block(BlockType::Empty).local_get(0).f64_reinterpret_i64();
        paths.pack_flonum(&mut code, 0);
        code.return_().end();
        code.i64_const(BROKEN as i64).end();
        function
    }

    /// `gc_flonum`: pushes the flonum for the `f64` in local `float`, which can start a collection, or `ERROR_SENTINEL`.
    pub fn make_flonum(&self, code: &mut InstructionSink<'_>, float: u32) {
        code.local_get(float).call(self.function(Import::Flonum));
    }

    /// Pushes the `f64` whose rotated bits are the word in local `value`.
    fn unrotate(code: &mut InstructionSink<'_>, value: u32) {
        code.local_get(value).i64_const(!(FLONUM_MASK as i64)).i64_and();
        code.i64_const(2).local_get(value).i64_const(63).i64_shr_u().i64_sub().i64_or();
        code.i64_const(i64::from(FLONUM_ROTATE)).i64_rotr().f64_reinterpret_i64();
    }

    /// Pushes the distance of the word in local `value` from the word of 0.0, the first of the special doubles.
    fn special_distance(code: &mut InstructionSink<'_>, value: u32) {
        code.local_get(value).i64_const(FLONUM_SPECIAL_BASE as i64).i64_sub();
    }

    /// Returns the `f64` on the Wasm stack as a flonum. It is emitted directly inside a block, and goes on after its own code if the
    /// flonum does not fit in a word.
    fn return_float(&self, code: &mut InstructionSink<'_>) {
        let bits = self.result;
        code.i64_reinterpret_f64().local_tee(bits);
        // The top three bits of the exponent are `011` or `100` for the doubles whose word is their bits rotated.
        code.i64_const(60).i64_shr_u().i64_const(0b111).i64_and().i64_const(0b011).i64_sub().i64_const(2).i64_lt_u();
        code.if_(BlockType::Empty);
        code.local_get(bits).i64_const(i64::from(FLONUM_ROTATE)).i64_rotl().i64_const(FLONUM_MASK as i64).i64_or().local_tee(bits);
        // Six of them have the words of the special doubles, so they are boxed.
        code.i64_const(FLONUM_SPECIAL_BASE as i64).i64_sub().i64_const(LAST_SPECIAL).i64_le_u().br_if(1);
        code.local_get(bits).return_().end();
        // 0.0 and -0.0, as `push_float` reads them.
        code.local_get(bits).i64_const(1).i64_shl().i64_const(0).i64_ne().br_if(0);
        code.local_get(bits).i64_const(i64::from(FLONUM_SPECIAL_STEP.leading_zeros())).i64_shr_u();
        code.i64_const(FLONUM_SPECIAL_BASE as i64).i64_add().return_();
    }

    /// Begins a call that keeps the values in locals `kept`: passes them to `shared`, a [`Helper::Kept`], or stores them as
    /// [`FastPaths::keep`] does. The arguments follow, all of them `i64`s for a helper.
    fn begin_kept(&self, code: &mut InstructionSink<'_>, kept: &[u32], shared: Option<u32>) {
        if shared.is_none() {
            self.keep(code, kept);
            return;
        }
        for local in kept {
            code.local_get(*local);
        }
    }

    /// Makes the call of `import` that [`FastPaths::begin_kept`] began, and pushes its result.
    fn end_kept(&self, code: &mut InstructionSink<'_>, import: Import, kept: &[u32], shared: Option<u32>) {
        if let Some(shared) = shared {
            code.call(shared);
            return;
        }
        code.call(self.function(import));
        self.release(code, kept);
    }

    /// Opens a block that leaves an `i64` in `result`: stores the values in locals `kept` at `sp` and raises `sp` past them, so a
    /// collection in the call that follows keeps them. Compiled code holds values in Wasm locals, which no collection sees.
    /// Nothing moves inside a step, so the locals stay valid and are not read back. The call must leave its `i64` result,
    /// and [`FastPaths::release`] closes the block and pushes it. If the segment has no room and `gc_stack_grow` fails, the block leaves
    /// the sentinel, with its error, and the call is skipped. With no values it emits nothing.
    pub fn keep(&self, code: &mut InstructionSink<'_>, kept: &[u32]) {
        if kept.is_empty() {
            return;
        }
        code.block(BlockType::Empty);
        self.push(code, kept);
    }

    /// Stores the values in locals `values` at `sp` and raises `sp` past them, growing the segment first when it has no room.
    /// It is emitted directly inside a block that leaves an `i64` in `result`: if `gc_stack_grow` fails, that block leaves the sentinel,
    /// with its error. Afterwards `scratch` holds the address of the first value, read again after a growth moved the segment.
    /// With no values it only reads `sp` into `scratch`. Every call that passes values on the stack pushes them this way.
    pub fn push(&self, code: &mut InstructionSink<'_>, values: &[u32]) {
        code.global_get(self.window).i32_load(self.window_field(WINDOW_SP)).local_set(self.scratch);
        if values.is_empty() {
            return;
        }
        let bytes = (values.len() * 8) as i32;
        code.local_get(self.scratch).i32_const(bytes).i32_add().global_get(self.window).i32_load(self.window_field(WINDOW_END)).i32_gt_u();
        code.if_(BlockType::Empty);
        code.i32_const(values.len() as i32).call(self.function(Import::StackGrow)).i32_const(0).i32_lt_s().if_(BlockType::Empty);
        code.i64_const(ERROR_SENTINEL).local_set(self.result).br(2).end();
        code.global_get(self.window).i32_load(self.window_field(WINDOW_SP)).local_set(self.scratch);
        code.end();
        for (position, local) in (0..).zip(values) {
            code.local_get(self.scratch).local_get(*local).i64_store(self.memarg(position * 8));
        }
        code.global_get(self.window).local_get(self.scratch).i32_const(bytes).i32_add().i32_store(self.window_field(WINDOW_SP));
    }

    /// Lowers `sp` past the values that [`FastPaths::keep`] stored, closes its block and pushes the call's result.
    pub fn release(&self, code: &mut InstructionSink<'_>, kept: &[u32]) {
        if kept.is_empty() {
            return;
        }
        code.local_set(self.result);
        self.lower_past(code, kept);
        code.end().local_get(self.result);
    }

    /// Lowers `sp` by a slot for each of `kept`. The call may have moved the segment, so it starts from `sp` as it is now.
    fn lower_past(&self, code: &mut InstructionSink<'_>, kept: &[u32]) {
        if kept.is_empty() {
            return;
        }
        let bytes = (kept.len() * 8) as i32;
        code.global_get(self.window).global_get(self.window).i32_load(self.window_field(WINDOW_SP));
        code.i32_const(bytes).i32_sub().i32_store(self.window_field(WINDOW_SP));
    }

    /// `gc_table_get_hinted`: pushes the value of the key in local `key` in the table `table`, or the error sentinel. The
    /// cell is `cell` bytes past the address in global `cells` (see [`FastPaths::hint_cells`]); each read site has its own.
    /// It overwrites the scratch local.
    ///
    /// The table is a compact table that holds one value per key
    /// of its shape, or a table that holds them in its entries array. The read compares `key` with the cell's key, and
    /// the table's shape word, or 0 without a shape, joined with the epoch, with the cell's shape word. On a match it
    /// reads the value at the cell's position; without a shape it also compares the entry's key word with `key`. Anything else, an absent value included, calls
    /// `gc_table_get_hinted`, which reads the value as `gch_table_get` does and fills the cell. A collection that moves objects
    /// or frees a shape or a symbol changes the epoch, so no cell outlives the shape it names. See `docs/wasm-abi/layout-barrier-and-inline-reads.md`, section 4.12.
    ///
    /// A cell whose position is `HINT_ABSENT` remembers that the shape lacks `key`. The read then answers as `gch_table_get`
    /// does for an absent key, the error sentinel with `ERR_NOT_FOUND` in the last-error word.
    ///
    /// The slow path keeps the values in locals `kept` through a collection in the call. See [`FastPaths::keep`].
    ///
    /// The site itself reads only through `view`, the [view](FastPaths::view_table) of `table`, and only a key that is present. The `helpers` do the rest.
    #[allow(clippy::too_many_arguments)]
    pub fn table_ref_hinted(&self, code: &mut InstructionSink<'_>, table: u32, key: u32, cells: u32, cell: u32, view: TableView, kept: &[u32], helpers: TableHelpers) {
        code.block(BlockType::Empty);
        self.read_viewed(code, view, cells, cell);
        code.local_get(table).local_get(key).global_get(cells).i32_const(cell as i32).i32_add().i64_extend_i32_u();
        code.call(helpers.read).local_tee(self.result).i64_const(BROKEN as i64).i64_ne().br_if(0);
        self.begin_kept(code, kept, helpers.get);
        code.local_get(table).local_get(key).global_get(cells).i32_const(cell as i32).i32_add();
        if helpers.get.is_some() {
            code.i64_extend_i32_u();
        }
        self.end_kept(code, Import::TableGetHinted, kept, helpers.get);
        code.local_set(self.result).end().local_get(self.result);
    }

    /// Makes `view` the view of the value in local `table`: a compact table, or a table with a shape. The view of anything else fails.
    pub fn view_table(&self, code: &mut InstructionSink<'_>, table: u32, view: TableView) {
        self.forget_view(code, view);
        code.block(BlockType::Empty);
        self.is_object(code, table, TABLE_RECORD);
        code.if_(BlockType::Empty);
        self.header(code, table);
        code.local_tee(view.items).i64_load(self.memarg(TABLE_RECORD.field_offset(TABLE_RECORD_SHAPE))).local_tee(self.result).i64_eqz().br_if(1);
        code.local_get(table).local_set(view.owner);
        self.view_items(code, TABLE_RECORD, view);
        code.else_();
        self.is_object(code, table, TABLE);
        code.i32_eqz().br_if(1);
        self.header(code, table);
        code.local_tee(view.items).i64_load(self.memarg(TABLE.field_offset(TABLE_SHAPE))).local_tee(self.result).i64_eqz().br_if(1);
        code.local_get(view.items).i64_load(self.memarg(TABLE.field_offset(TABLE_PAIRS))).local_tee(view.owner).i64_eqz().br_if(1);
        self.member_header(code, view.owner);
        code.local_set(view.items);
        code.local_get(view.owner).i64_const(i64::from(INDEX_SHIFT)).i64_shl().i64_const(TABLE_ENTRIES.reference_bits() as i64).i64_or().local_set(view.owner);
        self.view_items(code, TABLE_ENTRIES, view);
        code.end();
        code.local_get(self.result).global_get(self.hint_epoch).i64_load(self.memarg(0)).i64_or().local_set(view.shape);
        code.end();
    }

    /// Sets the count of `view`, and its items from the header of the object of `layout` there.
    fn view_items(&self, code: &mut InstructionSink<'_>, layout: ObjectLayout, view: TableView) {
        code.local_get(view.items);
        Self::item_count(code, self.memarg(0));
        code.local_set(view.count);
        code.local_get(view.items).i32_const(layout.items_offset() as i32).i32_add().local_set(view.items);
    }

    /// Makes `view` fail until it is made again.
    pub fn forget_view(&self, code: &mut InstructionSink<'_>, view: TableView) {
        code.i64_const(NO_SHAPE).local_set(view.shape);
    }

    /// Leaves the address of the item in `scratch` that `view` has at the position of the cell. It branches to `slow` if the cell is for another shape, or the
    /// item is absent. A cell has only the key of its site, so the shape tells that the key is right too.
    fn viewed_item(&self, code: &mut InstructionSink<'_>, view: TableView, cells: u32, cell: u32, slow: u32) {
        let cell = HintCell::Global { cells, offset: cell };
        let at = cell.push(code);
        code.i64_load(self.memarg(at + HINT_CELL_SHAPE)).local_get(view.shape).i64_ne().br_if(slow);
        self.cell_position(code, cell);
        code.local_tee(self.scratch).local_get(view.count).i32_ge_u().br_if(slow);
        code.local_get(view.items).local_get(self.scratch).i32_const(3).i32_shl().i32_add();
    }

    /// Reads through `view` and leaves the block that it is emitted in, with the value in `result`. It goes on after its own code if it cannot.
    fn read_viewed(&self, code: &mut InstructionSink<'_>, view: TableView, cells: u32, cell: u32) {
        code.block(BlockType::Empty);
        self.viewed_item(code, view, cells, cell, 0);
        code.i64_load(self.memarg(0)).local_tee(self.result).i64_const(BROKEN as i64).i64_ne().br_if(1);
        code.end();
    }

    /// Writes the value in local `value` through `view` and applies the write barrier, whose [`Helper::WriteBarrier`] is `shared`. It opens a block, which
    /// it leaves if it cannot write.
    pub fn write_viewed(&self, code: &mut InstructionSink<'_>, view: TableView, cells: u32, cell: u32, value: u32, shared: Option<u32>) {
        code.block(BlockType::Empty);
        self.viewed_item(code, view, cells, cell, 0);
        code.local_tee(self.scratch).i64_load(self.memarg(0)).i64_const(BROKEN as i64).i64_eq().br_if(0);
        code.local_get(self.scratch).local_get(value).i64_store(self.memarg(0));
        code.block(BlockType::Empty);
        code.local_get(value).i32_wrap_i64().i32_const(TAG_MASK as i32).i32_and().i32_const(OBJECT_TAG as i32).i32_ne().br_if(0);
        code.local_get(self.scratch).global_get(self.heap_base).i32_sub().i32_const(3).i32_shr_u();
        Self::word_index(code, view.owner);
        code.i32_sub().i64_extend_i32_u().local_set(self.result);
        self.shared_barrier(code, view.owner, Slot::Offset(self.result), value, shared);
        code.end();
    }

    /// Reads any kind of table through the cell, without a call. It is emitted directly inside a block. With the answer in `result`
    /// it leaves that block, and it goes on after its own code if only `gc_table_get_hinted` can answer.
    fn read_any_table(&self, code: &mut InstructionSink<'_>, table: u32, key: u32, cell: HintCell, wide: u32) {
        let holder = self.scratch;
        code.block(BlockType::Empty);
        code.block(BlockType::Empty);
        code.block(BlockType::Empty);
        // Here a branch to 0 takes the compact path, to 1 the table path and to 2 the slow path.
        self.cell_key(code, cell);
        code.local_get(key).i64_ne().br_if(2);
        self.is_object(code, table, TABLE_RECORD);
        code.if_(BlockType::Empty);
        self.header(code, table);
        code.local_set(holder).br(1).end();
        self.is_object(code, table, TABLE);
        code.i32_eqz().br_if(2);
        self.header(code, table);
        code.local_set(holder).br(1);
        code.end();

        // The compact path: a record and its shape. Here a branch to 1 takes the slow path and to 2 ends.
        code.local_get(holder).i64_load(self.memarg(TABLE_RECORD.field_offset(TABLE_RECORD_SHAPE))).local_tee(wide).i64_eqz();
        code.if_(BlockType::Empty);
        self.grown(code, wide, 2);
        code.br(1).end();
        self.matches_cell(code, wide, cell);
        code.i32_eqz().br_if(1);
        self.cell_position(code, cell);
        code.local_get(holder);
        Self::item_count(code, self.memarg(0));
        code.i32_ge_u().if_(BlockType::Empty);
        self.absent(code, cell, 2);
        code.end();
        code.local_get(holder);
        self.cell_position(code, cell);
        code.i32_const(3).i32_shl().i32_add().i64_load(self.memarg(TABLE_RECORD.items_offset())).local_tee(wide);
        code.i64_const(BROKEN as i64).i64_eq().br_if(1);
        code.local_get(wide).local_set(self.result).br(2);
        code.end();

        // The table path: a table with or without a shape. Here a branch to 0 takes the slow path and to 1 ends.
        code.local_get(holder).i64_load(self.memarg(TABLE.field_offset(TABLE_SHAPE))).local_set(wide);
        self.matches_cell(code, wide, cell);
        code.i32_eqz().br_if(0);
        code.local_get(holder).i64_load(self.memarg(TABLE.field_offset(TABLE_PAIRS))).local_tee(wide).i64_eqz().br_if(0);
        self.member_header(code, wide);
        code.local_set(holder);
        // The low half of the cell's shape word is the shape's word index, or 0 for a table without a shape.
        let at = cell.push(code);
        code.i32_load(self.memarg32(at + HINT_CELL_SHAPE));
        code.if_(BlockType::Empty);
        // A table with a shape holds one value per key of the shape. Here a branch to 1 takes the slow path.
        self.cell_position(code, cell);
        code.local_get(holder);
        Self::item_count(code, self.memarg(0));
        code.i32_ge_u().if_(BlockType::Empty);
        self.absent(code, cell, 2);
        code.end();
        code.local_get(holder);
        self.cell_position(code, cell);
        code.i32_const(3).i32_shl().i32_add().i64_load(self.memarg(TABLE_ENTRIES.items_offset())).local_tee(wide);
        code.i64_const(BROKEN as i64).i64_eq().br_if(1);
        code.local_get(wide).local_set(self.result).br(2);
        code.else_();
        // A table without a shape holds `(key, value)` pairs: the pair's key must be `key`.
        self.cell_position(code, cell);
        code.i32_const(1).i32_shl().i32_const(1).i32_add().local_get(holder);
        Self::item_count(code, self.memarg(0));
        code.i32_ge_u().br_if(1);
        code.local_get(holder);
        self.cell_position(code, cell);
        code.i32_const(4).i32_shl().i32_add().local_tee(holder).i64_load(self.memarg(TABLE_ENTRIES.items_offset()));
        code.local_get(key).i64_ne().br_if(1);
        code.local_get(holder).i64_load(self.memarg(TABLE_ENTRIES.items_offset() + 8)).local_tee(wide);
        code.i64_const(BROKEN as i64).i64_eq().br_if(1);
        code.local_get(wide).local_set(self.result).br(2);
        code.end();
        code.end();
    }

    /// Moves `scratch` from the header of a compact table that grew past its shape to the header of the table it grew into. It branches to `slow` if
    /// there is none.
    fn grown(&self, code: &mut InstructionSink<'_>, wide: u32, slow: u32) {
        code.local_get(self.scratch).i64_load(self.memarg(TABLE_RECORD.field_offset(TABLE_RECORD_OWN))).local_tee(wide).i64_eqz().br_if(slow);
        self.member_header(code, wide);
        code.local_set(self.scratch);
    }

    /// Answers an absent key for [`FastPaths::table_ref_hinted`] if the cell remembers its key as absent, by
    /// a branch to `slow + 1` with the error sentinel. Otherwise it branches to `slow`, the slow path.
    fn absent(&self, code: &mut InstructionSink<'_>, cell: HintCell, slow: u32) {
        self.cell_position(code, cell);
        code.i32_const(HINT_ABSENT as i32).i32_ne().br_if(slow);
        code.global_get(self.last_error).i32_const(ERR_NOT_FOUND).i32_store(self.memarg32(0));
        code.i64_const(ERROR_SENTINEL).local_set(self.result).br(slow + 1);
    }

    /// Pushes the byte address of the header of the object whose word index is in the `i64` local `member`, as a field
    /// that refers to an object holds it, masked as the collector masks it.
    fn member_header(&self, code: &mut InstructionSink<'_>, member: u32) {
        code.local_get(member)
            .i32_wrap_i64()
            .i32_const(3)
            .i32_shl()
            .i32_const((INDEX_MASK << 3) as i32)
            .i32_and()
            .global_get(self.heap_base)
            .i32_add();
    }

    /// Pushes 1 if the shape word in the `i64` local `shape`, joined with the epoch, is the cell's shape word, else 0.
    fn matches_cell(&self, code: &mut InstructionSink<'_>, shape: u32, cell: HintCell) {
        code.local_get(shape).global_get(self.hint_epoch).i64_load(self.memarg(0)).i64_or();
        let at = cell.push(code);
        code.i64_load(self.memarg(at + HINT_CELL_SHAPE)).i64_eq();
    }

    /// Pushes the key of the cell.
    fn cell_key(&self, code: &mut InstructionSink<'_>, cell: HintCell) {
        let at = cell.push(code);
        code.i64_load(self.memarg(at + HINT_CELL_KEY));
    }

    /// Pushes the position of the cell as an `i32`.
    fn cell_position(&self, code: &mut InstructionSink<'_>, cell: HintCell) {
        let at = cell.push(code);
        code.i32_load(self.memarg32(at + HINT_CELL_POSITION));
    }

    /// Returns the `MemArg` of an `i32` at byte `offset`.
    fn memarg32(&self, offset: u32) -> MemArg {
        MemArg { offset: u64::from(offset), align: 2, target: MemArgTarget::Memory(self.memory), ordering: None }
    }

    /// `gc_cons`: allocates a pair `(head . tail)` inline via bump allocation, or calls `gc_cons` when the collector is
    /// marking or the active hole is full. Overwrites `self.scratch`. The call keeps the values in locals `kept`; see
    /// [`FastPaths::keep`]. `shared` is the module's [`Helper::Kept`] of [`Import::Cons`], which makes the call.
    pub fn cons(&self, code: &mut InstructionSink<'_>, head: u32, tail: u32, kept: &[u32], shared: Option<u32>) {
        self.alloc_object(
            code,
            PAIR,
            0,
            |code| {
                code.local_get(self.scratch).local_get(head).i64_store(self.memarg(PAIR.field_offset(PAIR_HEAD)));
                code.local_get(self.scratch).local_get(tail).i64_store(self.memarg(PAIR.field_offset(PAIR_TAIL)));
                // Compute proper-list length: 1 for `()`, `tail.length + 1` for a proper-list pair, else 0. It takes the upper
                // half of the header.
                let length = self.result;
                code.i64_const(1).local_set(length);
                code.local_get(tail).i64_const(NULL).i64_ne().if_(BlockType::Empty);
                code.i64_const(0).local_set(length);
                self.is_object(code, tail, PAIR);
                code.if_(BlockType::Empty);
                self.header(code, tail);
                code.i64_load32_u(self.memarg32(LENGTH_SHIFT / 8)).local_tee(length);
                code.i64_const(1).i64_add().i64_const(0).local_get(length).i64_const(0).i64_ne().select().local_set(length);
                code.end().end();
                code.local_get(self.scratch).local_get(length).i64_store32(self.memarg32(LENGTH_SHIFT / 8));
            },
            |code| {
                self.begin_kept(code, kept, shared);
                code.local_get(head).local_get(tail);
                self.end_kept(code, Import::Cons, kept, shared);
            },
        );
    }

    /// `gc_make_box`: allocates a mutable box holding `value` inline via bump allocation, or calls `gc_make_box`, which
    /// keeps the values in locals `kept`. Overwrites `self.scratch`.
    pub fn make_box(&self, code: &mut InstructionSink<'_>, value: u32, kept: &[u32]) {
        self.alloc_object(
            code,
            BOX,
            0,
            |code| {
                code.local_get(self.scratch).local_get(value).i64_store(self.memarg(BOX.field_offset(BOX_VALUE)));
            },
            |code| {
                self.keep(code, kept);
                code.local_get(value).call(self.function(Import::MakeBox));
                self.release(code, kept);
            },
        );
    }

    /// `gcc_make_winder`: allocates a `WasmWinder` inline via bump allocation, or calls `gcc_make_winder`.
    /// When `parent` is `None`, stores `()` (`Value::NULL`) as the parent. Overwrites `self.scratch`. The call keeps the
    /// values in locals `kept`.
    pub fn make_winder(&self, code: &mut InstructionSink<'_>, before: u32, after: u32, parent: Option<u32>, kept: &[u32]) {
        self.alloc_object(
            code,
            WASM_WINDER,
            0,
            |code| {
                code.local_get(self.scratch).local_get(before).i64_store(self.memarg(WASM_WINDER.field_offset(WASM_WINDER_BEFORE)));
                code.local_get(self.scratch).local_get(after).i64_store(self.memarg(WASM_WINDER.field_offset(WASM_WINDER_AFTER)));
                code.local_get(self.scratch);
                match parent {
                    Some(local) => {
                        code.local_get(local);
                    }
                    None => {
                        code.i64_const(NULL);
                    }
                }
                code.i64_store(self.memarg(WASM_WINDER.field_offset(WASM_WINDER_PARENT)));
            },
            |code| {
                self.keep(code, kept);
                code.local_get(before).local_get(after);
                match parent {
                    Some(local) => {
                        code.local_get(local);
                    }
                    None => {
                        code.i64_const(NULL);
                    }
                }
                code.call(self.function(Import::MakeWinder));
                self.release(code, kept);
            },
        );
    }

    /// `gcc_make_closure`: allocates a `WasmClosure` with `upvalues` slots initialized to `()` inline when
    /// `upvalues <= MAX_INLINE_UPVALUES`, or calls `gcc_make_closure`. `emit_func_idx` must push the `i32` funcref
    /// table index without modifying `self.scratch`. Overwrites `self.scratch`. The call keeps the values in locals `kept`.
    /// `shared` is the module's [`Helper::Kept`] of [`Import::MakeClosure`], which makes the call after an inline allocation that
    /// found no room.
    pub fn make_closure(
        &self,
        code: &mut InstructionSink<'_>,
        emit_func_idx: impl Fn(&mut InstructionSink<'_>),
        arity: u32,
        upvalues: u32,
        kept: &[u32],
        shared: Option<u32>,
    ) {
        if upvalues > MAX_INLINE_UPVALUES {
            self.keep(code, kept);
            emit_func_idx(code);
            code.i32_const(arity as i32).i32_const(upvalues as i32).call(self.function(Import::MakeClosure));
            self.release(code, kept);
            return;
        }
        self.alloc_object(
            code,
            WASM_CLOSURE,
            upvalues,
            |code| {
                code.local_get(self.scratch);
                emit_func_idx(code);
                code.i64_extend_i32_u().i64_store(self.memarg(WASM_CLOSURE.field_offset(WASM_CLOSURE_FUNC)));
                code.local_get(self.scratch)
                    .i64_const(i64::from(arity))
                    .i64_store(self.memarg(WASM_CLOSURE.field_offset(WASM_CLOSURE_ARITY)));
                for index in 0..upvalues {
                    code.local_get(self.scratch)
                        .i64_const(NULL)
                        .i64_store(self.memarg(WASM_CLOSURE.items_offset() + index * 8));
                }
            },
            |code| {
                self.begin_kept(code, kept, shared);
                emit_func_idx(code);
                if shared.is_some() {
                    code.i64_extend_i32_u().i64_const(i64::from(arity)).i64_const(i64::from(upvalues));
                } else {
                    code.i32_const(arity as i32).i32_const(upvalues as i32);
                }
                self.end_kept(code, Import::MakeClosure, kept, shared);
            },
        );
    }

    /// Allocates a mutable vector of the values in locals `items` inline, or calls `function`, the import of the intrinsic that makes the same vector,
    /// for more than [`MAX_INLINE_ITEMS`]. Overwrites `self.scratch`. The call keeps the values in locals `kept`. `shared` is that of
    /// [`FastPaths::intrinsic_call`].
    pub fn make_vector(&self, code: &mut InstructionSink<'_>, function: u32, items: &[u32], kept: &[u32], shared: Option<u32>) {
        if items.len() > MAX_INLINE_ITEMS {
            self.intrinsic_call(code, function, items, kept, shared);
            return;
        }
        self.alloc_object(
            code,
            VECTOR,
            items.len() as u32,
            |code| self.fill_items(code, VECTOR, items),
            |code| self.intrinsic_call(code, function, items, kept, shared),
        );
    }

    /// Allocates a compact table of the shape in the first of the locals `args`, with the values in the others in the order of its keys.
    /// The caller has checked that the first is a shape with that many keys. Calls `function`, the import of the intrinsic that does the
    /// same, for more than [`MAX_INLINE_ITEMS`] keys and when there is no room. Overwrites `self.scratch`. `kept` and `shared` are those of
    /// [`FastPaths::make_vector`].
    pub fn make_shaped_table(&self, code: &mut InstructionSink<'_>, function: u32, args: &[u32], kept: &[u32], shared: Option<u32>) {
        let (shape, values) = match args {
            [shape, values @ ..] if values.len() <= MAX_INLINE_ITEMS => (*shape, values),
            _ => {
                self.intrinsic_call(code, function, args, kept, shared);
                return;
            }
        };
        code.block(BlockType::Empty).block(BlockType::Empty);
        // The header bits hold the number of keys that are present: all of them.
        self.bump_with(code, TABLE_RECORD, values.len() as u32, values.len() as u64);
        code.local_get(self.scratch).local_get(shape).i64_const(i64::from(INDEX_SHIFT)).i64_shr_u();
        code.i64_store(self.memarg(TABLE_RECORD.field_offset(TABLE_RECORD_SHAPE)));
        code.local_get(self.scratch).i64_const(0).i64_store(self.memarg(TABLE_RECORD.field_offset(TABLE_RECORD_OWN)));
        self.fill_items(code, TABLE_RECORD, values);
        code.local_set(self.result).br(1).end();
        self.intrinsic_call(code, function, args, kept, shared);
        code.local_set(self.result).end().local_get(self.result);
    }

    /// Allocates a table without keys whose shape is the root shape, which is in local `shape`. The caller has checked that. The rest is as in
    /// [`FastPaths::make_shaped_table`].
    pub fn make_empty_table(&self, code: &mut InstructionSink<'_>, function: u32, shape: u32, kept: &[u32], shared: Option<u32>) {
        code.block(BlockType::Empty).block(BlockType::Empty);
        self.bump(code, TABLE, 0);
        for field in 0..TABLE.fields as usize {
            code.local_get(self.scratch);
            match field {
                TABLE_SHAPE => code.local_get(shape).i64_const(i64::from(INDEX_SHIFT)).i64_shr_u(),
                TABLE_META => code.i64_const(FALSE as i64),
                TABLE_EPOCH => code.i64_const(TABLE_STILL as i64),
                _ => code.i64_const(0),
            };
            code.i64_store(self.memarg(TABLE.field_offset(field)));
        }
        code.local_set(self.result).br(1).end();
        self.intrinsic_call(code, function, &[shape], kept, shared);
        code.local_set(self.result).end().local_get(self.result);
    }

    /// Stores the values in locals `items` as the items of the new object of `layout` whose header is at `self.scratch`. The
    /// object is young and no collection marks, so the stores need no barrier.
    fn fill_items(&self, code: &mut InstructionSink<'_>, layout: ObjectLayout, items: &[u32]) {
        for (position, item) in (0..).zip(items) {
            code.local_get(self.scratch).local_get(*item).i64_store(self.memarg(layout.items_offset() + position * 8));
        }
    }

    /// Allocates an object of `layout` with `items` trailing item words via the bump-pointer window, or runs `slow`
    /// when a major collection is marking or the active hole has fewer than `1 + layout.fields + items` words left.
    ///
    /// Inside `write_body`, `self.scratch` holds the byte address of the object's header and the tagged object value
    /// sits on the operand stack; `write_body` must leave stack height unchanged and may overwrite `self.result`. `slow` must
    /// push one `i64` result.
    fn alloc_object(
        &self,
        code: &mut InstructionSink<'_>,
        layout: ObjectLayout,
        items: u32,
        write_body: impl FnOnce(&mut InstructionSink<'_>),
        slow: impl FnOnce(&mut InstructionSink<'_>),
    ) {
        code.block(BlockType::Empty).block(BlockType::Empty);
        self.bump(code, layout, items);
        write_body(code);
        code.local_set(self.result).br(1).end();
        slow(code);
        code.local_set(self.result).end().local_get(self.result);
    }

    /// Takes the room for an object of `layout` with `items` item words and writes its header, or branches to the end of the
    /// innermost block when a major collection is marking or the active hole is too small. Leaves the byte address of the
    /// header in `self.scratch` and the tagged object value on the operand stack. The caller must write every field and item
    /// before any call.
    fn bump(&self, code: &mut InstructionSink<'_>, layout: ObjectLayout, items: u32) {
        self.bump_with(code, layout, items, 0);
    }

    /// Does the same as [`FastPaths::bump`], with `bits` in the header's bits.
    fn bump_with(&self, code: &mut InstructionSink<'_>, layout: ObjectLayout, items: u32, bits: u64) {
        let size = 1 + layout.fields + items;
        let bytes = (size * 8) as i32;
        let header = u64::from(layout.number) | (bits << HEADER_BITS_SHIFT) | (u64::from(items) << LENGTH_SHIFT);

        // Allocations during `Phase::Marking` must be colored marked; fall back to the runtime export.
        code.global_get(self.marking).i32_load(self.window_field(0)).br_if(0);
        // Check `cursor + size <= end`, saving the allocated word index `at` in `self.scratch`.
        code.global_get(self.alloc_window)
            .i32_load(self.window_field(ALLOC_CURSOR))
            .local_tee(self.scratch)
            .i32_const(size as i32)
            .i32_add()
            .global_get(self.alloc_window)
            .i32_load(self.window_field(ALLOC_END))
            .i32_gt_u()
            .br_if(0);
        // Advance `cursor` and `young`.
        code.global_get(self.alloc_window)
            .local_get(self.scratch)
            .i32_const(size as i32)
            .i32_add()
            .i32_store(self.window_field(ALLOC_CURSOR));
        code.global_get(self.alloc_window)
            .global_get(self.alloc_window)
            .i32_load(self.window_field(ALLOC_YOUNG))
            .i32_const(bytes)
            .i32_add()
            .i32_store(self.window_field(ALLOC_YOUNG));
        // Set `Bits::Starts` for word index `at` (`self.scratch`) in its page record.
        self.starts_word_addr(code, self.scratch);
        self.starts_word_addr(code, self.scratch);
        code.i64_load(self.memarg((STARTS_OFFSET * 8) as u32))
            .i64_const(1)
            .local_get(self.scratch)
            .i64_extend_i32_u()
            .i64_shl()
            .i64_or()
            .i64_store(self.memarg((STARTS_OFFSET * 8) as u32));
        // Push the tagged object value before replacing `self.scratch` with the header's byte address.
        code.local_get(self.scratch)
            .i64_extend_i32_u()
            .i64_const(i64::from(INDEX_SHIFT))
            .i64_shl()
            .i64_const(layout.reference_bits() as i64)
            .i64_or();
        code.local_get(self.scratch)
            .i32_const(3)
            .i32_shl()
            .global_get(self.heap_base)
            .i32_add()
            .local_tee(self.scratch);
        code.i64_const(header as i64).i64_store(self.memarg(0));
    }

    /// Pushes the byte address of the page-record bitmap word holding the start bit of word index `at` (`i32` local),
    /// to be loaded or stored at byte offset `STARTS_OFFSET * 8`.
    fn starts_word_addr(&self, code: &mut InstructionSink<'_>, at: u32) {
        let page_shift = PAGE.trailing_zeros();
        let bitmap_words = PAGE / 64;
        code.local_get(at).i32_const(page_shift as i32).i32_shr_u().i32_const(RECORD_WORDS as i32).i32_mul();
        code.local_get(at).i32_const(6).i32_shr_u().i32_const((bitmap_words - 1) as i32).i32_and().i32_add();
        code.i32_const(3).i32_shl().global_get(self.records_base).i32_add();
    }

    /// `gcc_box_get`: pushes the value in the box `value`.
    pub fn box_get(&self, code: &mut InstructionSink<'_>, value: u32) {
        self.field(code, value, BOX, BOX_VALUE, Import::BoxGet);
    }

    /// Pushes 1 if `value` refers to a vector, mutable or not, else 0.
    pub fn is_vector_object(&self, code: &mut InstructionSink<'_>, value: u32) {
        self.is_either(code, value, VECTOR, IMMUTABLE_VECTOR);
    }

    /// Pushes the address of the header of the object `value`, as an `i32`. The caller has checked that `value` is an object,
    /// or knows it, as compiled code knows its program vector. Item `i` of a vector is at `items_offset() + 8 * i` from it.
    pub fn object_address(&self, code: &mut InstructionSink<'_>, value: u32) {
        self.header(code, value);
    }

    /// Pushes the length of the vector `value` as an `i32`, for a `value` that [`FastPaths::is_vector_object`] accepted.
    pub fn vector_count(&self, code: &mut InstructionSink<'_>, value: u32) {
        self.header(code, value);
        Self::item_count(code, self.memarg(0));
    }

    /// Pushes item `index`, an `i32` local, of the vector `value`, for a `value` that [`FastPaths::is_vector_object`] accepted
    /// and an `index` below its [`FastPaths::vector_count`].
    pub fn vector_item(&self, code: &mut InstructionSink<'_>, value: u32, index: u32) {
        self.header(code, value);
        code.local_get(index).i32_const(3).i32_shl().i32_add().i64_load(self.memarg(VECTOR.items_offset()));
    }

    /// Stores `new` as item `index`, an `i32` local, of the mutable vector `value`, and applies the write barrier. `value` must
    /// be a mutable vector and `index` below its [`FastPaths::vector_count`]. Overwrites the scratch local. `shared` is that of
    /// [`FastPaths::write_barrier`].
    pub fn store_vector_item(&self, code: &mut InstructionSink<'_>, value: u32, index: u32, new: u32, shared: Option<u32>) {
        self.header(code, value);
        code.local_get(index).i32_const(3).i32_shl().i32_add().local_get(new).i64_store(self.memarg(VECTOR.items_offset()));
        self.write_barrier(code, value, Slot::Item(VECTOR, index), new, shared);
    }

    /// Pushes variable `index`, an `i32` local, of the module `value`, for a `value` that is a module with more variables than
    /// `index`.
    pub fn module_item(&self, code: &mut InstructionSink<'_>, value: u32, index: u32) {
        self.header(code, value);
        code.local_get(index).i32_const(3).i32_shl().i32_add().i64_load(self.memarg(MODULE.items_offset()));
    }

    /// Pushes variable `slot` of the module `value`, for a `value` that is a module with more variables than `slot`.
    pub fn module_slot(&self, code: &mut InstructionSink<'_>, value: u32, slot: u32) {
        self.header(code, value);
        code.i64_load(self.memarg(MODULE.items_offset() + 8 * slot));
    }

    /// Pushes upvalue `index` of the closure `value`, single-clause or `case-lambda`. The caller knows that `value` is a closure
    /// with more upvalues than `index`, as compiled code knows the closure it runs in.
    pub fn closure_item(&self, code: &mut InstructionSink<'_>, value: u32, index: u32) {
        self.header(code, value);
        code.i64_load(self.memarg(WASM_CLOSURE.items_offset() + 8 * index));
    }

    /// Pushes item `index` of the vector `value`. The caller knows that `value` is a vector with more items than `index`.
    pub fn packed_item(&self, code: &mut InstructionSink<'_>, value: u32, index: u32) {
        self.header(code, value);
        code.i64_load(self.memarg(VECTOR.items_offset() + 8 * index));
    }

    /// Stores `new` as variable `index` of the module `value`, as [`FastPaths::module_item`] reads it, and applies the write
    /// barrier. Overwrites the scratch local. `shared` is that of [`FastPaths::write_barrier`].
    pub fn store_module_item(&self, code: &mut InstructionSink<'_>, value: u32, index: u32, new: u32, shared: Option<u32>) {
        self.header(code, value);
        code.local_get(index).i32_const(3).i32_shl().i32_add().local_get(new).i64_store(self.memarg(MODULE.items_offset()));
        self.write_barrier(code, value, Slot::Item(MODULE, index), new, shared);
    }

    /// Pushes 1 if `value` is `#f`, `#nil` or `#none`, which a conditional treats as false, else 0.
    pub fn is_false(&self, code: &mut InstructionSink<'_>, value: u32) {
        code.local_get(value).i64_const(!FALSE_IDS as i64).i64_and().i64_const(FALSE as i64).i64_eq();
    }

    /// Pushes 1 if the kind of `value` ([`ragwort_common_core::kind::Kind::of_in`]) is in `kinds`, else 0. Reads no memory.
    ///
    /// The tests come from the kind map of this build: whole classes of immediates, then runs of type numbers and of
    /// constant ids, each run one range check. When the other kinds need fewer tests, it tests those and negates the
    /// result.
    pub fn is_kind(&self, code: &mut InstructionSink<'_>, value: u32, kinds: Kinds) {
        let map = KindMap::current();
        let tests = KindTests::of(kinds, map);
        let others = KindTests::of(kinds.not(), map);
        if others.count() < tests.count() {
            others.emit(code, value);
            code.i32_eqz();
        } else {
            tests.emit(code, value);
        }
    }

    /// `gcc_box_set`: stores `new` in the box `value` and pushes 0, the status of a success. `shared` is that of
    /// [`FastPaths::write_barrier`].
    pub fn box_set(&self, code: &mut InstructionSink<'_>, value: u32, new: u32, shared: Option<u32>) {
        code.block(BlockType::Empty).block(BlockType::Empty);
        self.is_object(code, value, BOX);
        code.i32_eqz().br_if(0);
        self.header(code, value);
        code.local_get(new).i64_store(self.memarg(BOX.field_offset(BOX_VALUE)));
        self.write_barrier(code, value, Slot::Field(BOX, BOX_VALUE), new, shared);
        code.i32_const(0).local_set(self.scratch).br(1).end();
        code.local_get(value).local_get(new).call(self.function(Import::BoxSet)).local_set(self.scratch).end();
        code.local_get(self.scratch);
    }

    /// Applies the write barrier after a store of `value` into `slot` of `owner`. Overwrites the scratch local.
    ///
    /// Only a store of an object into a marked owner needs the collector. An unmarked owner is young, and a collection
    /// traces it anyway. For a marked owner, `gcc_write_barrier` marks the slot's card dirty and, while a major
    /// collection marks, marks the stored object. So the call is skipped too when no major collection marks and the
    /// card is already dirty.
    ///
    /// The slot must be inside `owner`, as after a checked store: the code reads the card of the slot's address.
    ///
    /// `shared` is the module's [`Helper::WriteBarrier`]. With it, the site only tests whether `value` is an object.
    pub fn write_barrier(&self, code: &mut InstructionSink<'_>, owner: u32, slot: Slot, value: u32, shared: Option<u32>) {
        code.block(BlockType::Empty);
        code.local_get(value).i32_wrap_i64().i32_const(TAG_MASK as i32).i32_and().i32_const(OBJECT_TAG as i32).i32_ne();
        code.br_if(0);
        self.shared_barrier(code, owner, slot, value, shared);
        code.end();
    }

    /// The rest of [`FastPaths::write_barrier`] for a `value` that is an object. It is emitted directly inside a block.
    fn shared_barrier(&self, code: &mut InstructionSink<'_>, owner: u32, slot: Slot, value: u32, shared: Option<u32>) {
        if let Some(shared) = shared {
            code.local_get(owner);
            Self::slot_offset(code, slot);
            code.i64_extend_i32_u().local_get(value).call(shared).drop();
        } else {
            self.object_barrier(code, owner, slot, value);
        }
    }

    /// The part of [`FastPaths::write_barrier`] after its test of `value`, which is an object. It is emitted directly inside a
    /// block, which it leaves when the store needs no call.
    fn object_barrier(&self, code: &mut InstructionSink<'_>, owner: u32, slot: Slot, value: u32) {
        let page_shift = PAGE.trailing_zeros();
        self.mark_word(code, owner);
        // A 64-bit shift uses only the low six bits of the index: the header's bit in its bitmap word.
        code.local_get(owner).i64_const(i64::from(INDEX_SHIFT)).i64_shr_u().i64_shr_u().i64_const(1).i64_and().i64_eqz();
        code.br_if(0);
        code.block(BlockType::Empty);
        code.global_get(self.marking).i32_load(MemArg {
            offset: 0,
            align: 2,
            target: MemArgTarget::Memory(self.memory),
            ordering: None,
        });
        code.br_if(0);
        Self::word_index(code, owner);
        Self::slot_offset(code, slot);
        code.i32_add().local_tee(self.scratch);
        code.i32_const(page_shift as i32)
            .i32_shr_u()
            .i32_const(RECORD_WORDS as i32)
            .i32_mul()
            .i32_const(3)
            .i32_shl()
            .global_get(self.records_base)
            .i32_add()
            .i64_load(self.memarg((CARDS_OFFSET * 8) as u32));
        code.local_get(self.scratch)
            .i32_const((PAGE - 1) as i32)
            .i32_and()
            .i32_const(CARD.trailing_zeros() as i32)
            .i32_shr_u()
            .i64_extend_i32_u()
            .i64_shr_u()
            .i32_wrap_i64()
            .i32_const(1)
            .i32_and()
            .br_if(1)
            .end();
        code.local_get(owner);
        Self::slot_offset(code, slot);
        code.local_get(value).call(self.function(Import::WriteBarrier)).drop();
    }

    /// Pushes the word offset of `slot` from its object's header.
    fn slot_offset(code: &mut InstructionSink<'_>, slot: Slot) {
        match slot {
            Slot::Field(_, field) => {
                code.i32_const(1 + field as i32);
            }
            Slot::Item(layout, index) => {
                code.local_get(index).i32_const(1 + layout.fields as i32).i32_add();
            }
            Slot::Offset(offset) => {
                code.local_get(offset).i32_wrap_i64();
            }
        }
    }

    /// Pushes the mark bitmap word that holds the bit of the header of `owner`.
    fn mark_word(&self, code: &mut InstructionSink<'_>, owner: u32) {
        let page_shift = PAGE.trailing_zeros();
        Self::word_index(code, owner);
        code.i32_const(page_shift as i32).i32_shr_u().i32_const(RECORD_WORDS as i32).i32_mul();
        Self::word_index(code, owner);
        let bitmap_words = PAGE / 64;
        code.i32_const(6).i32_shr_u().i32_const((bitmap_words - 1) as i32).i32_and().i32_add();
        code.i32_const(3).i32_shl().global_get(self.records_base).i32_add();
        code.i64_load(self.memarg((MARKS_OFFSET * 8) as u32));
    }

    /// Pushes the word index of the header of `owner`, masked as the collector masks it.
    fn word_index(code: &mut InstructionSink<'_>, owner: u32) {
        code.local_get(owner)
            .i64_const(i64::from(INDEX_SHIFT))
            .i64_shr_u()
            .i32_wrap_i64()
            .i32_const(INDEX_MASK as i32)
            .i32_and();
    }
}

/// The checks that together decide whether a value's kind is in a set. Each check is one comparison.
struct KindTests {
    classes: Vec<Class>,
    /// Runs of type numbers, as first number and count.
    types: Vec<(u64, u64)>,
    /// Runs of constant ids, as first id and count.
    constants: Vec<(u64, u64)>,
}

impl KindTests {
    fn of(kinds: Kinds, map: &KindMap) -> Self {
        let mut classes = Vec::new();
        for &(class, kind) in &map.classes {
            if kinds.has(kind) {
                classes.push(class);
            }
        }
        let types = Self::runs(kinds, &map.types, TYPE_MASK + 1);
        let constants = Self::runs(kinds, &map.constants, CHAR_BIT >> CONSTANT_SHIFT);
        Self { classes, types, constants }
    }

    /// Returns the runs of `map` whose kind is in `kinds`, joined where they touch. The last run ends at `end`.
    fn runs(kinds: Kinds, map: &[(u64, Kind)], end: u64) -> Vec<(u64, u64)> {
        let mut runs = Vec::new();
        for (position, &(first, kind)) in map.iter().enumerate() {
            if kinds.has(kind) {
                let next = map.get(position + 1).map_or(end, |run| run.0);
                Self::extend(&mut runs, first, next);
            }
        }
        runs
    }

    /// Adds `start..end` to `runs`, joining it to the last run if they touch.
    fn extend(runs: &mut Vec<(u64, u64)>, start: u64, end: u64) {
        if let Some(last) = runs.last_mut()
            && last.0 + last.1 == start
        {
            last.1 = end - last.0;
            return;
        }
        runs.push((start, end - start));
    }

    fn count(&self) -> usize {
        self.classes.len() + self.types.len() + self.constants.len()
    }

    /// Pushes 1 if any check passes, else 0.
    fn emit(&self, code: &mut InstructionSink<'_>, value: u32) {
        let mut pushed = 0;
        for &class in &self.classes {
            Self::class(code, value, class);
            pushed += 1;
        }
        let object = TAG_MASK | TYPE_MASK << TYPE_SHIFT;
        for &(first, count) in &self.types {
            Self::range(code, value, object, OBJECT_TAG, TYPE_SHIFT, first, count);
            pushed += 1;
        }
        // The mask keeps the character bit, so a character is never in a run of constant ids.
        let constant = TAG_MASK | u64::MAX << CONSTANT_SHIFT;
        for &(first, count) in &self.constants {
            Self::range(code, value, constant, CONSTANT_TAG, CONSTANT_SHIFT, first, count);
            pushed += 1;
        }
        if pushed == 0 {
            code.i32_const(0);
        }
        for _ in 1..pushed {
            code.i32_or();
        }
    }

    fn class(code: &mut InstructionSink<'_>, value: u32, class: Class) {
        code.local_get(value);
        match class {
            Class::Fixnum => {
                code.i32_wrap_i64().i32_const(FIXNUM_MASK as i32).i32_and().i32_eqz();
            }
            Class::Flonum => {
                code.i32_wrap_i64().i32_const(FLONUM_MASK as i32).i32_and().i32_const(FLONUM_MASK as i32).i32_eq();
            }
            Class::Char => {
                code.i64_const((CHAR_BIT | TAG_MASK) as i64).i64_and().i64_const((CHAR_BIT | CONSTANT_TAG) as i64).i64_eq();
            }
            Class::InlineString => {
                code.i32_wrap_i64().i32_const(TAG_MASK as i32).i32_and().i32_const(INLINE_STRING_TAG as i32).i32_eq();
            }
            Class::Cursor => {
                code.i32_wrap_i64().i32_const(TAG_MASK as i32).i32_and().i32_const(CURSOR_TAG as i32).i32_eq();
            }
        }
    }

    /// Pushes 1 if `value` has tag `tag` and, at `shift`, a number in `first..first + count`. `mask` keeps the tag and
    /// the number.
    fn range(code: &mut InstructionSink<'_>, value: u32, mask: u64, tag: u64, shift: u32, first: u64, count: u64) {
        let base = first << shift | tag;
        code.local_get(value).i64_const(mask as i64).i64_and().i64_const(base as i64);
        if count == 1 {
            code.i64_eq();
            return;
        }
        // After the subtraction a match is its offset in the run, shifted up, with zero low bits. A wrong tag leaves
        // low bits set, and a number below the run borrows; the rotation makes both larger than any offset.
        code.i64_sub().i64_const(i64::from(shift)).i64_rotr().i64_const(count as i64).i64_lt_u();
    }
}
