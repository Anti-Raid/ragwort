//! Inline fast paths: Wasm instruction sequences that read objects without a call into the runtime.
//!
//! The fast paths read arena memory as the runtime's layout descriptor ([`Descriptor`]) describes it, never as this
//! crate's own constants do. A fast path whose facts the descriptor lacks, or describes with a kind this crate does not
//! know, is emitted as a call to the runtime export it stands for; [`RuntimeLayout::disabled`] names those. When the
//! value has another type or an index is out of range, a fast path calls that export too, so it returns what the export
//! returns. The one difference is that a success leaves `gc_last_error` as it was.
//!
//! The value encoding and the kind numbers are not optional: [`RuntimeLayout::new`] refuses a descriptor whose values
//! differ from this crate's, because compiled code depends on them everywhere.
//!
//! The module that uses the fast paths imports the runtime's memory and the exports in [`Import`], keeps the addresses
//! that [`FastPaths::load_bases`] loads in globals, and checks [`FastPaths::stamp_matches`] before its first read.
//! `gc_init` and `gc_reset` move the heap, so the module loads the globals again after either.

use ragwort_common_core::kind::{Kind, Kinds};
use ragwort_common_core::layout::{
    CHAR_BIT, CONSTANT_SHIFT, CONSTANT_TAG, CURSOR_TAG, Class, Descriptor, FALSE, FALSE_IDS, FIXNUM_MASK, FLONUM_MASK,
    INDEX_SHIFT, INLINE_STRING_TAG, Key, OBJECT_TAG, ObjectEntry, ObjectLayout, TAG_MASK, TYPE_MASK, TYPE_SHIFT,
    kind_names,
};
use wasm_encoder::{BlockType, EntityType, ImportSection, InstructionSink, MemArg, MemArgTarget, TypeSection, ValType};

/// The result of a runtime call that failed: an impossible value, since object index 0 is never used. See ABI.md §2.
const ERROR_SENTINEL: i64 = 1;

/// Byte offset of `end` in the stack window, the address past the running segment's last slot. See ABI.md §4.4.
const WINDOW_END: u32 = 4;
/// Byte offset of `sp` in the stack window, the address of the first free slot.
const WINDOW_SP: u32 = 8;

#[cfg(test)]
#[path = "tests/fast_paths.rs"]
mod tests;

/// A runtime export that the fast paths call.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Import {
    HeapBase,
    RecordsBase,
    MarkingAddr,
    LayoutStamp,
    Car,
    Cdr,
    BoxGet,
    VectorLen,
    VectorRef,
    StructRef,
    StructIs,
    WriteBarrier,
    VectorSet,
    BoxSet,
    KindOf,
    StackWindow,
    StackGrow,
    Intrinsic,
}

impl Import {
    pub const COUNT: usize = 18;
    pub const ALL: [Import; Import::COUNT] = [
        Import::HeapBase,
        Import::RecordsBase,
        Import::MarkingAddr,
        Import::LayoutStamp,
        Import::Car,
        Import::Cdr,
        Import::BoxGet,
        Import::VectorLen,
        Import::VectorRef,
        Import::StructRef,
        Import::StructIs,
        Import::WriteBarrier,
        Import::VectorSet,
        Import::BoxSet,
        Import::KindOf,
        Import::StackWindow,
        Import::StackGrow,
        Import::Intrinsic,
    ];

    /// The export's name in the runtime module.
    pub const fn name(self) -> &'static str {
        match self {
            Import::HeapBase => "gc_heap_base",
            Import::RecordsBase => "gc_records_base",
            Import::MarkingAddr => "gc_marking_addr",
            Import::LayoutStamp => "gc_layout_stamp",
            Import::Car => "gc_car",
            Import::Cdr => "gc_cdr",
            Import::BoxGet => "gc_box_get",
            Import::VectorLen => "gc_vector_len",
            Import::VectorRef => "gc_vector_ref",
            Import::StructRef => "gc_struct_ref",
            Import::StructIs => "gc_struct_is",
            Import::WriteBarrier => "gc_write_barrier",
            Import::VectorSet => "gc_vector_set",
            Import::BoxSet => "gc_box_set",
            Import::KindOf => "gc_kind_of",
            Import::StackWindow => "gc_stack_window",
            Import::StackGrow => "gc_stack_grow",
            Import::Intrinsic => "gc_intrinsic",
        }
    }

    pub const fn params(self) -> &'static [ValType] {
        match self {
            Import::HeapBase | Import::RecordsBase | Import::MarkingAddr | Import::LayoutStamp | Import::StackWindow => &[],
            Import::Car | Import::Cdr | Import::BoxGet | Import::VectorLen | Import::KindOf => &[ValType::I64],
            Import::StackGrow => &[ValType::I32],
            Import::Intrinsic => &[ValType::I32, ValType::I32],
            Import::VectorRef | Import::StructRef => &[ValType::I64, ValType::I32],
            Import::StructIs | Import::BoxSet => &[ValType::I64, ValType::I64],
            Import::WriteBarrier | Import::VectorSet => &[ValType::I64, ValType::I32, ValType::I64],
        }
    }

    pub const fn results(self) -> &'static [ValType] {
        match self {
            Import::HeapBase
            | Import::RecordsBase
            | Import::MarkingAddr
            | Import::VectorLen
            | Import::StructIs
            | Import::WriteBarrier
            | Import::VectorSet
            | Import::BoxSet
            | Import::KindOf
            | Import::StackWindow
            | Import::StackGrow => &[ValType::I32],
            Import::LayoutStamp
            | Import::Car
            | Import::Cdr
            | Import::BoxGet
            | Import::VectorRef
            | Import::StructRef
            | Import::Intrinsic => &[ValType::I64],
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

/// A required fact that a descriptor lacks or gives another value than this crate's.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Mismatch(pub Key);

/// The header format and the region size ([`Key::Objects`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Objects {
    index_mask: u64,
    length_shift: u32,
}

impl Objects {
    fn read(descriptor: &Descriptor) -> Option<Self> {
        if descriptor.get(Key::Objects)? != 1 {
            return None;
        }
        let index_mask = descriptor.get(Key::IndexMask)?;
        let length_shift = u32::try_from(descriptor.get(Key::LengthShift)?).ok()?;
        // The byte address of a header is computed in `i32`, and item counts are `i32`s.
        if index_mask > (i32::MAX >> 3) as u64 || !(32..64).contains(&length_shift) {
            return None;
        }
        Some(Self { index_mask, length_shift })
    }
}

/// Where the page records keep the mark bits and the cards ([`Key::Barrier`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Barrier {
    page_shift: u32,
    record_words: u32,
    marks_offset: u32,
    cards_offset: u32,
    card_shift: u32,
}

impl Barrier {
    fn read(descriptor: &Descriptor, objects: Objects) -> Option<Self> {
        if descriptor.get(Key::Barrier)? != 1 {
            return None;
        }
        let barrier = Self {
            page_shift: Self::small(descriptor, Key::PageShift)?,
            record_words: Self::small(descriptor, Key::RecordWords)?,
            marks_offset: Self::small(descriptor, Key::MarksOffset)?,
            cards_offset: Self::small(descriptor, Key::CardsOffset)?,
            card_shift: Self::small(descriptor, Key::CardShift)?,
        };
        // A page has at least one bitmap word and at most 64 cards, and both fit in its record.
        let page = 1_u64 << barrier.page_shift.min(63);
        let bitmap_fits = u64::from(barrier.marks_offset) + page / 64 <= u64::from(barrier.record_words);
        let cards = barrier.page_shift >= barrier.card_shift && barrier.page_shift - barrier.card_shift <= 6;
        // Record byte offsets are computed in `i32`.
        let records = ((objects.index_mask >> barrier.page_shift.min(63)) + 1) * u64::from(barrier.record_words) * 8;
        let valid = (6..=30).contains(&barrier.page_shift)
            && bitmap_fits
            && cards
            && barrier.cards_offset < barrier.record_words
            && records <= i32::MAX as u64;
        if valid {
            Some(barrier)
        } else {
            None
        }
    }

    fn small(descriptor: &Descriptor, key: Key) -> Option<u32> {
        u32::try_from(descriptor.get(key)?).ok()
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
    fn read(descriptor: &Descriptor) -> Option<Self> {
        let entries = descriptor.all(Key::KindOfClass);
        let mut classes = Vec::new();
        for class in Class::ALL {
            let mut found = None;
            for &entry in &entries {
                // As in `Descriptor::get`, the first entry for a class counts.
                if entry >> 8 == class as u64 {
                    found = Some(Self::kind(entry)?);
                    break;
                }
            }
            classes.push((class, found?));
        }
        let types = Self::runs(&descriptor.all(Key::KindOfTypes), TYPE_MASK + 1)?;
        let constants = Self::runs(&descriptor.all(Key::KindOfConstants), CHAR_BIT >> CONSTANT_SHIFT)?;
        Some(Self { classes, types, constants })
    }

    fn kind(entry: u64) -> Option<Kind> {
        Kind::ALL.get((entry & 0xFF) as usize).copied()
    }

    /// Reads runs that start at 0, increase, and start below `end`.
    fn runs(entries: &[u64], end: u64) -> Option<Vec<(u64, Kind)>> {
        let mut runs: Vec<(u64, Kind)> = Vec::new();
        for &entry in entries {
            let first = entry >> 8;
            let increases = match runs.last() {
                Some(last) => last.0 < first,
                None => first == 0,
            };
            if !increases || first >= end {
                return None;
            }
            runs.push((first, Self::kind(entry)?));
        }
        if runs.is_empty() {
            return None;
        }
        Some(runs)
    }
}

/// What the fast paths know of a runtime, read from its descriptor. Each group is `None` when the descriptor lacks it,
/// gives it a kind this crate does not know, or gives values the emitted code cannot use.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct RuntimeLayout {
    stamp: u64,
    objects: Option<Objects>,
    pair: Option<ObjectEntry>,
    /// The mutable and the immutable vector, which have the same fields.
    vectors: Option<(ObjectLayout, ObjectLayout)>,
    boxes: Option<ObjectEntry>,
    /// A struct instance and a struct type.
    structs: Option<(ObjectEntry, ObjectLayout)>,
    kinds: Option<KindMap>,
    barrier: Option<Barrier>,
}

impl RuntimeLayout {
    /// Reads the layout from a runtime's descriptor. Fails if the value encoding or the kind numbers differ from this
    /// crate's, or are missing.
    pub fn new(descriptor: &Descriptor) -> Result<Self, Mismatch> {
        for (key, value) in [
            (Key::TagMask, TAG_MASK),
            (Key::ObjectTag, OBJECT_TAG),
            (Key::TypeShift, u64::from(TYPE_SHIFT)),
            (Key::TypeMask, TYPE_MASK),
            (Key::IndexShift, u64::from(INDEX_SHIFT)),
            (Key::FixnumMask, FIXNUM_MASK),
            (Key::FlonumMask, FLONUM_MASK),
            (Key::InlineStringTag, INLINE_STRING_TAG),
            (Key::CursorTag, CURSOR_TAG),
            (Key::ConstantTag, CONSTANT_TAG),
            (Key::ConstantShift, u64::from(CONSTANT_SHIFT)),
            (Key::CharBit, CHAR_BIT),
            (Key::False, FALSE),
            (Key::FalseIds, FALSE_IDS),
            (Key::KindNames, kind_names()),
        ] {
            if descriptor.get(key) != Some(value) {
                return Err(Mismatch(key));
            }
        }
        let objects = Objects::read(descriptor);
        let pair = Self::entry(descriptor, Key::Pair, objects)
            .filter(|pair| pair.first < pair.layout.fields as usize && pair.second < pair.layout.fields as usize);
        let vectors = match (Self::entry(descriptor, Key::Vector, objects), Self::entry(descriptor, Key::ImmutableVector, objects)) {
            (Some(mutable), Some(immutable))
                if mutable.layout.items && immutable.layout.items && mutable.layout.fields == immutable.layout.fields =>
            {
                Some((mutable.layout, immutable.layout))
            }
            _ => None,
        };
        let boxes = Self::entry(descriptor, Key::Box, objects).filter(|cell| cell.first < cell.layout.fields as usize);
        let structs = match (Self::entry(descriptor, Key::Struct, objects), Self::entry(descriptor, Key::StructType, objects)) {
            (Some(instance), Some(ty)) if instance.layout.items && instance.first < instance.layout.fields as usize => {
                Some((instance, ty.layout))
            }
            _ => None,
        };
        let barrier = objects.and_then(|objects| Barrier::read(descriptor, objects));
        let kinds = KindMap::read(descriptor);
        Ok(Self { stamp: descriptor.stamp(), objects, pair, vectors, boxes, structs, kinds, barrier })
    }

    /// Reads an object layout. A layout is no use without the header format.
    fn entry(descriptor: &Descriptor, key: Key, objects: Option<Objects>) -> Option<ObjectEntry> {
        objects?;
        Some(ObjectEntry::unpack(descriptor.get(key)?))
    }

    /// The stamp of the descriptor, which [`FastPaths::stamp_matches`] compares with the runtime's.
    pub fn stamp(&self) -> u64 {
        self.stamp
    }

    /// Returns the layout of the object type that `key` names, if the fast paths read it.
    pub fn object(&self, key: Key) -> Option<ObjectLayout> {
        match key {
            Key::Pair => self.pair.map(|pair| pair.layout),
            Key::Vector => self.vectors.map(|vectors| vectors.0),
            Key::ImmutableVector => self.vectors.map(|vectors| vectors.1),
            Key::Box => self.boxes.map(|cell| cell.layout),
            Key::Struct => self.structs.map(|structs| structs.0.layout),
            Key::StructType => self.structs.map(|structs| structs.1),
            _ => None,
        }
    }

    /// Names the groups of facts the descriptor lacks. Their fast paths are runtime calls.
    pub fn disabled(&self) -> Vec<&'static str> {
        let mut names = Vec::new();
        for (name, present) in [
            ("objects", self.objects.is_some()),
            ("pair", self.pair.is_some()),
            ("vectors", self.vectors.is_some()),
            ("box", self.boxes.is_some()),
            ("structs", self.structs.is_some()),
            ("kinds", self.kinds.is_some()),
            ("barrier", self.barrier.is_some()),
        ] {
            if !present {
                names.push(name);
            }
        }
        names
    }
}

/// The word of an object that a store wrote.
#[derive(Clone, Copy, Debug)]
pub enum Slot {
    /// Field number `.1` of an object of the layout.
    Field(ObjectLayout, usize),
    /// The item whose index is in `i32` local `.1`.
    Item(ObjectLayout, u32),
}

/// The type test of an item read: one type, or either vector type.
#[derive(Clone, Copy)]
enum Owner {
    One(ObjectLayout),
    Vectors(ObjectLayout, ObjectLayout),
}

impl Owner {
    fn layout(self) -> ObjectLayout {
        match self {
            Owner::One(layout) | Owner::Vectors(layout, _) => layout,
        }
    }
}

/// Emits the fast paths for one module. Value arguments are `i64` locals, and indexes are `i32` locals.
#[derive(Clone, Copy)]
pub struct FastPaths<'a> {
    /// The runtime's layout, which the emitted code reads memory by.
    pub layout: &'a RuntimeLayout,
    /// Index of the runtime's memory in the module.
    pub memory: u32,
    /// Global that holds `gc_heap_base()`.
    pub heap_base: u32,
    /// Global that holds `gc_records_base()`.
    pub records_base: u32,
    /// Global that holds `gc_marking_addr()`.
    pub marking: u32,
    /// Global that holds `gc_stack_window()`, the address of the window onto the running segment.
    pub window: u32,
    /// An `i32` local that a fast path may overwrite.
    pub scratch: u32,
    /// Function index of each import, in [`Import::ALL`] order.
    pub imports: [u32; Import::COUNT],
}

impl FastPaths<'_> {
    fn function(&self, import: Import) -> u32 {
        self.imports[import as usize]
    }

    fn memarg(&self, offset: u32) -> MemArg {
        MemArg { offset: u64::from(offset), align: 3, target: MemArgTarget::Memory(self.memory), ordering: None }
    }

    /// Stores `gc_heap_base()`, `gc_records_base()`, `gc_marking_addr()` and `gc_stack_window()` in their globals.
    pub fn load_bases(&self, code: &mut InstructionSink<'_>) {
        code.call(self.function(Import::HeapBase)).global_set(self.heap_base);
        code.call(self.function(Import::RecordsBase)).global_set(self.records_base);
        code.call(self.function(Import::MarkingAddr)).global_set(self.marking);
        code.call(self.function(Import::StackWindow)).global_set(self.window);
    }

    /// Returns the `MemArg` of the `u32` field of the stack window at byte `offset`.
    fn window_field(&self, offset: u32) -> MemArg {
        MemArg { offset: u64::from(offset), align: 2, target: MemArgTarget::Memory(self.memory), ordering: None }
    }

    /// Pushes 1 if the runtime's descriptor is the one these fast paths were built from, else 0.
    pub fn stamp_matches(&self, code: &mut InstructionSink<'_>) {
        code.call(self.function(Import::LayoutStamp)).i64_const(self.layout.stamp as i64).i64_eq();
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

    /// Pushes 1 if the kind of `value` is vector, mutable or not, else 0.
    pub fn is_vector(&self, code: &mut InstructionSink<'_>, value: u32) {
        self.is_kind(code, value, Kinds::of(Kind::Vector));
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

    /// Pushes the test of an item read's owner type.
    fn is_owner(&self, code: &mut InstructionSink<'_>, value: u32, owner: Owner) {
        match owner {
            Owner::One(layout) => self.is_object(code, value, layout),
            Owner::Vectors(mutable, immutable) => self.is_either(code, value, mutable, immutable),
        }
    }

    /// Pushes the byte address of the header of the object `value` refers to, masked as the collector masks it.
    fn header(&self, code: &mut InstructionSink<'_>, value: u32, objects: Objects) {
        // Shifting by three less than the index position leaves the index times 8; the mask clears the type bits below.
        code.local_get(value)
            .i64_const(i64::from(INDEX_SHIFT - 3))
            .i64_shr_u()
            .i32_wrap_i64()
            .i32_const((objects.index_mask << 3) as i32)
            .i32_and()
            .global_get(self.heap_base)
            .i32_add();
    }

    /// Reads field `.1` of an object of layout `.0`, or calls `fallback` with `value`.
    fn field(&self, code: &mut InstructionSink<'_>, value: u32, field: Option<(ObjectLayout, usize)>, fallback: Import) {
        let (Some(objects), Some((layout, number))) = (self.layout.objects, field) else {
            code.local_get(value).call(self.function(fallback));
            return;
        };
        code.block(BlockType::Result(ValType::I64)).block(BlockType::Empty);
        self.is_object(code, value, layout);
        code.i32_eqz().br_if(0);
        self.header(code, value, objects);
        code.i64_load(self.memarg(layout.field_offset(number))).br(1).end();
        code.local_get(value).call(self.function(fallback)).end();
    }

    /// Reads item `index` of an object of type `owner`, or calls `fallback` with `value` and `index`.
    fn item(&self, code: &mut InstructionSink<'_>, value: u32, index: u32, owner: Option<Owner>, fallback: Import) {
        let (Some(objects), Some(owner)) = (self.layout.objects, owner) else {
            code.local_get(value).local_get(index).call(self.function(fallback));
            return;
        };
        code.block(BlockType::Result(ValType::I64)).block(BlockType::Empty);
        self.is_owner(code, value, owner);
        code.i32_eqz().br_if(0);
        self.header(code, value, objects);
        code.local_tee(self.scratch);
        self.item_count(code, objects);
        code.local_get(index).i32_le_u().br_if(0);
        code.local_get(self.scratch)
            .local_get(index)
            .i32_const(3)
            .i32_shl()
            .i32_add()
            .i64_load(self.memarg(owner.layout().items_offset()))
            .br(1)
            .end();
        code.local_get(value).local_get(index).call(self.function(fallback)).end();
    }

    /// Replaces the header address on the stack with the object's item count.
    fn item_count(&self, code: &mut InstructionSink<'_>, objects: Objects) {
        code.i64_load(self.memarg(0)).i64_const(i64::from(objects.length_shift)).i64_shr_u().i32_wrap_i64();
    }

    fn vectors(&self) -> Option<Owner> {
        self.layout.vectors.map(|(mutable, immutable)| Owner::Vectors(mutable, immutable))
    }

    /// `gc_car`: pushes the head of the pair `value`.
    pub fn car(&self, code: &mut InstructionSink<'_>, value: u32) {
        self.field(code, value, self.layout.pair.map(|pair| (pair.layout, pair.first)), Import::Car);
    }

    /// `gc_cdr`: pushes the tail of the pair `value`.
    pub fn cdr(&self, code: &mut InstructionSink<'_>, value: u32) {
        self.field(code, value, self.layout.pair.map(|pair| (pair.layout, pair.second)), Import::Cdr);
    }

    /// `gc_intrinsic`: pushes the result of intrinsic number `op` on the values in locals `args`, or the error sentinel. The
    /// numbers come from the runtime's [`IntrinsicIndex`](ragwort_common_intrinsics::IntrinsicIndex).
    ///
    /// The arguments go at `sp` of the running segment, which keeps them through a collection in the call, and `sp` rises
    /// past them, with no call. The call lowers `sp` again. If the segment has no room, `gc_stack_grow` moves it first; if
    /// that fails, the result is the sentinel, with its error.
    pub fn intrinsic_call(&self, code: &mut InstructionSink<'_>, op: u32, args: &[u32]) {
        let bytes = (args.len() * 8) as i32;
        code.block(BlockType::Result(ValType::I64));
        // `scratch` holds `sp`, read again after a growth moved the segment.
        code.global_get(self.window).i32_load(self.window_field(WINDOW_SP)).local_set(self.scratch);
        code.local_get(self.scratch).i32_const(bytes).i32_add().global_get(self.window).i32_load(self.window_field(WINDOW_END)).i32_gt_u();
        code.if_(BlockType::Empty);
        code.i32_const(args.len() as i32).call(self.function(Import::StackGrow)).i32_const(0).i32_lt_s().if_(BlockType::Empty);
        code.i64_const(ERROR_SENTINEL).br(2).end();
        code.global_get(self.window).i32_load(self.window_field(WINDOW_SP)).local_set(self.scratch);
        code.end();
        for (position, arg) in (0..).zip(args) {
            code.local_get(self.scratch).local_get(*arg).i64_store(self.memarg(position * 8));
        }
        code.global_get(self.window).local_get(self.scratch).i32_const(bytes).i32_add().i32_store(self.window_field(WINDOW_SP));
        let count = args.len() as i32;
        code.i32_const(op as i32).i32_const(count).call(self.function(Import::Intrinsic)).end();
    }

    /// `gc_box_get`: pushes the value in the box `value`.
    pub fn box_get(&self, code: &mut InstructionSink<'_>, value: u32) {
        self.field(code, value, self.layout.boxes.map(|cell| (cell.layout, cell.first)), Import::BoxGet);
    }

    /// `gc_vector_len`: pushes the length of the vector `value` as an `i32`.
    pub fn vector_len(&self, code: &mut InstructionSink<'_>, value: u32) {
        let (Some(objects), Some(owner)) = (self.layout.objects, self.vectors()) else {
            code.local_get(value).call(self.function(Import::VectorLen));
            return;
        };
        code.block(BlockType::Result(ValType::I32)).block(BlockType::Empty);
        self.is_owner(code, value, owner);
        code.i32_eqz().br_if(0);
        self.header(code, value, objects);
        self.item_count(code, objects);
        code.br(1).end();
        code.local_get(value).call(self.function(Import::VectorLen)).end();
    }

    /// `gc_vector_ref`: pushes item `index` of the vector `value`.
    pub fn vector_ref(&self, code: &mut InstructionSink<'_>, value: u32, index: u32) {
        self.item(code, value, index, self.vectors(), Import::VectorRef);
    }

    /// `gc_struct_ref`: pushes field `index` of the struct instance `value`.
    pub fn struct_ref(&self, code: &mut InstructionSink<'_>, value: u32, index: u32) {
        let owner = self.layout.structs.map(|structs| Owner::One(structs.0.layout));
        self.item(code, value, index, owner, Import::StructRef);
    }

    /// Pushes 1 if `value` is `#f`, `#nil` or `#none`, which a conditional treats as false, else 0.
    pub fn is_false(&self, code: &mut InstructionSink<'_>, value: u32) {
        code.local_get(value).i64_const(!FALSE_IDS as i64).i64_and().i64_const(FALSE as i64).i64_eq();
    }

    /// Pushes 1 if the kind of `value` ([`ragwort_common_core::kind::Kind::of_in`]) is in `kinds`, else 0. Reads no memory.
    ///
    /// The tests come from the descriptor's kind map: whole classes of immediates, then runs of type numbers and of
    /// constant ids, each run one range check. When the other kinds need fewer tests, it tests those and negates the
    /// result. Without the kind map it calls `gc_kind_of`.
    pub fn is_kind(&self, code: &mut InstructionSink<'_>, value: u32, kinds: Kinds) {
        let Some(map) = &self.layout.kinds else {
            // Shifts the set right by the kind's number and keeps the low bit.
            code.i64_const(kinds.bits()).local_get(value).call(self.function(Import::KindOf));
            code.i64_extend_i32_u().i64_shr_u().i32_wrap_i64().i32_const(1).i32_and();
            return;
        };
        let tests = KindTests::of(kinds, map);
        let others = KindTests::of(kinds.not(), map);
        if others.count() < tests.count() {
            others.emit(code, value);
            code.i32_eqz();
        } else {
            tests.emit(code, value);
        }
    }

    /// `gc_struct_is`: pushes 1 if `value` is an instance of the struct type `ty` or of a subtype. An instance of `ty`
    /// itself needs no call. Any other case calls the runtime, which walks the parent types.
    pub fn struct_is(&self, code: &mut InstructionSink<'_>, value: u32, ty: u32) {
        let (Some(objects), Some((instance, struct_type))) = (self.layout.objects, self.layout.structs) else {
            code.local_get(value).local_get(ty).call(self.function(Import::StructIs));
            return;
        };
        code.block(BlockType::Result(ValType::I32)).block(BlockType::Empty);
        self.is_object(code, value, instance.layout);
        code.i32_eqz().br_if(0);
        self.is_object(code, ty, struct_type);
        code.i32_eqz().br_if(0);
        self.header(code, value, objects);
        // The type field holds the type's word index in its low 32 bits.
        code.i32_load(MemArg {
            offset: u64::from(instance.layout.field_offset(instance.first)),
            align: 2,
            target: MemArgTarget::Memory(self.memory),
            ordering: None,
        });
        code.local_get(ty).i64_const(i64::from(INDEX_SHIFT)).i64_shr_u().i32_wrap_i64().i32_ne().br_if(0);
        code.i32_const(1).br(1).end();
        code.local_get(value).local_get(ty).call(self.function(Import::StructIs)).end();
    }

    /// `gc_box_set`: stores `new` in the box `value` and pushes 0, the status of a success.
    pub fn box_set(&self, code: &mut InstructionSink<'_>, value: u32, new: u32) {
        let (Some(objects), Some(cell)) = (self.layout.objects, self.layout.boxes) else {
            code.local_get(value).local_get(new).call(self.function(Import::BoxSet));
            return;
        };
        code.block(BlockType::Result(ValType::I32)).block(BlockType::Empty);
        self.is_object(code, value, cell.layout);
        code.i32_eqz().br_if(0);
        self.header(code, value, objects);
        code.local_get(new).i64_store(self.memarg(cell.layout.field_offset(cell.first)));
        self.write_barrier(code, value, Slot::Field(cell.layout, cell.first), new);
        code.i32_const(0).br(1).end();
        code.local_get(value).local_get(new).call(self.function(Import::BoxSet)).end();
    }

    /// `gc_vector_set`: stores `new` as item `index` of the mutable vector `value` and pushes 0.
    pub fn vector_set(&self, code: &mut InstructionSink<'_>, value: u32, index: u32, new: u32) {
        let (Some(objects), Some((vector, _))) = (self.layout.objects, self.layout.vectors) else {
            code.local_get(value).local_get(index).local_get(new).call(self.function(Import::VectorSet));
            return;
        };
        code.block(BlockType::Result(ValType::I32)).block(BlockType::Empty);
        self.is_object(code, value, vector);
        code.i32_eqz().br_if(0);
        self.header(code, value, objects);
        code.local_tee(self.scratch);
        self.item_count(code, objects);
        code.local_get(index).i32_le_u().br_if(0);
        code.local_get(self.scratch)
            .local_get(index)
            .i32_const(3)
            .i32_shl()
            .i32_add()
            .local_get(new)
            .i64_store(self.memarg(vector.items_offset()));
        self.write_barrier(code, value, Slot::Item(vector, index), new);
        code.i32_const(0).br(1).end();
        code.local_get(value).local_get(index).local_get(new).call(self.function(Import::VectorSet)).end();
    }

    /// Applies the write barrier after a store of `value` into `slot` of `owner`. Overwrites the scratch local.
    ///
    /// Only a store of an object into a marked owner needs the collector. An unmarked owner is young, and a collection
    /// traces it anyway. For a marked owner, `gc_write_barrier` marks the slot's card dirty and, while a major
    /// collection marks, marks the stored object. So the call is skipped too when no major collection marks and the
    /// card is already dirty. Without the barrier facts, every store calls `gc_write_barrier`.
    ///
    /// The slot must be inside `owner`, as after a checked store: the code reads the card of the slot's address.
    pub fn write_barrier(&self, code: &mut InstructionSink<'_>, owner: u32, slot: Slot, value: u32) {
        let (Some(objects), Some(barrier)) = (self.layout.objects, self.layout.barrier) else {
            code.local_get(owner);
            Self::slot_offset(code, slot);
            code.local_get(value).call(self.function(Import::WriteBarrier)).drop();
            return;
        };
        code.block(BlockType::Empty);
        code.local_get(value).i32_wrap_i64().i32_const(TAG_MASK as i32).i32_and().i32_const(OBJECT_TAG as i32).i32_ne();
        code.br_if(0);
        self.mark_word(code, owner, objects, barrier);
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
        self.word_index(code, owner, objects);
        Self::slot_offset(code, slot);
        code.i32_add().local_tee(self.scratch);
        code.i32_const(barrier.page_shift as i32)
            .i32_shr_u()
            .i32_const(barrier.record_words as i32)
            .i32_mul()
            .i32_const(3)
            .i32_shl()
            .global_get(self.records_base)
            .i32_add()
            .i64_load(self.memarg(barrier.cards_offset * 8));
        code.local_get(self.scratch)
            .i32_const(((1_u32 << barrier.page_shift) - 1) as i32)
            .i32_and()
            .i32_const(barrier.card_shift as i32)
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
        code.local_get(value).call(self.function(Import::WriteBarrier)).drop().end();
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
        }
    }

    /// Pushes the mark bitmap word that holds the bit of the header of `owner`.
    fn mark_word(&self, code: &mut InstructionSink<'_>, owner: u32, objects: Objects, barrier: Barrier) {
        self.word_index(code, owner, objects);
        code.i32_const(barrier.page_shift as i32).i32_shr_u().i32_const(barrier.record_words as i32).i32_mul();
        self.word_index(code, owner, objects);
        let bitmap_words = (1_u32 << barrier.page_shift) / 64;
        code.i32_const(6).i32_shr_u().i32_const((bitmap_words - 1) as i32).i32_and().i32_add();
        code.i32_const(3).i32_shl().global_get(self.records_base).i32_add();
        code.i64_load(self.memarg(barrier.marks_offset * 8));
    }

    /// Pushes the word index of the header of `owner`, masked as the collector masks it.
    fn word_index(&self, code: &mut InstructionSink<'_>, owner: u32, objects: Objects) {
        code.local_get(owner)
            .i64_const(i64::from(INDEX_SHIFT))
            .i64_shr_u()
            .i32_wrap_i64()
            .i32_const(objects.index_mask as i32)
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
