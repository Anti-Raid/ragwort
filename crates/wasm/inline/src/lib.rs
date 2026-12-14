//! Inline fast paths: Wasm instruction sequences that read objects without a call into the runtime.
//!
//! Each fast path reads arena memory as [`ragwort_vm_core::layout`] describes it. When the value has another type or
//! an index is out of range, it calls the runtime export it stands for, so it returns what that export returns. The one
//! difference is that a success leaves `gc_last_error` as it was.
//!
//! The module that uses them imports the runtime's memory and the exports in [`Import`], keeps the addresses that
//! [`FastPaths::load_bases`] loads in globals, and checks [`FastPaths::stamp_matches`] before its first read. `gc_init`
//! and `gc_reset` move the heap, so the module loads the globals again after either.

use ragwort_vm_core::kind::Kinds;
use ragwort_vm_core::layout::{
    BOX, BOX_VALUE, CARD, CARDS_OFFSET, CHAR_BIT, CONSTANT_SHIFT, CONSTANT_TAG, CURSOR_TAG, Class, FALSE, FALSE_IDS, FIXNUM_MASK, FLONUM_MASK,
    IMMUTABLE_VECTOR, INDEX_MASK, INDEX_SHIFT, INLINE_STRING_TAG, KIND_CONSTANTS, KIND_TYPES, LENGTH_SHIFT, MARKS_OFFSET,
    OBJECT_TAG, ObjectLayout, PAGE, PAIR, PAIR_HEAD, PAIR_TAIL, RECORD_WORDS, STRUCT, STRUCT_KIND, STRUCT_TYPE, TAG_MASK,
    TYPE_MASK, TYPE_SHIFT, VECTOR, kind_of_constant, kind_of_type, stamp,
};
use wasm_encoder::{BlockType, EntityType, ImportSection, InstructionSink, MemArg, MemArgTarget, TypeSection, ValType};

#[cfg(test)]
#[path = "tests/fast_paths.rs"]
mod tests;

// The byte address of a header is computed in `i32`, and item counts are returned as `i32`.
const _: () = assert!(INDEX_MASK << 3 <= i32::MAX as u64);
// The barrier finds a page's record by shifting, and the bitmap word of a header by masking.
const _: () = assert!(PAGE.is_power_of_two() && PAGE >= 64 && CARD.is_power_of_two() && PAGE / CARD <= 64);
// `is_vector` tests both vector types with one range check.
const _: () = assert!(IMMUTABLE_VECTOR.number == VECTOR.number + 1 && IMMUTABLE_VECTOR.fields == VECTOR.fields);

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
}

impl Import {
    pub const COUNT: usize = 14;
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
        }
    }

    pub const fn params(self) -> &'static [ValType] {
        match self {
            Import::HeapBase | Import::RecordsBase | Import::MarkingAddr | Import::LayoutStamp => &[],
            Import::Car | Import::Cdr | Import::BoxGet | Import::VectorLen => &[ValType::I64],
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
            | Import::BoxSet => &[ValType::I32],
            Import::LayoutStamp | Import::Car | Import::Cdr | Import::BoxGet | Import::VectorRef | Import::StructRef => {
                &[ValType::I64]
            }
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

/// The word of an object that a store wrote.
#[derive(Clone, Copy, Debug)]
pub enum Slot {
    /// Field number `.1` of an object of the layout.
    Field(ObjectLayout, usize),
    /// The item whose index is in `i32` local `.1`.
    Item(ObjectLayout, u32),
}

/// Emits the fast paths for one module. Value arguments are `i64` locals, and indexes are `i32` locals.
pub struct FastPaths {
    /// Index of the runtime's memory in the module.
    pub memory: u32,
    /// Global that holds `gc_heap_base()`.
    pub heap_base: u32,
    /// Global that holds `gc_records_base()`.
    pub records_base: u32,
    /// Global that holds `gc_marking_addr()`.
    pub marking: u32,
    /// An `i32` local that a fast path may overwrite.
    pub scratch: u32,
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

    /// Stores `gc_heap_base()`, `gc_records_base()` and `gc_marking_addr()` in their globals.
    pub fn load_bases(&self, code: &mut InstructionSink<'_>) {
        code.call(self.function(Import::HeapBase)).global_set(self.heap_base);
        code.call(self.function(Import::RecordsBase)).global_set(self.records_base);
        code.call(self.function(Import::MarkingAddr)).global_set(self.marking);
    }

    /// Pushes 1 if the runtime's layouts are the ones these fast paths read, else 0.
    pub fn stamp_matches(&self, code: &mut InstructionSink<'_>) {
        code.call(self.function(Import::LayoutStamp)).i64_const(stamp() as i64).i64_eq();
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

    pub fn is_pair(&self, code: &mut InstructionSink<'_>, value: u32) {
        self.is_object(code, value, PAIR);
    }

    /// Pushes 1 if `value` is a mutable or an immutable vector, else 0.
    pub fn is_vector(&self, code: &mut InstructionSink<'_>, value: u32) {
        // After the subtraction, a reference of either type is its type offset (0 or 1) times `1 << TYPE_SHIFT`, with
        // zero low bits. Any other tag leaves low bits set, which the rotation moves to the top, so the result is large.
        code.local_get(value)
            .i64_const((TAG_MASK | TYPE_MASK << TYPE_SHIFT) as i64)
            .i64_and()
            .i64_const(VECTOR.reference_bits() as i64)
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

    /// Reads field `field` of a `layout` object, or calls `fallback` with `value`.
    fn field(&self, code: &mut InstructionSink<'_>, value: u32, layout: ObjectLayout, field: usize, fallback: Import) {
        code.block(BlockType::Result(ValType::I64)).block(BlockType::Empty);
        self.is_object(code, value, layout);
        code.i32_eqz().br_if(0);
        self.header(code, value);
        code.i64_load(self.memarg(layout.field_offset(field))).br(1).end();
        code.local_get(value).call(self.function(fallback)).end();
    }

    /// Reads item `index` of an object whose type `is_type` tests, or calls `fallback` with `value` and `index`.
    fn item(&self, code: &mut InstructionSink<'_>, value: u32, index: u32, layout: ObjectLayout, fallback: Import) {
        code.block(BlockType::Result(ValType::I64)).block(BlockType::Empty);
        if fallback == Import::VectorRef {
            self.is_vector(code, value);
        } else {
            self.is_object(code, value, layout);
        }
        code.i32_eqz().br_if(0);
        self.header(code, value);
        code.local_tee(self.scratch);
        self.item_count(code);
        code.local_get(index).i32_le_u().br_if(0);
        code.local_get(self.scratch)
            .local_get(index)
            .i32_const(3)
            .i32_shl()
            .i32_add()
            .i64_load(self.memarg(layout.items_offset()))
            .br(1)
            .end();
        code.local_get(value).local_get(index).call(self.function(fallback)).end();
    }

    /// Replaces the header address on the stack with the object's item count.
    fn item_count(&self, code: &mut InstructionSink<'_>) {
        code.i64_load(self.memarg(0)).i64_const(i64::from(LENGTH_SHIFT)).i64_shr_u().i32_wrap_i64();
    }

    /// `gc_car`: pushes the head of the pair `value`.
    pub fn car(&self, code: &mut InstructionSink<'_>, value: u32) {
        self.field(code, value, PAIR, PAIR_HEAD, Import::Car);
    }

    /// `gc_cdr`: pushes the tail of the pair `value`.
    pub fn cdr(&self, code: &mut InstructionSink<'_>, value: u32) {
        self.field(code, value, PAIR, PAIR_TAIL, Import::Cdr);
    }

    /// `gc_box_get`: pushes the value in the box `value`.
    pub fn box_get(&self, code: &mut InstructionSink<'_>, value: u32) {
        self.field(code, value, BOX, BOX_VALUE, Import::BoxGet);
    }

    /// `gc_vector_len`: pushes the length of the vector `value` as an `i32`.
    pub fn vector_len(&self, code: &mut InstructionSink<'_>, value: u32) {
        code.block(BlockType::Result(ValType::I32)).block(BlockType::Empty);
        self.is_vector(code, value);
        code.i32_eqz().br_if(0);
        self.header(code, value);
        self.item_count(code);
        code.br(1).end();
        code.local_get(value).call(self.function(Import::VectorLen)).end();
    }

    /// `gc_vector_ref`: pushes item `index` of the vector `value`.
    pub fn vector_ref(&self, code: &mut InstructionSink<'_>, value: u32, index: u32) {
        self.item(code, value, index, VECTOR, Import::VectorRef);
    }

    /// Pushes 1 if `value` is `#f`, `#nil` or `#none`, which a conditional treats as false, else 0.
    pub fn is_false(&self, code: &mut InstructionSink<'_>, value: u32) {
        code.local_get(value).i64_const(!FALSE_IDS as i64).i64_and().i64_const(FALSE as i64).i64_eq();
    }

    /// Pushes 1 if the kind of `value` ([`ragwort_vm_core::kind::Kind::of`]) is in `kinds`, else 0. Reads no memory.
    ///
    /// The tests come from `Kind::of` itself: whole classes of immediates, then runs of type numbers and of constant ids,
    /// each run one range check. When the other kinds need fewer tests, it tests those and negates the result.
    pub fn is_kind(&self, code: &mut InstructionSink<'_>, value: u32, kinds: Kinds) {
        let tests = KindTests::of(kinds);
        let others = KindTests::of(kinds.not());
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
        code.block(BlockType::Result(ValType::I32)).block(BlockType::Empty);
        self.is_object(code, value, STRUCT);
        code.i32_eqz().br_if(0);
        self.is_object(code, ty, STRUCT_TYPE);
        code.i32_eqz().br_if(0);
        self.header(code, value);
        // The type field holds the type's word index in its low 32 bits.
        code.i32_load(MemArg {
            offset: u64::from(STRUCT.field_offset(STRUCT_KIND)),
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
        code.block(BlockType::Result(ValType::I32)).block(BlockType::Empty);
        self.is_object(code, value, BOX);
        code.i32_eqz().br_if(0);
        self.header(code, value);
        code.local_get(new).i64_store(self.memarg(BOX.field_offset(BOX_VALUE)));
        self.write_barrier(code, value, Slot::Field(BOX, BOX_VALUE), new);
        code.i32_const(0).br(1).end();
        code.local_get(value).local_get(new).call(self.function(Import::BoxSet)).end();
    }

    /// `gc_vector_set`: stores `new` as item `index` of the mutable vector `value` and pushes 0.
    pub fn vector_set(&self, code: &mut InstructionSink<'_>, value: u32, index: u32, new: u32) {
        code.block(BlockType::Result(ValType::I32)).block(BlockType::Empty);
        self.is_object(code, value, VECTOR);
        code.i32_eqz().br_if(0);
        self.header(code, value);
        code.local_tee(self.scratch);
        self.item_count(code);
        code.local_get(index).i32_le_u().br_if(0);
        code.local_get(self.scratch)
            .local_get(index)
            .i32_const(3)
            .i32_shl()
            .i32_add()
            .local_get(new)
            .i64_store(self.memarg(VECTOR.items_offset()));
        self.write_barrier(code, value, Slot::Item(VECTOR, index), new);
        code.i32_const(0).br(1).end();
        code.local_get(value).local_get(index).local_get(new).call(self.function(Import::VectorSet)).end();
    }

    /// Applies the write barrier after a store of `value` into `slot` of `owner`. Overwrites the scratch local.
    ///
    /// Only a store of an object into a marked owner needs the collector. An unmarked owner is young, and a collection
    /// traces it anyway. For a marked owner, `gc_write_barrier` marks the slot's card dirty and, while a major
    /// collection marks, marks the stored object. So the call is skipped too when no major collection marks and the
    /// card is already dirty.
    pub fn write_barrier(&self, code: &mut InstructionSink<'_>, owner: u32, slot: Slot, value: u32) {
        code.block(BlockType::Empty);
        code.local_get(value).i32_wrap_i64().i32_const(TAG_MASK as i32).i32_and().i32_const(OBJECT_TAG as i32).i32_ne();
        code.br_if(0);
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
        self.word_index(code, owner);
        Self::slot_offset(code, slot);
        code.i32_add().local_tee(self.scratch);
        code.i32_const(PAGE.trailing_zeros() as i32)
            .i32_shr_u()
            .i32_const(RECORD_WORDS as i32)
            .i32_mul()
            .i32_const(3)
            .i32_shl()
            .global_get(self.records_base)
            .i32_add()
            .i64_load(self.memarg(CARDS_OFFSET as u32 * 8));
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
    fn mark_word(&self, code: &mut InstructionSink<'_>, owner: u32) {
        self.word_index(code, owner);
        code.i32_const(PAGE.trailing_zeros() as i32).i32_shr_u().i32_const(RECORD_WORDS as i32).i32_mul();
        self.word_index(code, owner);
        code.i32_const(6).i32_shr_u().i32_const((PAGE / 64 - 1) as i32).i32_and().i32_add();
        code.i32_const(3).i32_shl().global_get(self.records_base).i32_add();
        code.i64_load(self.memarg(MARKS_OFFSET as u32 * 8));
    }

    /// Pushes the word index of the header of `owner`, masked as the collector masks it.
    fn word_index(&self, code: &mut InstructionSink<'_>, owner: u32) {
        code.local_get(owner)
            .i64_const(i64::from(INDEX_SHIFT))
            .i64_shr_u()
            .i32_wrap_i64()
            .i32_const(INDEX_MASK as i32)
            .i32_and();
    }

    /// `gc_struct_ref`: pushes field `index` of the struct instance `value`.
    pub fn struct_ref(&self, code: &mut InstructionSink<'_>, value: u32, index: u32) {
        self.item(code, value, index, STRUCT, Import::StructRef);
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
    fn of(kinds: Kinds) -> Self {
        let mut classes = Vec::new();
        for class in Class::ALL {
            if kinds.has(class.kind()) {
                classes.push(class);
            }
        }
        // The last number scanned stands for every number above it.
        let mut types = Vec::new();
        for number in 0..=KIND_TYPES {
            if kinds.has(kind_of_type(number)) {
                let end = if number == KIND_TYPES {
                    TYPE_MASK + 1
                } else {
                    u64::from(number) + 1
                };
                Self::extend(&mut types, u64::from(number), end);
            }
        }
        let mut constants = Vec::new();
        for id in 0..=KIND_CONSTANTS {
            if kinds.has(kind_of_constant(id)) {
                let end = if id == KIND_CONSTANTS {
                    CHAR_BIT >> CONSTANT_SHIFT
                } else {
                    u64::from(id) + 1
                };
                Self::extend(&mut constants, u64::from(id), end);
            }
        }
        Self { classes, types, constants }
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
