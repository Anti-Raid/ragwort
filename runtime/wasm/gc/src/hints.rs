//! The cells of the inline table read of compiled code, and the epoch that makes them stale. See `docs/wasm-abi/layout-barrier-and-inline-reads.md`, section 4.12.
//!
//! A cell remembers a key, the shape of the object that held its value and the key's position there. Compiled code
//! compares the cell with the key and the shape word it reads, and on a match reads the value at the position, with no
//! call. The collector does not see the cells: a shape or key can move or die, and another object can take its word
//! index. So a cell's shape word carries the epoch it was filled in, and the epoch changes when a collection moves objects or
//! frees a shape or a symbol ([`ragwort_common_types::gc::Arena::hint_changes`]).
//!
//! That is enough because a cell names only objects whose deaths are counted, or objects that those keep alive. A cell
//! names a shape only if the shape is held by the weak lists of the shape tree ([`Table::inline_place`]). A shape keeps
//! its keys alive, so the key of a cell with a shape lives as long as the shape. A cell without a shape names no object:
//! the read compares the entry's own key word. A cell that remembers an absent key names a shape and a key that is not an
//! object or is an interned symbol, which the intern table holds weakly ([`Table::inline_absent`]).
//!
//! The cell of a dot can also remember a field of a struct. It then has the number of the type that declares the field in
//! place of the shape word ([`ragwort_common_core::objects::StructType`]), and serves that type and its subtypes. No two types have the same number, so no collection makes such a cell stale. A shape word
//! is never a type's number: the numbers are below 2^32, and the epoch, which is in the upper half, is not 0.
//!
//! The cells live outside the arena, in areas that `gc_hint_cells` makes and that stay for the life of the module, so a
//! module keeps their address through `gch_init` and `gch_reset`. Each arena's budget counts them.

use std::cell::{Cell, RefCell};

use ragwort_common_core::objects::{Struct, StructFields, StructTypeFields};
use ragwort_common_core::structs::Structs;
use ragwort_common_core::{Fault, Fuel};
use ragwort_common_intrinsics::{Direct, Entry, Intrinsic, IntrinsicBackend, Operation};
use ragwort_common_types::gc::{Mutation, Value};
use ragwort_common_types::table::Table;
use ragwort_wasm_layout::{HINT_ABSENT, HINT_CELL_BYTES, HINT_CELL_DEPTH, HINT_CELL_KEY, HINT_CELL_POSITION, HINT_CELL_SHAPE, HINT_CELLS_MAX, HINT_EPOCH_SHIFT, TABLE_READS_SEED, TableReads};

use crate::{ERR_INVALID_ARG, ERR_NO_FIELD, ERR_NOT_FOUND, ERR_OUT_OF_MEMORY, ERR_TYPE, ERROR_SENTINEL, RUNTIME, code, set_error, with_mutation_u64};

/// Words of one cell.
const CELL_WORDS: usize = (HINT_CELL_BYTES / 8) as usize;
/// The multiplier of the linear congruential generator of [`one_in_eight`].
const MULTIPLIER: u32 = 1_664_525;

/// The record [`TableReads`], as the runtime writes it.
#[repr(C)]
struct Reads {
    epoch: Cell<u64>,
    seed: Cell<u64>,
}

const _: () = assert!(size_of::<Reads>() == size_of::<TableReads>() && std::mem::offset_of!(Reads, seed) as u32 == TABLE_READS_SEED);

/// Returns the epoch shifted to its place in a cell's shape word.
fn epoch_word() -> u64 {
    READS.with(|reads| reads.epoch.get())
}

fn set_epoch_word(word: u64) {
    READS.with(|reads| reads.epoch.set(word));
}

thread_local! {
    /// What compiled code reads for its inline table reads. The epoch starts at 1, so a zeroed cell matches no table.
    static READS: Reads = const { Reads { epoch: Cell::new(1 << HINT_EPOCH_SHIFT), seed: Cell::new(0) } };
    /// The areas of cells that `gc_hint_cells` made, by address: every miss looks for the area of its cell.
    static AREAS: RefCell<Vec<Box<[Cell<u64>]>>> = const { RefCell::new(Vec::new()) };
    /// The arena's `Arena::hint_changes` when the epoch last changed.
    static SEEN: Cell<u64> = const { Cell::new(0) };
    /// The state of the generator of [`one_in_eight`].
    static MISSES: Cell<u32> = const { Cell::new(0) };
    /// The cell of the running [`run_hinted`], for its entry point, which gets only the arguments of the operation.
    static RUNNING: Cell<Place> = const { Cell::new(Place { area: 0, first: 0 }) };
}

/// Starts a new epoch if a collection since the last call moved objects or freed a shape or a symbol. `changes` is
/// `Arena::hint_changes`. Every path that can collect calls it before compiled code runs again.
pub(crate) fn saw_changes(changes: u64) {
    if SEEN.get() != changes {
        SEEN.set(changes);
        new_epoch();
    }
}

/// Starts a new epoch for a new arena, whose objects reuse the word indices of the old one and whose hashes use `seed`.
pub(crate) fn new_arena(seed: u64) {
    READS.with(|reads| reads.seed.set(seed));
    SEEN.set(0);
    new_epoch();
}

/// Returns the bytes of all cells, which every arena's budget counts.
pub(crate) fn cell_bytes() -> usize {
    AREAS.with(|areas| {
        let mut words = 0;
        for area in areas.borrow().iter() {
            words += area.len();
        }
        words * 8
    })
}

/// Returns the byte address of the record [`TableReads`], whose first word holds the epoch shifted by `HINT_EPOCH_SHIFT`. It is a static,
/// so its address never changes and works before `gch_init`.
pub fn hint_epoch_addr() -> u32 {
    READS.with(|reads| reads.epoch.as_ptr() as usize as u32)
}

/// Starts a new epoch, after which every cell misses. When the epoch would wrap, every cell is zeroed and it starts again at 1.
fn new_epoch() {
    let next = (epoch_word() >> HINT_EPOCH_SHIFT) + 1;
    if next >> (64 - HINT_EPOCH_SHIFT) != 0 {
        AREAS.with(|areas| {
            for area in areas.borrow().iter() {
                for word in area.iter() {
                    word.set(0);
                }
            }
        });
        set_epoch_word(1 << HINT_EPOCH_SHIFT);
    } else {
        set_epoch_word(next << HINT_EPOCH_SHIFT);
    }
}

/// Returns the address of `count` new zeroed cells, or 0 with the status: `ERR_INVALID_ARG` for 0 or more than
/// `HINT_CELLS_MAX` cells, `ERR_OUT_OF_MEMORY` if they do not fit. The cells of a form go with it (see `free_cells`), and others stay as
/// long as the module.
///
/// The arena's budget counts the cells, and `gch_init` counts all cells against the new arena's budget. All calls together
/// give at most `HINT_CELLS_MAX` cells, so a module without an arena cannot take more.
pub fn hint_cells(count: u32) -> u32 {
    if count == 0 || count > HINT_CELLS_MAX {
        set_error(ERR_INVALID_ARG);
        return 0;
    }
    let words = count as usize * CELL_WORDS;
    if cell_bytes() / 8 + words > HINT_CELLS_MAX as usize * CELL_WORDS {
        set_error(ERR_OUT_OF_MEMORY);
        return 0;
    }
    let charged = RUNTIME.with(|cell| match cell.borrow().as_ref() {
        Some(runtime) => runtime.arena.charge_kept(words * 8).is_ok(),
        None => true,
    });
    if !charged {
        set_error(ERR_OUT_OF_MEMORY);
        return 0;
    }
    let mut cells: Vec<Cell<u64>> = Vec::new();
    if cells.try_reserve_exact(words).is_err() {
        set_error(ERR_OUT_OF_MEMORY);
        return 0;
    }
    for _ in 0..words {
        cells.push(Cell::new(0));
    }
    let area = cells.into_boxed_slice();
    let address = area.as_ptr() as usize as u32;
    AREAS.with(|areas| {
        let mut areas = areas.borrow_mut();
        let at = areas.partition_point(|other| (other.as_ptr() as usize as u32) < address);
        areas.insert(at, area);
    });
    address
}

/// Frees the cells that [`hint_cells`] gave at `address`, and returns their bytes, which the caller refunds. Returns 0 if there are none.
pub(crate) fn free_cells(address: u32) -> usize {
    AREAS.with(|areas| {
        let mut areas = areas.borrow_mut();
        let at = areas.partition_point(|area| (area.as_ptr() as usize as u32) < address);
        if areas.get(at).is_none_or(|area| area.as_ptr() as usize as u32 != address) {
            return 0;
        }
        areas.remove(at).len() * 8
    })
}

/// Where a cell lies in [`AREAS`].
#[derive(Clone, Copy)]
struct Place {
    area: usize,
    /// The number of the cell's first word in the area.
    first: usize,
}

impl Place {
    /// Returns the place of the cell at byte address `cell`, or `None` if no cell starts there.
    fn of(cell: u32) -> Option<Place> {
        AREAS.with(|areas| {
            let areas = areas.borrow();
            let number = areas.partition_point(|area| area.as_ptr() as usize as u32 <= cell).checked_sub(1)?;
            let area = areas.get(number)?;
            let offset = cell - area.as_ptr() as usize as u32;
            if (offset as usize) < area.len() * 8 && offset.is_multiple_of(HINT_CELL_BYTES) {
                Some(Place { area: number, first: (offset / 8) as usize })
            } else {
                None
            }
        })
    }

    /// Returns the key, the shape word and the position of the cell.
    fn read(self) -> [u64; 3] {
        AREAS.with(|areas| {
            let mut words = [0; 3];
            if let Some(area) = areas.borrow().get(self.area) {
                for (word, offset) in words.iter_mut().zip([HINT_CELL_KEY, HINT_CELL_SHAPE, HINT_CELL_POSITION]) {
                    *word = area[self.first + (offset / 8) as usize].get();
                }
            }
            words
        })
    }

    fn fill(self, key: u64, shape: u64, position: u32) {
        self.write(key, shape, u64::from(position));
    }

    /// Fills the cell with the field `position` of the struct type `number`, which has `depth` ancestors.
    fn fill_field(self, key: u64, number: u64, position: u32, depth: u32) {
        self.write(key, number, u64::from(position) | u64::from(depth) << (8 * (HINT_CELL_DEPTH - HINT_CELL_POSITION)));
    }

    fn write(self, key: u64, shape: u64, position: u64) {
        AREAS.with(|areas| {
            if let Some(area) = areas.borrow().get(self.area) {
                area[self.first + (HINT_CELL_KEY / 8) as usize].set(key);
                area[self.first + (HINT_CELL_SHAPE / 8) as usize].set(shape);
                area[self.first + (HINT_CELL_POSITION / 8) as usize].set(position);
            }
        });
    }

    /// Fills the cell with where a dot with the arguments `args`, which has just succeeded, found the field. `absent` says whether the cell may
    /// remember that a table lacks it.
    ///
    /// This is another search, so a cell that names another type or shape is filled at one access in eight.
    fn fill_for_dot<'gc>(self, mc: &Mutation<'gc>, args: &[Value<'gc>], absent: bool) {
        let [object, name, owner, ..] = *args else { return };
        if self.is_filled(name.to_bits()) && !one_in_eight() {
            return;
        }
        if let Some(instance) = object.downcast::<Struct>(mc) {
            let Some(kind) = instance.kind(mc) else { return };
            // A field that this access may read or write may be read or written in each type below the one that declares it.
            if let Some(field) = Structs(mc).field_named(kind, name, owner) {
                let known = Structs(mc).declaring(kind, field);
                if known.number(mc) != 0 {
                    self.fill_field(name.to_bits(), known.number(mc), field as u32, known.items(mc).len() as u32);
                }
            }
            return;
        }
        // The access is done, so a failure here only leaves the cell as it was.
        let Some(table) = Table::of(object) else { return };
        match table.find(mc, name) {
            Ok(Some((found, _))) => {
                if let Ok(Some((shape, position))) = table.inline_place(mc, name, found.position) {
                    self.fill(name.to_bits(), epoch_word() | u64::from(shape), position);
                }
            }
            Ok(None) if absent => {
                if let Ok(Some(shape)) = table.inline_absent(mc, name) {
                    self.fill(name.to_bits(), epoch_word() | u64::from(shape), HINT_ABSENT);
                }
            }
            _ => {}
        }
    }

    /// Returns whether the cell names a shape of this epoch or a struct type for `key`.
    fn is_filled(self, key: u64) -> bool {
        let [known, shape, _] = self.read();
        let epoch = shape >> HINT_EPOCH_SHIFT;
        known == key && shape != 0 && (epoch == 0 || epoch == epoch_word() >> HINT_EPOCH_SHIFT)
    }
}

/// Returns `true` one time in eight. A plain count could stay in step with a loop, and then pick the same site each time.
pub(crate) fn one_in_eight() -> bool {
    let next = MISSES.get().wrapping_mul(MULTIPLIER).wrapping_add(1);
    MISSES.set(next);
    next >> 29 == 0
}

/// Returns the value of `key` in `table`, as `gch_table_get` does, but fails with `ERR_NO_FIELD` if a strict table lacks the key, and fills the cell at byte address `cell` with where the
/// inline read finds it, when it can. The slow path of `FastPaths::table_ref_hinted`. If `table` is no table, the error names
/// `table-ref`. It does not show the default value, which is not passed here.
pub fn table_get_hinted(table: u64, key: u64, cell: u32) -> u64 {
    let Some(place) = Place::of(cell) else {
        set_error(ERR_INVALID_ARG);
        return ERROR_SENTINEL;
    };
    with_mutation_u64(|mc| {
        let Some(table) = Table::of(Value::from_bits(table)) else {
            crate::intrinsics::note_inline_failure(Intrinsic::TableRef, Fault::WrongType, &[table, key]);
            return Err(ERR_TYPE);
        };
        let key = Value::from_bits(key);
        match table.find(mc, key).map_err(code)? {
            Some((found, value)) => {
                if let Some((shape, position)) = table.inline_place(mc, key, found.position).map_err(code)? {
                    place.fill(key.to_bits(), epoch_word() | u64::from(shape), position);
                }
                Ok(value)
            }
            None if table.is_strict(mc) => {
                crate::intrinsics::note_inline_failure(Intrinsic::TableRef, Fault::NoField, &[table.value(mc).to_bits(), key.to_bits()]);
                Err(ERR_NO_FIELD)
            }
            None => {
                if let Some(shape) = table.inline_absent(mc, key).map_err(code)? {
                    place.fill(key.to_bits(), epoch_word() | u64::from(shape), HINT_ABSENT);
                }
                Err(ERR_NOT_FOUND)
            }
        }
    })
}

/// Runs `table-set!` on the top three slots below `sp`, the table, the key and the value, as `gci_table-set!` does, and fills the cell at
/// byte address `cell` with where the inline write finds the value, when it can. The slow path of `Helper::TableWrite`.
///
/// A write that adds the key gives the table another shape, so it does not fill the cell: the next table that comes to the same
/// place in the program lacks the key too.
pub fn table_set_hinted(cell: u32) -> u64 {
    run_hinted::<HintedSet>(cell, 3)
}

/// Runs `dot-ref` on the top three slots below `sp`, as `gci_dot-ref` does, and fills the cell at byte address `cell` with where the inline
/// read finds the field, when it can. The slow path of `Helper::DotRead`.
pub fn dot_ref_hinted(cell: u32) -> u64 {
    run_hinted::<HintedDotRef>(cell, 3)
}

/// Runs `dot-set!` on the top four slots below `sp`, as `gci_dot-set!` does, and fills the cell at byte address `cell` with where the inline
/// write finds the field, when it can. The slow path of `Helper::DotWrite`.
pub fn dot_set_hinted(cell: u32) -> u64 {
    run_hinted::<HintedDotSet>(cell, 4)
}

/// Runs `O` on the top `count` slots below `sp`, for the cell at byte address `cell`.
fn run_hinted<O: Direct>(cell: u32, count: u32) -> u64 {
    let Some(place) = Place::of(cell) else {
        set_error(ERR_INVALID_ARG);
        return ERROR_SENTINEL;
    };
    RUNNING.set(place);
    crate::intrinsics::call::<O>(count)
}

/// The entry point of `table-set!` for [`table_set_hinted`].
struct HintedSet;

impl Direct for HintedSet {
    const INTRINSIC: Intrinsic = Intrinsic::TableSet;

    fn run<'gc, B: IntrinsicBackend>(mc: &Mutation<'gc>, fuel: &mut Fuel, fault: &mut Fault, args: &[Value<'gc>]) -> Value<'gc> {
        Entry::returned(set_filling(mc, fuel, args), fault)
    }
}

/// The entry point of `dot-ref` for [`dot_ref_hinted`].
struct HintedDotRef;

impl Direct for HintedDotRef {
    const INTRINSIC: Intrinsic = Intrinsic::DotRef;

    fn run<'gc, B: IntrinsicBackend>(mc: &Mutation<'gc>, fuel: &mut Fuel, fault: &mut Fault, args: &[Value<'gc>]) -> Value<'gc> {
        let value = Operation::<{ Intrinsic::DotRef.to_u16() }>::run::<B>(mc, fuel, fault, args);
        if value != Value::VALUES {
            RUNNING.get().fill_for_dot(mc, args, true);
        }
        value
    }
}

/// The entry point of `dot-set!` for [`dot_set_hinted`].
struct HintedDotSet;

impl Direct for HintedDotSet {
    const INTRINSIC: Intrinsic = Intrinsic::DotSet;

    fn run<'gc, B: IntrinsicBackend>(mc: &Mutation<'gc>, fuel: &mut Fuel, fault: &mut Fault, args: &[Value<'gc>]) -> Value<'gc> {
        let table = args.first().copied().and_then(Table::of);
        let before = table.and_then(|table| table.shape(mc));
        let value = Operation::<{ Intrinsic::DotSet.to_u16() }>::run::<B>(mc, fuel, fault, args);
        // As with `table-set!`, a write that gave the table another shape does not fill the cell.
        let same = table.is_none_or(|table| before.is_some() && table.shape(mc) == before);
        if value != Value::VALUES && same {
            RUNNING.get().fill_for_dot(mc, args, false);
        }
        value
    }
}

/// Sets a key of a table, and fills the cell at [`RUNNING`] if the table had the key and has a shape.
///
/// Finding what to fill the cell with costs more than the write. So a cell that names another shape is filled at one write in eight: a
/// site that meets several shapes keeps one of them for a while.
fn set_filling<'gc>(mc: &Mutation<'gc>, fuel: &mut Fuel, args: &[Value<'gc>]) -> Result<Value<'gc>, Fault> {
    let [table, key, value] = *args else { return Err(Fault::Arity) };
    let table = Table::of(table).ok_or(Fault::WrongType)?;
    let before = table.shape(mc);
    let found = Intrinsic::table_set(mc, fuel, table, key, value)?;
    let cell = RUNNING.get();
    // The write is done, so a failure here only leaves the cell as it was.
    if before.is_some()
        && table.shape(mc) == before
        && (!cell.is_filled(key.to_bits()) || one_in_eight())
        && let Ok(Some((shape, position))) = table.inline_place(mc, key, found.position)
    {
        cell.fill(key.to_bits(), epoch_word() | u64::from(shape), position);
    }
    Ok(Value::VOID)
}

/// Sets the epoch, for tests of its wrap.
#[cfg(test)]
fn set_epoch(epoch: u64) {
    set_epoch_word(epoch << HINT_EPOCH_SHIFT);
}

/// Returns the key, shape word and position of the cell at byte address `cell`.
#[cfg(test)]
fn cell_words(cell: u32) -> Option<[u64; 3]> {
    AREAS.with(|areas| {
        for area in areas.borrow().iter() {
            let base = area.as_ptr() as usize as u32;
            if cell >= base && ((cell - base) as usize) < area.len() * 8 {
                let first = ((cell - base) / 8) as usize;
                let key = area[first + (HINT_CELL_KEY / 8) as usize].get();
                let shape = area[first + (HINT_CELL_SHAPE / 8) as usize].get();
                let position = area[first + (HINT_CELL_POSITION / 8) as usize].get();
                return Some([key, shape, position]);
            }
        }
        None
    })
}

#[cfg(test)]
#[path = "tests/hints.rs"]
mod tests;
