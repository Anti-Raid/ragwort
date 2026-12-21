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
//! The cells live outside the arena, in areas that `gc_hint_cells` makes and that stay for the life of the module, so a
//! module keeps their address through `gc_init` and `gc_reset`. Each arena's budget counts them.

use std::cell::{Cell, RefCell};

use ragwort_common_types::gc::Value;
use ragwort_common_types::table::Table;
use ragwort_wasm_layout::{HINT_ABSENT, HINT_CELL_BYTES, HINT_CELL_KEY, HINT_CELL_POSITION, HINT_CELL_SHAPE, HINT_CELLS_MAX, HINT_EPOCH_SHIFT};

use crate::{ERR_INVALID_ARG, ERR_NOT_FOUND, ERR_OUT_OF_MEMORY, ERR_TYPE, ERROR_SENTINEL, RUNTIME, SMALL, code, room, set_error, with_mutation_u64};

/// Words of one cell.
const CELL_WORDS: usize = (HINT_CELL_BYTES / 8) as usize;

thread_local! {
    /// The epoch shifted to its place in a cell's shape word. It starts at 1, so a zeroed cell matches no table.
    static EPOCH: Cell<u64> = const { Cell::new(1 << HINT_EPOCH_SHIFT) };
    /// The areas of cells that `gc_hint_cells` made.
    static AREAS: RefCell<Vec<Box<[Cell<u64>]>>> = const { RefCell::new(Vec::new()) };
    /// The arena's `Arena::hint_changes` when the epoch last changed.
    static SEEN: Cell<u64> = const { Cell::new(0) };
}

/// Starts a new epoch if a collection since the last call moved objects or freed a shape or a symbol. `changes` is
/// `Arena::hint_changes`. Every path that can collect calls it before compiled code runs again.
pub(crate) fn saw_changes(changes: u64) {
    if SEEN.get() != changes {
        SEEN.set(changes);
        new_epoch();
    }
}

/// Starts a new epoch for a new arena, whose objects reuse the word indices of the old one.
pub(crate) fn new_arena() {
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

/// Returns the byte address of the epoch word, a `u64` that holds the epoch shifted by `HINT_EPOCH_SHIFT`. It is a static,
/// so its address never changes and works before `gc_init`.
pub fn hint_epoch_addr() -> u32 {
    EPOCH.with(|epoch| epoch.as_ptr() as usize as u32)
}

/// Starts a new epoch, after which every cell misses. When the epoch would wrap, every cell is zeroed and it starts again at 1.
fn new_epoch() {
    let next = (EPOCH.get() >> HINT_EPOCH_SHIFT) + 1;
    if next >> (64 - HINT_EPOCH_SHIFT) != 0 {
        AREAS.with(|areas| {
            for area in areas.borrow().iter() {
                for word in area.iter() {
                    word.set(0);
                }
            }
        });
        EPOCH.set(1 << HINT_EPOCH_SHIFT);
    } else {
        EPOCH.set(next << HINT_EPOCH_SHIFT);
    }
}

/// Returns the address of `count` new zeroed cells, or 0 with the status: `ERR_INVALID_ARG` for 0 or more than
/// `HINT_CELLS_MAX` cells, `ERR_OUT_OF_MEMORY` if they do not fit. The cells stay as long as the module.
///
/// The arena's budget counts the cells, and `gc_init` counts all cells against the new arena's budget. All calls together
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
    AREAS.with(|areas| areas.borrow_mut().push(area));
    address
}

/// Fills the cell at byte address `cell`, if an area has a cell there.
fn fill(cell: u32, key: u64, shape: u64, position: u32) {
    AREAS.with(|areas| {
        for area in areas.borrow().iter() {
            let base = area.as_ptr() as usize as u32;
            let bytes = (area.len() * 8) as u32;
            if cell < base || cell - base >= bytes || !(cell - base).is_multiple_of(HINT_CELL_BYTES) {
                continue;
            }
            let first = ((cell - base) / 8) as usize;
            area[first + (HINT_CELL_KEY / 8) as usize].set(key);
            area[first + (HINT_CELL_SHAPE / 8) as usize].set(shape);
            area[first + (HINT_CELL_POSITION / 8) as usize].set(u64::from(position));
        }
    });
}

/// Returns whether a cell starts at byte address `cell`.
fn is_cell(cell: u32) -> bool {
    AREAS.with(|areas| {
        for area in areas.borrow().iter() {
            let base = area.as_ptr() as usize as u32;
            let bytes = (area.len() * 8) as u32;
            if cell >= base && cell - base < bytes {
                return (cell - base).is_multiple_of(HINT_CELL_BYTES);
            }
        }
        false
    })
}

/// Returns the value of `key` in `table`, as `gc_table_get` does, and fills the cell at byte address `cell` with where the
/// inline read finds it, when it can. The slow path of `FastPaths::table_ref_hinted`.
pub fn table_get_hinted(table: u64, key: u64, cell: u32) -> u64 {
    if !is_cell(cell) {
        set_error(ERR_INVALID_ARG);
        return ERROR_SENTINEL;
    }
    with_mutation_u64(|mc| {
        let table = Table::of(Value::from_bits(table)).ok_or(ERR_TYPE)?;
        if table.is_external() {
            // The cache may grow, and the host is asked only after the room is there.
            room(mc, SMALL)?;
        }
        let key = Value::from_bits(key);
        match table.find(mc, key).map_err(code)? {
            Some((found, value)) => {
                if let Some((shape, position)) = table.inline_place(mc, key, found.position).map_err(code)? {
                    fill(cell, key.to_bits(), EPOCH.get() | u64::from(shape), position);
                }
                Ok(value)
            }
            None => {
                if let Some(shape) = table.inline_absent(mc, key).map_err(code)? {
                    fill(cell, key.to_bits(), EPOCH.get() | u64::from(shape), HINT_ABSENT);
                }
                Err(ERR_NOT_FOUND)
            }
        }
    })
}

/// Sets the epoch, for tests of its wrap.
#[cfg(test)]
fn set_epoch(epoch: u64) {
    EPOCH.set(epoch << HINT_EPOCH_SHIFT);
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
