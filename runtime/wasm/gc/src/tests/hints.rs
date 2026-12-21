use ragwort_common_types::gc::Value;
use ragwort_wasm_layout::{HINT_CELL_BYTES, HINT_CELLS_MAX, HINT_EPOCH_SHIFT};

use super::{cell_words, set_epoch};
use crate::test_ops::*;
use crate::abi::*;
use crate::{ERR_INVALID_ARG, ERR_NOT_FOUND, ERROR_SENTINEL, OK, last_error, with_arena_mut};

fn fix(n: i64) -> u64 {
    Value::fixnum(n).expect("fixnum").to_bits()
}

/// Returns the epoch, as the epoch word holds it.
fn epoch() -> u64 {
    super::EPOCH.get() >> HINT_EPOCH_SHIFT
}

/// Returns a table that maps fixnum 1 to 10 and 2 to 20, without a shape.
fn table() -> u64 {
    let table = gc_make_table();
    assert_eq!(gc_table_set(table, fix(1), fix(10)), OK);
    assert_eq!(gc_table_set(table, fix(2), fix(20)), OK);
    table
}

#[test]
fn a_hinted_read_fills_its_cell_and_answers_as_a_plain_read() {
    assert_eq!(gc_init(2 << 20, 4), OK);
    assert_eq!(gc_begin_step(), OK);
    let cells = gc_hint_cells(2);
    assert_ne!(cells, 0);
    let table = table();
    assert_eq!(gc_table_get_hinted(table, fix(2), cells + HINT_CELL_BYTES), fix(20));
    let [key, shape, position] = cell_words(cells + HINT_CELL_BYTES).expect("a cell");
    assert_eq!((key, shape, position), (fix(2), epoch() << HINT_EPOCH_SHIFT, 1));
    // A miss answers as `gc_table_get` does and leaves the cell as it was.
    assert_eq!(gc_table_get_hinted(table, fix(3), cells), ERROR_SENTINEL);
    assert_eq!(last_error(), ERR_NOT_FOUND as u32);
    assert_eq!(cell_words(cells), Some([0, 0, 0]));
    assert_eq!(gc_table_get_hinted(fix(1), fix(3), cells), gc_table_get(fix(1), fix(3)));
}

#[test]
fn only_a_cell_that_the_runtime_gave_is_filled() {
    assert_eq!(gc_init(2 << 20, 4), OK);
    assert_eq!(gc_begin_step(), OK);
    let cells = gc_hint_cells(2);
    let table = table();
    for wrong in [0, cells + 8, cells + 2 * HINT_CELL_BYTES, cells.wrapping_sub(HINT_CELL_BYTES)] {
        assert_eq!(gc_table_get_hinted(table, fix(1), wrong), ERROR_SENTINEL, "{wrong:#x}");
        assert_eq!(last_error(), ERR_INVALID_ARG as u32);
    }
    assert_eq!(cell_words(cells), Some([0, 0, 0]));
    for count in [0, HINT_CELLS_MAX + 1, u32::MAX] {
        assert_eq!(gc_hint_cells(count), 0);
        assert_eq!(last_error(), ERR_INVALID_ARG as u32);
    }
    // The cells of all calls together are capped too: this thread already has two. Without an arena no budget counts them.
    gc_reset();
    assert_eq!(gc_hint_cells(HINT_CELLS_MAX - 1), 0);
    assert_eq!(last_error(), crate::ERR_OUT_OF_MEMORY as u32);
    assert_ne!(gc_hint_cells(HINT_CELLS_MAX - 2), 0);
    assert_eq!(gc_hint_cells(1), 0);
}

/// Checks that the epoch is no longer `seen`, then stores it there.
fn changed(seen: &mut u64, what: &str) {
    let now = epoch();
    assert_ne!(now, *seen, "{what} kept the epoch");
    *seen = now;
}

/// The budget counts the cells, and a new arena counts the cells that are there already.
#[test]
fn the_budget_counts_the_cells() {
    assert_eq!(gc_init(2 << 20, 4), OK);
    let used = gc_used_bytes();
    assert_ne!(gc_hint_cells(1000), 0);
    assert_eq!(gc_used_bytes(), used + 1000 * HINT_CELL_BYTES);
    // More cells than the budget fails, and the cells that fit are still there.
    assert_eq!(gc_hint_cells(100_000), 0);
    assert_eq!(last_error(), crate::ERR_OUT_OF_MEMORY as u32);
    assert_eq!(gc_used_bytes(), used + 1000 * HINT_CELL_BYTES);
    assert_eq!(gc_init(2 << 20, 4), OK);
    assert_eq!(gc_used_bytes(), used + 1000 * HINT_CELL_BYTES);
    // An arena whose budget cannot hold the cells is not made.
    assert_eq!(gc_init(16 << 10, 4), -crate::ERR_OUT_OF_MEMORY);
}

/// A collection that moves nothing and frees no shape or symbol keeps the epoch, so a cell stays filled. A new arena changes
/// it.
#[test]
fn only_a_collection_that_frees_a_shape_or_moves_changes_the_epoch() {
    assert_eq!(gc_init(2 << 20, 4), OK);
    assert_eq!(gc_begin_step(), OK);
    let kept = epoch();
    // Garbage that holds no shape or symbol.
    for _ in 0..100 {
        gc_make_vector(10, fix(0));
        gc_cons(fix(1), fix(2));
    }
    assert_eq!(gc_collect_minor(), OK);
    assert_eq!(gc_trim(), OK);
    assert_eq!(epoch(), kept, "a minor collection that freed no shape changed the epoch");
    let mut seen = epoch();
    gc_reset();
    changed(&mut seen, "a reset");
    assert_eq!(gc_init(2 << 20, 4), OK);
    changed(&mut seen, "an init");
    // A step without a collection keeps it.
    let kept = epoch();
    assert_eq!(gc_begin_step(), OK);
    assert_eq!(gc_end_step(), OK);
    assert_eq!(epoch(), kept);
}

#[test]
fn the_epoch_wraps_to_one_and_zeroes_every_cell() {
    assert_eq!(gc_init(2 << 20, 4), OK);
    assert_eq!(gc_begin_step(), OK);
    let cells = gc_hint_cells(1);
    let table = table();
    set_epoch(u64::from(u32::MAX));
    assert_eq!(gc_table_get_hinted(table, fix(1), cells), fix(10));
    assert_eq!(cell_words(cells).expect("a cell")[1] >> HINT_EPOCH_SHIFT, u64::from(u32::MAX));
    gc_reset();
    assert_eq!(epoch(), 1);
    assert_eq!(cell_words(cells), Some([0, 0, 0]));
}

/// Interns `name` as a symbol, through a bytevector and a string.
fn sym(name: &str) -> u64 {
    let bytes = make_bytevector(name.len() as u32, 0);
    for (index, byte) in name.bytes().enumerate() {
        assert_eq!(bytevector_set(bytes, index as u32, u32::from(byte)), OK);
    }
    intern_symbol(string_from_bv(bytes, 0, name.len() as u32))
}

/// Makes a vector of `items`.
fn vector(items: &[u64]) -> u64 {
    let made = gc_make_vector(items.len() as u32, fix(0));
    for (index, &item) in items.iter().enumerate() {
        assert_eq!(gc_vector_set(made, index as u32, item), OK);
    }
    made
}

#[test]
fn a_collection_inside_a_step_that_frees_the_shape_changes_the_epoch() {
    assert_eq!(gc_init(2 << 20, 4), OK);
    assert_eq!(gc_begin_step(), OK);
    let cells = gc_hint_cells(1);
    let (a, b) = (sym("a"), sym("b"));
    let shape = gc_make_shape(vector(&[a, b]));
    let record = gc_make_shaped_table(shape, vector(&[fix(1), fix(2)]));
    assert_eq!(gc_set_root(0, gc_make_weak(shape)), OK);
    assert_eq!(gc_set_root(1, a), OK);
    assert_eq!(gc_table_get_hinted(record, a, cells), fix(1));
    let index = shape >> ragwort_wasm_layout::INDEX_SHIFT & ragwort_wasm_layout::INDEX_MASK;
    assert_eq!(cell_words(cells).expect("a cell")[1], super::EPOCH.get() | index);
    // Nothing keeps the record, so its shape dies in a collection inside the step, which never moves an object. The last
    // export call held no value.
    assert_eq!(gc_weak_get(gc_get_root(0)), shape);
    let before = epoch();
    gc_get_root(0);
    assert_eq!(with_arena_mut(Err(-1), |runtime| runtime.collect_for_call()), Ok(()));
    assert_ne!(gc_weak_get(gc_get_root(0)), shape, "the shape outlived the collection");
    assert_ne!(epoch(), before, "a collection inside the step kept the epoch, though it freed the shape");
}

/// A minor collection that frees a shape changes the epoch, even when its keys live on.
#[test]
fn a_minor_collection_that_frees_a_shape_changes_the_epoch() {
    assert_eq!(gc_init(2 << 20, 4), OK);
    assert_eq!(gc_begin_step(), OK);
    let (a, b) = (sym("a"), sym("b"));
    assert_eq!(gc_set_root(0, a), OK);
    assert_eq!(gc_set_root(1, b), OK);
    let kept = gc_make_shape(vector(&[a, b]));
    assert_eq!(gc_set_root(2, kept), OK);
    assert_eq!(gc_collect_minor(), OK);
    let before = epoch();
    let (a, b) = (gc_get_root(0), gc_get_root(1));
    // A shape of the same keys in another order, which nothing keeps.
    assert_ne!(gc_make_shape(vector(&[b, a])), ERROR_SENTINEL);
    assert_eq!(gc_collect_minor(), OK);
    assert_ne!(epoch(), before, "a minor collection freed a shape and kept the epoch");
}

/// Reads `key` of `table` through the cell at `cells`, and returns the cell's position word.
fn hinted_position(table: u64, key: u64, cells: u32) -> u64 {
    gc_table_get_hinted(table, key, cells);
    cell_words(cells).expect("a cell")[2]
}

/// A record remembers an absent key that is no object, or an interned symbol. A table without a shape and a host table never do.
#[test]
fn only_a_shape_of_the_arena_remembers_an_absent_key() {
    assert_eq!(gc_init(2 << 20, 4), OK);
    assert_eq!(gc_begin_step(), OK);
    let cells = gc_hint_cells(1);
    let (a, b, c) = (sym("a"), sym("b"), sym("c"));
    let shape = gc_make_shape(vector(&[a, b]));
    let record = gc_make_shaped_table(shape, vector(&[fix(1), fix(2)]));
    let absent = u64::from(ragwort_wasm_layout::HINT_ABSENT);
    for key in [c, fix(7)] {
        assert_eq!(gc_table_get_hinted(record, key, cells), gc_table_get(record, key));
        assert_eq!(last_error(), ERR_NOT_FOUND as u32);
        assert_eq!(cell_words(cells).expect("a cell")[2], absent);
    }
    assert_eq!(hinted_position(record, a, cells), 0);
    // A table without a shape.
    assert_eq!(hinted_position(table(), c, cells), 0);
    assert_eq!(hinted_position(table(), fix(9), cells), 0);
    assert_eq!(cell_words(cells).expect("a cell")[0], a);
    // A host table with the shape: this build has no host, and the read fails, but no cell is filled either way.
    let host = gc_make_host_table(5, shape, 0, 64, 0);
    assert_ne!(host, ERROR_SENTINEL);
    hinted_position(host, c, cells);
    assert_eq!(cell_words(cells).expect("a cell")[0], a);
}
