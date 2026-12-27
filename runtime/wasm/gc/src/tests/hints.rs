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
    super::epoch_word() >> HINT_EPOCH_SHIFT
}

/// Returns a table that maps fixnum 1 to 10 and 2 to 20, without a shape.
fn table() -> u64 {
    let table = gch_make_table();
    assert_eq!(gch_table_set(table, fix(1), fix(10)), OK);
    assert_eq!(gch_table_set(table, fix(2), fix(20)), OK);
    table
}

#[test]
fn a_hinted_read_fills_its_cell_and_answers_as_a_plain_read() {
    assert_eq!(gch_init(2 << 20, 4), OK);
    let cells = gc_hint_cells(2);
    assert_ne!(cells, 0);
    let table = table();
    assert_eq!(gc_table_get_hinted(table, fix(2), cells + HINT_CELL_BYTES), fix(20));
    let [key, shape, position] = cell_words(cells + HINT_CELL_BYTES).expect("a cell");
    assert_eq!((key, shape, position), (fix(2), epoch() << HINT_EPOCH_SHIFT, 1));
    // A miss answers as `gch_table_get` does and leaves the cell as it was.
    assert_eq!(gc_table_get_hinted(table, fix(3), cells), ERROR_SENTINEL);
    assert_eq!(last_error(), ERR_NOT_FOUND as u32);
    assert_eq!(cell_words(cells), Some([0, 0, 0]));
    assert_eq!(gc_table_get_hinted(fix(1), fix(3), cells), gch_table_get(fix(1), fix(3)));
}

/// Pushes the table, the key and the value, and writes through `cell`.
fn set_hinted(table: u64, key: u64, value: u64, cell: u32) -> u64 {
    for word in [table, key, value] {
        assert!(crate::coroutines::push(word) >= 0);
    }
    gc_table_set_hinted(cell)
}

#[test]
fn a_hinted_write_fills_its_cell_once_the_key_is_there() {
    assert_eq!(gch_init(2 << 20, 4), OK);
    let cells = gc_hint_cells(1);
    let x = sym("x");
    let table = gch_make_table();
    let depth = crate::coroutines::depth();
    // The first write adds the key, which gives the table another shape.
    assert_eq!(set_hinted(table, x, fix(1), cells), Value::VOID.to_bits());
    assert_eq!(cell_words(cells), Some([0, 0, 0]));
    assert_eq!(set_hinted(table, x, fix(2), cells), Value::VOID.to_bits());
    let filled = cell_words(cells).expect("a cell");
    assert_eq!((filled[0], filled[1] >> HINT_EPOCH_SHIFT, filled[2]), (x, epoch(), 0));
    assert_ne!(filled[1] as u32, 0, "the cell names the shape");
    assert_eq!(gch_table_get(table, x), fix(2));
    // A failed write reports as `gci_table-set!` does, pops its arguments and leaves the cell.
    assert_eq!(gch_table_freeze(table), OK);
    assert_eq!(set_hinted(table, x, fix(3), cells), ERROR_SENTINEL);
    assert_eq!(last_error(), crate::ERR_IMMUTABLE as u32);
    assert_eq!((cell_words(cells), gch_table_get(table, x)), (Some(filled), fix(2)));
    assert_eq!(set_hinted(fix(1), x, fix(3), cells), ERROR_SENTINEL);
    assert_eq!((last_error(), cell_words(cells)), (crate::ERR_TYPE as u32, Some(filled)));
    assert_eq!(crate::coroutines::depth(), depth);
    // Without a cell it writes nothing and leaves the arguments.
    let other = gch_make_table();
    assert_eq!(set_hinted(other, x, fix(3), cells + 8), ERROR_SENTINEL);
    assert_eq!((last_error(), crate::coroutines::depth(), gch_table_len(other)), (ERR_INVALID_ARG as u32, depth + 3, 0));
}

/// A site that meets other shapes, or only adds keys, still fills its cell again once it writes to one shape.
#[test]
fn the_cell_of_a_write_follows_the_site_to_another_shape() {
    assert_eq!(gch_init(2 << 20, 4), OK);
    let cells = gc_hint_cells(1);
    let (x, y) = (sym("x"), sym("y"));
    let (one, other) = (gch_make_table(), gch_make_table());
    for table in [one, other] {
        assert_eq!(gch_table_set(table, x, fix(0)), OK);
    }
    assert_eq!(gch_table_set(other, y, fix(0)), OK);
    for turn in 0..20 {
        let added = gch_make_table();
        assert_eq!(set_hinted(added, x, fix(turn), cells), Value::VOID.to_bits());
        assert_eq!(gch_table_get(added, x), fix(turn));
    }
    assert_eq!(cell_words(cells).expect("a cell")[1], 0, "adding a key filled the cell");
    let mut last = 0;
    for table in [one, other, one] {
        let mut turn = 0;
        while cell_words(cells).expect("a cell")[1] == last {
            turn += 1;
            assert!(turn < 200, "the cell never followed");
            assert_eq!(set_hinted(table, x, fix(turn), cells), Value::VOID.to_bits());
            assert_eq!(gch_table_get(table, x), fix(turn));
        }
        last = cell_words(cells).expect("a cell")[1];
    }
}

/// The areas lie wherever the allocator puts them, in any order.
#[test]
fn every_cell_of_many_areas_is_found() {
    let mut cells = Vec::new();
    for turn in 0..60 {
        let count = turn * 37 % 101 + 1;
        cells.push((gc_hint_cells(count), count));
    }
    assert!(!cells.is_sorted(), "the areas happen to lie in order, so this tests nothing");
    for (first, count) in cells {
        assert_ne!(first, 0);
        for number in 0..count {
            assert!(super::Place::of(first + number * HINT_CELL_BYTES).is_some(), "cell {number} of {count}");
        }
    }
}

#[test]
fn only_a_cell_that_the_runtime_gave_is_filled() {
    assert_eq!(gch_init(2 << 20, 4), OK);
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
    gch_reset();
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
    assert_eq!(gch_init(2 << 20, 4), OK);
    let used = gch_used_bytes();
    assert_ne!(gc_hint_cells(1000), 0);
    assert_eq!(gch_used_bytes(), used + 1000 * HINT_CELL_BYTES);
    // More cells than the budget fails, and the cells that fit are still there.
    assert_eq!(gc_hint_cells(100_000), 0);
    assert_eq!(last_error(), crate::ERR_OUT_OF_MEMORY as u32);
    assert_eq!(gch_used_bytes(), used + 1000 * HINT_CELL_BYTES);
    assert_eq!(gch_init(2 << 20, 4), OK);
    assert_eq!(gch_used_bytes(), used + 1000 * HINT_CELL_BYTES);
    // An arena whose budget cannot hold the cells is not made.
    assert_eq!(gch_init(16 << 10, 4), -crate::ERR_OUT_OF_MEMORY);
}

/// A collection that moves nothing and frees no shape or symbol keeps the epoch, so a cell stays filled. A new arena changes
/// it.
#[test]
fn only_a_collection_that_frees_a_shape_or_moves_changes_the_epoch() {
    assert_eq!(gch_init(2 << 20, 4), OK);
    let kept = epoch();
    // Garbage that holds no shape or symbol.
    for _ in 0..100 {
        make_vector(10, fix(0));
        gc_cons(fix(1), fix(2));
    }
    assert_eq!(gch_collect_minor(), OK);
    assert_eq!(gch_trim(), OK);
    assert_eq!(epoch(), kept, "a minor collection that freed no shape changed the epoch");
    let mut seen = epoch();
    gch_reset();
    changed(&mut seen, "a reset");
    assert_eq!(gch_init(2 << 20, 4), OK);
    changed(&mut seen, "an init");
    // A run without a collection keeps it.
    let kept = epoch();
    assert_eq!(epoch(), kept);
}

#[test]
fn the_epoch_wraps_to_one_and_zeroes_every_cell() {
    assert_eq!(gch_init(2 << 20, 4), OK);
    let cells = gc_hint_cells(1);
    let table = table();
    set_epoch(u64::from(u32::MAX));
    assert_eq!(gc_table_get_hinted(table, fix(1), cells), fix(10));
    assert_eq!(cell_words(cells).expect("a cell")[1] >> HINT_EPOCH_SHIFT, u64::from(u32::MAX));
    gch_reset();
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
#[test]
fn a_collection_for_a_call_that_frees_the_shape_changes_the_epoch() {
    assert_eq!(gch_init(2 << 20, 4), OK);
    let cells = gc_hint_cells(1);
    let (a, b) = (sym("a"), sym("b"));
    let shape = shape_of(&[a, b]);
    let record = shaped_table(shape, &[fix(1), fix(2)]);
    set_root(0, make_weak(shape));
    set_root(1, a);
    assert_eq!(gc_table_get_hinted(record, a, cells), fix(1));
    let index = shape >> ragwort_wasm_layout::INDEX_SHIFT & ragwort_wasm_layout::INDEX_MASK;
    assert_eq!(cell_words(cells).expect("a cell")[1], super::epoch_word() | index);
    // Nothing keeps the record, so its shape dies in a collection for a call, which never moves an object. The last
    // export call held no value.
    assert_eq!(weak_get(root(0)), shape);
    let before = epoch();
    gc_heap_base();
    assert_eq!(with_arena_mut(Err(-1), |runtime| runtime.collect_for_call()), Ok(()));
    assert_ne!(weak_get(root(0)), shape, "the shape outlived the collection");
    assert_ne!(epoch(), before, "a collection for a call kept the epoch, though it freed the shape");
}

/// A minor collection that frees a shape changes the epoch, even when its keys live on.
#[test]
fn a_minor_collection_that_frees_a_shape_changes_the_epoch() {
    assert_eq!(gch_init(2 << 20, 4), OK);
    let (a, b) = (sym("a"), sym("b"));
    set_root(0, a);
    set_root(1, b);
    let kept = shape_of(&[a, b]);
    set_root(2, kept);
    assert_eq!(gch_collect_minor(), OK);
    let before = epoch();
    let (a, b) = (root(0), root(1));
    // A shape of the same keys in another order, which nothing keeps.
    assert_ne!(shape_of(&[b, a]), ERROR_SENTINEL);
    assert_eq!(gch_collect_minor(), OK);
    assert_ne!(epoch(), before, "a minor collection freed a shape and kept the epoch");
}

/// Reads `key` of `table` through the cell at `cells`, and returns the cell's position word.
fn hinted_position(table: u64, key: u64, cells: u32) -> u64 {
    gc_table_get_hinted(table, key, cells);
    cell_words(cells).expect("a cell")[2]
}

/// A record remembers an absent key that is no object, or an interned symbol. A table without a shape never does.
#[test]
fn only_a_shape_remembers_an_absent_key() {
    assert_eq!(gch_init(2 << 20, 4), OK);
    let cells = gc_hint_cells(1);
    let (a, b, c) = (sym("a"), sym("b"), sym("c"));
    let shape = shape_of(&[a, b]);
    let record = shaped_table(shape, &[fix(1), fix(2)]);
    let absent = u64::from(ragwort_wasm_layout::HINT_ABSENT);
    for key in [c, fix(7)] {
        assert_eq!(gc_table_get_hinted(record, key, cells), gch_table_get(record, key));
        assert_eq!(last_error(), ERR_NOT_FOUND as u32);
        assert_eq!(cell_words(cells).expect("a cell")[2], absent);
    }
    assert_eq!(hinted_position(record, a, cells), 0);
    // A table without a shape.
    assert_eq!(hinted_position(table(), c, cells), 0);
    assert_eq!(hinted_position(table(), fix(9), cells), 0);
    assert_eq!(cell_words(cells).expect("a cell")[0], a);
}

/// Registers a form of ten functions from `start` on, with a program vector in root slot `root`, a guard and a cell. Returns the
/// address of the cell.
fn add_form(start: u32, root: u32) -> u32 {
    let cells = gc_hint_cells(1);
    assert_ne!(cells, 0);
    set_root(root, make_vector(3, Value::NULL.to_bits()));
    assert_eq!(gcc_add_sites(start, 10, root, 2, cells), OK);
    assert_eq!(gcc_add_guard(start + 3, start + 4, 0), OK);
    cells
}

#[test]
fn a_form_that_nothing_can_run_gives_back_its_cells_and_guards() {
    use crate::coroutines::records::guards;
    assert_eq!(gch_init(2 << 20, 4), OK);
    let first = add_form(100, 0);
    let second = add_form(200, 1);
    assert_eq!(gch_collect(), OK);
    let before = gch_used_bytes();
    for _ in 0..3 {
        let kept = add_form(100, 0);
        set_root(2, gcc_make_closure(105, 0, 0));
        let dropped = add_form(200, 1);
        assert_eq!(gch_collect(), OK);
        assert_eq!((cell_words(kept).is_some(), cell_words(dropped)), (true, None));
        assert_eq!(guards(), 1);
        set_root(2, 0);
        assert_eq!(gch_collect(), OK);
        assert_eq!((cell_words(kept), guards()), (None, 0));
        assert_eq!(gch_used_bytes(), before);
    }
    assert_eq!((cell_words(first), cell_words(second)), (None, None));
}

#[test]
fn a_new_arena_forgets_the_forms_of_the_old_one() {
    assert_eq!(gch_init(2 << 20, 4), OK);
    let of_the_host = gc_hint_cells(1);
    let of_a_form = add_form(100, 0);
    assert_eq!(gch_init(2 << 20, 4), OK);
    assert_eq!((cell_words(of_the_host), cell_words(of_a_form)), (Some([0; 3]), None));
    assert_eq!(crate::coroutines::records::guards(), 0);
    let again = add_form(100, 0);
    gch_reset();
    assert_eq!((cell_words(of_the_host), cell_words(again)), (Some([0; 3]), None));
}

#[test]
fn a_form_that_does_not_fit_gives_back_its_cells() {
    assert_eq!(gch_init(2 << 20, 4), OK);
    let cells = gc_hint_cells(1);
    set_root(0, make_vector(3, Value::NULL.to_bits()));
    // The list of the functions' forms would take 4 MB.
    assert_eq!(gcc_add_sites(1 << 20, 10, 0, 2, cells), -crate::ERR_OUT_OF_MEMORY);
    assert_eq!(cell_words(cells), None);
}

fn list(items: &[u64]) -> u64 {
    let mut list = Value::NULL.to_bits();
    for item in items.iter().rev() {
        list = gc_cons(*item, list);
    }
    list
}

/// Returns an instance with the fields 1, 2, .. of a new type with the fields `names`, all mutable.
fn instance(names: &[&str]) -> u64 {
    let (mut fields, mut flags) = (Vec::new(), Vec::new());
    let mut args = Vec::new();
    for (index, name) in names.iter().enumerate() {
        fields.push(sym(name));
        flags.push(fix(1));
        args.push(fix(index as i64 + 1));
    }
    args.insert(0, make_struct_type(sym("s"), Value::FALSE.to_bits(), list(&fields), list(&flags), fix(0)));
    intrinsic("make-struct", &args)
}

fn dot(cell: u32, args: &[u64]) -> u64 {
    for word in args {
        assert!(crate::coroutines::push(*word) >= 0);
    }
    if args.len() == 3 {
        gcc_dot_ref_hinted(cell)
    } else {
        gcc_dot_set_hinted(cell)
    }
}

#[test]
fn a_dot_fills_its_cell_with_the_number_of_a_type() {
    assert_eq!(gch_init(2 << 20, 4), OK);
    let cells = gc_hint_cells(2);
    let (x, no) = (sym("x"), Value::FALSE.to_bits());
    let (one, other) = (instance(&["x"]), instance(&["y", "x"]));
    let depth = crate::coroutines::depth();
    assert_eq!(dot(cells, &[one, x, no]), fix(1));
    let filled = cell_words(cells).expect("a cell");
    assert_eq!((filled[0], filled[2]), (x, 0));
    assert!(filled[1] != 0 && filled[1] >> HINT_EPOCH_SHIFT == 0, "the cell has no number of a type: {filled:?}");
    // A cell that knows a type goes to another one after some reads.
    let mut turns = 0;
    while cell_words(cells) == Some(filled) {
        turns += 1;
        assert!(turns < 200, "the cell never followed");
        assert_eq!(dot(cells, &[other, x, no]), fix(2));
    }
    let followed = cell_words(cells).expect("a cell");
    assert_eq!((followed[0], followed[2]), (x, 1));
    assert_ne!(followed[1], filled[1], "two types have one number");
    let write = cells + HINT_CELL_BYTES;
    assert_eq!(dot(write, &[one, x, no, fix(9)]), Value::VOID.to_bits());
    assert_eq!(cell_words(write), Some(filled));
    assert_eq!(dot(cells, &[one, x, no]), fix(9));
    // A field that is not there, or an object of another kind, leaves the cell.
    let before = cell_words(cells);
    assert_eq!(dot(cells, &[one, sym("z"), no]), ERROR_SENTINEL);
    assert_eq!(dot(cells, &[fix(1), x, no]), ERROR_SENTINEL);
    assert_eq!((cell_words(cells), crate::coroutines::depth()), (before, depth));
}

#[test]
fn the_types_of_a_new_arena_have_new_numbers() {
    let mut numbers = Vec::new();
    for _ in 0..2 {
        assert_eq!(gch_init(2 << 20, 4), OK);
        let cells = gc_hint_cells(1);
        for _ in 0..3 {
            let made = instance(&["x"]);
            // The cell of an older type is filled at one read in eight.
            let before = cell_words(cells).expect("a cell")[1];
            while cell_words(cells).expect("a cell")[1] == before {
                assert_eq!(dot(cells, &[made, sym("x"), Value::FALSE.to_bits()]), fix(1));
            }
            numbers.push(cell_words(cells).expect("a cell")[1]);
        }
    }
    let count = numbers.len();
    numbers.sort_unstable();
    numbers.dedup();
    assert_eq!(numbers.len(), count);
}

/// The cell names the type that declares the field, so the instances of its subtypes find it filled.
#[test]
fn a_dot_on_a_subtype_fills_its_cell_with_the_type_that_declares_the_field() {
    assert_eq!(gch_init(2 << 20, 4), OK);
    let cells = gc_hint_cells(4);
    let no = Value::FALSE.to_bits();
    let (x, y) = (sym("x"), sym("y"));
    let above = make_struct_type(sym("a"), no, list(&[x]), list(&[fix(1)]), fix(0));
    let below = make_struct_type(sym("b"), above, list(&[y]), list(&[fix(1)]), fix(0));
    let last = make_struct_type(sym("c"), below, list(&[sym("z")]), list(&[fix(1)]), fix(0));
    let one = intrinsic("make-struct", &[above, fix(1)]);
    let two = intrinsic("make-struct", &[below, fix(1), fix(2)]);
    let three = intrinsic("make-struct", &[last, fix(1), fix(2), fix(3)]);
    let mut filled = Vec::new();
    for (index, (object, name, value)) in [(one, x, 1), (three, x, 1), (two, y, 2), (three, y, 2)].into_iter().enumerate() {
        let cell = cells + index as u32 * HINT_CELL_BYTES;
        assert_eq!(dot(cell, &[object, name, no]), fix(value));
        filled.push(cell_words(cell).expect("a cell"));
    }
    assert_eq!(filled[0], filled[1]);
    assert_eq!(filled[2], filled[3]);
    assert_ne!(filled[0][1], filled[2][1]);
    // The position is the low half of the word, and the number of ancestors the high half.
    assert_eq!((filled[0][2], filled[2][2]), (0, 1 | 1 << 32));
}
