//! Tests that act as compiled code: they write frames into the window's segment and move `sp`.

use ragwort_common_types::gc::Value;
use ragwort_common_types::gc::raw::Raw;
use ragwort_common_types::gc::slot;

use crate::abi::*;
use crate::test_ops::{continuation_winders, coroutine_state, root, set_root};
use ragwort_common_core::Fault;
use ragwort_common_types::string::Strings;
use ragwort_common_types::symbol::Symbols;
use ragwort_wasm_layout::{
    ContinuationKind, ENTRY_RECORD_SLOTS, HOST_CO_YIELD, HOST_YIELD, LINK_RECORD_SLOTS, RECORD_HEADER_SLOTS, RECORD_MARKED, RECORD_RESUME_SHIFT, RecordKind, START_BODY,
    START_RECORD_SLOTS, Support,
};

use crate::{CORO_DEAD, CORO_FAILED, CORO_SUSPENDED, CORO_WAITING, ERR_INVALID_ARG, ERR_OUT_OF_BOUNDS, ERROR_SENTINEL, OK, WasmCoroutine, WasmCoroutineFields, stress_collections, with_arena_mut};

use super::{DEFAULT_SLOTS, MAIN_SLOTS, SLOT, push};

fn fix(n: i64) -> u64 {
    Value::fixnum(n).expect("fixnum").to_bits()
}

/// Writes `bits` to slot `index` of the current segment.
fn set_slot(index: usize, bits: u64) {
    with_arena_mut((), |rt| {
        rt.arena.mutate(|mc| {
            let (segment, _) = rt.stacks.place(mc, Value::from_bits(rt.stacks.current)).expect("a segment");
            segment.slots(mc).set(mc, index, Value::from_bits(bits));
        });
    });
}

/// Writes `bits` to slot `index` of the current segment as compiled code does, without a write barrier.
fn set_unseen_slot(index: usize, bits: u64) {
    with_arena_mut((), |rt| {
        rt.arena.mutate(|mc| {
            let (segment, _) = rt.stacks.place(mc, Value::from_bits(rt.stacks.current)).expect("a segment");
            segment.item_slots::<slot::u64>(mc).words()[index].set(bits);
        });
    });
}

/// Reads slot `index` of the current segment.
fn slot(index: usize) -> u64 {
    with_arena_mut(0, |rt| {
        rt.arena.mutate(|mc| {
            let (segment, _) = rt.stacks.place(mc, Value::from_bits(rt.stacks.current)).expect("a segment");
            segment.slots(mc).get(index).to_bits()
        })
    })
}

/// Moves `sp` to `slots` slots above `base`.
fn set_sp(slots: usize) {
    with_arena_mut((), |rt| rt.stacks.window.sp.set(rt.stacks.window.base.get() + slots * SLOT));
}

/// Returns how many slots lie below `sp`.
fn sp() -> usize {
    with_arena_mut(0, |rt| (rt.stacks.window.sp.get() - rt.stacks.window.base.get()) / SLOT)
}

/// Returns the slots of the current segment.
fn len() -> usize {
    with_arena_mut(0, |rt| (rt.stacks.window.end.get() - rt.stacks.window.base.get()) / SLOT)
}

fn frame() -> usize {
    with_arena_mut(0, |rt| rt.stacks.window.frame.get())
}

/// Moves the window's `frame` to byte offset `offset`.
fn set_frame(offset: usize) {
    with_arena_mut((), |rt| rt.stacks.window.frame.set(offset));
}

/// The funcref-table index that the tests give the support module's first function.
const SUPPORT: u32 = 100;

/// Returns the funcref-table index of support function `which`.
fn support(which: Support) -> u32 {
    SUPPORT + which as u32
}

/// Starts a step of a new arena of `limit` bytes with `roots` host roots, with the support module at [`SUPPORT`].
fn start(limit: u32, roots: u32) {
    assert_eq!(gc_init(limit, roots), OK);
    assert_eq!(gc_set_support(SUPPORT), OK);
    assert_eq!(gc_begin_step(), OK);
}

/// Writes a record at slot `at` that returns into function `resume`: its header, then `values`.
fn write_record(at: usize, parent: usize, resume: u32, kind: RecordKind, values: &[u64]) {
    set_slot(at, parent as u64 | u64::from(resume) << RECORD_RESUME_SHIFT);
    set_slot(at + 1, kind.size_word(RECORD_HEADER_SLOTS + values.len() as u32));
    set_slot(at + 2, Value::NULL.to_bits());
    for (index, value) in values.iter().enumerate() {
        set_slot(at + RECORD_HEADER_SLOTS as usize + index, *value);
    }
}

/// Writes the entry record of a run at slot `at`, whose marks are `marks` and winders `winders`, and makes it the top record.
fn write_entry(at: usize, parent: usize, marks: u64, winders: u64) {
    let below = with_arena_mut(0, |rt| rt.stacks.window.delimiter.replace(at * SLOT)) as u64;
    write_record(at, parent, support(Support::ReturnToHost), RecordKind::Entry, &[winders, below]);
    set_slot(at, slot(at) | RECORD_MARKED);
    set_slot(at + 2, marks);
    set_frame(at * SLOT);
    set_sp(at + ENTRY_RECORD_SLOTS as usize);
}

/// Returns the window's `value`.
fn value() -> u64 {
    with_arena_mut(0, |rt| rt.stacks.window.value.get())
}

/// Returns the window's `marks`.
fn marks() -> u64 {
    with_arena_mut(0, |rt| rt.stacks.window.marks.get())
}

/// Returns the window's `winders`.
fn winders() -> u64 {
    with_arena_mut(0, |rt| rt.stacks.window.winders.get())
}

/// Sets the window's `marks` and `winders`.
fn set_registers(marks: u64, winders: u64) {
    with_arena_mut((), |rt| {
        rt.stacks.window.marks.set(marks);
        rt.stacks.window.winders.set(winders);
    });
}

/// Returns the resume function of the record at byte offset `at`.
fn resume_of(at: usize) -> u32 {
    (slot(at / SLOT) >> RECORD_RESUME_SHIFT) as u32
}

/// Returns the symbol `name`.
fn symbol(name: &str) -> u64 {
    with_arena_mut(0, |rt| {
        rt.arena.mutate(|mc| {
            let symbols = Symbols::of_arena(mc).expect("symbols");
            symbols.intern_str(&Strings::new(mc), name).expect("room").value(mc).to_bits()
        })
    })
}

/// Returns the body of coroutine `co`.
fn proc_of(co: u64) -> u64 {
    with_arena_mut(0, |rt| {
        rt.arena.mutate(|mc| Value::from_bits(co).downcast::<WasmCoroutine>(mc).expect("a coroutine").proc(mc).to_bits())
    })
}

/// Returns the finalizers of coroutine `co`.
fn finalizers_of(co: u64) -> u64 {
    with_arena_mut(0, |rt| {
        rt.arena.mutate(|mc| Value::from_bits(co).downcast::<WasmCoroutine>(mc).expect("a coroutine").finalizers(mc).to_bits())
    })
}

/// Returns the index in `Fault::KINDS` of fault kind `name`.
fn kind(name: &str) -> i32 {
    Fault::KINDS.iter().position(|kind| *kind == name).expect("a fault kind") as i32
}

#[test]
fn a_coroutine_keeps_its_frames_across_a_collection() {
    start(4 << 20, 1);
    let no = Value::FALSE.to_bits();
    // The main program has two slots of frames.
    set_slot(0, fix(1));
    set_slot(1, fix(2));
    set_sp(2);
    let co = gc_make_coroutine(no, 16);
    set_root(0, co);
    // A new coroutine's top record is its start record, which calls the body with the value.
    assert_eq!(gc_coroutine_resume(co, fix(5)), 0);
    assert_eq!(value(), fix(5));
    assert_eq!(gc_coroutine_current(), co);
    assert_eq!((sp(), len()), (START_RECORD_SLOTS as usize, 16));
    assert_eq!(slot(0), u64::from(support(Support::Start)) << RECORD_RESUME_SHIFT);
    assert_eq!(slot(1), RecordKind::Start.size_word(START_RECORD_SLOTS));
    assert_eq!(slot(START_BODY as usize), no);
    // The body made a continuation call whose record holds a pair nothing else reaches.
    let pair = gc_cons(fix(7), fix(8));
    write_record(4, 0, 7, RecordKind::Call, &[pair]);
    set_frame(32);
    set_sp(8);
    assert_eq!(gc_coroutine_suspend(fix(6)), 0);
    assert_eq!((gc_coroutine_current(), value()), (no, fix(6)));
    assert_eq!((sp(), slot(1)), (2, fix(2)));
    assert_eq!(gc_end_step(), OK);
    assert_eq!(gc_collect(), OK);
    assert_eq!(gc_begin_step(), OK);
    assert_eq!(sp(), 2);

    assert_eq!(gc_coroutine_resume(co, fix(9)), 32);
    assert_eq!((sp(), frame()), (8, 32));
    assert_eq!(gc_car(slot(7)), fix(7));
    assert_eq!(gc_cdr(slot(7)), fix(8));
    assert_eq!(gc_coroutine_finish(fix(10)), 0);
    assert_eq!(coroutine_state(co), CORO_DEAD);
    assert_eq!((gc_coroutine_current(), sp(), value()), (no, 2, fix(10)));
    assert_eq!(gc_end_step(), OK);
    gc_reset();
}

#[test]
fn the_main_coroutine_is_one_object_also_while_another_runs() {
    start(4 << 20, 2);
    let no = Value::FALSE.to_bits();
    let co = gc_make_coroutine(no, 16);
    set_root(0, co);
    // Its first use is while another coroutine runs.
    assert_eq!(gc_coroutine_resume(co, fix(5)), 0);
    let main = gc_main_coroutine();
    set_root(1, main);
    assert_ne!(main, co);
    assert_eq!((gc_running(), gc_coroutine_current()), (co, co));
    assert_eq!(gc_coroutine_suspend(fix(6)), 0);
    assert_eq!((gc_running(), gc_main_coroutine()), (main, main));
    gc_reset();
}

#[test]
fn a_suspended_coroutine_goes_back_to_the_coroutine_that_resumed_it() {
    start(4 << 20, 2);
    let no = Value::FALSE.to_bits();
    write_entry(0, 0, Value::NULL.to_bits(), Value::NULL.to_bits());
    let outer = gc_make_coroutine(no, 16);
    let inner = gc_make_coroutine(no, 16);
    set_root(0, outer);
    set_root(1, inner);
    assert_eq!(gc_coroutine_resume(outer, no), 0);
    write_record(4, 0, 7, RecordKind::Call, &[]);
    set_frame(32);
    set_sp(7);
    assert_eq!(gc_coroutine_resume(inner, no), 0);
    // A running coroutine cannot be resumed again: the resume raises, and no guard in the inner coroutine catches it. So
    // the inner coroutine dies, and the raise goes on in the outer one, whose start record ends it too. The raise reaches
    // the main program's entry record, which returns to the host.
    assert_eq!(gc_coroutine_resume(outer, no), 0);
    assert_eq!(gc_error_kind(value()), kind("not-pending"));
    assert_eq!((coroutine_state(inner), coroutine_state(outer)), (CORO_FAILED, CORO_FAILED));
    assert_eq!((gc_coroutine_current(), frame(), resume_of(0)), (no, 0, support(Support::RaiseToHost)));
    assert_eq!(gc_end_step(), OK);
    gc_reset();
}

#[test]
fn a_switch_goes_back_to_its_resumer_and_keeps_the_marks_and_winders_of_each() {
    start(4 << 20, 2);
    let no = Value::FALSE.to_bits();
    let outer = gc_make_coroutine(no, 16);
    let inner = gc_make_coroutine(no, 16);
    set_root(0, outer);
    set_root(1, inner);
    set_registers(fix(1), fix(2));
    assert_eq!(gc_coroutine_resume(outer, no), 0);
    assert_eq!((marks(), winders()), (Value::NULL.to_bits(), Value::NULL.to_bits()));
    set_registers(fix(3), fix(4));
    set_sp(4);
    assert_eq!(gc_coroutine_resume(inner, no), 0);
    set_registers(fix(5), fix(6));
    assert_eq!(gc_coroutine_suspend(no), 0);
    assert_eq!((gc_coroutine_current(), sp(), marks(), winders()), (outer, 4, fix(3), fix(4)));
    set_frame(8);
    assert_eq!(gc_coroutine_suspend(no), 0);
    assert_eq!((gc_coroutine_current(), sp(), marks(), winders()), (no, 0, fix(1), fix(2)));
    assert_eq!(gc_coroutine_resume(inner, no), 0);
    assert_eq!((marks(), winders()), (fix(5), fix(6)));
    assert_eq!(gc_coroutine_suspend(no), 0);
    assert_eq!(gc_coroutine_resume(outer, no), 8);
    assert_eq!((marks(), winders()), (fix(3), fix(4)));
    assert_eq!(gc_end_step(), OK);
    gc_reset();
}

#[test]
fn the_main_program_and_bad_frames_cannot_be_suspended() {
    start(4 << 20, 1);
    write_entry(0, 0, Value::NULL.to_bits(), Value::NULL.to_bits());
    // The main program has nothing to leave: the suspend raises `no-coroutine` into the entry record.
    assert_eq!(gc_coroutine_suspend(fix(1)), 0);
    assert_eq!(gc_error_kind(value()), kind("no-coroutine"));
    assert_eq!(resume_of(0), support(Support::RaiseToHost));
    let co = gc_make_coroutine(Value::FALSE.to_bits(), 0);
    set_root(0, co);
    assert_eq!(gc_coroutine_resume(co, fix(1)), 0);
    set_sp(5);
    // The top record starts below `sp`, at a slot.
    set_frame(40);
    assert_eq!(gc_coroutine_suspend(fix(1)), -ERR_OUT_OF_BOUNDS);
    set_frame(4);
    assert_eq!(gc_coroutine_suspend(fix(1)), -ERR_OUT_OF_BOUNDS);
    // An `sp` between two slots is refused and changes nothing.
    set_frame(8);
    with_arena_mut((), |rt| rt.stacks.window.sp.set(rt.stacks.window.base.get() + 3));
    assert_eq!(gc_coroutine_suspend(fix(1)), -ERR_OUT_OF_BOUNDS);
    assert_eq!(gc_coroutine_current(), co);
    set_sp(5);
    assert_eq!(gc_coroutine_suspend(fix(1)), 0);
    assert_eq!(coroutine_state(co), CORO_SUSPENDED);
    assert_eq!(gc_end_step(), OK);
    gc_reset();
}

#[test]
fn a_coroutine_needs_the_support_module() {
    assert_eq!(gc_init(4 << 20, 1), OK);
    assert_eq!(gc_begin_step(), OK);
    crate::coroutines::records::forget_support();
    assert_eq!(gc_make_coroutine(Value::FALSE.to_bits(), 0), ERROR_SENTINEL);
    assert_eq!(crate::last_error(), ERR_INVALID_ARG as u32);
    assert_eq!(gc_end_step(), OK);
    gc_reset();
}

#[test]
fn growing_moves_the_frames_to_a_larger_segment() {
    start(4 << 20, 1);
    let co = gc_make_coroutine(Value::FALSE.to_bits(), 8);
    set_root(0, co);
    assert_eq!(gc_coroutine_resume(co, fix(0)), 0);
    for index in 4..8 {
        set_slot(index, fix(index as i64));
    }
    set_sp(8);
    assert_eq!(gc_stack_grow(4), OK);
    assert_eq!((sp(), len()), (8, 16));
    for index in 4..8 {
        assert_eq!(slot(index), fix(index as i64));
    }
    assert_eq!(slot(1), RecordKind::Start.size_word(START_RECORD_SLOTS));
    assert_eq!(gc_coroutine_suspend(fix(0)), 0);
    assert_eq!(gc_end_step(), OK);
    assert_eq!(gc_collect(), OK);
    assert_eq!(gc_begin_step(), OK);
    assert_eq!(gc_coroutine_resume(co, fix(0)), 0);
    assert_eq!((sp(), len(), slot(7)), (8, 16, fix(7)));
    assert_eq!(gc_end_step(), OK);
    gc_reset();
}

#[test]
fn growing_never_collects_inside_a_step() {
    start(1 << 20, 1);
    stress_collections(true);
    // Compiled code holds this pair only in a Wasm local while the segment grows.
    let held = gc_cons(fix(7), fix(8));
    let collections = gc_minors() + gc_majors();
    set_sp(MAIN_SLOTS);
    assert_eq!(gc_stack_grow(1), OK);
    assert_eq!(gc_minors() + gc_majors(), collections);
    assert_eq!(gc_car(held), fix(7));
    set_sp(0);
    stress_collections(false);
    assert_eq!(gc_end_step(), OK);
    gc_reset();
}

#[test]
fn a_collection_clears_the_slots_above_sp() {
    start(4 << 20, 1);
    let co = gc_make_coroutine(Value::FALSE.to_bits(), 16);
    set_root(0, co);
    assert_eq!(gc_coroutine_resume(co, fix(0)), 0);
    set_slot(4, 0);
    set_slot(5, gc_cons(fix(7), fix(8)));
    set_sp(5);
    assert_eq!(gc_coroutine_suspend(fix(0)), 0);
    assert_eq!(gc_end_step(), OK);
    assert_eq!(gc_collect(), OK);
    assert_eq!(gc_begin_step(), OK);
    assert_eq!(gc_coroutine_resume(co, fix(0)), 0);
    assert_eq!(slot(5), Value::VOID.to_bits());
    assert_eq!(gc_end_step(), OK);
    gc_reset();
}

#[test]
fn a_young_value_on_an_old_segment_survives_a_minor_collection() {
    start(4 << 20, 1);
    let co = gc_make_coroutine(Value::FALSE.to_bits(), 16);
    set_root(0, co);
    assert_eq!(gc_end_step(), OK);
    // The coroutine and its segment are old now.
    assert_eq!(gc_collect(), OK);
    assert_eq!(gc_begin_step(), OK);
    assert_eq!(gc_coroutine_resume(root(0), fix(0)), 0);
    set_slot(4, 0);
    set_slot(5, gc_cons(fix(5), fix(6)));
    set_sp(6);
    assert_eq!(gc_coroutine_suspend(fix(0)), 0);
    assert_eq!(gc_end_step(), OK);
    assert_eq!(gc_collect_minor(), OK);
    // Garbage that would reuse a freed pair's words.
    assert_eq!(gc_begin_step(), OK);
    for _ in 0..1000 {
        gc_cons(fix(0), fix(0));
    }
    assert_eq!(gc_coroutine_resume(root(0), fix(0)), 0);
    assert_eq!(gc_car(slot(5)), fix(5));
    assert_eq!(gc_cdr(slot(5)), fix(6));
    assert_eq!(gc_end_step(), OK);
    gc_reset();
}

/// Slots of a link record.
const LINKED: usize = LINK_RECORD_SLOTS as usize;

/// The function that the first of the records of [`write_records`] returns into, above those of the support module.
const FIRST: u32 = 1000;

/// Writes `count` call records of one value each from slot `at`, the first with parent `parent`. Record `index` returns into function
/// `FIRST + index` and holds `index`. Makes the last one the top record.
fn write_records(at: usize, parent: usize, count: usize) {
    let mut parent = parent;
    for index in 0..count {
        let first = at + 4 * index;
        write_record(first, parent, FIRST + index as u32, RecordKind::Call, &[fix(index as i64)]);
        parent = first * SLOT;
    }
    set_frame(parent);
    set_sp(at + 4 * count);
}

/// Returns into the top record as compiled code does, through link records, and returns its resume function and its value. The
/// record is gone afterwards.
fn return_into() -> (u32, u64) {
    let mut at = frame();
    if resume_of(at) == support(Support::Underflow) {
        set_frame(parent_of(at));
        at = usize::try_from(gc_underflow(at as u32)).expect("the records come back");
        assert_eq!(at, frame());
    }
    set_frame(parent_of(at));
    set_sp(at / SLOT);
    (resume_of(at), slot(at / SLOT + 3))
}

/// Returns the offset of the parent of the record at byte offset `at`.
fn parent_of(at: usize) -> usize {
    (slot(at / SLOT) & ragwort_wasm_layout::RECORD_PARENT_MASK) as usize
}

fn collect_between_steps() {
    assert_eq!(gc_end_step(), OK);
    assert_eq!(gc_collect_evacuating(), OK);
    assert_eq!(gc_begin_step(), OK);
}

#[test]
fn the_body_of_a_coroutine_follows_a_move_before_the_first_resume() {
    start(4 << 20, 1);
    for number in 0..2000 {
        gc_cons(fix(number), fix(0));
    }
    let co = gc_make_coroutine(gc_cons(fix(7), fix(8)), 0);
    set_root(0, co);
    let before = proc_of(co);
    collect_between_steps();
    let co = root(0);
    let body = proc_of(co);
    assert_ne!(body, before, "the collection moved nothing");
    assert_eq!(gc_coroutine_resume(co, fix(5)), 0);
    assert_eq!(slot(START_BODY as usize), body);
}

/// Returns whether coroutine `co` has a segment.
fn has_segment(co: u64) -> bool {
    with_arena_mut(false, |rt| {
        rt.arena.mutate(|mc| Value::from_bits(co).downcast::<WasmCoroutine>(mc).expect("a coroutine").segment(mc) != Value::FALSE)
    })
}

/// Returns the bytes in use after a full collection between steps, without the pages that it freed.
fn used_after_collection() -> usize {
    assert_eq!(gc_end_step(), OK);
    assert_eq!(gc_collect(), OK);
    assert_eq!(gc_trim(), OK);
    let used = gc_used_bytes() as usize;
    assert_eq!(gc_begin_step(), OK);
    used
}

#[test]
fn an_ended_coroutine_keeps_no_segment() {
    start(4 << 20, 1);
    let no = Value::FALSE.to_bits();
    set_sp(2);
    // Ended by its body, and closed before and after its first resume.
    let finished = gc_make_coroutine(no, 0);
    assert_eq!(gc_coroutine_resume(finished, fix(1)), 0);
    assert!(has_segment(finished));
    assert_eq!(gc_coroutine_finish(fix(2)), 0);
    let closed = gc_make_coroutine(no, 0);
    assert_eq!(gc_coroutine_close(closed, no), 0);
    let suspended = gc_make_coroutine(no, 0);
    assert_eq!(gc_coroutine_resume(suspended, fix(1)), 0);
    assert_eq!(gc_coroutine_suspend(fix(2)), 0);
    assert!(has_segment(suspended));
    assert_eq!(gc_coroutine_close(suspended, no), 0);
    for co in [finished, closed, suspended] {
        assert_eq!((coroutine_state(co), has_segment(co)), (CORO_DEAD, false));
        // It cannot run again.
        gc_coroutine_resume(co, no);
        assert_eq!(gc_coroutine_current(), no);
    }
}

#[test]
fn idle_and_ended_coroutines_are_small() {
    const COUNT: usize = 2000;
    for (ended, most) in [(false, 440), (true, 144)] {
        start(4 << 20, 1);
        let no = Value::FALSE.to_bits();
        let before = used_after_collection();
        let mut list = Value::NULL.to_bits();
        for _ in 0..COUNT {
            let co = gc_make_coroutine(no, 0);
            assert_eq!(gc_coroutine_resume(co, no), 0);
            let moved = if ended {
                gc_coroutine_finish(no)
            } else {
                gc_coroutine_suspend(no)
            };
            assert_eq!(moved, 0);
            list = gc_cons(co, list);
            set_root(0, list);
        }
        let each = (used_after_collection() - before) / COUNT;
        assert!(each <= most, "{each} bytes for each coroutine, ended: {ended}");
    }
}

/// An ended coroutine's segment that survived a collection stays on the heap until a full one. What was on it does not.
#[test]
fn a_minor_collection_frees_what_an_ended_coroutine_had_on_its_stack() {
    const INDEXED: u32 = ragwort_wasm_layout::EXTERNAL_INDEXED;
    start(4 << 20, 1);
    assert_eq!(gc_grow_external_marks(64), OK);
    let co = gc_make_coroutine(Value::FALSE.to_bits(), 0);
    set_root(0, co);
    assert_eq!(gc_coroutine_resume(co, fix(1)), 0);
    write_record(4, 0, 7, RecordKind::Call, &[fix(2)]);
    set_frame(4 * SLOT);
    set_sp(8);
    // The collection leaves the runtime's stack on the segment, with 8 slots in use.
    assert_eq!((gc_end_step(), gc_collect(), gc_begin_step()), (OK, OK, OK));
    assert_eq!(gc_coroutine_current(), root(0));
    set_unseen_slot(7, gc_make_external(INDEXED, 5));
    assert_eq!(gc_coroutine_finish(fix(2)), 0);
    assert_eq!(gc_end_step(), OK);
    assert_eq!(gc_collect_minor(), OK);
    assert!(!with_arena_mut(true, |rt| rt.arena.is_index_marked(5)));
}

#[test]
fn a_reset_coroutine_gets_a_new_segment() {
    start(4 << 20, 2);
    let no = Value::FALSE.to_bits();
    set_sp(2);
    let co = gc_make_coroutine(no, 0);
    set_root(0, co);
    assert_eq!(gc_coroutine_resume(co, fix(1)), 0);
    assert_eq!(gc_stack_grow(500), OK);
    assert!(len() > 500);
    assert_eq!(gc_coroutine_finish(fix(2)), 0);
    collect_between_steps();
    // Any procedure is a body.
    let body = gc_make_closure(3, 0, 0);
    set_root(1, body);
    assert_eq!(gc_coroutine_close(root(0), root(1)), 0);
    collect_between_steps();
    assert_eq!(coroutine_state(root(0)), crate::CORO_NEW);
    assert_eq!(gc_coroutine_resume(root(0), fix(5)), 0);
    assert_eq!((len(), sp(), slot(START_BODY as usize)), (DEFAULT_SLOTS as usize, START_RECORD_SLOTS as usize, root(1)));
    assert_eq!(resume_of(0), support(Support::Start));
}

#[test]
fn a_small_continuation_is_copied_and_returns_above_any_delimiter() {
    start(4 << 20, 2);
    // An entry record at slot 0, then two call records: one at slot 5 holding a pair, one at slot 9.
    write_entry(0, 0, Value::NULL.to_bits(), Value::NULL.to_bits());
    let pair = gc_cons(fix(7), fix(8));
    write_record(5, 0, 2, RecordKind::Call, &[pair]);
    write_record(9, 40, 3, RecordKind::Call, &[fix(4)]);
    set_frame(72);
    set_sp(13);
    let k = gc_capture(ContinuationKind::Full as u32);
    assert_ne!(k, ERROR_SENTINEL);
    set_root(0, k);
    assert_eq!(continuation_winders(k), Value::NULL.to_bits());
    // The records are still on the stack.
    assert_eq!((frame(), sp()), (72, 13));
    // The run goes on under a second entry record, at slot 16.
    write_record(13, 72, 1, RecordKind::Call, &[]);
    write_entry(16, 104, Value::NULL.to_bits(), Value::NULL.to_bits());
    write_record(21, 128, 1, RecordKind::Call, &[]);
    set_frame(168);
    set_sp(24);
    collect_between_steps();
    for round in 0..3 {
        // The top record comes back above a link record, which stands for the other one.
        let top = (21 + LINKED) * SLOT;
        assert_eq!(gc_throw(root(0), fix(round)), top as i32);
        assert_eq!((frame(), value(), parent_of(top)), (top, fix(round), 168));
        assert_eq!(return_into(), (3, fix(4)));
        let (resume, held) = return_into();
        assert_eq!((resume, gc_car(held)), (2, fix(7)));
        // Nothing is left of the continuation: what comes next is the second entry record.
        assert_eq!((frame(), sp()), (128, 21));
        // The run goes on from its call record again.
        write_record(21, 128, 1, RecordKind::Call, &[]);
        set_frame(168);
        set_sp(24);
    }
    gc_reset();
}

/// Captures over `count` records, collects, and returns through them, through the first capture's link and again after a throw.
fn capture_and_return(count: usize) {
    start(8 << 20, 1);
    write_entry(0, 0, Value::NULL.to_bits(), Value::NULL.to_bits());
    let first = ENTRY_RECORD_SLOTS as usize;
    let missing = (first + 4 * count + 8).saturating_sub(with_arena_mut(0, |rt| (rt.stacks.window.end.get() - rt.stacks.window.base.get()) / SLOT));
    if missing > 0 {
        set_frame(0);
        set_sp(first);
        assert_eq!(gc_stack_grow((4 * count + 8) as u32), OK);
    }
    write_records(first, 0, count);
    let k = gc_capture(ContinuationKind::Full as u32);
    assert_ne!(k, ERROR_SENTINEL);
    set_root(0, k);
    for _ in 0..2 {
        collect_between_steps();
        for index in (0..count).rev() {
            assert_eq!(return_into(), (FIRST + index as u32, fix(index as i64)), "record {index} of {count}");
        }
        assert_eq!((frame(), sp()), (0, first), "the entry record is next");
        assert!(gc_throw(root(0), fix(0)) > 0);
    }
    gc_reset();
}

#[test]
fn records_come_back_in_order_at_every_depth() {
    // Copied in place, moved into the continuation, and left on a segment that the continuation takes over.
    for count in [1, 8, 9, 100, 128, 200, 3000] {
        capture_and_return(count);
    }
}

#[test]
fn a_capture_of_many_records_moves_them_once() {
    start(8 << 20, 2);
    write_entry(0, 0, Value::NULL.to_bits(), Value::NULL.to_bits());
    set_frame(0);
    set_sp(ENTRY_RECORD_SLOTS as usize);
    assert_eq!(gc_stack_grow(12_100), OK);
    let first = ENTRY_RECORD_SLOTS as usize;
    write_records(first, 0, 3000);
    let before = gc_work_left();
    set_root(0, gc_capture(ContinuationKind::Full as u32));
    let spent = before - gc_work_left();
    assert!(spent < 1000, "a capture of 12,000 slots spent {spent} units");
    // One link record is all that is left on the stack, and a capture right above it adds none.
    assert_eq!((frame(), sp()), (first * SLOT, first + LINKED));
    set_root(1, gc_capture(ContinuationKind::Full as u32));
    assert_eq!((frame(), sp()), (first * SLOT, first + LINKED));
    for k in [0, 1] {
        assert!(gc_throw(root(k), fix(0)) > 0);
        assert_eq!(return_into(), (FIRST + 2999, fix(2999)));
    }
    gc_reset();
}

#[test]
fn values_stay_on_top_of_the_records_that_come_back() {
    start(4 << 20, 1);
    write_entry(0, 0, Value::NULL.to_bits(), Value::NULL.to_bits());
    let first = ENTRY_RECORD_SLOTS as usize;
    write_records(first, 0, 20);
    set_root(0, gc_capture(ContinuationKind::Full as u32));
    let mut expected = 19;
    while expected >= 0 {
        // A return with three values into the top record.
        for value in 100..103 {
            push(fix(value));
        }
        let mut at = frame();
        if resume_of(at) == support(Support::Underflow) {
            set_frame(parent_of(at));
            at = usize::try_from(gc_underflow(at as u32)).expect("the records come back");
        }
        let values = [slot(sp() - 3), slot(sp() - 2), slot(sp() - 1)];
        assert_eq!(values, [fix(100), fix(101), fix(102)]);
        assert_eq!((slot(at / SLOT + 3), at / SLOT + 4), (fix(expected), sp() - 3));
        set_frame(parent_of(at));
        set_sp(at / SLOT);
        expected -= 1;
    }
    assert_eq!((frame(), sp()), (0, first));
    gc_reset();
}

#[test]
fn an_escape_continuation_is_refused_after_its_call_returned() {
    start(4 << 20, 1);
    write_entry(0, 0, Value::NULL.to_bits(), Value::NULL.to_bits());
    write_record(5, 0, 2, RecordKind::Call, &[fix(1)]);
    set_frame(40);
    set_sp(9);
    let k = gc_capture(ContinuationKind::Escape as u32);
    set_root(0, k);
    // The escape record lies above the caller's.
    assert_eq!((frame(), sp(), resume_of(72)), (72, 13, support(Support::EscapeExit)));
    assert_eq!(gc_escape_done(k), OK);
    set_frame(40);
    set_sp(9);
    assert_eq!(gc_throw(k, fix(3)), 0);
    assert_eq!(gc_error_kind(value()), kind("continuation-used"));
    assert_eq!((sp(), frame()), (ENTRY_RECORD_SLOTS as usize, 0));
    // Capturing at the delimiter (with no call records above it) produces an empty continuation that returns directly to the delimiter.
    write_entry(0, 0, Value::NULL.to_bits(), Value::NULL.to_bits());
    let empty = gc_capture(ContinuationKind::Full as u32);
    assert_ne!(empty, ERROR_SENTINEL);
    for round in 7..9 {
        assert_eq!(gc_throw(empty, fix(round)), 0);
        assert_eq!((sp(), frame(), value()), (ENTRY_RECORD_SLOTS as usize, 0, fix(round)));
    }
    // A throw to what is no continuation raises.
    assert_eq!(gc_throw(fix(3), fix(4)), 0);
    assert_eq!(gc_error_kind(value()), kind("not-procedure"));
    assert_eq!(gc_end_step(), OK);
    gc_reset();
}

#[test]
fn unwinding_a_run_kills_the_coroutines_it_entered_and_lowers_sp_below_its_entry_record() {
    start(4 << 20, 1);
    let no = Value::FALSE.to_bits();
    // An older run's call record, then this run's entry record and one call record.
    write_record(0, 0, 1, RecordKind::Call, &[]);
    write_entry(3, 0, fix(11), fix(12));
    write_record(8, 24, 2, RecordKind::Call, &[]);
    set_frame(64);
    set_sp(11);
    set_registers(fix(13), fix(14));
    let co = gc_make_coroutine(no, 16);
    set_root(0, co);
    assert!(gc_coroutine_finally(co, gc_make_closure(1, 1, 0)) >= 0);
    assert_eq!(gc_coroutine_resume(co, no), 0);
    write_record(4, 0, 2, RecordKind::Call, &[]);
    set_frame(32);
    set_sp(7);
    assert_eq!(gc_unwind_run(), OK);
    assert_eq!(coroutine_state(co), CORO_DEAD);
    assert_eq!((gc_coroutine_current(), sp(), frame()), (no, 3, 0));
    // The code that entered gets its marks and winders back.
    assert_eq!((marks(), winders()), (fix(11), fix(12)));
    // Its finalizers did not run and are gone.
    assert_eq!(finalizers_of(co), Value::NULL.to_bits());
    // Nothing is left to unwind: the record below is a call whose parent is not below it.
    assert_eq!(gc_unwind_run(), -ERR_OUT_OF_BOUNDS);
    assert_eq!(gc_end_step(), OK);
    gc_reset();
}

/// Returns the procedure and the first argument of the apply record at byte offset `at`, which a finalizer's call wrote, then
/// returns from it as the support module does. Returns the offset of the record that comes next too.
fn finalizer_call(at: i32) -> (u64, u64, i32) {
    let at = usize::try_from(at).expect("a record") / SLOT;
    assert_eq!(resume_of(at * SLOT), support(Support::Apply));
    let (procedure, arguments) = (slot(at + 3), slot(at + 4));
    let wind = (slot(at) & 0xffff_ffff) as usize;
    assert_eq!(resume_of(wind), support(Support::Wind));
    let jump = slot(wind / SLOT + 3);
    set_frame((slot(wind / SLOT) & 0xffff_ffff) as usize);
    set_sp(wind / SLOT);
    (procedure, gc_car(arguments), gc_jump(jump))
}

/// A host call yields inside a coroutine that another one resumed, and the outer one is closed. Both end, the inner one first.
#[test]
fn closing_a_waiting_chain_calls_the_finalizers_of_each_coroutine() {
    start(4 << 20, 4);
    let no = Value::FALSE.to_bits();
    write_record(0, 0, support(Support::ReturnToHost), RecordKind::HostEntry, &[Value::NULL.to_bits(), 0]);
    set_slot(0, slot(0) | RECORD_MARKED);
    set_frame(0);
    set_sp(ENTRY_RECORD_SLOTS as usize);
    let (outer, inner) = (gc_make_coroutine(no, 16), gc_make_coroutine(no, 16));
    set_root(0, outer);
    set_root(1, inner);
    let mut finalizers = Vec::new();
    for (index, co) in [outer, outer, inner, inner].into_iter().enumerate() {
        let finalizer = gc_make_closure(index as u32, 1, 0);
        assert_eq!(gc_coroutine_finally(co, finalizer), 0);
        assert_eq!(value(), Value::VOID.to_bits());
        finalizers.push(finalizer);
    }
    assert_eq!(gc_coroutine_resume(outer, no), 0);
    assert_eq!(gc_coroutine_resume(inner, no), 0);
    push_values(sp(), 0);
    assert_eq!(gc_coroutine_host_yield(HOST_YIELD), 0);
    assert_eq!((coroutine_state(outer), coroutine_state(inner)), (CORO_WAITING, CORO_WAITING));
    let mut at = gc_coroutine_close(outer, no);
    assert_eq!((coroutine_state(outer), coroutine_state(inner)), (CORO_DEAD, CORO_DEAD));
    assert!(!has_segment(outer) && !has_segment(inner));
    for finalizer in finalizers.iter().rev() {
        let (procedure, how, next) = finalizer_call(at);
        assert_eq!(procedure, *finalizer);
        assert_eq!(how, symbol("cancelled"));
        at = next;
    }
    // The close returns into the record that was on top.
    assert_eq!((at, value()), (0, Value::VOID.to_bits()));
    assert_eq!(gc_end_step(), OK);
    gc_reset();
}

/// The values of a yield move to the stack of whoever gets them, and leave nothing on the one of the coroutine.
#[test]
fn a_yield_of_a_host_call_takes_its_values_along() {
    for status in [HOST_YIELD, HOST_CO_YIELD] {
        for count in 0..4 {
            start(4 << 20, 1);
            write_record(0, 0, support(Support::ReturnToHost), RecordKind::HostEntry, &[Value::NULL.to_bits(), 0]);
            set_slot(0, slot(0) | RECORD_MARKED);
            set_frame(0);
            set_sp(ENTRY_RECORD_SLOTS as usize);
            let co = gc_make_coroutine(Value::FALSE.to_bits(), 16);
            set_root(0, co);
            assert_eq!(gc_coroutine_host_resume(co, Value::VOID.to_bits()), 0);
            let below = sp();
            push_values(below, count);
            assert_eq!(gc_coroutine_host_yield(status), 0);
            let first = ENTRY_RECORD_SLOTS as usize;
            if count == 1 {
                assert_eq!((value(), sp()), (fix(0), first), "{status}");
            } else {
                assert_eq!((value(), sp()), (Value::VALUES.to_bits(), first + count), "{status}");
                for index in 0..count {
                    assert_eq!(slot(first + index), fix(index as i64), "{status}");
                }
            }
            assert_eq!(gc_coroutine_host_resume(co, fix(9)), 0);
            assert_eq!((value(), sp()), (fix(9), below), "{status} {count}");
            gc_reset();
        }
    }
}

#[test]
fn a_host_call_with_an_unknown_status_ends_the_run() {
    start(4 << 20, 1);
    write_entry(0, 0, Value::NULL.to_bits(), Value::NULL.to_bits());
    set_frame(0);
    push_values(ENTRY_RECORD_SLOTS as usize, 1);
    for status in [HOST_YIELD - 1, HOST_CO_YIELD + 1] {
        assert!(gc_coroutine_host_yield(status) < 0, "{status}");
    }
    gc_reset();
}

#[test]
fn a_collection_inside_a_step_keeps_the_values_below_sp() {
    assert_eq!(gc_init(1 << 20, 1), OK);
    assert_eq!(gc_begin_step(), OK);
    // Compiled code stored a young pair in its frame before it called the allocator.
    let kept = gc_cons(fix(7), fix(8));
    set_slot(0, kept);
    set_sp(1);
    let majors = gc_majors();
    let mut made = 0;
    while gc_majors() == majors {
        assert_ne!(gc_cons(fix(1), fix(2)), ERROR_SENTINEL);
        made += 1;
        assert!(made < 1 << 20, "no collection ran inside the step");
    }
    assert_eq!(slot(0), kept);
    assert_eq!(gc_car(kept), fix(7));
    set_sp(0);
    assert_eq!(gc_end_step(), OK);
    gc_reset();
}

#[test]
fn frames_written_since_the_last_settle_survive_a_collection_between_steps() {
    assert_eq!(gc_init(1 << 20, 1), OK);
    assert_eq!(gc_begin_step(), OK);
    // The main program unwound one frame that holds a young pair.
    set_slot(0, gc_cons(fix(7), fix(8)));
    set_sp(1);
    assert_eq!(gc_end_step(), OK);
    assert_eq!(gc_collect(), OK);
    assert_eq!(gc_begin_step(), OK);
    assert_eq!(sp(), 1);
    assert_eq!(gc_car(slot(0)), fix(7));
    set_sp(0);
    assert_eq!(gc_end_step(), OK);
    gc_reset();
}

/// Pushes `count` numbers from slot `at` as the values of a returned `VALUES`, which it returns.
fn push_values(at: usize, count: usize) -> u64 {
    for index in 0..count {
        set_slot(at + index, fix(index as i64));
    }
    set_sp(at + count);
    with_arena_mut((), |rt| rt.stacks.window.count.set(count as u64));
    Value::VALUES.to_bits()
}

#[test]
fn a_switch_moves_its_values_and_charges_for_each() {
    /// Resumes a new coroutine, whose segment has `slots` slots, with `count` values and returns the work that took.
    fn work_of(count: usize, slots: u32) -> u64 {
        start(4 << 20, 1);
        let co = gc_make_coroutine(Value::FALSE.to_bits(), slots);
        set_root(0, co);
        let main = sp();
        let values = push_values(main, count);
        let before = gc_work_left();
        assert_eq!(gc_coroutine_resume(co, values), 0);
        let spent = before - gc_work_left();
        // They are on top of the coroutine's stack, which grows if it has no room for them.
        assert_eq!((value(), sp()), (values, START_RECORD_SLOTS as usize + count));
        for index in 0..count {
            assert_eq!(slot(START_RECORD_SLOTS as usize + index), fix(index as i64));
        }
        assert_eq!(gc_coroutine_suspend(fix(1)), 0);
        assert_eq!(sp(), main, "the resumer's stack is as it was");
        assert_eq!(gc_end_step(), OK);
        gc_reset();
        spent
    }
    // Growing charges too, so the segments that are compared have room.
    assert_eq!(work_of(1000, 2048), work_of(2, 2048) + 998);
    assert!(work_of(1000, 16) > work_of(1000, 2048));
}
