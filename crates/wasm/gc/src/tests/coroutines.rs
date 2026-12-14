//! Tests that act as compiled code: they write frames into the window's segment and move `sp`.

use ragwort_common_types::gc::Value;
use ragwort_common_types::gc::raw::Raw;

use crate::abi::*;
use crate::{CORO_DEAD, CORO_NEW, CORO_SUSPENDED, ERR_INVALID_ARG, ERR_OUT_OF_BOUNDS, ERROR_SENTINEL, OK, with_arena_mut};

use super::SLOT;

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

#[test]
fn a_coroutine_keeps_its_frames_across_a_collection() {
    assert_eq!(gc_init(4 << 20, 1), OK);
    assert_eq!(gc_begin_step(), OK);
    let no = Value::FALSE.to_bits();
    // The main program has two slots of frames.
    set_slot(0, fix(1));
    set_slot(1, fix(2));
    set_sp(2);
    let co = gc_make_coroutine(no, 16);
    assert_eq!(gc_set_root(0, co), OK);
    assert_eq!(gc_coroutine_resume(co), CORO_NEW as i32);
    assert_eq!(gc_coroutine_current(), co);
    assert_eq!((sp(), len()), (0, 16));
    // The body unwinds one frame that holds a pair nothing else reaches.
    let pair = gc_cons(fix(7), fix(8));
    set_slot(0, 0);
    set_slot(1, pair);
    set_slot(2, fix(3));
    set_sp(3);
    assert_eq!(gc_coroutine_suspend(0), OK);
    assert_eq!(gc_coroutine_current(), no);
    assert_eq!((sp(), slot(1)), (2, fix(2)));
    assert_eq!(gc_end_step(), OK);
    assert_eq!(gc_collect(), OK);
    assert_eq!(gc_begin_step(), OK);
    assert_eq!(sp(), 2);

    assert_eq!(gc_coroutine_resume(co), CORO_SUSPENDED as i32);
    assert_eq!((sp(), frame()), (3, 0));
    assert_eq!(gc_car(slot(1)), fix(7));
    assert_eq!(gc_cdr(slot(1)), fix(8));
    assert_eq!(gc_coroutine_finish(), OK);
    assert_eq!(gc_coroutine_state(co), CORO_DEAD as i32);
    assert_eq!((gc_coroutine_current(), sp()), (no, 2));
    assert_eq!(gc_coroutine_resume(co), -ERR_INVALID_ARG);
    assert_eq!(gc_end_step(), OK);
    gc_reset();
}

#[test]
fn a_suspended_coroutine_goes_back_to_the_coroutine_that_resumed_it() {
    assert_eq!(gc_init(4 << 20, 2), OK);
    assert_eq!(gc_begin_step(), OK);
    let no = Value::FALSE.to_bits();
    let outer = gc_make_coroutine(no, 16);
    let inner = gc_make_coroutine(no, 16);
    assert_eq!(gc_set_root(0, outer), OK);
    assert_eq!(gc_set_root(1, inner), OK);
    assert_eq!(gc_coroutine_resume(outer), CORO_NEW as i32);
    set_sp(4);
    assert_eq!(gc_coroutine_resume(inner), CORO_NEW as i32);
    // A running coroutine cannot be resumed again.
    assert_eq!(gc_coroutine_resume(outer), -ERR_INVALID_ARG);
    set_sp(1);
    assert_eq!(gc_coroutine_suspend(0), OK);
    assert_eq!((gc_coroutine_current(), sp()), (outer, 4));
    assert_eq!(gc_coroutine_suspend(8), OK);
    assert_eq!((gc_coroutine_current(), sp()), (no, 0));
    assert_eq!(gc_end_step(), OK);
    gc_reset();
}

#[test]
fn the_main_program_and_bad_frames_cannot_be_suspended() {
    assert_eq!(gc_init(4 << 20, 1), OK);
    assert_eq!(gc_begin_step(), OK);
    assert_eq!(gc_coroutine_suspend(0), -ERR_INVALID_ARG);
    let co = gc_make_coroutine(Value::FALSE.to_bits(), 0);
    assert_eq!(gc_set_root(0, co), OK);
    assert_eq!(gc_coroutine_resume(co), CORO_NEW as i32);
    set_sp(2);
    // The innermost frame starts below `sp`, at a slot.
    assert_eq!(gc_coroutine_suspend(16), -ERR_OUT_OF_BOUNDS);
    assert_eq!(gc_coroutine_suspend(4), -ERR_OUT_OF_BOUNDS);
    // An `sp` between two slots is refused and changes nothing.
    with_arena_mut((), |rt| rt.stacks.window.sp.set(rt.stacks.window.base.get() + 3));
    assert_eq!(gc_coroutine_suspend(0), -ERR_OUT_OF_BOUNDS);
    assert_eq!(gc_coroutine_current(), co);
    set_sp(2);
    assert_eq!(gc_coroutine_suspend(8), OK);
    assert_eq!(gc_coroutine_state(co), CORO_SUSPENDED as i32);
    assert_eq!(gc_end_step(), OK);
    gc_reset();
}

#[test]
fn growing_moves_the_frames_to_a_larger_segment() {
    assert_eq!(gc_init(4 << 20, 1), OK);
    assert_eq!(gc_begin_step(), OK);
    let co = gc_make_coroutine(Value::FALSE.to_bits(), 8);
    assert_eq!(gc_set_root(0, co), OK);
    assert_eq!(gc_coroutine_resume(co), CORO_NEW as i32);
    for index in 0..8 {
        set_slot(index, fix(index as i64));
    }
    set_sp(8);
    assert_eq!(gc_stack_grow(4), OK);
    assert_eq!((sp(), len()), (8, 16));
    for index in 0..8 {
        assert_eq!(slot(index), fix(index as i64));
    }
    assert_eq!(gc_coroutine_suspend(0), OK);
    assert_eq!(gc_end_step(), OK);
    assert_eq!(gc_collect(), OK);
    assert_eq!(gc_begin_step(), OK);
    assert_eq!(gc_coroutine_resume(co), CORO_SUSPENDED as i32);
    assert_eq!((sp(), len(), slot(7)), (8, 16, fix(7)));
    assert_eq!(gc_end_step(), OK);
    gc_reset();
}

#[test]
fn a_collection_clears_the_slots_above_sp() {
    assert_eq!(gc_init(4 << 20, 1), OK);
    assert_eq!(gc_begin_step(), OK);
    let co = gc_make_coroutine(Value::FALSE.to_bits(), 16);
    assert_eq!(gc_set_root(0, co), OK);
    assert_eq!(gc_coroutine_resume(co), CORO_NEW as i32);
    set_slot(0, 0);
    set_slot(1, gc_cons(fix(7), fix(8)));
    set_sp(1);
    assert_eq!(gc_coroutine_suspend(0), OK);
    assert_eq!(gc_end_step(), OK);
    assert_eq!(gc_collect(), OK);
    assert_eq!(gc_begin_step(), OK);
    assert_eq!(gc_coroutine_resume(co), CORO_SUSPENDED as i32);
    assert_eq!(slot(1), Value::VOID.to_bits());
    assert_eq!(gc_end_step(), OK);
    gc_reset();
}

#[test]
fn a_young_value_on_an_old_segment_survives_a_minor_collection() {
    assert_eq!(gc_init(4 << 20, 1), OK);
    assert_eq!(gc_begin_step(), OK);
    let co = gc_make_coroutine(Value::FALSE.to_bits(), 16);
    assert_eq!(gc_set_root(0, co), OK);
    assert_eq!(gc_end_step(), OK);
    // The coroutine and its segment are old now.
    assert_eq!(gc_collect(), OK);
    assert_eq!(gc_begin_step(), OK);
    assert_eq!(gc_coroutine_resume(gc_get_root(0)), CORO_NEW as i32);
    set_slot(0, 0);
    set_slot(1, gc_cons(fix(5), fix(6)));
    set_sp(2);
    assert_eq!(gc_coroutine_suspend(0), OK);
    assert_eq!(gc_end_step(), OK);
    assert_eq!(gc_collect_minor(), OK);
    // Garbage that would reuse a freed pair's words.
    assert_eq!(gc_begin_step(), OK);
    for _ in 0..1000 {
        gc_cons(fix(0), fix(0));
    }
    assert_eq!(gc_coroutine_resume(gc_get_root(0)), CORO_SUSPENDED as i32);
    assert_eq!(gc_car(slot(1)), fix(5));
    assert_eq!(gc_cdr(slot(1)), fix(6));
    assert_eq!(gc_end_step(), OK);
    gc_reset();
}

#[test]
fn a_collection_inside_a_step_keeps_the_values_below_sp() {
    assert_eq!(gc_init(1 << 20, 1), OK);
    assert_eq!(gc_collect_inside_steps(1), OK);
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
