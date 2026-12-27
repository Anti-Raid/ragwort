//! Tests that act as compiled code around records: continuation marks and guards.

use ragwort_common_types::gc::Value;
use ragwort_common_types::gc::raw::Raw;
use ragwort_wasm_layout::objects::{WasmMark, WasmMarkFields};
use ragwort_wasm_layout::{RECORD_HEADER_SLOTS, RECORD_MARKED, RECORD_RESUME_SHIFT, RecordKind, Support};

use crate::abi::*;
use crate::test_ops::make_vector;
use crate::{OK, with_arena_mut};

use super::super::SLOT;

/// The funcref-table index that the tests give the support module's first function.
const SUPPORT: u32 = 100;

fn fix(n: i64) -> u64 {
    Value::fixnum(n).expect("fixnum").to_bits()
}

fn start() {
    assert_eq!(gch_init(4 << 20, 1), OK);
    assert_eq!(gcc_set_support(SUPPORT), OK);
}

fn set_slot(index: usize, bits: u64) {
    with_arena_mut((), |rt| {
        rt.arena.mutate(|mc| {
            let (segment, _) = rt.stacks.place(mc, Value::from_bits(rt.stacks.current)).expect("a segment");
            segment.slots(mc).set(mc, index, Value::from_bits(bits));
        });
    });
}

fn slot(index: usize) -> u64 {
    with_arena_mut(0, |rt| {
        rt.arena.mutate(|mc| {
            let (segment, _) = rt.stacks.place(mc, Value::from_bits(rt.stacks.current)).expect("a segment");
            segment.slots(mc).get(index).to_bits()
        })
    })
}

/// Writes a record at slot `at` and makes it the top record, with `sp` right above it.
fn push_record(at: usize, parent: usize, resume: u32, kind: RecordKind, values: &[u64]) {
    set_slot(at, parent as u64 | u64::from(resume) << RECORD_RESUME_SHIFT);
    set_slot(at + 1, kind.size_word(RECORD_HEADER_SLOTS + values.len() as u32));
    set_slot(at + 2, Value::NULL.to_bits());
    for (index, value) in values.iter().enumerate() {
        set_slot(at + RECORD_HEADER_SLOTS as usize + index, *value);
    }
    with_arena_mut((), |rt| {
        let window = &rt.stacks.window;
        window.frame.set(at * SLOT);
        if kind != RecordKind::Call {
            window.delimiter.set(at * SLOT);
        }
        window.sp.set(window.base.get() + (at + RECORD_HEADER_SLOTS as usize + values.len()) * SLOT);
    });
}

fn marks() -> u64 {
    with_arena_mut(0, |rt| rt.stacks.window.marks.get())
}

/// Returns the number of marks in the chain `marks`.
fn length(marks: u64) -> usize {
    with_arena_mut(0, |rt| {
        rt.arena.mutate(|mc| {
            let mut count = 0;
            let mut at = Value::from_bits(marks);
            while let Some(mark) = at.downcast::<WasmMark>(mc) {
                count += 1;
                at = mark.next(mc);
            }
            count
        })
    })
}

#[test]
fn a_mark_set_again_in_the_same_frame_replaces_the_old_one() {
    start();
    let (key, other) = (gc_cons(fix(1), fix(1)), gc_cons(fix(2), fix(2)));
    let missing = Value::FALSE.to_bits();
    // A run's entry record is the top record: the code that the host entered has no own marks yet.
    push_record(0, 0, SUPPORT + Support::ReturnToHost as u32, RecordKind::Entry, &[Value::NULL.to_bits(), 0]);
    set_slot(0, slot(0) | RECORD_MARKED);
    assert_eq!(gcc_set_mark(key, fix(0)), OK);
    assert_eq!(gcc_mark_value(key, missing), fix(0));
    // A call record above it: the callee's marks lie above the record's snapshot.
    push_record(5, 0, 7, RecordKind::Call, &[]);
    let outer = marks();
    for round in 1..=1000 {
        assert_eq!(gcc_set_mark(key, fix(round)), OK);
    }
    assert_eq!(gcc_set_mark(other, fix(5)), OK);
    assert_eq!(gcc_set_mark(key, fix(6)), OK);
    // The tail loop kept one mark for each key.
    assert_eq!(length(marks()), 3);
    assert_eq!(gcc_mark_value(key, missing), fix(6));
    assert_eq!(gcc_mark_value(other, missing), fix(5));
    // The record keeps the marks of the frame that it returns to, and its flag says so.
    assert_eq!(slot(5) & RECORD_MARKED, RECORD_MARKED);
    assert_eq!(slot(7), outer);
    gch_reset();
}

#[test]
fn a_raise_lands_in_the_nearest_guard() {
    start();
    assert_eq!(gcc_add_guard(10, 20, 0), OK);
    assert_eq!(gcc_add_guard(11, 21, 0), OK);
    push_record(0, 0, SUPPORT + Support::ReturnToHost as u32, RecordKind::Entry, &[Value::NULL.to_bits(), 0]);
    set_slot(0, slot(0) | RECORD_MARKED);
    push_record(5, 0, 10, RecordKind::Call, &[]);
    push_record(8, 40, 50, RecordKind::Call, &[]);
    push_record(11, 64, 11, RecordKind::Call, &[]);
    push_record(14, 88, 51, RecordKind::Call, &[]);
    let raised = fix(9);
    assert_eq!(gcc_raise(raised), 88);
    // The guard's record now returns into its handler, with the raised value.
    assert_eq!(slot(11) >> RECORD_RESUME_SHIFT, 21);
    with_arena_mut((), |rt| {
        let window = &rt.stacks.window;
        assert_eq!((window.frame.get(), (window.sp.get() - window.base.get()) / SLOT), (88, 14));
        assert_eq!(window.value.get(), raised);
    });
    gch_reset();
}

/// Returns whether the runtime knows a form with function `function`.
fn has_form(function: u32) -> bool {
    with_arena_mut(false, |rt| rt.arena.mutate(|mc| mc.form_of(function).is_some()))
}

#[test]
fn a_collection_while_a_run_is_paused_keeps_every_form() {
    start();
    let program = make_vector(3, Value::NULL.to_bits());
    let stored = with_arena_mut(false, |rt| rt.arena.mutate(|mc| mc.set_host_root(0, Value::from_bits(program))));
    assert!(stored);
    assert_eq!(gcc_add_sites(10, 10, 0, 2, 0), OK);
    // A host that enters compiled code itself may collect while the run is paused. Its records are then on the running stack.
    push_record(4, 0, 15, RecordKind::Call, &[]);
    assert_eq!(gch_collect(), OK);
    assert!(has_form(15));
    with_arena_mut((), |rt| rt.stacks.window.frame.set(0));
    assert_eq!(gch_collect(), OK);
    assert!(!has_form(15));
}
