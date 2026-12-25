use super::code::{Form, Returns};
use super::*;

/// The types these tests use.
#[derive(ObjectGroup, Clone, Copy, PartialEq, Debug)]
enum Kind<'gc> {
    Vector(Gc<'gc, Vector>),
    Procedure(Gc<'gc, Procedure>),
    Paused(Gc<'gc, Paused>),
    Watch(Gc<'gc, Watch>),
    Keyed(Gc<'gc, Keyed>),
}

#[derive(Object)]
#[items(slot::Value)]
struct Vector;

#[derive(Object)]
struct Procedure { function: slot::Function, captured: slot::Value }

/// A stand-in for a coroutine: each item is the number of a function that it returns into, or [`UNREADABLE`].
#[derive(Object)]
#[items(u64)]
#[records]
struct Paused;

#[derive(Object)]
struct Watch { target: slot::Weak<Vector> }

#[derive(Object)]
struct Keyed { only: slot::Ephemeron }

const UNREADABLE: u64 = u64::MAX;

fn find_returns<'gc>(mc: &Mutation<'gc>, holder: Value<'gc>, found: &mut Returns<'_, 'gc>) {
    let Some(paused) = holder.downcast::<Paused>(mc) else { return found.lose() };
    let items = paused.items(mc);
    for index in 0..items.len() {
        match u32::try_from(items.get(index)) {
            Ok(function) => found.add(function),
            Err(_) => found.lose(),
        }
    }
}

/// An arena with ten functions for each form: form `n` has the functions from `10 * n` on, and root slot `n`.
fn arena() -> Arena {
    let arena = Arena::new(1 << 22, 8);
    arena.mutate(|mc| {
        mc.grow_host_roots(8).unwrap();
        mc.set_return_finder(find_returns);
    });
    arena
}

fn form(number: u32) -> Form {
    Form { start: 10 * number, len: 10, root: number, sites: 1, cells: 0 }
}

/// Adds form `number`, whose program vector holds `constant`, and returns the vector.
fn add<'gc>(mc: &Mutation<'gc>, number: u32, constant: Value<'gc>) -> Gc<'gc, Vector> {
    let program = Vector::new(mc, 1, constant).unwrap();
    assert!(mc.set_host_root(number as usize, Value::object(mc, program)));
    assert_eq!(mc.add_form(form(number)).unwrap(), []);
    program
}

fn procedure<'gc>(mc: &Mutation<'gc>, function: u32) -> Value<'gc> {
    Value::object(mc, Procedure::new(mc, function, Value::NULL).unwrap())
}

fn paused<'gc>(mc: &Mutation<'gc>, function: u64) -> Value<'gc> {
    Value::object(mc, Paused::new(mc, 2, function).unwrap())
}

/// Returns which of the first four forms the arena still knows, after checking that the root slot of every other one holds 0.
fn known(arena: &Arena) -> Vec<u32> {
    arena.mutate(|mc| {
        let mut known = Vec::new();
        for number in 0..4 {
            let program = mc.host_root(number as usize).unwrap();
            if mc.form_of(10 * number + 9).is_some() {
                assert!(program.downcast::<Vector>(mc).is_some(), "form {number} lost its program vector");
                known.push(number);
            } else if program != Value::NULL {
                assert_eq!(program.to_bits(), 0);
            }
        }
        known
    })
}

#[test]
fn a_full_collection_drops_the_forms_that_nothing_can_run() {
    let mut arena = arena();
    arena.mutate(|mc| {
        for number in 0..3 {
            add(mc, number, Value::NULL);
        }
        mc.set_root(0, procedure(mc, 15));
        let program = mc.host_root(2).unwrap().downcast::<Vector>(mc).unwrap();
        mc.set_root(1, Value::object(mc, Watch::new(mc, Some(program)).unwrap()));
    });
    arena.collect();
    assert_eq!(known(&arena), [1]);
    assert_eq!(arena.take_dead_forms(), [form(0), form(2)]);
    assert_eq!(arena.take_dead_forms(), []);
    let watched = arena.mutate(|mc| mc.root(1).downcast::<Watch>(mc).unwrap().target(mc).is_some());
    assert!(!watched, "the program vector was kept");
    arena.mutate(|mc| mc.set_root(0, Value::NULL));
    arena.collect();
    assert_eq!(arena.take_dead_forms(), [form(1)]);
}

#[test]
fn a_form_is_not_kept_by_its_own_program_vector() {
    let mut arena = arena();
    arena.mutate(|mc| {
        let own = procedure(mc, 5);
        add(mc, 0, own);
        // These two keep each other only.
        add(mc, 1, procedure(mc, 20));
        add(mc, 2, procedure(mc, 10));
    });
    arena.collect();
    assert_eq!(known(&arena), []);
}

#[test]
fn a_kept_form_keeps_the_forms_whose_procedures_it_holds() {
    let mut arena = arena();
    arena.mutate(|mc| {
        add(mc, 0, procedure(mc, 10));
        add(mc, 1, procedure(mc, 20));
        add(mc, 2, Value::NULL);
        add(mc, 3, Value::NULL);
        mc.set_root(0, procedure(mc, 0));
    });
    arena.collect();
    assert_eq!(known(&arena), [0, 1, 2]);
}

#[test]
fn records_keep_the_forms_that_they_return_into() {
    let mut arena = arena();
    arena.mutate(|mc| {
        // Only the records of what form 0 holds lead to form 1, and so on.
        add(mc, 0, paused(mc, 11));
        add(mc, 1, paused(mc, 22));
        add(mc, 2, Value::NULL);
        add(mc, 3, Value::NULL);
        mc.set_root(0, paused(mc, 3));
    });
    arena.collect();
    assert_eq!(known(&arena), [0, 1, 2]);
    arena.mutate(|mc| mc.set_root(0, Value::NULL));
    arena.collect();
    assert_eq!(known(&arena), []);
}

#[test]
fn records_that_cannot_be_read_keep_every_form() {
    let mut arena = arena();
    arena.mutate(|mc| {
        add(mc, 0, Value::NULL);
        add(mc, 1, Value::NULL);
        mc.set_root(0, paused(mc, UNREADABLE));
    });
    arena.collect();
    assert_eq!(known(&arena), [0, 1]);
}

#[test]
fn a_form_that_a_record_keeps_keeps_the_values_of_live_ephemeron_keys() {
    let mut arena = arena();
    arena.mutate(|mc| {
        let key = Value::object(mc, Vector::new(mc, 0, Value::NULL).unwrap());
        add(mc, 0, key);
        add(mc, 1, Value::NULL);
        // The key is reached from form 0, which only the record keeps. The value keeps form 1.
        let keyed = Keyed::new(mc, (key, procedure(mc, 19))).unwrap();
        let both = Vector::new(mc, 2, Value::object(mc, keyed)).unwrap();
        both.items(mc).set(mc, 1, paused(mc, 0));
        mc.set_root(0, Value::object(mc, both));
    });
    arena.collect();
    assert_eq!(known(&arena), [0, 1]);
}

#[test]
fn every_form_stays_while_code_runs() {
    let mut arena = arena();
    arena.mutate(|mc| {
        add(mc, 0, Value::NULL);
        assert!(mc.collect_nonmoving());
    });
    assert_eq!(known(&arena), [0]);
    arena.collect_minor();
    assert_eq!(known(&arena), [0]);
    arena.mutate(|mc| mc.hold_code(true));
    arena.collect();
    assert_eq!(known(&arena), [0]);
    arena.mutate(|mc| mc.hold_code(false));
    arena.collect();
    assert_eq!(known(&arena), []);
}

#[test]
fn a_procedure_made_while_marking_keeps_its_form() {
    let mut arena = arena();
    arena.mutate(|mc| {
        add(mc, 0, Value::NULL);
        // Enough for the first slice to leave marking unfinished.
        let mut list = Value::NULL;
        for _ in 0..2000 {
            list = Value::object(mc, Vector::new(mc, 4, list).unwrap());
        }
        mc.set_root(1, list);
    });
    arena.collect_slice(64);
    assert_eq!(arena.phase(), Phase::Marking);
    arena.mutate(|mc| mc.set_root(0, procedure(mc, 1)));
    while arena.phase() != Phase::Idle {
        arena.collect_slice(1 << 20);
    }
    assert_eq!(known(&arena), [0]);
}

#[test]
fn the_slot_of_a_form_follows_its_program_vector() {
    let mut arena = arena();
    arena.mutate(|mc| {
        add(mc, 0, Value::fixnum(7).unwrap());
        mc.set_root(0, procedure(mc, 0));
    });
    let before = arena.mutate(|mc| mc.host_root(0).unwrap().to_bits());
    arena.set_evacuate_all(true);
    arena.collect();
    arena.mutate(|mc| {
        let program = mc.host_root(0).unwrap();
        assert_ne!(program.to_bits(), before);
        assert_eq!(program.downcast::<Vector>(mc).unwrap().items(mc).get(0), Value::fixnum(7).unwrap());
    });
}

#[test]
fn the_slot_and_the_functions_of_a_dropped_form_can_be_used_again() {
    let mut arena = arena();
    arena.mutate(|mc| {
        add(mc, 0, Value::NULL);
    });
    arena.collect();
    arena.mutate(|mc| {
        // An ordinary value now, which nothing else keeps.
        let value = Vector::new(mc, 0, Value::NULL).unwrap();
        assert!(mc.set_host_root(0, Value::object(mc, value)));
        mc.set_root(1, Value::object(mc, Watch::new(mc, Some(value)).unwrap()));
    });
    arena.collect();
    arena.mutate(|mc| {
        assert!(mc.root(1).downcast::<Watch>(mc).unwrap().target(mc).is_some(), "the slot did not keep its value");
        add(mc, 0, Value::NULL);
        mc.set_root(0, procedure(mc, 9));
    });
    arena.collect();
    assert_eq!(known(&arena), [0]);
}

#[test]
fn a_form_replaces_those_that_had_its_functions() {
    let arena = arena();
    arena.mutate(|mc| {
        add(mc, 0, Value::NULL);
        add(mc, 1, Value::NULL);
        let wide = Form { start: 5, len: 10, root: 2, sites: 1, cells: 0 };
        assert_eq!(mc.add_form(wide).unwrap(), [form(0), form(1)]);
        assert_eq!(mc.form_of(4), None);
        assert_eq!(mc.form_of(5), Some(wide));
        assert_eq!(mc.form_of(14), Some(wide));
        assert_eq!(mc.form_of(15), None);
        assert!(mc.add_form(Form { start: u32::MAX, len: 2, root: 3, sites: 1, cells: 0 }).is_err());
    });
}

#[test]
fn the_budget_gets_back_what_a_dropped_form_cost() {
    let mut arena = arena();
    arena.mutate(|mc| {
        add(mc, 0, Value::NULL);
    });
    arena.collect();
    arena.take_dead_forms();
    let before = arena.used();
    for _ in 0..1000 {
        arena.mutate(|mc| {
            add(mc, 0, Value::NULL);
        });
        arena.collect();
        assert_eq!(arena.take_dead_forms(), [form(0)]);
    }
    assert_eq!(arena.used(), before);
}
