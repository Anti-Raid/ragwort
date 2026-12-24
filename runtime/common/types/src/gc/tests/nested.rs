use super::*;

#[derive(ObjectGroup, Clone, Copy, PartialEq, Debug)]
enum Kind<'gc> {
    Pair(Gc<'gc, Pair>),
}

#[derive(Object)]
struct Pair { car: slot::Value, cdr: slot::Value }

fn pair<'gc>(mc: &Mutation<'gc>, car: Value<'gc>, cdr: Value<'gc>) -> Result<Value<'gc>, OutOfMemory> {
    Ok(Value::object(mc, Pair::new(mc, car, cdr)?))
}

/// A nested step sees what the outer step made, and the outer step sees what it made.
#[test]
fn nested_steps_share_the_heap() {
    let arena = Arena::new(1 << 20, 2);
    arena.mutate(|mc| {
        mc.set_root(0, pair(mc, Value::TRUE, Value::NULL).unwrap());
        arena.mutate(|inner| {
            let outer = inner.root(0).downcast::<Pair>(inner).unwrap();
            assert_eq!(outer.car(inner), Value::TRUE);
            inner.set_root(1, pair(inner, Value::FALSE, inner.root(0)).unwrap());
        });
        let made = mc.root(1).downcast::<Pair>(mc).unwrap();
        assert_eq!(made.car(mc), Value::FALSE);
        assert_eq!(made.cdr(mc), mc.root(0));
    });
}

/// Only the outermost step sets the allocation window, and the depth unwinds.
#[test]
fn a_nested_step_keeps_the_window() {
    let arena = Arena::new(1 << 20, 1);
    arena.mutate(|mc| {
        let end = arena.meta.step_end.get();
        for _ in 0..100 {
            pair(mc, Value::NULL, Value::NULL).unwrap();
        }
        arena.mutate(|_| assert_eq!(arena.meta.depth.get(), 2));
        assert_eq!(arena.meta.step_end.get(), end);
        assert_eq!(arena.meta.depth.get(), 1);
    });
    assert_eq!(arena.meta.depth.get(), 0);
    let unwound = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| arena.mutate(|_| arena.mutate(|_| panic!("unwind")))));
    assert!(unwound.is_err());
    assert_eq!(arena.meta.depth.get(), 0);
}

/// An allocation that fails in a nested step fails the step around it.
#[test]
fn a_nested_failure_fails_the_outer_step() {
    let mut arena = Arena::new(1 << 20, 1);
    arena.begin_step().unwrap();
    arena.mutate(|_| {
        arena.mutate(|mc| {
            while let Ok(list) = pair(mc, Value::NULL, mc.root(0)) {
                mc.set_root(0, list);
            }
        });
    });
    assert_eq!(arena.end_step(), Err(StepError::OutOfMemoryCollectionFailed));
    arena.mutate(|mc| mc.set_root(0, Value::NULL));
    arena.collect();
    arena.step(|mc| pair(mc, Value::NULL, Value::NULL).map(drop)).unwrap().unwrap();
}

/// Steps made of `begin_step`, `mutate` and `end_step` collect as `step` does.
#[test]
fn split_steps_collect() {
    let mut arena = Arena::new(1 << 20, 1);
    for _ in 0..200 {
        arena.begin_step().unwrap();
        arena.mutate(|mc| (0..1000).try_for_each(|_| pair(mc, Value::NULL, Value::NULL).map(drop))).unwrap();
        arena.end_step().unwrap();
    }
    let (majors, minors) = arena.collections();
    assert!(majors + minors > 0);
    assert!(arena.peak() <= arena.limit());
}

/// Steps with no `begin_step` still collect, and stay within the limit.
#[test]
fn unmatched_end_steps_collect() {
    let mut arena = Arena::new(1 << 20, 1);
    for _ in 0..200 {
        arena.mutate(|mc| (0..1000).try_for_each(|_| pair(mc, Value::NULL, Value::NULL).map(drop))).unwrap();
        arena.end_step().unwrap();
        arena.end_step().unwrap();
    }
    let (majors, minors) = arena.collections();
    assert!(majors + minors > 0);
    assert!(arena.peak() <= arena.limit());
}
