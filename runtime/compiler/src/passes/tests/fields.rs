//! Which reads of fields are left after `reuse_fields`, by the text of `L5`.

use ragwort_common_intrinsics::Intrinsic::{Cons, TableRef, TableSet};
use ragwort_common_types::gc::{Arena, Mutation, Value};
use ragwort_common_types::string::Strings;
use ragwort_common_types::symbol::Symbols;

use crate::front::{Core, Lambda, Place, Var};
use crate::passes::{CompilerOptions, Passes, Pipeline, Prim};

/// Makes the parts of a procedure with the parameters `t`, `u` and `f`.
struct Source<'m, 'gc>(&'m Mutation<'gc>);

const T: u32 = 0;
const U: u32 = 1;
const F: u32 = 2;

impl<'gc> Source<'_, 'gc> {
    fn var(&self, var: u32) -> Core<'gc> {
        Core::Ref(Place::Local(Var(var)))
    }

    fn name(&self, name: &str) -> Core<'gc> {
        let symbols = Symbols::of_arena(self.0).expect("the intern table");
        Core::Quote(symbols.intern_str(&Strings::new(self.0), name).expect("room for a symbol").value(self.0))
    }

    fn of(&self, table: Core<'gc>, name: &str) -> Core<'gc> {
        Core::Intrinsic(Prim::Intrinsic(TableRef), vec![table, self.name(name)], None)
    }

    /// Reads a field of the table in a variable.
    fn read(&self, table: u32, name: &str) -> Core<'gc> {
        self.of(self.var(table), name)
    }

    fn read_or(&self, table: u32, name: &str, default: i64) -> Core<'gc> {
        Core::Intrinsic(Prim::Intrinsic(TableRef), vec![self.var(table), self.name(name), self.number(default)], None)
    }

    fn number(&self, number: i64) -> Core<'gc> {
        Core::Quote(Value::fixnum(number).expect("a fixnum"))
    }

    fn write(&self, table: u32, name: &str, value: i64) -> Core<'gc> {
        Core::Intrinsic(Prim::Intrinsic(TableSet), vec![self.var(table), self.name(name), self.number(value)], None)
    }

    fn call(&self) -> Core<'gc> {
        Core::App(Box::new(self.var(F)), vec![self.var(T)], None)
    }

    fn when(&self, test: Core<'gc>, then: Core<'gc>, other: Core<'gc>) -> Core<'gc> {
        Core::If(Box::new(test), Box::new(then), Box::new(other))
    }

    /// Evaluates `steps` in order and returns a list of their values.
    fn all(&self, steps: Vec<Core<'gc>>) -> Core<'gc> {
        let mut result = Core::Quote(Value::NULL);
        for step in 0..steps.len() as u32 {
            result = Core::Intrinsic(Prim::Intrinsic(Cons), vec![self.var(100 + step), result], None);
        }
        for (step, value) in steps.into_iter().enumerate().rev() {
            result = Core::Let(vec![(Var(100 + step as u32), value)], Box::new(result));
        }
        result
    }
}

/// Returns the `L5` of a procedure whose body is made by `build`, with or without the pass.
fn l5_of(build: impl for<'m, 'gc> Fn(Source<'m, 'gc>) -> Core<'gc>, passes: Passes) -> String {
    let arena = Arena::new(1 << 24, 0);
    arena.mutate(|mc| {
        let trees = ragwort_common_alloc::Arena::new();
        let pipeline = Pipeline { runtime: &crate::compiler::NoRuntime, options: CompilerOptions { passes, ..CompilerOptions::DEFAULT } };
        let body = Box::new(build(Source(mc)));
        let procedure = Core::Lambda(Lambda { id: 1, params: vec![Var(T), Var(U), Var(F)], optional: 0, rest: None, body, name: None, at: None });
        let mut program = pipeline.core_to_l5(mc, &trees, &procedure, &mut crate::passes::ir::Origins::default()).expect("it compiles");
        pipeline.optimize_l5(&mut program);
        program.verify().unwrap_or_else(|error| panic!("{error}\n{program}"));
        program.to_string()
    })
}

/// Checks that the procedure of `build` has `before` reads without the pass and `after` with it.
fn check(before: usize, after: usize, build: impl for<'m, 'gc> Fn(Source<'m, 'gc>) -> Core<'gc>) {
    for (reads, passes) in [(before, Passes::all() - Passes::MERGE), (after, Passes::all())] {
        let text = l5_of(&build, passes);
        assert_eq!(text.matches("table-ref").count(), reads, "{text}");
    }
}

#[test]
fn a_field_that_was_read_or_written_is_not_read_again() {
    check(3, 2, |s| s.all(vec![s.read(T, "a"), s.read(T, "b"), s.read(T, "a")]));
    check(2, 1, |s| s.all(vec![s.read(T, "a"), s.write(U, "b", 1), s.read(T, "a")]));
    check(1, 0, |s| s.all(vec![s.write(T, "a", 1), s.read(T, "a")]));
    // Each read of the second chain is of the table that the first one found.
    check(6, 3, |s| s.all(vec![s.of(s.of(s.read(T, "a"), "b"), "c"), s.of(s.of(s.read(T, "a"), "b"), "c")]));
}

/// `u` can be `t`.
#[test]
fn a_write_to_the_same_name_forgets_the_field_of_every_table() {
    check(2, 2, |s| s.all(vec![s.read(T, "a"), s.write(U, "a", 1), s.read(T, "a")]));
    check(3, 2, |s| s.all(vec![s.read(T, "a"), s.write(U, "a", 1), s.read(U, "a"), s.read(T, "a")]));
}

#[test]
fn a_call_forgets_every_field() {
    check(2, 2, |s| s.all(vec![s.read(T, "a"), s.call(), s.read(T, "a")]));
    check(1, 1, |s| s.all(vec![s.write(T, "a", 1), s.call(), s.read(T, "a")]));
}

/// Only a write tells that the table has the field, so that no default matters.
#[test]
fn a_default_is_part_of_a_read() {
    check(3, 2, |s| s.all(vec![s.read_or(T, "a", 1), s.read_or(T, "a", 2), s.read_or(T, "a", 1)]));
    check(2, 2, |s| s.all(vec![s.read(T, "a"), s.read_or(T, "a", 2)]));
    check(2, 0, |s| s.all(vec![s.write(T, "a", 1), s.read(T, "a"), s.read_or(T, "a", 2)]));
}

#[test]
fn a_field_is_known_after_a_branch_if_both_ways_agree() {
    check(3, 2, |s| s.all(vec![s.read(T, "a"), s.when(s.read(U, "k"), s.write(T, "b", 1), s.write(T, "c", 1)), s.read(T, "a")]));
    check(3, 3, |s| s.all(vec![s.read(T, "a"), s.when(s.read(U, "k"), s.write(U, "a", 1), s.write(T, "c", 1)), s.read(T, "a")]));
    check(3, 3, |s| s.all(vec![s.read(T, "a"), s.when(s.read(U, "k"), s.call(), s.write(T, "c", 1)), s.read(T, "a")]));
}

/// The run can pause where a loop jumps back.
#[test]
fn a_loop_knows_no_field_at_its_start() {
    check(2, 2, |s| {
        let round = Core::App(Box::new(s.var(50)), vec![s.var(51)], None);
        let body = s.when(s.read(T, "a"), round, s.number(1));
        let lambda = Core::Lambda(Lambda { id: 2, params: vec![Var(51)], optional: 0, rest: None, body: Box::new(body), name: None, at: None });
        let start = Core::App(Box::new(s.var(50)), vec![s.number(0)], None);
        s.all(vec![s.read(T, "a"), Core::Letrec(vec![(Var(50), lambda)], Box::new(start))])
    });
}
