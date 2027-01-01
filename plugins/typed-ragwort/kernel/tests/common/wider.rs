//! Pairs of types where one fits the other, next to similar ones where it does not. The kernel has to tell them apart.

use std::collections::HashSet;

use ragwort_typekernel::{Base, Context, Count, Lit, Mode, NumOp, NumRow, Place, Prim, Rule, Term, TermId};

use super::terms::Terms;

/// What `(as to x)` is for an `x` of the type `from`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Fits {
    /// The value itself.
    Total,
    /// A new value, in which the types are wider.
    Prog,
    No,
}

struct Pairs {
    terms: Terms,
}

impl Pairs {
    fn base(&mut self, base: Base) -> TermId {
        self.terms.base(base)
    }

    fn nullable(&mut self, ty: TermId) -> TermId {
        self.terms.add(Term::Nullable(ty))
    }

    fn box_of(&mut self, ty: TermId) -> TermId {
        self.terms.add(Term::BoxOf(ty))
    }

    fn list(&mut self, ty: TermId) -> TermId {
        self.terms.data(0, &[ty])
    }

    /// Returns the integers above `number`.
    fn above(&mut self, number: i64) -> TermId {
        let int = self.base(Base::Int);
        let number = self.terms.int(number);
        let variable = self.terms.var(0);
        let test = self.terms.kernel.store.compare_ints(NumOp::Less, number, variable).expect("the term fits the limits");
        self.terms.add(Term::Such(int, test))
    }

    fn expect(&mut self, from: TermId, to: TermId, expected: Fits) {
        let context = self.terms.assume(from);
        let to_inside = self.terms.kernel.store.shift(to, 1).expect("the term fits the limits");
        let variable = self.terms.var(0);
        let up = self.terms.add(Term::Up(to_inside, variable));
        let found = match self.terms.kernel.infer(Place::Erased, context, up) {
            Ok(typing) if typing.mode == Mode::Total => Fits::Total,
            Ok(_) => Fits::Prog,
            Err(_) => Fits::No,
        };
        let store = &self.terms.kernel.store;
        assert_eq!(found, expected, "from {} to {}", store.show(from), store.show(to));
    }
}

/// Checks all pairs, and returns the rules that they use.
pub fn run_wider_types() -> HashSet<Rule> {
    let mut pairs = Pairs { terms: Terms::new() };
    let any = pairs.base(Base::Any);
    let never = pairs.base(Base::Never);
    let int = pairs.base(Base::Int);
    let big = pairs.base(Base::BigInt);
    let float = pairs.base(Base::Float);
    let number = pairs.base(Base::Number);
    let string = pairs.base(Base::String);

    for (from, to) in [(int, big), (int, number), (big, number), (float, number), (never, int), (int, any), (int, int)] {
        pairs.expect(from, to, Fits::Total);
    }
    for (from, to) in [(big, int), (number, float), (int, float), (int, string), (any, int), (int, never)] {
        pairs.expect(from, to, Fits::No);
    }

    // Types that may be missing, and types with a test
    let maybe_int = pairs.nullable(int);
    let maybe_big = pairs.nullable(big);
    let above_zero = pairs.above(0);
    let above_one = pairs.above(1);
    let maybe_above_zero = pairs.nullable(above_zero);
    for (from, to) in [(maybe_int, maybe_big), (int, maybe_big), (maybe_int, any), (above_zero, int), (above_zero, big), (above_zero, maybe_above_zero), (above_zero, maybe_big), (above_zero, any)] {
        pairs.expect(from, to, Fits::Total);
    }
    for (from, to) in [(maybe_big, maybe_int), (maybe_int, int), (above_zero, above_one), (int, above_zero), (maybe_int, maybe_above_zero)] {
        pairs.expect(from, to, Fits::No);
    }

    // A wider function takes less, returns more, and may be a program.
    let base_function = pairs.terms.function(Mode::Total, big, int);
    for (mode, takes, gives, expected) in [
        (Mode::Total, int, big, Fits::Total),
        (Mode::Prog, big, int, Fits::Total),
        (Mode::Total, number, int, Fits::No),
        (Mode::Total, big, string, Fits::No),
    ] {
        let to = pairs.terms.function(mode, takes, gives);
        pairs.expect(base_function, to, expected);
    }
    let program = pairs.terms.function(Mode::Prog, big, int);
    pairs.expect(program, base_function, Fits::No);
    let two_parameters = pairs.terms.function(Mode::Total, big, base_function);
    pairs.expect(two_parameters, base_function, Fits::No);

    // What untyped code may see
    let any_program = pairs.terms.function(Mode::Prog, any, any);
    let any_total = pairs.terms.function(Mode::Total, any, any);
    let int_program = pairs.terms.function(Mode::Prog, int, any);
    let any_box = pairs.box_of(any);
    let int_box = pairs.box_of(int);
    let any_effect = pairs.terms.kernel.store.plain_effect(any, any).expect("the term fits the limits");
    let int_effect = pairs.terms.kernel.store.plain_effect(any, int).expect("the term fits the limits");
    let any_list = pairs.list(any);
    let box_list = pairs.list(int_box);
    for from in [any_program, any_box, any_effect, any_list] {
        pairs.expect(from, any, Fits::Total);
    }
    let maybe_box = pairs.nullable(int_box);
    let yes = pairs.terms.kernel.store.bool(true).expect("the term fits the limits");
    let tested_box = pairs.terms.add(Term::Such(int_box, yes));
    for from in [any_total, int_program, int_box, int_effect, box_list, maybe_box, tested_box] {
        pairs.expect(from, any, Fits::No);
    }
    let sort = pairs.terms.sort();
    pairs.expect(sort, any, Fits::No);

    // Boxes and effects never get wider: a program could write the wider type into the box.
    let big_box = pairs.box_of(big);
    pairs.expect(int_box, big_box, Fits::No);
    pairs.expect(int_effect, any_effect, Fits::No);
    let string_effect = pairs.terms.kernel.store.plain_effect(string, int).expect("the term fits the limits");
    pairs.expect(int_effect, string_effect, Fits::No);

    // A continuation is a function, but a function is no continuation.
    let resumption = pairs.terms.add(Term::Resumption(int, int));
    let resume_function = pairs.terms.function(Mode::Prog, int, int);
    let total_function = pairs.terms.function(Mode::Total, int, int);
    let any_resumption = pairs.terms.add(Term::Resumption(any, any));
    pairs.expect(resumption, resume_function, Fits::Total);
    pairs.expect(any_resumption, any, Fits::Total);
    pairs.expect(resumption, any, Fits::No);
    pairs.expect(resumption, total_function, Fits::No);
    pairs.expect(resume_function, resumption, Fits::No);

    run_changed_values(&mut pairs);
    run_levels(&mut pairs);
    pairs.terms.kernel.used_rules().clone()
}

/// Values whose own types change. Only a program can do that.
fn run_changed_values(pairs: &mut Pairs) {
    let int = pairs.base(Base::Int);
    let big = pairs.base(Base::BigInt);
    let string = pairs.base(Base::String);
    let ints = pairs.list(int);
    let bigs = pairs.list(big);
    let strings = pairs.list(string);
    let maybe_ints = pairs.nullable(ints);
    let maybe_bigs = pairs.nullable(bigs);
    let ints_with_name = pairs.terms.data(1, &[ints, string]);
    let bigs_with_name = pairs.terms.data(1, &[bigs, string]);
    let names = pairs.terms.data(1, &[ints, int]);
    for (from, to) in [(ints, bigs), (maybe_ints, maybe_bigs), (ints, maybe_bigs), (ints_with_name, bigs_with_name)] {
        pairs.expect(from, to, Fits::Prog);
        pairs.expect(to, from, Fits::No);
    }
    pairs.expect(ints, strings, Fits::No);
    pairs.expect(ints_with_name, names, Fits::No);

    let narrow = pairs.terms.function(Mode::Prog, bigs, ints);
    let wide = pairs.terms.function(Mode::Prog, ints, bigs);
    pairs.expect(narrow, wide, Fits::Prog);
    pairs.expect(wide, narrow, Fits::No);
    // One part that does not fit is enough.
    let other_parameter = pairs.terms.function(Mode::Prog, strings, bigs);
    let other_result = pairs.terms.function(Mode::Prog, ints, strings);
    pairs.expect(narrow, other_parameter, Fits::No);
    pairs.expect(narrow, other_result, Fits::No);
    // The new function has to be a program, since it changes values.
    let narrow = pairs.terms.function(Mode::Total, bigs, ints);
    let wide = pairs.terms.function(Mode::Total, ints, bigs);
    pairs.expect(narrow, wide, Fits::No);

    // The same type without the flag `covariant`
    let sort = pairs.terms.sort();
    let element = pairs.terms.var(0);
    let holder = pairs.terms.declare(&[(sort, true)], &[&[(Count::Many, element, false)]]).expect("the declaration is right");
    let from = pairs.terms.data(holder, &[int]);
    let to = pairs.terms.data(holder, &[big]);
    pairs.expect(from, to, Fits::No);
    // It does not claim to be safe either.
    let any = pairs.base(Base::Any);
    let held = pairs.terms.data(holder, &[any]);
    pairs.expect(held, any, Fits::No);
}

fn run_levels(pairs: &mut Pairs) {
    let int = pairs.base(Base::Int);
    let sort = pairs.terms.sort();
    let above = pairs.terms.add(Term::Sort(ragwort_typekernel::Level::Type(1)));
    let up = pairs.terms.add(Term::Up(above, int));
    assert!(pairs.terms.kernel.infer(Place::Erased, Context::EMPTY, up).is_ok());
    let down = pairs.terms.add(Term::Up(sort, sort));
    assert!(pairs.terms.kernel.infer(Place::Erased, Context::EMPTY, down).is_err(), "`Type` is no value of `Type`");

    // Two types that are only equal if functions are compared by what they do
    let function = pairs.terms.int_function(Mode::Total);
    let context = pairs.terms.assume(function);
    let called = pairs.terms.var(1);
    let argument = pairs.terms.var(0);
    let call = pairs.terms.call(Mode::Total, called, &[argument]);
    let body = pairs.terms.add(Term::Body(Mode::Total, call));
    let expanded = pairs.terms.add(Term::Lam(Count::Many, int, body));
    let itself = pairs.terms.var(0);
    let short = pairs.terms.add(Term::Eq(function, itself, itself));
    let long = pairs.terms.add(Term::Eq(function, itself, expanded));
    let refl = pairs.terms.add(Term::Refl);
    let proof = pairs.terms.add(Term::The(short, refl));
    let up = pairs.terms.add(Term::Up(long, proof));
    assert!(pairs.terms.kernel.infer(Place::Erased, context, up).is_ok());
}

/// Checks which declarations may claim that a parameter gets wider, and returns the rules.
pub fn run_covariant_types() -> HashSet<Rule> {
    let mut terms = Terms::new();
    let sort = terms.sort();
    let int = terms.base(Base::Int);
    let element = terms.var(0);
    let maybe = terms.add(Term::Nullable(element));
    let list = terms.data(0, &[element]);
    let pair = terms.data(1, &[int, element]);
    let cell = terms.add(Term::BoxOf(element));
    let maybe_cell = terms.add(Term::Nullable(cell));
    let takes = terms.function(Mode::Prog, element, int);
    let holder = terms.declare(&[(sort, true)], &[&[(Count::Many, element, false)]]).expect("the declaration is right");
    let held = terms.data(holder, &[element]);
    for (field, mutable, right) in [
        (int, false, true),
        (int, true, true),
        (element, false, true),
        (maybe, false, true),
        (list, false, true),
        (pair, false, true),
        (element, true, false),
        (cell, false, false),
        (maybe_cell, false, false),
        (takes, false, false),
        // The type of the field does not get wider itself.
        (held, false, false),
    ] {
        let mut data = terms.declaration(&[(sort, true)], &[&[(Count::Many, field, mutable)]]);
        data.covariant = vec![true];
        let shown = terms.kernel.store.show(field);
        assert_eq!(terms.kernel.declare(vec![data]).is_ok(), right, "a field {shown}, mutable: {mutable}");
    }
    terms.kernel.used_rules().clone()
}

/// Checks which declarations may claim that untyped code can use their values.
pub fn run_safe_types() {
    let mut terms = Terms::new();
    let sort = terms.sort();
    let any = terms.base(Base::Any);
    let int = terms.base(Base::Int);
    let element = terms.var(0);
    let any_box = terms.add(Term::BoxOf(any));
    let element_box = terms.add(Term::BoxOf(element));
    let total = terms.function(Mode::Total, int, int);
    let list = terms.data(0, &[element]);
    for (field, mutable, exact, right) in [
        (int, false, false, true),
        (any_box, false, false, true),
        (element, false, false, true),
        (list, false, false, true),
        (any, true, false, true),
        (int, true, false, false),
        (total, false, false, false),
        // Untyped code could write anything into a mutable field or a box, unless the parameter is `Any`.
        (element, true, false, false),
        (element, true, true, true),
        (element_box, false, false, false),
        (element_box, false, true, true),
    ] {
        for positive in [true, false] {
            let mut data = terms.declaration(&[(sort, positive)], &[&[(Count::Many, field, mutable)]]);
            data.safe = true;
            data.exact = vec![exact];
            let shown = terms.kernel.store.show(field);
            assert_eq!(terms.kernel.declare(vec![data]).is_ok(), right, "a field {shown}, mutable: {mutable}, exact: {exact}, positive: {positive}");
        }
    }

    // A program that takes the type itself is right, but untyped code could call it with anything.
    for safe in [false, true] {
        let itself = terms.data(terms.kernel.next_data(), &[element]);
        let callback = terms.function(Mode::Prog, itself, int);
        let mut data = terms.declaration(&[(sort, true)], &[&[(Count::Many, callback, false)]]);
        data.safe = safe;
        assert_eq!(terms.kernel.declare(vec![data]).is_ok(), !safe);
    }
    run_safe_groups();
}

/// Fields that contain the type itself next to something that untyped code could break.
fn run_safe_groups() {
    let mut terms = Terms::new();
    let sort = terms.sort();
    let any = terms.base(Base::Any);
    let int = terms.base(Base::Int);
    let total = terms.function(Mode::Total, int, int);
    let element = terms.var(0);
    let unsafe_holder = terms.declare(&[(sort, true)], &[&[(Count::Many, element, false)]]).expect("the declaration is right");
    let mut writable = terms.declaration(&[(sort, true)], &[&[(Count::Many, element, true)]]);
    writable.safe = true;
    writable.exact = vec![true];
    let writable = terms.kernel.declare(vec![writable]).expect("the declaration is right");
    // The first parameter makes no claim about how it is used, and may be exact.
    let first = terms.var(1);
    let mut mixed = Vec::new();
    for exact in [false, true] {
        let second = terms.var(1);
        let mut data = terms.declaration(&[(sort, false), (sort, true)], &[&[(Count::Many, first, exact), (Count::Many, second, false)]]);
        data.safe = true;
        data.exact = vec![exact, false];
        mixed.push(terms.kernel.declare(vec![data]).expect("the declaration is right"));
    }
    for (case, when_safe) in [(0, false), (1, false), (2, true), (3, false), (4, true), (5, false), (6, true), (7, false)] {
        for safe in [false, true] {
            let itself = terms.data(terms.kernel.next_data(), &[]);
            let field = match case {
                0 => terms.data(1, &[itself, total]),
                1 => terms.data(unsafe_holder, &[itself]),
                2 => terms.data(0, &[itself]),
                3 => terms.data(mixed[0], &[total, itself]),
                4 => terms.data(mixed[0], &[int, itself]),
                5 => terms.data(mixed[1], &[int, itself]),
                6 => terms.data(mixed[1], &[any, itself]),
                _ => terms.data(writable, &[itself]),
            };
            let mut data = terms.declaration(&[], &[&[], &[(Count::Many, field, false)]]);
            data.safe = safe;
            assert_eq!(terms.kernel.declare(vec![data]).is_ok(), !safe || when_safe, "case {case}, safe: {safe}");
        }
    }
}

/// Checks proofs that a value is a part of another one, and returns the rules.
pub fn run_parts() -> HashSet<Rule> {
    let mut terms = Terms::new();
    let int = terms.base(Base::Int);
    let list = terms.data(0, &[int]);
    let pair = terms.data(1, &[int, list]);
    let context = terms.assume(pair);
    let value = terms.var(0);
    let refl = terms.add(Term::Refl);
    let read = terms.add(Term::Proof(refl));
    let first = terms.add(Term::Field(2, value));
    let second = terms.add(Term::Field(3, value));
    for (ty, small, right) in [(int, first, true), (list, second, true), (pair, value, false)] {
        let statement = terms.add(Term::Part(ty, small, pair, value));
        terms.kernel.sort_of(context, statement).expect("the statement is well formed");
        assert_eq!(terms.kernel.check(Place::Erased, context, read, statement).is_ok(), right);
    }

    // A field of one pair is no part of another one.
    let two_pairs = terms.kernel.assume(context, Count::Many, pair).expect("the type is right");
    let other = terms.var(1);
    let statement = terms.add(Term::Part(int, first, pair, other));
    terms.kernel.sort_of(two_pairs, statement).expect("the statement is well formed");
    assert!(terms.kernel.check(Place::Erased, two_pairs, read, statement).is_err());

    // `z` is a part of `y`, and `y` of `x`.
    let mut context = Context::EMPTY;
    for _ in 0..3 {
        context = terms.kernel.assume(context, Count::Many, list).expect("the type is right");
    }
    let (x, y, z) = (terms.var(2), terms.var(1), terms.var(0));
    let near = terms.add(Term::Part(list, z, list, y));
    let context = terms.kernel.assume(context, Count::Erased, near).expect("the statement is right");
    let (x_below, y_below) = (terms.kernel.store.shift(x, 1).expect("small"), terms.kernel.store.shift(y, 1).expect("small"));
    let far = terms.add(Term::Part(list, y_below, list, x_below));
    let context = terms.kernel.assume(context, Count::Erased, far).expect("the statement is right");
    let (x, y, z) = (terms.var(4), terms.var(3), terms.var(2));
    let (far, near) = (terms.var(0), terms.var(1));
    let both = terms.add(Term::Sides(near, far));
    let both = terms.add(Term::Proof(both));
    let wrong_order = terms.add(Term::Sides(far, near));
    let wrong_order = terms.add(Term::Proof(wrong_order));
    let statement = terms.add(Term::Part(list, z, list, x));
    assert!(terms.kernel.check(Place::Erased, context, both, statement).is_ok());
    assert!(terms.kernel.check(Place::Erased, context, wrong_order, statement).is_err());
    let backwards = terms.add(Term::Part(list, x, list, z));
    assert!(terms.kernel.check(Place::Erased, context, both, backwards).is_err());

    // The same value as a `(nullable (List Int))`
    let maybe = terms.add(Term::Nullable(list));
    let proof = terms.add(Term::Proof(near));
    for (large, right) in [(y, true), (x, false)] {
        let large = terms.add(Term::Up(maybe, large));
        let statement = terms.add(Term::Part(list, z, maybe, large));
        terms.kernel.sort_of(context, statement).expect("the statement is well formed");
        assert_eq!(terms.kernel.check(Place::Erased, context, proof, statement).is_ok(), right);
    }
    terms.kernel.used_rules().clone()
}

/// Checks types with more than one `nullable`, and returns the rules.
pub fn run_nested() -> HashSet<Rule> {
    let mut terms = Terms::new();
    let (int, any, string) = (terms.base(Base::Int), terms.base(Base::Any), terms.base(Base::String));
    let once = terms.add(Term::Nullable(int));
    let twice = terms.add(Term::Nullable(once));
    let thrice = terms.add(Term::Nullable(twice));
    let other = terms.add(Term::Nullable(string));
    for (from, to, right) in
        [(twice, once, true), (thrice, once, true), (once, twice, true), (twice, thrice, true), (thrice, twice, true), (twice, any, true), (twice, int, false), (once, int, false), (twice, other, false)]
    {
        let context = terms.assume(from);
        let value = terms.var(0);
        let wider = terms.add(Term::Up(to, value));
        assert_eq!(terms.infer(context, wider).is_ok(), right, "{from:?} as {to:?}");
    }
    terms.kernel.used_rules().clone()
}

/// Checks an `if` whose test is no `Bool`, and returns the rules.
pub fn run_truthy() -> HashSet<Rule> {
    let mut terms = Terms::new();
    let int = terms.base(Base::Int);
    let maybe = terms.add(Term::Nullable(int));
    let function = terms.int_function(Mode::Total);
    let maybe_function = terms.add(Term::Nullable(function));
    let (one, two) = (terms.int(1), terms.int(2));
    for (ty, always) in [(maybe, false), (function, true), (maybe_function, false)] {
        let context = terms.assume(ty);
        let value = terms.var(0);
        let yes = terms.kernel.store.tested(ty, value, true).expect("the term fits the limits");
        let no = terms.kernel.store.tested(ty, value, false).expect("the term fits the limits");
        let right = terms.add(Term::Ite(value, yes, one, no, two));
        let right = terms.add(Term::The(int, right));
        assert_eq!(terms.infer(context, right), Ok(int));
        // Only a function always counts as true.
        assert_eq!(terms.kernel.equal(context, right, one, int), Ok(always));
        assert_eq!(terms.kernel.equal(context, right, two, int), Ok(false));
        for (first, second) in [(no, yes), (yes, yes), (no, no)] {
            let wrong = terms.add(Term::Ite(value, first, one, second, two));
            let wrong = terms.add(Term::The(int, wrong));
            assert!(terms.infer(context, wrong).is_err());
        }
    }
    // `truthy` itself
    let nil = terms.add(Term::Lit(Lit::Nil));
    let truthy = terms.add(Term::Prim(Prim::Truthy));
    let no = terms.kernel.store.bool(false).expect("the term fits the limits");
    let yes = terms.kernel.store.bool(true).expect("the term fits the limits");
    for (value, expected) in [(nil, no), (one, yes), (no, no)] {
        let done = terms.kernel.store.done();
        let arguments = terms.add(Term::Arg(Count::Many, value, done));
        let arguments = terms.add(Term::Arg(Count::Erased, int, arguments));
        let call = terms.add(Term::App(Mode::Total, truthy, arguments));
        assert_eq!(terms.kernel.compute_value(Context::EMPTY, call), Ok(expected));
    }
    terms.kernel.used_rules().clone()
}

/// Checks that types compute only with integers. The runtime decides everything about floats and mixed numbers.
pub fn run_numbers() {
    let mut terms = Terms::new();
    let (one, two) = (terms.int(1), terms.int(2));
    for (row, computed) in [(NumRow::Fixed, true), (NumRow::Exact, true), (NumRow::Float, false), (NumRow::Number, false)] {
        let plus = terms.add(Term::Prim(Prim::Arith(NumOp::Add, row)));
        let sum = terms.call(Mode::Total, plus, &[one, two]);
        let value = terms.kernel.compute_value(Context::EMPTY, sum).expect("the sum fits the limits");
        assert_eq!(value != sum, computed, "{row:?}");
    }
    // A quotient can fail, and complex numbers have no order.
    for (op, row, mode) in [(NumOp::Div, NumRow::Float, Mode::Total), (NumOp::Div, NumRow::Fixed, Mode::Prog), (NumOp::Less, NumRow::Number, Mode::Prog), (NumOp::Less, NumRow::Float, Mode::Total)] {
        assert_eq!(op.mode(row), mode);
    }
}
