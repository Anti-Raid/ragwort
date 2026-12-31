//! Each test breaks one condition of a rule, and nothing else. Without that condition, the kernel would accept a wrong program or a false proof.

mod common;

use common::terms::Terms;
use ragwort_typekernel::{Base, Context, Count, Mode, NumOp, NumRow, Place, Prim, Refusal, Term, TermId};

const TOTAL: Mode = Mode::Total;

impl Terms {
    /// Returns a context with a program `(-> (Int) result)`, and the call of it with 1.
    fn program_call(&mut self, result: TermId) -> (Context, TermId) {
        let int = self.base(Base::Int);
        let one = self.int(1);
        let ty = self.function(Mode::Prog, int, result);
        let context = self.assume(ty);
        let function = self.var(0);
        (context, self.call(Mode::Prog, function, &[one]))
    }

    /// Returns `left = right` for two integers.
    fn equation(&mut self, left: TermId, right: TermId) -> TermId {
        let int = self.base(Base::Int);
        self.add(Term::Eq(int, left, right))
    }

    /// Returns the proof of a true equation, with the equation written on it.
    fn reflexive(&mut self, value: TermId) -> TermId {
        let statement = self.equation(value, value);
        let refl = self.add(Term::Refl);
        self.add(Term::The(statement, refl))
    }

    fn expect_program(&mut self, context: Context, term: TermId) {
        let typing = self.kernel.infer(Place::Runtime, context, term).expect("the program is right");
        assert_eq!(typing.mode, Mode::Prog);
    }

    /// Returns an arm of the type `ty` that ignores its fields.
    fn arm(&mut self, ty: TermId, mode: Mode, result: TermId) -> TermId {
        if let Term::Pi(count, domain, rest) = self.kernel.store.get(ty) {
            let rest = self.arm(rest, mode, result);
            return self.add(Term::Lam(count, domain, rest));
        }
        self.add(Term::Body(mode, result))
    }

    fn refuse_proof(&mut self, context: Context, term: TermId, statement: TermId) {
        self.kernel.sort_of(context, statement).expect("the statement is well formed");
        assert!(self.kernel.check(Place::Erased, context, term, statement).is_err(), "a wrong proof was accepted");
    }
}

#[test]
fn a_proof_is_only_for_its_own_statement() {
    let mut terms = Terms::new();
    let int = terms.base(Base::Int);
    let (one, two) = (terms.int(1), terms.int(2));
    let proof = terms.reflexive(one);

    // `1 = 1` does not turn a proof of `1 = 1` into one of `2 = 1`.
    let variable = terms.var(0);
    let body = terms.equation(variable, one);
    let body = terms.add(Term::Body(TOTAL, body));
    let family = terms.add(Term::Lam(Count::Many, int, body));
    let target = terms.call(TOTAL, family, &[two]);
    let cast = terms.add(Term::Down(target, proof, proof));
    let statement = terms.equation(two, one);
    terms.refuse_proof(Context::EMPTY, cast, statement);

    // `1 = 1` does not prove that the test `(= 1 1)` gives `#f`.
    let test = terms.kernel.store.compare_ints(NumOp::Equal, one, one).expect("the term fits the limits");
    let statement = terms.gives(test, false);
    let wrong = terms.add(Term::Proof(proof));
    terms.refuse_proof(Context::EMPTY, wrong, statement);

    // The number 1 proves nothing, not even `Int`.
    let wrong = terms.add(Term::Proof(one));
    let refusal = terms.kernel.infer(Place::Erased, Context::EMPTY, wrong).expect_err("this is no proof");
    assert_eq!(refusal, Refusal::Rule("this proves nothing"));
}

#[test]
fn only_checked_terms_are_compared() {
    let mut terms = Terms::new();
    let (one, two) = (terms.int(1), terms.int(2));
    // All proofs of a statement are equal, but these two numbers are no proofs.
    let falsum = terms.add(Term::False);
    let statement = terms.equation(one, two);
    for ty in [falsum, statement] {
        assert!(terms.kernel.equal(Context::EMPTY, one, two, ty).is_err());
    }
}

/// The checker refuses these terms before it evaluates them. Evaluation does not rely on that.
#[test]
fn evaluation_needs_a_complete_constructor() {
    let mut terms = Terms::new();
    let int = terms.base(Base::Int);
    let one = terms.int(1);
    let done = terms.kernel.store.done();
    // A pair without its second field
    let arguments = terms.add(Term::Arg(Count::Many, one, done));
    let arguments = terms.add(Term::Arg(Count::Erased, int, arguments));
    let arguments = terms.add(Term::Arg(Count::Erased, int, arguments));
    let pair = terms.add(Term::Ctor(1, 0));
    let pair = terms.add(Term::App(TOTAL, pair, arguments));
    let field = terms.add(Term::Field(2, pair));
    assert_eq!(terms.kernel.compute_value(Context::EMPTY, field), Ok(field));
    let arm = terms.add(Term::Body(TOTAL, one));
    let arm = terms.add(Term::Lam(Count::Erased, int, arm));
    let arm = terms.add(Term::Lam(Count::Many, int, arm));
    let arms = terms.add(Term::Case(arm, done));
    let matched = terms.add(Term::Match(2, pair, arms));
    assert_eq!(terms.kernel.compute_value(Context::EMPTY, matched), Ok(matched));
    // A struct with a field that never changes and a mutable one
    let number = terms.declare(&[], &[&[(Count::Many, int, false), (Count::Many, int, true)]]).expect("the declaration is right");
    let made = terms.add(Term::Ctor(number, 0));
    let made = terms.call(TOTAL, made, &[one, one]);
    let field = terms.add(Term::Field(0, made));
    assert_eq!(terms.kernel.compute_value(Context::EMPTY, field), Ok(field));
}

#[test]
fn a_value_is_no_part_of_itself() {
    let mut terms = Terms::new();
    let int = terms.base(Base::Int);
    let list = terms.data(0, &[int]);
    let context = terms.assume(list);
    let context = terms.kernel.assume(context, Count::Many, list).expect("the type is right");
    // `h` proves `xs = (Cons 1 ys)`.
    let (xs, ys, one) = (terms.var(1), terms.var(0), terms.int(1));
    let done = terms.kernel.store.done();
    let arguments = terms.add(Term::Arg(Count::Many, ys, done));
    let arguments = terms.add(Term::Arg(Count::Many, one, arguments));
    let arguments = terms.add(Term::Arg(Count::Erased, int, arguments));
    let cons = terms.add(Term::Ctor(0, 1));
    let made = terms.add(Term::App(TOTAL, cons, arguments));
    let equation = terms.add(Term::Eq(list, xs, made));
    let context = terms.kernel.assume(context, Count::Erased, equation).expect("the statement is right");
    let proof = terms.var(0);
    let proof = terms.add(Term::Proof(proof));
    let (xs, ys) = (terms.var(2), terms.var(1));
    let right = terms.add(Term::Part(list, ys, list, xs));
    assert!(terms.kernel.check(Place::Erased, context, proof, right).is_ok());
    for (small, large) in [(ys, ys), (xs, xs), (xs, ys)] {
        let wrong = terms.add(Term::Part(list, small, list, large));
        terms.refuse_proof(context, proof, wrong);
    }
}

#[test]
fn types_and_proofs_cannot_use_programs() {
    let mut terms = Terms::new();
    let int = terms.base(Base::Int);
    let (context, call) = terms.program_call(int);
    let total = Refusal::Rule("a definition has to be total");
    assert_eq!(terms.kernel.define(context, Count::Many, call), Err(total));
    assert_eq!(terms.kernel.assume_known(context, Count::Many, call), Err(total));

    let any = terms.base(Base::Any);
    let (context, call) = terms.program_call(any);
    let refl = terms.add(Term::Refl);
    let tested = terms.add(Term::Down(int, call, refl));
    terms.refuse_in(context, tested, "only a total value can be tested");

    // The value would pass the test, but it could be another one the next time.
    let yes = terms.kernel.store.bool(true).expect("the term fits the limits");
    let such = terms.add(Term::Such(int, yes));
    let (context, call) = terms.program_call(such);
    let proof = terms.add(Term::Proof(call));
    let refusal = terms.kernel.infer(Place::Erased, context, proof).expect_err("this is no proof");
    assert_eq!(refusal, Refusal::Rule("this has to be total"));

    // A field and an arm of a program are programs too.
    let pair = terms.data(1, &[int, int]);
    let (context, call) = terms.program_call(pair);
    let field = terms.add(Term::Field(2, call));
    terms.expect_program(context, field);
}

#[test]
fn mutable_fields_cannot_be_read_as_if_they_never_changed() {
    let mut terms = Terms::new();
    let int = terms.base(Base::Int);
    let number = terms.declare(&[], &[&[(Count::Many, int, true)]]).expect("the declaration is right");
    let ty = terms.data(number, &[]);
    let context = terms.assume(ty);
    let value = terms.var(0);
    let field = terms.add(Term::Field(0, value));
    terms.expect_program(context, field);
    // An arm cannot learn that the value still has these fields.
    for learned in [true, false] {
        let known = if learned {
            Some(value)
        } else {
            None
        };
        let done = terms.kernel.store.done();
        let arm_type = terms.kernel.arm_type(Mode::Prog, number, 0, done, known, int).expect("the term fits the limits").expect("the arguments are right");
        let one = terms.int(1);
        let arm = terms.arm(arm_type, Mode::Prog, one);
        let arms = terms.add(Term::Case(arm, done));
        let matched = terms.add(Term::Match(0, value, arms));
        let matched = terms.add(Term::The(int, matched));
        if learned {
            terms.refuse_in(context, matched, "a parameter has another type or count than expected");
        } else {
            terms.expect_program(context, matched);
        }
    }
}

#[test]
fn counts_are_respected() {
    let mut terms = Terms::new();
    let int = terms.base(Base::Int);
    let (one, variable) = (terms.int(1), terms.var(0));
    let twice = terms.plus(variable, variable);
    let once = terms.add(Term::Let(Count::Once, int, one, twice));
    terms.refuse(once, "a variable is used too often");

    // An argument that claims to be erased, for a parameter that is not
    let context = terms.int_function(TOTAL);
    let context = terms.assume(context);
    let done = terms.kernel.store.done();
    let arguments = terms.add(Term::Arg(Count::Erased, one, done));
    let call = terms.add(Term::App(TOTAL, variable, arguments));
    terms.refuse_in(context, call, "an argument has another count than its parameter");

    // A parameter that is a proof exists only in types.
    let statement = terms.equation(one, one);
    let ty = terms.function(TOTAL, statement, int);
    assert_eq!(terms.kernel.sort_of(Context::EMPTY, ty), Err(Refusal::Rule("a parameter that is a proof has to be erased")));

    // `(if #t h ...)` returns the proof `h` of its own test. The other branch is closed with an assumption of `False`.
    let falsum = terms.add(Term::False);
    let context = terms.kernel.assume(Context::EMPTY, Count::Erased, falsum).expect("the type is right");
    let test = terms.kernel.store.bool(true).expect("the term fits the limits");
    let (yes, no) = (terms.gives(test, true), terms.gives(test, false));
    let assumption = terms.var(1);
    let other = terms.add(Term::Absurd(yes, assumption));
    let conditional = terms.add(Term::Ite(test, yes, variable, no, other));
    let conditional = terms.add(Term::The(yes, conditional));
    terms.refuse_in(context, conditional, "the proof of a branch is used at run time");
}

#[test]
fn functions_have_the_type_that_is_written_on_them() {
    let mut terms = Terms::new();
    let (int, string) = (terms.base(Base::Int), terms.base(Base::String));
    let variable = terms.var(0);
    let body = terms.add(Term::Body(TOTAL, variable));
    let identity = terms.add(Term::Lam(Count::Many, int, body));
    for (parameter, result) in [(string, int), (int, string), (string, string)] {
        let ty = terms.function(TOTAL, parameter, result);
        let wrong = terms.add(Term::The(ty, identity));
        assert!(terms.infer(Context::EMPTY, wrong).is_err());
    }
    // A recursive function has to be total, and to have as many parameters as it says.
    let program = terms.int_function(Mode::Prog);
    let total = terms.int_function(TOTAL);
    for (parameters, ty) in [(1, program), (2, total)] {
        let recursive = terms.add(Term::Fix(parameters, identity));
        let recursive = terms.add(Term::The(ty, recursive));
        terms.refuse(recursive, "a function that calls itself has to be total");
    }
}

#[test]
fn a_match_has_no_extra_arms() {
    let mut terms = Terms::new();
    let int = terms.base(Base::Int);
    let pair = terms.data(1, &[int, int]);
    let context = terms.assume(pair);
    // `(match p [(pair x y) 1])`, whose arm also gets the proof that `p` is `(pair x y)`
    let (one, value) = (terms.int(1), terms.var(0));
    let arm_type = terms.kernel.arm_type(TOTAL, 1, 0, terms_of(&terms, pair), Some(value), int).expect("the term fits the limits").expect("the arguments are right");
    let arm = terms.arm(arm_type, TOTAL, one);
    let done = terms.kernel.store.done();
    let one_arm = terms.add(Term::Case(arm, done));
    let two_arms = terms.add(Term::Case(arm, one_arm));
    let right = terms.add(Term::Match(2, value, one_arm));
    let right = terms.add(Term::The(int, right));
    assert_eq!(terms.infer(context, right), Ok(int));
    let wrong = terms.add(Term::Match(2, value, two_arms));
    let wrong = terms.add(Term::The(int, wrong));
    terms.refuse_in(context, wrong, "a match needs one arm for each constructor");
}

/// Returns the arguments of a data type.
fn terms_of(terms: &Terms, ty: TermId) -> TermId {
    match terms.kernel.store.get(ty) {
        Term::App(_, _, arguments) => arguments,
        _ => terms.kernel.store.done(),
    }
}

#[test]
fn operations_need_two_arguments() {
    let mut terms = Terms::new();
    let one = terms.int(1);
    let plus = terms.add(Term::Prim(Prim::Arith(NumOp::Add, NumRow::Fixed)));
    let few = terms.call(TOTAL, plus, &[one]);
    terms.refuse(few, "too few arguments");
    let many = terms.call(TOTAL, plus, &[one, one, one]);
    terms.refuse(many, "too many arguments");
}
