//! Each test breaks one condition of a rule for programs, next to a program that keeps it.

mod common;

use common::terms::Terms;
use ragwort_typekernel::{Base, Context, Count, Data, Level, Lit, Mode, NumOp, NumRow, Place, Prim, Refusal, Term, TermId};

const PROG: Mode = Mode::Prog;
const TOTAL: Mode = Mode::Total;
const MANY: Count = Count::Many;

impl Terms {
    /// Checks that the kernel accepts exactly the terms that are marked with `true`.
    fn expect_all(&mut self, context: Context, terms: &[(TermId, bool)]) {
        for (index, (term, right)) in terms.iter().enumerate() {
            let result = self.kernel.infer(Place::Runtime, context, *term);
            assert_ne!(result.as_ref().err(), Some(&Refusal::Limit), "term {index}");
            let message = match &result {
                Ok(_) => "accepted".to_string(),
                Err(refusal) => refusal.message(&self.kernel.store),
            };
            assert_eq!(result.is_ok(), *right, "term {index}, {}: {message}", self.kernel.store.show(*term));
        }
    }

    fn effect_type(&mut self, request: TermId, answer: TermId) -> TermId {
        self.kernel.store.plain_effect(request, answer).expect("the term fits the limits")
    }

    /// Returns `(lambda ([n Int]) body)` for a program.
    fn int_program(&mut self, body: TermId) -> TermId {
        let int = self.base(Base::Int);
        let body = self.add(Term::Body(PROG, body));
        self.add(Term::Lam(MANY, int, body))
    }

    /// Compares two bodies of a program `(-> ([n Int]) Int)`.
    fn same_programs(&mut self, context: Context, left: TermId, right: TermId) -> bool {
        let ty = self.int_function(PROG);
        let left = self.int_program(left);
        let right = self.int_program(right);
        self.kernel.equal(context, left, right, ty).expect("both programs are right")
    }

    fn below(&mut self, term: TermId, variables: u32) -> TermId {
        self.kernel.store.shift(term, variables).expect("the term fits the limits")
    }
}

#[test]
fn variables_of_programs() {
    let mut terms = Terms::new();
    let int = terms.base(Base::Int);
    let string = terms.base(Base::String);
    let (one, variable) = (terms.int(1), terms.var(0));
    let text = terms.kernel.store.text("a").expect("the term fits the limits");
    let twice = terms.plus(variable, variable);
    let assign = terms.add(Term::Assign(variable, one));
    let assign_text = terms.add(Term::Assign(variable, text));
    let assign_nothing = terms.add(Term::Assign(one, one));
    // `(let ((x 1)) body)` with a use count, and whether some `set!` names `x`
    let mut cases = Vec::new();
    for (count, assigned, ty, value, body, right) in [
        (MANY, false, int, one, twice, true),
        (Count::Once, false, int, one, variable, true),
        (Count::Once, false, int, one, twice, false),
        (Count::Erased, false, int, one, one, false),
        (MANY, true, int, one, assign, true),
        (Count::Once, true, int, one, assign, false),
        // The variable is not one that `set!` may name.
        (MANY, false, int, one, assign, false),
        (MANY, true, int, one, assign_text, false),
        (MANY, true, int, one, assign_nothing, false),
        (MANY, false, string, one, variable, false),
    ] {
        cases.push((terms.add(Term::LetRun(count, assigned, ty, value, body)), right));
    }
    // A total `let` has no variable that `set!` may name, and neither has a parameter.
    cases.push((terms.add(Term::Let(MANY, int, one, assign)), false));
    cases.push((terms.add(Term::Declare(int, assign)), true));
    cases.push((terms.add(Term::Declare(int, assign_text)), false));
    cases.push((terms.add(Term::Declare(one, one)), false));
    cases.push((terms.add(Term::LetRec(int, one, variable)), true));
    cases.push((terms.add(Term::LetRec(int, text, variable)), false));
    cases.push((terms.add(Term::LetRec(one, one, one)), false));
    terms.expect_all(Context::EMPTY, &cases);
    let context = terms.assume(int);
    terms.expect_all(context, &[(assign, false)]);
}

#[test]
fn a_variable_that_changes_is_never_total() {
    let mut terms = Terms::new();
    let int = terms.base(Base::Int);
    let falsum = terms.add(Term::False);
    let variable = terms.var(0);
    // `(letrec ((x x)) x)` would prove anything if a statement could have it as its proof.
    let circle = terms.add(Term::LetRec(falsum, variable, variable));
    terms.expect_all(Context::EMPTY, &[(circle, false)]);
    let body = terms.add(Term::Body(TOTAL, variable));
    let function = terms.add(Term::Lam(MANY, int, body));
    let total = terms.int_function(TOTAL);
    let one = terms.int(1);
    let function = terms.add(Term::The(total, function));
    let call = terms.call(TOTAL, function, &[one]);
    let right = terms.add(Term::LetRun(MANY, false, total, function, call));
    // In the function, the variable of the `letrec` is number 1.
    let itself = terms.var(1);
    let loops = terms.call(PROG, itself, &[variable]);
    let mut functions = Vec::new();
    for (mode, right) in [(PROG, true), (TOTAL, false)] {
        let ty = terms.int_function(mode);
        let body = terms.add(Term::Body(mode, loops));
        let function = terms.add(Term::Lam(MANY, int, body));
        functions.push((terms.add(Term::LetRec(ty, function, one)), right));
    }
    functions.push((right, true));
    terms.expect_all(Context::EMPTY, &functions);
}

#[test]
fn fields_that_are_written() {
    let mut terms = Terms::new();
    let int = terms.base(Base::Int);
    let number = terms.declare(&[], &[&[(MANY, int, true), (MANY, int, false)]]).expect("the declaration is right");
    let ty = terms.data(number, &[]);
    let context = terms.assume(ty);
    let (value, one) = (terms.var(0), terms.int(1));
    let text = terms.kernel.store.text("a").expect("the term fits the limits");
    let mut cases = Vec::new();
    for (index, new, right) in [(0, one, true), (1, one, false), (2, one, false), (0, text, false)] {
        cases.push((terms.add(Term::SetField(index, value, new)), right));
    }
    terms.expect_all(context, &cases);
}

#[test]
fn effects_and_handlers() {
    let mut terms = Terms::new();
    let int = terms.base(Base::Int);
    let string = terms.base(Base::String);
    let effect = terms.effect_type(int, int);
    let context = terms.assume(effect);
    let program = terms.function(PROG, int, int);
    let program = terms.below(program, 1);
    let context = terms.kernel.assume(context, MANY, program).expect("the type is right");
    let (function, ask) = (terms.var(0), terms.var(1));
    let one = terms.int(1);
    let text = terms.kernel.store.text("a").expect("the term fits the limits");
    let done = terms.kernel.store.done();
    let question = terms.add(Term::Perform(ask, one));
    let call = terms.call(PROG, function, &[one]);
    let from_program = terms.add(Term::Perform(ask, call));
    let wrong_request = terms.add(Term::Perform(ask, text));
    let no_effect = terms.add(Term::Perform(one, one));
    terms.expect_all(context, &[(question, true), (from_program, true), (wrong_request, false), (no_effect, false)]);

    // `(k 1)`, once and twice
    let resume = terms.add(Term::Resumption(int, int));
    let as_function = terms.function(PROG, int, int);
    let continuation = terms.var(0);
    let continuation = terms.add(Term::Up(as_function, continuation));
    let once = terms.call(PROG, continuation, &[one]);
    let plus = terms.add(Term::Prim(Prim::Arith(NumOp::Add, NumRow::Fixed)));
    let twice = terms.call(PROG, plus, &[once, once]);
    let wrong_resume = terms.add(Term::Resumption(string, int));
    let wrong_result = terms.add(Term::Resumption(int, string));
    let mut cases = Vec::new();
    for (count, arm_effect, request, resume, body, rest, right) in [
        (MANY, ask, int, resume, once, done, true),
        (MANY, ask, int, resume, twice, done, true),
        (Count::Once, ask, int, resume, once, done, true),
        (Count::Once, ask, int, resume, twice, done, false),
        (MANY, ask, int, resume, one, done, true),
        (MANY, ask, int, resume, text, done, false),
        // The arm lies about the request, the answer or the result.
        (MANY, ask, string, resume, one, done, false),
        (MANY, ask, int, wrong_resume, one, done, false),
        (MANY, ask, int, wrong_result, one, done, false),
        (MANY, ask, int, int, one, done, false),
        (MANY, one, int, resume, one, done, false),
        (MANY, ask, int, resume, one, one, false),
    ] {
        let arm = terms.add(Term::Arm(count, arm_effect, request, resume, body, rest));
        let handle = terms.add(Term::Handle(question, arm));
        cases.push((terms.add(Term::The(int, handle)), right));
    }
    let no_arms = terms.add(Term::Handle(question, one));
    cases.push((terms.add(Term::The(int, no_arms)), false));
    let wrong_body = terms.add(Term::Handle(text, done));
    cases.push((terms.add(Term::The(int, wrong_body)), false));
    for (body, handler, right) in [(call, one, true), (text, one, false), (call, text, false)] {
        let guard = terms.add(Term::Guard(body, handler));
        cases.push((terms.add(Term::The(int, guard)), right));
    }
    terms.expect_all(context, &cases);
}

#[test]
fn the_effect_of_an_arm_is_total() {
    let mut terms = Terms::new();
    let int = terms.base(Base::Int);
    let effect = terms.effect_type(int, int);
    // A program that makes an effect each time
    let maker = terms.function(PROG, int, effect);
    let context = terms.assume(maker);
    let (function, one, done) = (terms.var(0), terms.int(1), terms.kernel.store.done());
    let made = terms.call(PROG, function, &[one]);
    let resume = terms.add(Term::Resumption(int, int));
    let arm = terms.add(Term::Arm(MANY, made, int, resume, one, done));
    let handle = terms.add(Term::Handle(one, arm));
    let handle = terms.add(Term::The(int, handle));
    terms.expect_all(context, &[(made, true), (handle, false)]);
}

#[test]
fn an_answer_whose_type_depends_on_the_request() {
    let mut terms = Terms::new();
    let bool_type = terms.base(Base::Bool);
    let int = terms.base(Base::Int);
    let string = terms.base(Base::String);
    // `(lambda ([r Bool]) (if r Int String))`
    let request = terms.var(0);
    let (yes, no) = (terms.gives(request, true), terms.gives(request, false));
    let sort = terms.sort();
    let either = terms.add(Term::Ite(request, yes, int, no, string));
    let either = terms.add(Term::The(sort, either));
    let body = terms.add(Term::Body(TOTAL, either));
    let answers = terms.add(Term::Lam(MANY, bool_type, body));
    let effect = terms.add(Term::Effect(bool_type, answers));
    let context = terms.assume(effect);
    let test = terms.function(PROG, bool_type, bool_type);
    let context = terms.kernel.assume(context, MANY, test).expect("the type is right");
    let (function, ask) = (terms.var(0), terms.var(1));
    let truth = terms.kernel.store.bool(true).expect("the term fits the limits");
    let total = terms.add(Term::Perform(ask, truth));
    let call = terms.call(PROG, function, &[truth]);
    let program = terms.add(Term::Perform(ask, call));
    terms.expect_all(context, &[(total, true), (call, true), (program, false)]);
    // The answer to `#t` is an `Int`.
    let as_int = terms.add(Term::The(int, total));
    let as_string = terms.add(Term::The(string, total));
    terms.expect_all(context, &[(as_int, true), (as_string, false)]);
    // The answers have to be types, and the requests values.
    let numbers = terms.int(1);
    let numbers = terms.add(Term::Body(TOTAL, numbers));
    let numbers = terms.add(Term::Lam(MANY, bool_type, numbers));
    for (request, answers, right) in [(bool_type, answers, true), (int, answers, false), (bool_type, numbers, false), (sort, answers, false)] {
        let effect = terms.add(Term::Effect(request, answers));
        assert_eq!(terms.kernel.sort_of(Context::EMPTY, effect).is_ok(), right);
    }
}

#[test]
fn values_of_untyped_code() {
    let mut terms = Terms::new();
    let any = terms.base(Base::Any);
    let int = terms.base(Base::Int);
    let sort = terms.sort();
    let element = terms.var(0);
    let holder = terms.declare(&[(sort, true)], &[&[(MANY, element, false)]]).expect("the declaration is right");
    let mut writable = terms.declaration(&[(sort, true)], &[&[(MANY, element, true)]]);
    writable.safe = true;
    writable.exact = vec![true];
    let writable = terms.kernel.declare(vec![writable]).expect("the declaration is right");

    // `(if [h (T? x)] (down T x h) ...)` for each type and its arguments
    let context = terms.assume(any);
    let (value, one) = (terms.var(0), terms.int(1));
    let mut cases = Vec::new();
    for (tested, data, arguments, right) in [
        (0, 0, vec![any], true),
        // The test says nothing about the elements.
        (0, 0, vec![int], false),
        (0, 0, vec![], false),
        (0, 1, vec![any, any], false),
        (writable, writable, vec![any], true),
        (writable, writable, vec![int], false),
        // This type has neither flag, so its elements could have any type that `Any` hides.
        (holder, holder, vec![any], false),
    ] {
        let test = terms.add(Term::IsData(tested));
        let test = terms.call(TOTAL, test, &[value]);
        let (yes, no) = (terms.gives(test, true), terms.gives(test, false));
        let ty = terms.data(data, &arguments);
        let (value_inside, proof) = (terms.var(1), terms.var(0));
        let down = terms.add(Term::Down(ty, value_inside, proof));
        // The branch ignores the value and returns 1.
        let branch = terms.add(Term::LetRun(MANY, false, ty, down, one));
        let conditional = terms.add(Term::Ite(test, yes, branch, no, one));
        cases.push((terms.add(Term::The(int, conditional)), right));
    }
    // Calls of untyped functions take and return `Any`.
    let done = terms.kernel.store.done();
    let as_any = terms.add(Term::Up(any, one));
    for (function, argument, count, right) in [(value, as_any, MANY, true), (value, one, MANY, false), (one, as_any, MANY, false), (value, as_any, Count::Erased, false)] {
        let arguments = terms.add(Term::Arg(count, argument, done));
        cases.push((terms.add(Term::AppAny(function, arguments)), right));
    }
    // A test at run time needs a value that untyped code may see.
    cases.push((terms.add(Term::Assert(Base::Int, value)), true));
    let body = terms.add(Term::Body(TOTAL, element));
    let function = terms.add(Term::Lam(MANY, int, body));
    cases.push((terms.add(Term::Assert(Base::Int, function)), false));
    terms.expect_all(context, &cases);
    let unknown = terms.add(Term::IsData(99));
    let not_declared = terms.add(Term::Prim(Prim::Host(0)));
    terms.expect_all(Context::EMPTY, &[(unknown, false), (not_declared, false)]);
}

#[test]
fn operations_of_the_runtime_have_the_declared_type() {
    let mut terms = Terms::new();
    let append = terms.kernel.declare_host(&[Base::String, Base::String], Base::String).expect("the signature fits the limits");
    let append = terms.add(Term::Prim(Prim::Host(append)));
    let text = terms.kernel.store.text("a").expect("the term fits the limits");
    let one = terms.int(1);
    let right = terms.call(PROG, append, &[text, text]);
    let wrong = terms.call(PROG, append, &[text, one]);
    // The kernel does not compute it, so it is a program.
    let total = terms.call(TOTAL, append, &[text, text]);
    terms.expect_all(Context::EMPTY, &[(right, true), (wrong, false), (total, false)]);
}

#[test]
fn large_literals_are_numbers() {
    let mut terms = Terms::new();
    let big = terms.base(Base::BigInt);
    for (digits, right) in [("4611686018427387904", true), ("-4611686018427387905", true), ("123456789012345678901234567890", true), ("5", false), ("04611686018427387904", false), ("", false), ("-", false), ("12a", false), ("1.5", false)] {
        let text = terms.kernel.store.text_id(digits).expect("the term fits the limits");
        let literal = terms.add(Term::Lit(Lit::Big(text)));
        let found = terms.infer(Context::EMPTY, literal);
        assert_eq!(found.is_ok(), right, "{digits}");
        if right {
            assert_eq!(found, Ok(big));
        }
    }
    // A long literal is paid for.
    let long = "9".repeat(100_000);
    let text = terms.kernel.store.text_id(&long).expect("the text fits the limits");
    let literal = terms.add(Term::Lit(Lit::Big(text)));
    assert_eq!(terms.infer(Context::EMPTY, literal), Err(Refusal::Limit));
}

/// The kernel knows that a ratio is a `Number`, and not which one.
#[test]
fn ratios_and_complex_numbers_are_numbers() {
    let mut terms = Terms::new();
    let number = terms.base(Base::Number);
    let any = terms.base(Base::Any);
    for text in ["1/2", "3+4i"] {
        let text = terms.kernel.store.text_id(text).expect("the term fits the limits");
        let literal = terms.add(Term::Lit(Lit::Number(text)));
        assert_eq!(terms.infer(Context::EMPTY, literal), Ok(number));
        let value = terms.add(Term::Up(any, literal));
        for (base, expected) in [(Base::Number, Some(true)), (Base::Any, Some(true)), (Base::String, Some(false)), (Base::Bool, Some(false)), (Base::Int, None), (Base::BigInt, None), (Base::Float, None)] {
            let test = terms.add(Term::Prim(Prim::Is(base)));
            let call = terms.call(TOTAL, test, &[value]);
            let result = terms.kernel.compute_value(Context::EMPTY, call).expect("the test fits the limits");
            let found = match terms.kernel.store.get(result) {
                Term::Lit(Lit::Bool(found)) => Some(found),
                _ => None,
            };
            assert_eq!(found, expected, "{base:?}");
        }
    }
}

#[test]
fn a_type_that_holds_types_stays_out_of_any() {
    let mut terms = Terms::new();
    let any = terms.base(Base::Any);
    let sort = terms.sort();
    let number = terms.kernel.next_data();
    let itself = terms.data(number, &[]);
    let above = terms.add(Term::Sort(Level::Type(1)));
    let ty = terms.add(Term::Ret(TOTAL, above));
    let end = terms.add(Term::Ret(TOTAL, itself));
    let ctor = terms.add(Term::Pi(Count::Erased, sort, end));
    let ctor = ragwort_typekernel::Ctor { ty: ctor, cells: vec![false] };
    let data = Data { ty, ctors: vec![ctor], positive: Vec::new(), safe: true, exact: Vec::new(), covariant: Vec::new() };
    terms.kernel.declare(vec![data]).expect("the declaration is right");
    let context = terms.assume(itself);
    let value = terms.var(0);
    let up = terms.add(Term::Up(any, value));
    terms.expect_all(context, &[(value, true), (up, false)]);
}

/// Programs that do different things. The rules would allow the kernel to call them equal, but that would confuse everyone.
#[test]
fn different_programs_are_not_equal() {
    let mut terms = Terms::new();
    let int = terms.base(Base::Int);
    let any = terms.base(Base::Any);
    let ty = terms.int_function(PROG);
    let context = terms.assume(ty);
    let (one, two, function, number) = (terms.int(1), terms.int(2), terms.var(1), terms.var(0));
    let first = terms.call(PROG, function, &[one]);
    let second = terms.call(PROG, function, &[two]);
    let sum = terms.plus(number, one);
    let swapped = terms.plus(one, number);
    let sum_call = terms.call(PROG, function, &[sum]);
    let swapped_call = terms.call(PROG, function, &[swapped]);
    let sum_any = terms.add(Term::Up(any, sum));
    let swapped_any = terms.add(Term::Up(any, swapped));
    let number_any = terms.add(Term::Up(any, number));
    let nothing = terms.kernel.store.nothing().expect("the term fits the limits");
    let mut programs = Vec::new();
    for (value, argument) in [(sum_call, sum_any), (swapped_call, swapped_any), (first, number_any), (second, sum_any)] {
        let assert = terms.add(Term::Assert(Base::Int, argument));
        let body = terms.add(Term::LetRun(MANY, false, int, value, number));
        let assigned = terms.add(Term::LetRun(MANY, true, int, value, number));
        let test = terms.add(Term::Ite(value, nothing, one, nothing, two));
        let test = terms.add(Term::The(int, test));
        programs.push([body, assigned, test, assert]);
    }
    let [sum, swapped, first, second] = programs.as_slice() else {
        panic!("there are four calls");
    };
    // The comparison does not look for equal sums below an `Up`, which is the last form.
    for (left, right) in sum.iter().zip(swapped).take(3) {
        assert!(terms.same_programs(context, *left, *right));
    }
    for (left, right) in sum.iter().zip(first).chain(first.iter().zip(second)) {
        assert!(!terms.same_programs(context, *left, *right));
    }
    assert!(!terms.same_programs(context, sum[0], sum[1]));
}

#[test]
fn types_and_proofs_do_not_exist_at_run_time() {
    let mut terms = Terms::new();
    let int = terms.base(Base::Int);
    let sort = terms.sort();
    let one = terms.int(1);
    let truth = terms.kernel.store.bool(true).expect("the term fits the limits");
    let equation = terms.add(Term::Eq(int, one, one));
    let refl = terms.add(Term::Refl);
    let written = terms.add(Term::The(equation, refl));
    let total = terms.int_function(TOTAL);
    let list = terms.data(0, &[int]);
    let effect = terms.effect_type(int, int);
    for term in [
        Term::Sort(Level::Type(0)),
        Term::Base(Base::Int),
        Term::False,
        Term::Data(0),
        Term::Nullable(int),
        Term::BoxOf(int),
        Term::Such(int, truth),
        Term::Eq(int, one, one),
        Term::Part(int, one, int, one),
        Term::Resumption(int, int),
        Term::Proof(written),
        Term::The(equation, refl),
        terms.kernel.store.get(total),
        terms.kernel.store.get(list),
        terms.kernel.store.get(effect),
    ] {
        let term = terms.add(term);
        let shown = terms.kernel.store.show(term);
        assert!(terms.kernel.infer(Place::Erased, Context::EMPTY, term).is_ok(), "{shown} is refused in a type");
        assert!(terms.kernel.infer(Place::Runtime, Context::EMPTY, term).is_err(), "{shown} is accepted at run time");
    }
    // The type of values that a variable, a box or an answer can have is no statement.
    let wrong = [
        Term::Nullable(equation),
        Term::BoxOf(equation),
        Term::Such(equation, truth),
        Term::Resumption(int, equation),
        Term::Resumption(sort, int),
        Term::Eq(equation, written, written),
        Term::LetRun(MANY, false, equation, written, one),
        Term::LetRun(MANY, true, equation, written, one),
        Term::LetRec(equation, written, one),
        Term::Declare(equation, one),
        Term::Let(MANY, equation, written, one),
        // A program proves nothing, whatever type it has.
        Term::LetRun(MANY, false, int, one, written),
        Term::Declare(int, written),
    ];
    // The same for the forms with branches, with the type written on them
    let nothing = terms.kernel.store.nothing().expect("the term fits the limits");
    let done = terms.kernel.store.done();
    let mut programs = Vec::new();
    for program in [Term::Guard(written, written), Term::Handle(written, done), Term::Ite(truth, nothing, written, nothing, written)] {
        let program = terms.add(program);
        programs.push(Term::The(equation, program));
    }
    for term in wrong.into_iter().chain(programs) {
        let term = terms.add(term);
        let shown = terms.kernel.store.show(term);
        assert!(terms.kernel.infer(Place::Erased, Context::EMPTY, term).is_err(), "{shown} is accepted");
    }
}

#[test]
fn conditions_that_only_strange_terms_break() {
    let mut terms = Terms::new();
    let int = terms.base(Base::Int);
    let sort = terms.sort();
    let (one, two) = (terms.int(1), terms.int(2));

    // The test of an `if` is a value and no type.
    let yes = terms.kernel.store.tested(sort, int, true).expect("the term fits the limits");
    let no = terms.kernel.store.tested(sort, int, false).expect("the term fits the limits");
    let conditional = terms.add(Term::Ite(int, yes, one, no, two));
    let conditional = terms.add(Term::The(int, conditional));
    assert!(terms.kernel.infer(Place::Erased, Context::EMPTY, conditional).is_err());

    // An erased field exists only in types.
    let number = terms.declare(&[], &[&[(Count::Erased, int, false), (MANY, int, false)]]).expect("the declaration is right");
    let ty = terms.data(number, &[]);
    let context = terms.assume(ty);
    let value = terms.var(0);
    let (erased, other) = (terms.add(Term::Field(0, value)), terms.add(Term::Field(1, value)));
    terms.expect_all(context, &[(erased, false), (other, true)]);
    assert!(terms.kernel.infer(Place::Erased, context, erased).is_ok());

    // A box is no way around the rule for total functions.
    let itself = terms.data(terms.kernel.next_data(), &[]);
    let takes_itself = terms.function(TOTAL, itself, int);
    let hidden = terms.add(Term::BoxOf(takes_itself));
    assert!(terms.declare(&[], &[&[(MANY, hidden, false)]]).is_err());

    // A type that contains itself below a type of a higher level would be too large.
    let number = terms.kernel.next_data();
    let above = terms.add(Term::Sort(Level::Type(1)));
    let end = terms.add(Term::Ret(TOTAL, above));
    let large = terms.add(Term::Pi(Count::Erased, sort, end));
    let element = terms.var(1);
    let result = terms.data(number, &[element]);
    let end = terms.add(Term::Ret(TOTAL, result));
    let element = terms.var(0);
    let ctor = terms.add(Term::Pi(MANY, element, end));
    let ctor = terms.add(Term::Pi(Count::Erased, sort, ctor));
    let ctor = ragwort_typekernel::Ctor { ty: ctor, cells: vec![false, false] };
    let data = Data { ty: large, ctors: vec![ctor], positive: vec![true], safe: false, exact: Vec::new(), covariant: Vec::new() };
    let large = terms.kernel.declare(vec![data]).expect("the declaration is right");
    let itself = terms.data(terms.kernel.next_data(), &[]);
    let field = terms.data(large, &[itself]);
    assert!(terms.declare(&[], &[&[(MANY, field, false)]]).is_err());
}
