//! The kernel accepts what the Lean checker accepts, and refuses terms that no elaborator would make.

mod common;

use std::collections::HashSet;

use common::programs::{PROGRAMS, Program, empty_kernel};
use common::script::Script;
use common::terms::{Terms, with_each_part_replaced};
use common::wider;
use ragwort_typekernel::{Base, Context, Count, Kernel, Level, Limits, Lit, Mode, NumOp, NumRow, Place, Prim, Refusal, Rule, Term};

const EXAMPLES: &[(&str, &str)] = &[
    ("numbers.scm", include_str!("../../proofs/examples/numbers.scm")),
    ("append.scm", include_str!("../../proofs/examples/append.scm")),
    ("first.scm", include_str!("../../proofs/examples/first.scm")),
    ("pairs.scm", include_str!("../../proofs/examples/pairs.scm")),
    ("programs.scm", include_str!("../../proofs/examples/programs.scm")),
    ("attacks.scm", include_str!("../../proofs/examples/attacks.scm")),
];

/// Checks the examples of the Lean version, and returns the rules that they use.
fn run_examples() -> HashSet<Rule> {
    let mut used = HashSet::new();
    for (name, source) in EXAMPLES {
        let mut script = Script::new();
        if let Err(message) = script.run(source) {
            panic!("{name}: {message}");
        }
        used.extend(script.kernel.used_rules());
    }
    for program in Program::read_all(PROGRAMS).expect("the file is well formed") {
        let mut kernel = empty_kernel();
        if let Err(message) = program.run(&mut kernel) {
            panic!("{}: {message}", program.name);
        }
        used.extend(kernel.used_rules());
    }
    used
}

#[test]
fn the_examples_get_the_same_answers_as_in_lean() {
    run_examples();
}

/// The same as `each_part_of_a_program_is_checked`, for the proofs in the examples.
#[test]
fn each_part_of_a_proof_is_checked() {
    let mut checked = 0;
    for (name, source) in EXAMPLES {
        let mut script = Script::new();
        script.run(source).expect("the example is right");
        // A definition can be much larger than its text, so each one gets the full limits.
        for index in 0..script.definitions.len() {
            let mut script = Script::new();
            script.run(source).expect("the example is right");
            let (context, value) = script.definitions[index];
            for damaged in with_each_part_replaced(&mut script.kernel, value) {
                checked += 1;
                let result = script.kernel.infer(Place::Erased, context, damaged);
                assert_ne!(result.as_ref().err(), Some(&Refusal::Limit), "{name}, definition {index}");
                assert!(result.is_err(), "{name}, definition {index} is accepted as {}", script.kernel.store.show(damaged));
            }
        }
    }
    println!("{checked} damaged proofs");
    assert!(checked > 1000, "only {checked} proofs were damaged");
}

/// Checks terms for the rules that the examples cannot reach, and returns the rules.
fn run_terms() -> HashSet<Rule> {
    let mut terms = Terms::new();
    let int = terms.base(Base::Int);
    let one = terms.int(1);

    // Wider types
    let big = terms.base(Base::BigInt);
    let up = terms.add(Term::Up(big, one));
    assert_eq!(terms.infer(Context::EMPTY, up), Ok(big));
    let maybe = terms.add(Term::Nullable(int));
    let nil = terms.add(Term::Lit(Lit::Nil));
    for value in [one, nil] {
        let up = terms.add(Term::Up(maybe, value));
        assert_eq!(terms.infer(Context::EMPTY, up), Ok(maybe));
    }
    let same = terms.add(Term::Up(int, one));
    assert_eq!(terms.infer(Context::EMPTY, same), Ok(int));

    // A value that is not `#nil`
    let context = terms.assume(maybe);
    let value = terms.var(0);
    let is_nil = terms.add(Term::Prim(Prim::IsNil));
    let done = terms.kernel.store.done();
    let arguments = terms.add(Term::Arg(Count::Many, value, done));
    let arguments = terms.add(Term::Arg(Count::Erased, maybe, arguments));
    let test = terms.add(Term::App(Mode::Total, is_nil, arguments));
    let yes = terms.gives(test, true);
    let no = terms.gives(test, false);
    let proof = terms.var(0);
    let inside = terms.var(1);
    let known = terms.add(Term::Down(int, inside, proof));
    let conditional = terms.add(Term::Ite(test, yes, one, no, known));
    let conditional = terms.add(Term::The(int, conditional));
    assert_eq!(terms.infer(context, conditional), Ok(int));
    // The other branch does not know it.
    let wrong = terms.add(Term::Ite(test, yes, known, no, one));
    let wrong = terms.add(Term::The(int, wrong));
    terms.refuse_in(context, wrong, "these types are not equal:");

    // A value that counts as true is not `#nil` either.
    let yes = terms.kernel.store.tested(maybe, value, true).expect("a statement");
    let no = terms.kernel.store.tested(maybe, value, false).expect("a statement");
    let conditional = terms.add(Term::Ite(value, yes, known, no, one));
    let conditional = terms.add(Term::The(int, conditional));
    assert_eq!(terms.infer(context, conditional), Ok(int));
    let wrong = terms.add(Term::Ite(value, yes, one, no, known));
    let wrong = terms.add(Term::The(int, wrong));
    terms.refuse_in(context, wrong, "these types are not equal:");
    // It has to be this value, and a `Nullable` of this type.
    let string = terms.base(Base::String);
    let other = terms.add(Term::Down(string, inside, proof));
    let wrong = terms.add(Term::Ite(value, yes, other, no, other));
    let wrong = terms.add(Term::The(string, wrong));
    terms.refuse_in(context, wrong, "this test says nothing about the type");

    // If no value of the type counts as false, the other branch knows that it is `#nil`.
    let nil_type = terms.base(Base::Nil);
    let is_nil = terms.add(Term::Down(nil_type, inside, proof));
    let conditional = terms.add(Term::Ite(value, yes, nil, no, is_nil));
    let conditional = terms.add(Term::The(nil_type, conditional));
    assert_eq!(terms.infer(context, conditional), Ok(nil_type));
    let wrong = terms.add(Term::Ite(value, yes, is_nil, no, nil));
    let wrong = terms.add(Term::The(nil_type, wrong));
    terms.refuse_in(context, wrong, "these types are not equal:");
    for base in [Base::Bool, Base::Any, Base::None] {
        let base = terms.base(base);
        let maybe = terms.add(Term::Nullable(base));
        let context = terms.assume(maybe);
        let yes = terms.kernel.store.tested(maybe, value, true).expect("a statement");
        let no = terms.kernel.store.tested(maybe, value, false).expect("a statement");
        let wrong = terms.add(Term::Ite(value, yes, nil, no, is_nil));
        let wrong = terms.add(Term::The(nil_type, wrong));
        terms.refuse_in(context, wrong, "this test says nothing about the type");
    }

    // A program as an argument of a total function, and in one branch of a conditional
    let program = terms.int_function(Mode::Prog);
    let context = terms.assume(program);
    let function = terms.var(0);
    let call = terms.call(Mode::Prog, function, &[one]);
    let plus = terms.add(Term::Prim(Prim::Arith(NumOp::Add, NumRow::Fixed)));
    let sum = terms.call(Mode::Prog, plus, &[call, one]);
    let typing = terms.kernel.infer(Place::Runtime, context, sum).expect("the sum is right");
    assert_eq!((typing.ty, typing.mode), (int, Mode::Prog));
    let marked_total = terms.call(Mode::Total, plus, &[call, one]);
    terms.refuse_in(context, marked_total, "this call is marked with the wrong mode");
    let test = terms.kernel.store.bool(true).expect("the term fits the limits");
    let yes = terms.gives(test, true);
    let no = terms.gives(test, false);
    let function = terms.var(1);
    let call = terms.call(Mode::Prog, function, &[one]);
    let conditional = terms.add(Term::Ite(test, yes, one, no, call));
    let conditional = terms.add(Term::The(int, conditional));
    let typing = terms.kernel.infer(Place::Runtime, context, conditional).expect("the conditional is right");
    assert_eq!(typing.mode, Mode::Prog);
    terms.kernel.used_rules().clone()
}

/// Declares types with all kinds of fields, and returns the rules that they use.
fn run_declarations() -> HashSet<Rule> {
    let mut terms = Terms::new();
    let int = terms.base(Base::Int);
    let sort = terms.sort();
    let many = Count::Many;

    // `(enum: Tree (leaf [n Int]) (node [children (List Tree)] [parent (nullable Tree)]))`
    let tree = terms.kernel.next_data();
    let itself = terms.data(tree, &[]);
    let children = terms.data(0, &[itself]);
    let parent = terms.add(Term::Nullable(itself));
    assert_eq!(terms.declare(&[], &[&[(many, int, false)], &[(many, children, false), (many, parent, false)]]), Ok(tree));

    // A type with callbacks. Programs may take the type itself, and a total function may return it.
    let itself = terms.data(tree + 1, &[]);
    let inner = terms.function(Mode::Prog, itself, itself);
    let later = terms.function(Mode::Prog, int, itself);
    let total = terms.function(Mode::Total, int, itself);
    assert_eq!(terms.declare(&[], &[&[(many, inner, false), (many, later, false), (many, total, false)]]), Ok(tree + 1));

    // Mutable fields
    let itself = terms.data(tree + 2, &[]);
    let next = terms.add(Term::Nullable(itself));
    assert_eq!(terms.declare(&[], &[&[(many, int, true), (many, next, true)]]), Ok(tree + 2));

    // A parameter that is a number, an erased field, and a proof about both
    let size = terms.var(1);
    let erased = terms.var(0);
    let statement = terms.add(Term::Eq(int, size, erased));
    assert_eq!(terms.declare(&[(int, false)], &[&[(Count::Erased, int, false), (Count::Erased, statement, false), (many, int, false)]]), Ok(tree + 3));

    // A type that contains itself below another type with such a parameter
    let element = terms.var(1);
    let pair = terms.declare(&[(sort, true), (int, false)], &[&[(many, element, false)]]);
    assert_eq!(pair, Ok(tree + 4));
    let itself = terms.data(tree + 5, &[]);
    let three = terms.int(3);
    let inner = terms.data(tree + 4, &[itself, three]);
    assert_eq!(terms.declare(&[], &[&[], &[(many, inner, false)]]), Ok(tree + 5));
    terms.kernel.used_rules().clone()
}

#[test]
fn types_that_would_prove_anything_are_refused() {
    let mut terms = Terms::new();
    let int = terms.base(Base::Int);
    let sort = terms.sort();
    let many = Count::Many;
    let number = terms.kernel.next_data();
    let itself = terms.data(number, &[]);
    let forever = "a total function in a field cannot take the type itself: total code could run forever";

    // `(struct: Bad [f (=> (Bad) Int)])`: `(lambda ([x Bad]) ((Bad-f x) x))` could call itself.
    let takes_itself = terms.function(Mode::Total, itself, int);
    terms.refuse_type(&[], &[&[(many, takes_itself, false)]], forever);
    // The same below a list, and as the parameter of a parameter
    let list = terms.data(0, &[itself]);
    let takes_list = terms.function(Mode::Total, list, int);
    terms.refuse_type(&[], &[&[(many, takes_list, false)]], forever);
    let twice = terms.function(Mode::Total, takes_itself, int);
    terms.refuse_type(&[], &[&[(many, twice, false)]], forever);
    // The same through a parameter that claims to be used only as the type of a value
    let parameter = terms.var(0);
    let takes_parameter = terms.function(Mode::Total, parameter, int);
    terms.refuse_type(&[(sort, true)], &[&[(many, takes_parameter, false)]], forever);
    // Inside of a type that may be missing
    let maybe = terms.add(Term::Nullable(takes_itself));
    terms.refuse_type(&[], &[&[(many, maybe, false)]], forever);
    // Without the claim, the declaration is right, but another type cannot put itself there.
    assert_eq!(terms.declare(&[(sort, false)], &[&[(many, takes_parameter, false)]]), Ok(number));
    let itself = terms.data(number + 1, &[]);
    let hidden = terms.data(number, &[itself]);
    terms.refuse_type(&[], &[&[(many, hidden, false)]], "unknown data type");
}

#[test]
fn malformed_declarations_are_refused() {
    let mut terms = Terms::new();
    let int = terms.base(Base::Int);
    let sort = terms.sort();
    let many = Count::Many;
    let number = terms.kernel.next_data();
    let itself = terms.data(number, &[]);

    // A type cannot contain all types, or a type that does not exist.
    terms.refuse_type(&[], &[&[(many, sort, false)]], "this declaration has a part of a higher level than itself");
    let too_high = "this declaration has a part of a higher level than itself";
    for (mode, takes, gives) in [(Mode::Prog, sort, itself), (Mode::Total, sort, itself), (Mode::Prog, itself, sort)] {
        let function = terms.function(mode, takes, gives);
        terms.refuse_type(&[], &[&[(many, function, false)]], too_high);
    }
    let unknown = terms.data(number + 7, &[]);
    terms.refuse_type(&[], &[&[(many, unknown, false)]], "unknown data type");
    // No type may mention a mutable field, or a field with the type itself.
    let field = terms.var(0);
    let statement = terms.add(Term::Eq(int, field, field));
    terms.refuse_type(&[], &[&[(many, int, true), (Count::Erased, statement, false)]], "no type can mention a mutable field");
    let void = terms.base(Base::Void);
    for ty in [itself, void] {
        let statement = terms.add(Term::Eq(ty, field, field));
        terms.refuse_type(&[], &[&[(many, itself, false), (Count::Erased, statement, false)]], "a field cannot have this type");
    }
    terms.refuse_type(&[], &[&[(many, itself, false), (many, field, false)]], "a field cannot have this type");
    terms.refuse_type(&[], &[&[(Count::Once, itself, false)]], "a field with the wrong count");
    // Too few arguments
    let list = terms.data(0, &[]);
    terms.refuse_type(&[], &[&[(many, list, false)]], "wrong type arguments");
    // A type argument that claims to exist at run time
    let done = terms.kernel.store.done();
    let argument = terms.add(Term::Arg(many, itself, done));
    let function = terms.add(Term::Data(0));
    let list = terms.add(Term::App(Mode::Total, function, argument));
    terms.refuse_type(&[], &[&[(many, list, false)]], "wrong type arguments");
    let mut data = terms.declaration(&[(sort, false)], &[]);
    let end = terms.add(Term::Ret(Mode::Total, sort));
    data.ty = terms.add(Term::Pi(many, sort, end));
    assert_eq!(terms.kernel.declare(vec![data]), Err(Refusal::Rule("a parameter of a data type has to be erased")));
    // A constructor whose parameter has another type than that of the data type
    let mut data = terms.declaration(&[(int, false)], &[&[]]);
    data.ctors[0].ty = terms.declaration(&[(sort, false)], &[&[]]).ctors[0].ty;
    assert_eq!(terms.kernel.declare(vec![data]), Err(Refusal::Rule("a constructor has to take the parameters of its type first")));

    // A constructor that returns another type, or that hides that it has a mutable field
    let mut data = terms.declaration(&[], &[&[(many, int, false)]]);
    let wrong = terms.data(0, &[int]);
    data.ctors[0].ty = terms.function(Mode::Total, int, wrong);
    assert_eq!(terms.kernel.declare(vec![data]), Err(Refusal::Rule("a constructor has to return its own type")));
    let mut data = terms.declaration(&[], &[&[(many, int, false)]]);
    data.ctors[0].cells = vec![true];
    assert_eq!(terms.kernel.declare(vec![data]), Err(Refusal::Rule("a constructor has to return its own type")));
    let mut data = terms.declaration(&[], &[&[(many, int, false)]]);
    data.ctors[0].cells = Vec::new();
    assert_eq!(terms.kernel.declare(vec![data]), Err(Refusal::Rule("a constructor has to return its own type")));
}

#[test]
fn types_can_refer_to_each_other() {
    let mut terms = Terms::new();
    let number = terms.kernel.next_data();
    let second = terms.data(number + 1, &[]);
    let mut first_type = terms.declaration(&[], &[&[], &[(Count::Many, second, false)]]);
    // Each one alone is refused, since the other one is unknown.
    assert_eq!(terms.kernel.declare(vec![first_type.clone()]), Err(Refusal::Rule("unknown data type")));
    let first = terms.data(number, &[]);
    let mut second_type = first_type.clone();
    let end = terms.add(Term::Ret(Mode::Total, second));
    second_type.ctors[0].ty = end;
    second_type.ctors[1].ty = terms.function(Mode::Total, first, second);
    first_type.positive = Vec::new();
    assert_eq!(terms.kernel.declare(vec![first_type, second_type]), Ok(number));
}

#[test]
fn wider_types() {
    wider::run_wider_types();
    wider::run_nested();
}

#[test]
fn claims_of_declarations_are_checked() {
    wider::run_covariant_types();
    wider::run_safe_types();
}

#[test]
fn parts_of_values() {
    wider::run_parts();
}

#[test]
fn conditionals_with_any_value() {
    wider::run_truthy();
}

#[test]
fn types_compute_only_with_integers() {
    wider::run_numbers();
}

#[test]
fn each_rule_is_used_by_a_test() {
    let mut used = run_examples();
    used.extend(run_terms());
    used.extend(run_declarations());
    used.extend(wider::run_wider_types());
    used.extend(wider::run_nested());
    used.extend(wider::run_covariant_types());
    used.extend(wider::run_parts());
    used.extend(wider::run_truthy());
    let mut unused = Vec::new();
    for rule in Rule::ALL {
        if !used.contains(rule) {
            unused.push(rule);
        }
    }
    assert!(unused.is_empty(), "no test uses {unused:?}");
}

#[test]
fn malformed_terms_are_refused() {
    let mut terms = Terms::new();
    let int = terms.base(Base::Int);
    let one = terms.int(1);
    let done = terms.kernel.store.done();

    let variable = terms.var(0);
    terms.refuse(variable, "unbound variable");
    terms.refuse(done, "this is no term on its own");
    // The kernel itself makes this term during evaluation. In a program, it would be a function that never ends.
    let body = terms.add(Term::Body(Mode::Total, one));
    let again = terms.add(Term::Again(0, body));
    terms.refuse(again, "this is no term on its own");
    let too_large = terms.int(1 << 62);
    terms.refuse(too_large, "an `Int` has at most 63 bits");
    for unknown in [Term::Data(9), Term::Ctor(9, 0), Term::Ctor(0, 9)] {
        let unknown = terms.add(unknown);
        assert!(terms.kernel.infer(Place::Erased, Context::EMPTY, unknown).is_err());
    }

    // An `if` whose branches claim to know something else about its test
    let test = terms.kernel.store.bool(false).expect("the term fits the limits");
    let yes = terms.gives(test, true);
    let truth = terms.kernel.store.bool(true).expect("the term fits the limits");
    let lie = terms.gives(truth, false);
    let conditional = terms.add(Term::Ite(test, yes, one, lie, one));
    let conditional = terms.add(Term::The(int, conditional));
    terms.refuse(conditional, "a conditional needs the statements about its test");

    // A `match` that lacks an arm, or that lies about the number of type arguments
    let nil = terms.add(Term::Ctor(0, 0));
    let arguments = terms.add(Term::Arg(Count::Erased, int, done));
    let list = terms.add(Term::App(Mode::Total, nil, arguments));
    let no_arms = terms.add(Term::Match(1, list, done));
    let no_arms = terms.add(Term::The(int, no_arms));
    terms.refuse(no_arms, "a match needs one arm for each constructor");
    let wrong_count = terms.add(Term::Match(0, list, done));
    let wrong_count = terms.add(Term::The(int, wrong_count));
    terms.refuse(wrong_count, "a match with the wrong number of type arguments");

    // A recursive function that asks for no proof
    let function_type = terms.int_function(Mode::Total);
    let argument = terms.var(1);
    let function = terms.var(0);
    let call = terms.call(Mode::Total, function, &[argument]);
    let body = terms.add(Term::Body(Mode::Total, call));
    let body = terms.add(Term::Lam(Count::Many, function_type, body));
    let body = terms.add(Term::Lam(Count::Many, int, body));
    let recursive = terms.add(Term::Fix(1, body));
    let recursive = terms.add(Term::The(function_type, recursive));
    terms.refuse(recursive, "no parameter gets smaller");

    // An erased `let` whose variable is used at run time
    let variable = terms.var(0);
    let erased = terms.add(Term::Let(Count::Erased, int, one, variable));
    terms.refuse(erased, "an erased variable is used at run time");
}

#[test]
fn large_numbers_are_not_computed() {
    let mut terms = Terms::new();
    let int = terms.base(Base::Int);
    let largest = terms.int((1 << 62) - 1);
    let smallest = terms.int(-(1 << 62));
    let one = terms.int(1);
    let sum = terms.plus(largest, one);
    // Wrapping would make these two equal.
    assert_eq!(terms.kernel.equal(Context::EMPTY, sum, smallest, int), Ok(false));
    let value = terms.kernel.compute_value(Context::EMPTY, sum);
    assert_eq!(value, Ok(sum));
    // The factors of a sum do not wrap either.
    let context = terms.assume(int);
    let times = terms.add(Term::Prim(Prim::Arith(NumOp::Mul, NumRow::Fixed)));
    let mut product = terms.var(0);
    for _ in 0..3 {
        product = terms.call(Mode::Total, times, &[largest, product]);
    }
    let zero = terms.int(0);
    assert_eq!(terms.kernel.equal(context, product, zero, int), Ok(false));
}

#[test]
fn a_check_ends_at_its_limits() {
    let mut kernel = Kernel::new(Limits { steps: 100, depth: 1000 });
    let mut result = Ok(());
    for index in 0..200 {
        if let Err(refusal) = kernel.store.var(index) {
            result = Err(refusal);
        }
    }
    assert_eq!(result, Err(Refusal::Limit));
}

/// The deepest terms fit on a stack of one megabyte.
#[test]
fn deep_terms_do_not_overflow_the_stack() {
    let thread = std::thread::Builder::new().stack_size(1 << 20).spawn(check_deep_terms).expect("a thread can start");
    thread.join().expect("the stack is large enough");
}

fn check_deep_terms() {
    for form in 0..13 {
        let mut terms = Terms::new();
        let int = terms.base(Base::Int);
        let one = terms.int(1);
        let done = terms.kernel.store.done();
        let function_end = terms.add(Term::Ret(Mode::Prog, int));
        // These forms are types.
        let mut term = if matches!(form, 8 | 9 | 11) {
            int
        } else {
            one
        };
        loop {
            let next = match form {
                0 => Term::Let(Count::Many, int, one, term),
                1 => Term::The(int, term),
                2 => Term::Up(int, term),
                3 => Term::LetRun(Count::Many, false, int, one, term),
                4 => Term::LetRun(Count::Many, false, int, term, one),
                5 => Term::LetRec(int, one, term),
                6 => Term::Declare(int, term),
                7 => Term::Assert(Base::Int, term),
                8 => Term::Nullable(term),
                9 => Term::BoxOf(term),
                10 => {
                    let guard = terms.kernel.store.add(Term::Guard(term, one));
                    guard.map_or(Term::Done, |guard| Term::The(int, guard))
                }
                11 => Term::Pi(Count::Many, term, function_end),
                _ => Term::Handle(term, done),
            };
            match terms.kernel.store.add(next) {
                Ok(next) if next != done => term = next,
                Ok(_) => break,
                Err(refusal) => {
                    assert_eq!(refusal, Refusal::Limit);
                    break;
                }
            }
        }
        // The answer does not matter, only that there is one.
        let _ = terms.infer(Context::EMPTY, term);
        let _ = terms.kernel.compute_value(Context::EMPTY, term);
        let _ = terms.kernel.equal(Context::EMPTY, term, one, int);
        let sort = terms.add(Term::Sort(Level::Type(0)));
        let _ = terms.kernel.equal(Context::EMPTY, term, one, sort);
        let any = terms.base(Base::Any);
        for (from, to) in [(term, any), (any, term), (term, int)] {
            let Ok(context) = terms.kernel.assume(Context::EMPTY, Count::Many, from) else {
                continue;
            };
            let value = terms.var(0);
            if let Ok(up) = terms.kernel.store.add(Term::Up(to, value)) {
                let _ = terms.kernel.infer(Place::Erased, context, up);
            }
        }
    }
}

/// Looking up a variable jumps over those inside of it, and has to end at the same one as a walk.
#[test]
fn variables_are_found_in_long_contexts() {
    let mut kernel = empty_kernel();
    let mut contexts = vec![Context::EMPTY];
    for number in 0..600 {
        // A context can go on in several ways.
        let outside = contexts[if number % 7 == 0 { number / 2 } else { number }];
        let ty = kernel.store.add(Term::Lit(Lit::Int(number as i64))).expect("a term");
        contexts.push(kernel.extend(outside, ragwort_typekernel::Entry::plain(Count::Many, ty)).expect("a context"));
    }
    for context in contexts {
        let entries: Vec<_> = kernel.store.entries(context).collect();
        for (index, entry) in (0..).zip(&entries) {
            assert_eq!(kernel.store.entry(context, index), Some(*entry));
        }
        assert_eq!(kernel.store.entry(context, entries.len() as u32), None);
    }
}
