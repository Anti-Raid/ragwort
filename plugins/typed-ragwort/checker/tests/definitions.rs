//! The definition files: the kernel accepts each definition, and programs get the types that the files say.

use ragwort_typechk::elab::Definitions;

/// Returns the definitions of ragwort's own files.
fn load() -> Definitions {
    let mut definitions = Definitions::new();
    for (name, source) in Definitions::FILES {
        if let Err(problem) = definitions.load(source) {
            let line = source[..problem.span.start].lines().count();
            panic!("{name}.rg, line {line}: {}", problem.message);
        }
    }
    definitions
}

#[test]
fn the_kernel_accepts_every_definition() {
    load();
}

/// Returns what the definitions say about a program: its type, or the message of its first mistake.
fn answers(programs: &[&str]) -> Vec<String> {
    let mut definitions = load();
    let mut answers = Vec::new();
    for program in programs {
        answers.push(match definitions.check_program(program) {
            Ok(ty) => ty,
            Err(problem) => format!("error: {}", problem.message),
        });
    }
    answers
}

/// Checks the answer for each program.
fn expect(cases: &[(&str, &str)]) {
    let programs: Vec<&str> = cases.iter().map(|(program, _)| *program).collect();
    for ((program, expected), answer) in cases.iter().zip(answers(&programs)) {
        assert_eq!(answer, *expected, "{program}");
    }
}

#[test]
fn numbers_take_the_first_overload_that_fits() {
    expect(&[
        ("(+ 1 2)", "Int"),
        ("(+ 1 2.5)", "Number"),
        ("(+ 1.5 2.5)", "Float"),
        ("(+ 1 2 3.5 4)", "Number"),
        ("(/ 1 2)", "Number"),
        ("(< 1 2)", "Bool"),
        ("(abs 3)", "Int"),
        ("(+ 1 \"a\")", "error: `+` takes numbers, got `String`"),
        ("(abs \"a\")", "error: `abs` takes a number, got `String`"),
    ]);
}

#[test]
fn the_expected_type_picks_between_a_list_and_a_pair() {
    expect(&[
        ("(cons 1 2)", "(Pair Int Int)"),
        ("(cons 1 (cons 2 '()))", "(List Int)"),
        ("(the (Pair Int (List Int)) (cons 1 '()))", "(Pair Int (List Int))"),
        ("(the (List Int) (the (Pair Int (List Int)) (cons 1 '())))", "(List Int)"),
        (
            "(the (Pair Int (List Int)) (the (List Int) (cons 1 '())))",
            "error: expected `(Pair Int (List Int))`, got `(List Int)`: the list can be empty: test it with `null?` first",
        ),
        ("(car (cons 1 2))", "Int"),
        ("(cdr (cons 1 \"a\"))", "String"),
        ("(car 5)", "error: `car` takes a pair or a list, got `Int`"),
    ]);
}

#[test]
fn generic_calls_find_their_types() {
    expect(&[
        ("(map (lambda (x) (number->string x)) (cons 1 '()))", "(List String)"),
        ("(map symbol->string (cons 'a '()))", "(List String)"),
        ("(map (lambda (x y) (+ x y)) (cons 1 '()) (cons 2.5 '()))", "(List Number)"),
        ("(foldl (lambda (x sum) (+ x sum)) 0 (cons 1 '()))", "Int"),
        ("(append (cons 1 '()) '() (cons 2 '()))", "(List Int)"),
        ("(the (List Int) '())", "(List Int)"),
        ("(reverse '())", "error: cannot tell which type is meant here: write it with `the`"),
        ("(length (cons 1 '()) 2)", "error: `length` takes 1 arguments, got 2"),
        ("(lambda (x) x)", "error: the type of `x` is not known here: write `[x Type]`"),
    ]);
}

#[test]
fn a_parameter_can_be_generic() {
    let twice = "(lambda ([f (forall (a) (-> (a) a))] [n Int] [s String]) (the (Pair Int String) (cons (f n) (f s))))";
    let with_identity = format!("({twice} identity 5 \"a\")");
    let with_lambda = format!("({twice} (lambda (x) x) 5 \"a\")");
    let only_for_int = format!("({twice} (lambda ([x Int]) x) 5 \"a\")");
    let answers = answers(&[&with_identity, &with_lambda, &only_for_int]);
    assert_eq!(answers[0], "(Pair Int String)");
    assert_eq!(answers[1], "(Pair Int String)");
    assert!(answers[2].starts_with("error: expected"), "{}", answers[2]);
}

#[test]
fn branches_get_one_type() {
    expect(&[
        ("(if #t 1 2.5)", "Number"),
        ("(if #t 1 \"a\")", "Any"),
        ("(let ((xs (cons 1 '()))) (match xs [Nil 0] [(Cons x rest) x]))", "Int"),
        ("(let ((xs (cons 1 '()))) (match xs [(Cons x rest) x]))", "error: non-exhaustive `match`: missing Nil"),
    ]);
}

#[test]
fn a_nullable_type_has_one_form() {
    expect(&[
        ("(the (Nullable Int) 5)", "(Nullable Int)"),
        ("(the (Nullable Int) #nil)", "(Nullable Int)"),
        ("(the (Nullable (List Int)) (cons 1 '()))", "(Nullable (List Int))"),
        ("(the (Nullable (Nullable Int)) 5)", "(Nullable Int)"),
        ("(the (Nullable Any) 5)", "Any"),
        ("(the (Nullable Int) \"a\")", "error: expected `(Nullable Int)`, got `String`"),
        ("(the Int (the (Nullable Int) 5))", "error: expected `Int`, got `(Nullable Int)`"),
        ("(the Int? 5)", "error: unknown type `Int?`: write `(Nullable Int)`"),
    ]);
}

/// A generic type can have a nullable one inside of a nullable one. It is the same type.
#[test]
fn a_generic_result_is_nullable_only_once() {
    let mut definitions = load();
    definitions.load("(total: (maybe [a] [x a]) -> (Nullable a) x)").expect("the definition is right");
    for (program, ty) in [
        ("(the (Nullable Int) (maybe (the (Nullable Int) 5)))", "(Nullable Int)"),
        ("(maybe (the (Nullable Int) 5))", "(Nullable Int)"),
        ("(maybe 5)", "(Nullable Int)"),
    ] {
        assert_eq!(definitions.check_program(program).expect("the program is right"), ty, "{program}");
    }
    assert!(definitions.check_program("(the Int (maybe (the (Nullable Int) 5)))").is_err());
}

/// Each line is a correct definition, a mistake in it, and a part of the message.
#[test]
fn mistakes_in_definitions_are_refused() {
    let mistakes = [
        // The narrowing relies on what the test does.
        ("(match xs [Nil #t] [(Cons x rest) #f])", "(match xs [Nil #f] [(Cons x rest) #f])", "`h` does not contradict"),
        ("(narrow: (null?/list xs) #f", "(narrow: (null?/list xs) #t", "`h` does not contradict"),
        ("(narrow: (pair?/list xs) #t", "(narrow: (pair?/list xs) #f", "`h` does not contradict"),
        ("(Cons (first p.first) (rest p.second))", "(Cons (rest p.second) (first p.first))", "expected"),
        ("[p (Pair a b)]) -> a p.first", "[p (Pair a b)]) -> a p.second", "expected `a`, got `b`"),
        ("(Cons first (map/one f rest))", "(Cons x (map/one f rest))", "expected"),
        ("(foldl f (f x start) rest)", "(foldl f (f start x) rest)", "expected"),
        ("(match xs [Nil done] [(Cons x rest)", "(match xs [(Cons x rest)", "missing Nil"),
        ("(overload: car car/pair car/list", "(overload: car car/pair car/lits", "unbound variable `car/lits`"),
        ("(runtime-form: List [Nil '()] [Cons pair]", "(runtime-form: List [Cons pair]", "missing Nil"),
        // A definition that calls itself may run forever, so types cannot know it.
        ("(define: (length [a]", "(total: (length [a]", "unbound variable `length`"),
    ];
    let position = Definitions::FILES.iter().position(|(name, _)| *name == "list").expect("the file about lists");
    let (list, others) = (Definitions::FILES[position], &Definitions::FILES[..position]);
    for (right, wrong, message) in mistakes {
        let mut definitions = Definitions::new();
        for (_, source) in others {
            definitions.load(source).expect("the other files are right");
        }
        assert_eq!(list.1.matches(right).count(), 1, "{right}");
        match definitions.load(&list.1.replace(right, wrong)) {
            Ok(()) => panic!("accepted: {wrong}"),
            Err(problem) => assert!(problem.message.contains(message), "{wrong}\n{}", problem.message),
        }
    }
}

#[test]
fn every_error_has_a_text_with_its_values() {
    let definitions = load();
    for (key, values) in Definitions::ERRORS {
        let text = definitions.text(key).unwrap_or_else(|| panic!("no text for `{key}`"));
        for part in text.split('{').skip(1) {
            let name = part.split('}').next().unwrap_or_default();
            assert!(values.contains(&name), "the text of `{key}` uses `{name}`");
        }
    }
}

/// A new trusted definition needs a test that compares it with the runtime, so it has to be added here on purpose.
#[test]
fn the_trusted_definitions_of_lists_are_known() {
    let mut definitions = Definitions::new();
    let mut of_lists = Vec::new();
    for (name, source) in Definitions::FILES {
        let before = definitions.trusted().len();
        definitions.load(source).expect("the files are right");
        if *name == "list" {
            of_lists = definitions.trusted()[before..].to_vec();
        }
    }
    assert_eq!(of_lists, ["runtime-form: List", "runtime-form: Pair", "test: null?/nullable", "test: null?/any", "test: pair?/nullable", "test: pair?/any", "test: list?/nullable", "test: list?/any", "primitive: car/list", "primitive: cdr/list"]);
    assert_eq!(definitions.missing_join(), None);
    assert_eq!(definitions.library_of("map"), Some("scheme/list"));
    assert_eq!(definitions.types_of("car"), ["(forall (t0 t1) (=> ((Pair t0 t1)) t0))", "(forall (t0) (-> ((List t0)) t0))"]);
}
