//! The new elaborator ([`ragwort_typechk::elab`]) next to the old one, on all programs of the other tests.

use ragwort_typechk::elab::Definitions;
use ragwort_typechk::{Config, Library, confirm_source};

/// Returns the texts of the string literals in Rust source that hold a typed program.
fn programs(rust: &str) -> Vec<String> {
    let (mut programs, mut letters) = (Vec::new(), rust.chars());
    while let Some(letter) = letters.next() {
        match letter {
            // A character, so that `'"'` starts no string. Lifetimes do not occur in the tests.
            '\'' => {
                if letters.next() == Some('\\') {
                    letters.next();
                }
            }
            '/' if letters.as_str().starts_with('/') => {
                letters.by_ref().find(|letter| *letter == '\n');
            }
            '"' => {
                let mut text = String::new();
                while let Some(letter) = letters.next() {
                    match letter {
                        '"' => break,
                        '\\' => match letters.next() {
                            Some('n') => text.push('\n'),
                            // The line goes on after the blanks of the next one.
                            Some('\n') => {
                                while letters.as_str().starts_with(' ') {
                                    letters.next();
                                }
                            }
                            Some(escaped) => text.push(escaped),
                            None => {}
                        },
                        _ => text.push(letter),
                    }
                }
                if text.contains("define:") || text.contains("struct:") {
                    programs.push(text);
                }
            }
            _ => {}
        }
    }
    programs
}

fn verdict<T>(result: &Result<T, ragwort_typechk::Problems>) -> &'static str {
    match result {
        Ok(_) => "right",
        Err(problems) if problems.0.iter().any(|problem| problem.message.contains("internal error")) => "internal error",
        Err(problems) if problems.0.iter().any(|problem| problem.is_unsupported()) => "unsupported",
        Err(_) => "wrong",
    }
}

/// Correct programs that the new elaborator refuses, and the old one does not support.
const NOT_YET: &[&str] = &[
    // No definition says what `pair?` tells about a list that can be `#nil`.
    "(define: (f [x (Nullable (List Int))]) -> Int (if (pair? x) (car x) 0))",
];

/// Programs that are right, and for which the older checker wants a type that the new elaborator finds. The kernel has checked them.
const FOUND: &[&str] = &["(let loop ((i 0))", "(let l ((i 0))", "(foldl (lambda (x [sum Int])"];

/// The verdicts on the programs of one test file.
#[derive(Default)]
struct Comparison {
    compared: usize,
    confirmed: usize,
    different: Vec<String>,
}

impl Comparison {
    fn of(source: &str) -> Self {
        let library = Library::load().expect("the library");
        let definitions = Definitions::standard().expect("the definition files");
        let mut comparison = Self::default();
        for program in programs(source) {
            // A template of `format!`
            if program.contains('{') && !program.contains("{'") {
                continue;
            }
            let module = library.read(&program);
            let old_module = library.read_old(&program);
            let old = old_module.clone().and_then(|module| library.elaborate(&module));
            let new = module.and_then(|module| library.confirm(&module, &definitions));
            let checked = old_module.and_then(|module| library.check(&module, Config::default()));
            comparison.compared += 1;
            if verdict(&new) == "right" {
                comparison.confirmed += 1;
            }
            let fine = match (verdict(&checked), verdict(&old), verdict(&new)) {
                (_, _, "internal error") => false,
                ("right", "right", new) => new == "right",
                ("right", _, "wrong") => NOT_YET.contains(&program.as_str()),
                ("wrong", _, "right") => FOUND.iter().any(|part| program.contains(part)),
                _ => true,
            };
            if !fine {
                let answer = match &new {
                    Ok(_) => "right".to_string(),
                    Err(problems) => problems.to_string(),
                };
                comparison.different.push(format!("{program}\n  checker: {}\n  old: {}\n  new: {answer}", verdict(&checked), verdict(&old)));
            }
        }
        comparison
    }
}

#[test]
fn the_new_elaborator_is_at_least_as_good() {
    let sources = [
        include_str!("elaborate.rs"),
        include_str!("accepted.rs"),
        include_str!("soundness.rs"),
        include_str!("spec.rs"),
        include_str!("lists.rs"),
        include_str!("examples.rs"),
    ];
    let mut all = Comparison::default();
    std::thread::scope(|scope| {
        let threads = sources.map(|source| scope.spawn(move || Comparison::of(source)));
        for thread in threads {
            let part = thread.join().expect("a comparison");
            all.compared += part.compared;
            all.confirmed += part.confirmed;
            all.different.extend(part.different);
        }
    });
    assert!(all.compared > 400, "only {} programs were compared", all.compared);
    assert!(all.confirmed > 180, "only {} programs were confirmed", all.confirmed);
    assert!(all.different.is_empty(), "{} of {} differ:\n\n{}", all.different.len(), all.compared, all.different.join("\n\n"));
}

/// A pair whose parts never fit has many ways to be converted, which all fail.
#[test]
fn deep_types_that_do_not_fit_take_few_steps() {
    let (mut from, mut to) = ("Int".to_string(), "String".to_string());
    for _ in 0..40 {
        from = format!("(Pair Int {from})");
        to = format!("(Pair Any {to})");
    }
    assert!(confirm_source(&format!("(define: (f [p {from}]) -> {to} p)")).is_err());
}

/// Several values are never taken for one, and types do not know the answers of tests whose values have several forms.
#[test]
fn what_is_not_known_is_not_used() {
    for (program, message) in [
        ("(define: (f) -> Any (values 1 2))", "not supported yet"),
        ("(define: (f [b Bool]) -> Any (let ((x (if b (values 1 2) #nil))) x))", "not supported yet"),
        ("(define: (f [x Any]) -> Int (match x ((P a) 1)))", "is not a variant"),
        ("(struct: P ([a Int])) (define: (f [x Any]) -> Int (match x ((P a) a)))", "non-exhaustive"),
    ] {
        match confirm_source(program) {
            Ok(_) => panic!("accepted: {program}"),
            Err(problems) => assert!(problems.to_string().contains(message), "{program}\n{problems}"),
        }
    }
}

fn assert_confirmed(programs: &[&str]) {
    for program in programs {
        if let Err(problems) = confirm_source(program) {
            panic!("refused: {program}\n{problems}");
        }
    }
}

fn assert_refused(programs: &[(&str, &str)]) {
    for (program, message) in programs {
        match confirm_source(program) {
            Ok(_) => panic!("accepted: {program}"),
            Err(problems) => assert!(problems.to_string().contains(message), "{program}\n{problems}"),
        }
    }
}

#[test]
fn a_struct_is_a_record_with_some_of_its_fields() {
    assert_confirmed(&[
        "(struct: P ([x Int] [y Int])) (define: (g [r (Record [x Int])]) -> Int (table-ref r 'x)) (define: (f [p P]) -> Int (+ (g p) (g (P 1 2))))",
        // The order of the fields does not matter.
        "(define: (g [r (Record [x Int] [y Int])]) -> Int (table-ref r 'y)) (define: (f [r (Record [y Int] [z Int] [x Int])]) -> Int (g r))",
        "(struct: P ([x Int])) (define: (f [p P]) -> (Record [x Number]) p)",
        "(struct: I ([v Int])) (struct: P ([i I])) (define: (f [p P]) -> (Record [i (Record [v Int])]) p)",
        "(struct: T ([v Int] [parts (List (Record [v Int]))])) (define: (f [t T]) -> (Record [parts (List (Record [v Int]))]) t)",
        "(define: g (forall (a) (-> ((Record [x a])) a)) (lambda (r) (table-ref r 'x))) (struct: P ([x Int] [y Int])) (define: (f [p P]) -> Int (g p))",
        "(struct: A ([x Int] [y Int])) (struct: B ([x Int])) (define: (f [b Bool] [p A] [q B]) -> (Record [x Int]) (if b p q))",
        "(struct: P ([x Int])) (define: (g [r (Record [x Int])]) -> Int (table-ref r 'x)) (define: (f [v Any]) -> Int (if (P? v) (g v) 0))",
    ]);
    assert_refused(&[
        ("(struct: P ([x Int])) (define: (f [p P]) -> (Record [x String]) p)", "expected `(Record [x String])`, got `P`"),
        ("(struct: P ([x Int])) (define: (f [p P]) -> (Record [y Int]) p)", "`P` has no field `y`"),
        ("(define: (f [r (Record [x Int] [x Int])]) -> Int 1)", "duplicate field `x`"),
        ("(define: (f [r (Record [x Int])]) -> Void (table-set! r 'x 1))", "immutable"),
        // A pair has fields for the kernel, and is no table when the program runs.
        ("(define: (f [p (Pair Int Int)]) -> (Record [first Int]) p)", "expected `(Record [first Int])`"),
        ("(define: (f [p (Pair Int Int)]) -> Int (table-ref p 'first))", "not supported yet"),
        // The struct would be taken for another type.
        ("(struct: P ([x Int])) (define: (f [r (Record [x Int])]) -> Int (match r ((P x) x)))", "`match` takes an enum"),
        ("(define: (f [r (Record [x Int])]) -> Int (match r (_ 1)))", "`match` takes an enum"),
    ]);
}

/// The struct can have a `(-> (Int) Int)` that the record does not show. Untyped code would find it and could call it with a string.
#[test]
fn a_record_never_becomes_an_any() {
    assert_refused(&[
        ("(struct: P ([x (-> (Int) Int)] [y Int])) (define: (f [p P]) -> Any (the (Record [y Int]) p))", "expected `Any`, got `(Record [y Int])`"),
        ("(define: (f [r (Record)]) -> Any r)", "a `Record` without fields"),
        ("(define: (f [rs (List (Record [x Int]))]) -> (List Any) rs)", "expected `(List Any)`"),
        ("(define: (f [r (Nullable (Record [x Int]))]) -> Any r)", "expected `Any`"),
        ("(define: (f [r (Record [x Int])]) -> Any (lambda () r))", "expected `Any`"),
        ("(struct: Q ([r (Record [x Int])])) (define: (f [q Q]) -> Any q)", "expected `Any`"),
        ("(struct: Q ([r (Record [x Int])])) (define (u r) (Q r))", "untyped code cannot use `Q`"),
        ("(define: r0 (-> () (Record [x Int])) (lambda () (r0))) (define (u) (r0))", "untyped code cannot use `r0`"),
        ("(define: (g [r (Record [x Int])]) -> Int 1) (define (u v) (g v))", "untyped code cannot use `g`"),
    ]);
}

/// The record is the struct itself, so it would change with the struct, and types would not know that.
#[test]
fn a_record_has_no_field_that_can_change() {
    assert_refused(&[
        ("(struct: P ([x Int #:mutable])) (define: (f [p P]) -> (Record [x Int]) p)", "field `x` of `P` is mutable"),
        ("(struct: I ([v Int #:mutable])) (struct: P ([i I])) (define: (f [p P]) -> (Record [i (Record [v Int])]) p)", "expected `(Record [i (Record [v Int])])`"),
    ]);
    assert_confirmed(&["(struct: P ([x Int #:mutable] [y Int])) (define: (f [p P]) -> (Record [y Int]) p)"]);
}

#[test]
fn narrowing_says_only_what_the_test_says() {
    assert_confirmed(&[
        "(define: (f [xs (List Int)]) -> (Pair Int (List Int)) (if (null? xs) (cons 0 xs) xs))",
        "(define: (f [x Any]) -> Int (let ((t (int? x))) (if t x 0)))",
        // As a value, not as the test of an `if`
        "(define: (f [x (Nullable Int)]) -> Any (and (not (nil? x)) (+ x 1)))",
        "(define: (f [x (Nullable Int)]) -> Bool (or (nil? x) (< x 1)))",
        "(define: (f [x Any]) -> Bool (or (not (int? x)) (< x 1)))",
        "(define: (f [x Any] [y Any]) -> Any (and (and (int? x) (int? y)) (+ x y)))",
        "(define: (f [x (Nullable Bool)] [y (Nullable Bool)]) -> (Nullable Bool) (and x (or y x)))",
        // The variable still has its own type.
        "(struct: Q ([r (-> (Int) Int)])) (define: (f [v Any]) -> Any (if (Q? v) v 1))",
    ]);
    assert_refused(&[
        ("(define: (f [xs (List Int)]) -> (Pair Int (List Int)) (if (null? xs) xs xs))", "expected `(Pair Int (List Int))`"),
        ("(define: (f [x Any]) -> Int (if (not (int? x)) x 0))", "expected `Int`, got `Any`"),
        ("(define: (f [x Any]) -> Int (if (or (int? x) (string? x)) x 0))", "expected `Int`, got `Any`"),
        // A variable that a `set!` names can have another value after the test.
        ("(define: (f [x (Nullable Int)]) -> Int (begin (set! x #nil) (if (nil? x) 0 x)))", "expected `Int`"),
        ("(define: (f [x (Nullable Int)]) -> (-> () Int) (if (nil? x) (lambda () 0) (begin (set! x #nil) (lambda () x))))", "expected"),
    ]);
}

#[test]
fn untyped_code_gets_only_what_it_cannot_break() {
    assert_confirmed(&["(struct: P ([x Any])) (define (u v) (P v))"]);
    assert_refused(&[
        ("(struct: P ([x Int])) (define (u v) (P v))", "untyped code cannot use `P`"),
        ("(struct: P ([x Int #:mutable])) (define: (g [p P]) -> Any p)", "expected `Any`, got `P`"),
        ("(define: x Int 1) (define (u) (set! x \"a\"))", "untyped code cannot `set!` typed binding `x`"),
        ("(define: (g [x Int]) -> Int x) (define (u v) (g v))", "untyped code cannot use `g`"),
    ]);
}

/// The elaborator knows `not` only from its definition.
#[test]
fn what_not_means_is_in_its_definition() {
    let library = Library::load().expect("the library");
    let definition = "(total: (not [a] [x a]) -> Bool (if x #f #t))";
    let negated = library.read("(define: (f [x Any]) -> Int (if (not (int? x)) 0 x))").expect("a module");
    let plain = library.read("(define: (f [x Any]) -> Int (if (not (int? x)) x 0))").expect("a module");
    for (written, [first, second]) in [(definition, [true, false]), ("(total: (not [a] [x a]) -> Bool (if x #t #f))", [false, true])] {
        let mut definitions = Definitions::new();
        for (_, source) in Definitions::FILES {
            definitions.load(&source.replace(definition, written)).expect("a definition file");
        }
        assert_eq!(library.confirm(&negated, &definitions).is_ok(), first, "{written}");
        assert_eq!(library.confirm(&plain, &definitions).is_ok(), second, "{written}");
    }
    assert_confirmed(&[
        "(define: (f [x Any] [y Any]) -> Int (if (not (and (int? x) (not (string? y)))) 0 x))",
        "(define: (f [x Any]) -> Int (if (not (not (int? x))) x 0))",
        "(define: (f [x Any] [y Any]) -> Int (if (not (or (not (int? x)) (not (int? y)))) (+ x y) 0))",
    ]);
}
