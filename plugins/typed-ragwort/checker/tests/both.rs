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

/// Programs that are right, and for which the older checker wants a type that the new elaborator finds. The kernel has checked them.
const FOUND: &[&str] = &["(let loop ((i 0))", "(let l ((i 0))", "(foldl (lambda (x [sum Int])", "(table-set! m 'a (lambda ([x Int]) x)) 1)", "-> Any (table-freeze! t))", "(if x\n              x\n              0)"];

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
                ("right", _, "wrong") => false,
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
        ("(define: (f [p (Pair Int Int)]) -> Int (table-ref p 'first))", "cannot read `(Pair Int Int)`"),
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
        "(define: (f [xs (Nullable (List Int))]) -> Int (cond ((null? xs) 0) ((pair? xs) (+ (car xs) 1)) (else 2)))",
        "(define: (f [xs (Nullable (List Int))]) -> (List Int) (if (list? xs) xs '()))",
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

/// The value that is converted is a call, which may never end.
#[test]
fn results_of_calls_are_converted() {
    assert_confirmed(&[
        "(define: (g) -> (Pair Int Null) (g)) (define: (f) -> (List Int) (g))",
        "(define: (g) -> (Pair Int (List Int)) (g)) (define: (f) -> (Nullable (List Any)) (g))",
        "(struct: P ([x Int])) (define: (g) -> P (g)) (define: (f) -> (Record [x Number]) (g))",
        "(enum: E (A [x Int]) B) (define: (g) -> E:A (g)) (define: (f) -> E (g))",
    ]);
}

#[test]
fn enums() {
    let shapes = "(enum: E (A [x Int]) (B [s String]) C)";
    let colors = "(enum: Color #:symbols red green)";
    let with = |programs: &[&str], head: &str| programs.iter().map(|program| format!("{head} {program}")).collect::<Vec<_>>();
    for program in with(
        &[
            "(define: (f [e E]) -> Int (match e ((E:B s) (string-length s)) ((E:A _) e.x) (E:C 0)))",
            "(define: (f [e E]) -> Int (match e ((E:A x) x) (_ 0)))",
            "(define: (f [e E]) -> Int (cond ((E:A? e) e.x) ((E:B? e) (string-length e.s)) (else 0)))",
            // Two failed tests leave one variant.
            "(define: (f [e E]) -> E:C (cond ((E:A? e) E:C) ((E:B? e) E:C) (else e)))",
            "(define: (f [e E]) -> String (if (or (E:A? e) (E:C? e)) \"\" e.s))",
            "(define: (f [e E]) -> Int (if (and (not (E:B? e)) (not (E:C? e))) e.x 0))",
            "(define: (f [e E]) -> String (match e ((E:A _) \"\") (E:C \"\") (_ e.s)))",
            "(define: (f) -> (List E) (list (E:A 1) E:C))",
            "(define: (f [b Bool]) -> E (let ((e (if b (E:A 1) E:C))) e))",
            "(define: (f [n Int]) -> E (let loop ((e E:C) (i 0)) (if (< i n) (loop (E:A i) (+ i 1)) e)))",
            "(define: (f [v Any]) -> Int (match v ((E:A x) x) (_ (if (E? v) 1 2))))",
            "(define: (f [e E:A]) -> Int e.x)",
            "(define: (f [e E]) -> Any e)",
            "(define: (f [es (List E)]) -> (List Any) (map E:C? es))",
            "(define (u) (list E:C (E? 1) (E:A? E:C)))",
        ],
        shapes,
    ) {
        assert_confirmed(&[program.as_str()]);
    }
    for program in with(
        &[
            "(define: (f [c Color]) -> Int (match c ('green 1) ('red 2)))",
            "(define: (f) -> (List Color) (cons 'red (list 'green)))",
            "(define: (f [s Symbol]) -> Color (if (Color? s) s 'red))",
            "(define: (f [c Color]) -> Symbol c)",
            "(define: (f [v Any]) -> Color (if (Color? v) v 'green))",
        ],
        colors,
    ) {
        assert_confirmed(&[program.as_str()]);
    }
    for (head, program, message) in [
        (shapes, "(define: (f [e E]) -> Int (match e ((E:A x) x)))", "missing `E:B`, `E:C`"),
        (shapes, "(define: (f [e E]) -> Int (if (E:A? e) 0 (string-length e.s)))", "`E` has no field `s`"),
        (shapes, "(define: (f [e E]) -> Int (match e ((E:A x y) x) (_ 0)))", "`E:A` has 1 fields, the pattern has 2"),
        // Only the same variable counts, and only one that does not change.
        (shapes, "(define: (f [e E] [o E]) -> String (cond ((E:A? e) \"\") ((E:C? o) \"\") (else e.s)))", "`E` has no field `s`"),
        (shapes, "(define: (f [e E]) -> String (cond ((E:A? e) \"\") ((E:A? e) \"\") (else e.s)))", "`E` has no field `s`"),
        (shapes, "(define: (f [e E]) -> String (if (E:A? e) \"\" (begin (set! e (E:A 1)) (if (E:C? e) \"\" e.s))))", "`E` has no field `s`"),
        (shapes, "(define: (f) -> E (E:A \"a\"))", "expected `Int`, got `String`"),
        (shapes, "(define: (f [e E]) -> E:A e)", "expected `E:A`, got `E`"),
        (shapes, "(define (u v) (E:A v))", "untyped code cannot use `E:A`"),
        (shapes, "(define: (f [e E]) -> (Record [x Int]) e)", "expected `(Record [x Int])`, got `E`"),
        (shapes, "(struct: F ([y Int])) (define: (f [e E]) -> Int (match e ((F y) y) (_ 0)))", "`F` is not a variant of `E`"),
        ("(enum: E (A [f (-> (Int) Int)]) B)", "(define: (f [e E]) -> Any e)", "expected `Any`, got `E`"),
        (shapes, "(define: (f) -> Bool (E:C? E:C 1))", "`E:C?` takes"),
        ("(enum: E A A)", "", "twice"),
        (colors, "(define: (f [c Color]) -> Int (match c ('red 1)))", "missing `'green`"),
        (colors, "(define: (f) -> Color 'blue)", "`'blue` is not a variant of `Color`"),
        (colors, "(define: (f [s Symbol]) -> Color s)", "expected `Color`, got `Symbol`"),
        (colors, "(define: (f [c Color]) -> Int (match c ('red 1) ('blue 2) (_ 3)))", "`'blue` is not a variant of `Color`"),
    ] {
        assert_refused(&[(format!("{head} {program}").as_str(), message)]);
    }
}

/// A mutable container keeps its type exactly, and only one of `Any`s can go to untyped code.
/// A `guard` has the type of its body and its handler together, and the raised value can be anything.
#[test]
fn guards() {
    for program in [
        "(define: (f [x Int]) -> Int (guard (e ((int? e) e) ((string? e) (string-length e)) (else 0)) (if (< x 0) (raise x) x)))",
        // Without a clause that fits, the value is raised again.
        "(define: (f [x Int]) -> String (guard (e ((string? e) e)) (raise x)))",
        "(define: (f [x Int]) -> Number (let ((y (guard (e (#t 2.5)) x))) y))",
        "(define: (f [x Any]) -> Any (guard (e ((error-object? e) (error-object-message e))) (error \"no\" x)))",
        "(define: (f [g (-> () Int)]) -> Int (let loop ((n 3)) (if (= n 0) 0 (guard (e (#t (loop (- n 1)))) (g)))))",
        "(define: (f [x Int]) -> Int (+ 1 (guard (e (#t (guard (d (#t 3)) (raise e)))) (raise 'a))))",
        "(define: (f [x Int]) -> Int (guard (e (#t (set! e 5) (if (int? e) 1 2))) x))",
    ] {
        confirm_source(program).unwrap_or_else(|problems| panic!("{program}\n{problems}"));
    }
    for (program, message) in [
        ("(define: (f [x Int]) -> Int (rg/guard (e e) x))", "expected `Int`, got `Any`"),
        ("(define: (f [x Int]) -> Int (rg/guard (e 0) \"a\"))", "expected `Int`, got `String`"),
        ("(define: (f [x Int]) -> Int (rg/guard (e \"a\") x))", "expected `Int`, got `String`"),
        ("(define: (f) -> Int (rg/guard (e (let ((mess (lambda () (set! e \"s\")))) (if (int? e) (begin (mess) e) 0))) 1))", "expected `Int`, got `Any`"),
        ("(define: (f [v (Vector Int)]) -> Int (guard (e (#t 0)) (raise v)))", "expected `Any`, got `(Vector Int)`"),
    ] {
        let problems = confirm_source(program).map(|_| ()).expect_err(program);
        assert!(problems.to_string().contains(message), "expected `{message}`:\n{program}\n{problems}");
    }
}

/// A `(Nullable T)` that counts as true is a `T`.
#[test]
fn a_true_value_is_not_nil() {
    for program in [
        "(define: (f [n (Nullable Int)]) -> Int (if n (+ n 1) 0))",
        "(define: (f [n (Nullable Int)]) -> Int (or n 0))",
        "(define: (f [n (Nullable Int)]) -> (Nullable Int) (and n (+ n 1)))",
        "(define: (f [n (Nullable Int)] [m (Nullable Int)]) -> Int (if (and n m) (+ n m) 0))",
        "(define: (f [n (Nullable Int)]) -> Int (if (not n) 0 n))",
        // No `Int` and no procedure counts as false, so the other value is `#nil`.
        "(define: (f [n (Nullable Int)]) -> Nil (if n #nil n))",
        "(define: (f [g (Nullable (-> (Int) Int))]) -> (Nullable Int) (and g (g 1)))",
        "(define: (f [g (Nullable (-> (Int) Int))]) -> Int (let ((r (and g (g 1)))) (if r (+ r 1) 0)))",
        "(define: (f [v (Nullable (Vector Int))]) -> (Nullable Int) (and v (vector-ref v 0)))",
        "(define: (f [n (Nullable Int)]) -> Int (let ((r (and n n))) (if r (+ r 1) 0)))",
        "(define: (f [b Bool]) -> Int (let ((r (if b 1 #nil))) (if r (+ r 1) 0)))",
        "(define: (f [n (Nullable Int)]) -> Int (let ((m n)) (if m m 0)))",
        "(define: (f [n (Nullable Bool)]) -> Bool (if n n #f))",
        "(struct: P ([x Int])) (define: (f [p (Nullable P)]) -> Int (if p p.x 0))",
        "(define: (f [a] [x (Nullable a)] [d a]) -> a (if x x d))",
        "(define: (f [x Int] [cb (Nullable (-> (Int) Int)) #nil]) -> Int (if cb (cb x) x)) (define: (g) -> Int (+ (f 1) (f 1 (lambda (y) (+ y 1)))))",
    ] {
        confirm_source(program).unwrap_or_else(|problems| panic!("{program}\n{problems}"));
    }
    for (program, message) in [
        ("(define: (f [n (Nullable Int)]) -> Int (if n 0 n))", "expected `Int`, got `Nil`"),
        ("(define: (f [n (Nullable Int)] [m (Nullable Int)]) -> Int (if (or n m) n 0))", "expected `Int`, got `(Nullable Int)`"),
        ("(define: (f [n (Nullable Int)]) -> Int (begin (set! n #nil) (if n n 0)))", "expected `Int`, got `(Nullable Int)`"),
        ("(define: (f [a] [x (Nullable a)]) -> Nil (if x #nil x))", "expected `Nil`, got `(Nullable a)`"),
        // `#f` is no `#nil`.
        ("(define: (f [n (Nullable Bool)]) -> Nil (if n #nil n))", "expected `Nil`, got `(Nullable Bool)`"),
    ] {
        let problems = confirm_source(program).map(|_| ()).expect_err(program);
        assert!(problems.to_string().contains(message), "expected `{message}`:\n{program}\n{problems}");
    }
}

/// Optional and rest parameters, and `case-lambda`.
#[test]
fn several_numbers_of_arguments() {
    for program in [
        "(define: (f [x Int] [y Int x] [z Int (+ x y)]) -> Int (+ x y z)) (define: (g) -> Int (+ (f 1) (f 1 2) (f 1 2 3)))",
        "(define: (f [n Int] [acc Int 0]) -> Int (if (= n 0) acc (f (- n 1) (+ acc n))))",
        "(define: (f [a] [x a] . [xs a]) -> (List a) (cons x xs)) (define: (g) -> (List Int) (append (f 1) (f 1 2)))",
        "(define: f (case-lambda (([x Int]) -> Int x) (([x Int] [y String]) -> String y))) (define: (g) -> String (f (f 1) \"a\"))",
        "(define: (f [a b] [g (-> (a) b)] . [xs a]) -> (List b) (map g xs)) (define: (h) -> (List String) (f (lambda (x) \"s\") 1 2))",
        "(struct: P ([h (-> (Int #:rest Int) Int)])) (define: (g [p P]) -> Int (p.h 1 2 3))",
        "(define: (f [x Int] [y Int 1]) -> Int y) (define: (g [xs (List Int)]) -> (List Int) (map f xs))",
        "(define: (f [x Int] [k (-> (Int) Int) (lambda (y) (+ y x))]) -> Int (k x)) (define: (g) -> Int (+ (f 1) (f 1 (lambda (y) y))))",
        "(define: (f [x Int]) -> Int (letrec ((h (lambda ([a Int] [b Int 5]) -> Int (if (= a 0) b (h (- a 1)))))) (h x)))",
        // Untyped code can pass any arguments to these.
        "(define: (f [x Any] . [r Any]) -> Any x) (define (g) (f 1 2 3)) (define: (h) -> Any f)",
        "(define: (f [x Any] [y Any 1]) -> Any y) (define (g) (f 1)) (define: (h) -> (-> (Any) Any) f)",
        "(define: (f [x Any] [y Int 1]) -> Any (+ y 1)) (define: (g) -> Any (lambda ([x Any]) (f x)))",
        "(define: (f [x Any] [y Int 1]) -> Any (+ y 1)) (define: (g [xs (List Int)]) -> (List Any) (map f xs))",
    ] {
        confirm_source(program).unwrap_or_else(|problems| panic!("{program}\n{problems}"));
    }
    let hidden = "untyped code could pass it more arguments";
    for (program, message) in [
        ("(define: (f [x Int] [y Int 1]) -> Int x) (define: (g) -> Int (f))", "`f` takes 1 or 2 arguments, got 0"),
        ("(define: (f [x Int] . [y Int]) -> Int x) (define: (g) -> Int (f))", "`f` takes at least 1 arguments, got 0"),
        ("(define: (f . [xs Int]) -> Int 1) (define: (g) -> Int (f 1 \"a\"))", "expected `Int`, got `String`"),
        ("(define: (f [x Int] [y Int \"a\"]) -> Int x)", "expected `Int`, got `String`"),
        ("(define: (f [x Any] [y Int 1]) -> Any x) (define (g) (f 1 \"a\"))", "untyped code cannot use `f`"),
        // The short types take only what untyped code can pass, but the procedure itself still takes more.
        ("(define: (f [x Any] [y Int 1]) -> Any (+ y 1)) (define: (g) -> Any (the (-> (Any) Any) f))", hidden),
        ("(define: (f [y Int 1]) -> Any (+ y 1)) (define: (g) -> Any (the (-> () Any) f))", hidden),
        ("(define: (f [x Any] . [y Int]) -> Any x) (define: (g) -> Any (the (-> (Any) Any) f))", hidden),
        ("(define: (f [x Any] . [y Int]) -> Any x) (define: (g) -> (-> (Any #:opt Any) Any) f)", "expected `(-> (Any #:opt Any) Any)`"),
        ("(define: (k [a] [h (-> (a #:opt Int) Int)]) -> (-> (a) Int) h)", hidden),
        ("(define: (f [x Any] [y Int 1]) -> Any (+ y 1)) (define: (g [xs (List Any)]) -> (List Any) (map f xs))", hidden),
    ] {
        let problems = confirm_source(program).map(|_| ()).expect_err(program);
        assert!(problems.to_string().contains(message), "expected `{message}`:\n{program}\n{problems}");
    }
}

#[test]
fn containers() {
    for program in [
        "(define: (f [v (Vector Int)]) -> Int (begin (vector-set! v 0 1) (+ (vector-ref v 0) (vector-length v))))",
        "(define: [v (Vector Number)] (vector 1 2.5))",
        "(define: (f) -> Any (vector 1 \"a\"))",
        "(define: (f) -> (Vector Int) (vector 1 2 3 4 5 6 7 8 9 10 11 12))",
        "(define: (f) -> (List Int) (list 1 2 3 4 5 6 7 8 9 10 11 12))",
        "(define: (f [v (FrozenVector Int)]) -> (FrozenVector Number) v)",
        "(define: (f [v (FrozenVector Int)]) -> Any v)",
        "(define: (f [v Any]) -> Any (if (vector? v) (vector-ref v 0) 0))",
        "(define: (f [v (Vector Int)]) -> (Vector String) (vector-map (lambda (x) \"a\") v))",
        "(define: (put [a] [v (Vector a)] [x a]) -> Void (vector-set! v 0 x)) (define: (f [v (Vector Number)]) -> Void (put v 1))",
        "(define: (f) -> Int (let (([b (Box (List Int))] (box '()))) (set-box! b '(1)) (length (unbox b))))",
        "(define: (f) -> (Table Symbol Int) {'a 1 'b 2 'c 3 'd 4 'e 5})",
        "(define: (f) -> Any {'a 1 'b \"x\"})",
        "(define: (f [t (Table Symbol Int)]) -> Int (let ((x t.x)) (if (nil? x) (table-ref t 'y 0) x)))",
        "(define: (f [t (Table Symbol Int)]) -> (Nullable Int) (let ((x t.x)) (begin (set! t.x 5) x)))",
        "(define: (f [t (FrozenTable String Int)]) -> (Nullable Int) (table-ref t \"a\"))",
        "(define: (f [t (Table Symbol Int)]) -> (List Int) (map (lambda (p) (cdr p)) (table->list t)))",
        "(define: (f [t Any] [k Any]) -> Any (begin (table-set! t k 1) (table-ref t k)))",
        "(define: (f [t Any]) -> Int (let ((x t.x)) 1))",
        "(define: [f Any] (lambda (x) (vector x)))",
        // After freezing, nobody can write a value of another type.
        "(define: (f [t (Table Symbol Int)]) -> (FrozenTable Symbol Number) (table-freeze! t))",
        "(define: (f [t (Table Symbol Int)]) -> Any (table-freeze! t))",
        "(define: (f [t (FrozenTable Symbol Int)]) -> (Table Symbol Number) (table-copy t))",
        // Code that only reads takes both kinds, also with wider parts.
        "(define: (f [t (ReadTable Symbol Number)]) -> Number (table-ref t 'a 0)) (define: (g [t (Table Symbol Int)] [u (FrozenTable Symbol Int)]) -> Number (+ (f t) (f u)))",
        "(define: (f [v (ReadVector Number)]) -> Number (vector-ref v 0)) (define: (g [v (Vector Int)]) -> Number (f v))",
        "(define: (f [b (ReadBox Number)]) -> Number (unbox b)) (define: (g [b (Box Int)]) -> Number (f b))",
        "(define: (f [t (Nullable (ReadTable Symbol Any))]) -> Any (if (nil? t) 0 t.a)) (define: (g [t (Table Symbol Int)]) -> Any (f t))",
        "(struct: P ([v (Vector Any)])) (define: (f [p P]) -> Any p)",
    ] {
        assert_confirmed(&[program]);
    }
    for (program, message) in [
        ("(define: (f [v (Vector Int)]) -> (Vector Number) v)", "expected `(Vector Number)`, got `(Vector Int)`"),
        ("(define: (f [v (Vector Int)]) -> Any v)", "expected `Any`, got `(Vector Int)`"),
        ("(define: (f [v (Vector Int)]) -> Void (vector-set! v 0 \"a\"))", "expected `Int`, got `String`"),
        ("(define: (f [v (FrozenVector Int)]) -> Void (vector-set! v 0 1))", "got `(FrozenVector Int)`"),
        ("(define: (f [v (FrozenVector (-> (Int) Int))]) -> Any v)", "expected `Any`"),
        ("(define: (f [b (Box Int)]) -> (Box Any) b)", "expected `(Box Any)`, got `(Box Int)`"),
        ("(define: (f [v (Vector Int)]) -> Int (match v (_ 1)))", "`match` takes an enum"),
        ("(define: (f [v (Vector Int)]) -> Int v.a)", "cannot read `(Vector Int)`"),
        ("(define: (f [t (Table Symbol Int)]) -> Int (table-ref t 'x))", "expected `Int`, got `(Nullable Int)`"),
        ("(define: (f [t (Table Symbol Int)]) -> Any t)", "expected `Any`, got `(Table Symbol Int)`"),
        ("(define: (f [t (Table Any Any)]) -> (Table Symbol Any) t)", "expected `(Table Symbol Any)`, got `(Table Any Any)`"),
        ("(define: (f) -> (Table Symbol Int) {'a 1 'b \"x\"})", "expected `(Table Symbol Int)`, got `(Table Any Any)`"),
        ("(define: (f) -> (Table Symbol Int) {'a 1 2 2})", "expected `(Table Symbol Int)`, got `(Table Any Int)`"),
        // What can still change stays out of untyped code, and cannot be written.
        ("(define: (f [t (ReadTable Symbol Int)]) -> Any t)", "expected `Any`, got `(ReadTable Symbol Int)`"),
        ("(define: (f [t (ReadTable Any Any)]) -> Any t)", "expected `Any`, got `(ReadTable Any Any)`"),
        ("(define: (f [v (ReadVector Any)]) -> Any v)", "expected `Any`, got `(ReadVector Any)`"),
        ("(define: (f [b (ReadBox Any)]) -> Any b)", "expected `Any`, got `(ReadBox Any)`"),
        ("(define: (f [t (ReadTable Symbol Int)]) -> Void (table-set! t 'a 1))", "got `(ReadTable Symbol Int)`"),
        ("(define: (f [t (ReadTable Symbol Int)]) -> (FrozenTable Symbol Int) t)", "expected `(FrozenTable Symbol Int)`, got `(ReadTable Symbol Int)`"),
        ("(define: (f [t (ReadTable Symbol Int)]) -> (Table Symbol Int) t)", "expected `(Table Symbol Int)`"),
        ("(define: (f [t (ReadTable Symbol Int)]) -> (ReadTable Symbol String) t)", "expected `(ReadTable Symbol String)`"),
        ("(struct: P ([t (ReadTable Any Any)])) (define: (f [p P]) -> Any p)", "expected `Any`, got `P`"),
        // A record can hide a field of another type, which any key could find.
        ("(define: (f [r (Record [x Int])]) -> (ReadTable Symbol Int) r)", "expected `(ReadTable Symbol Int)`"),
        ("(define: (f [r (Record [x Int])]) -> (FrozenTable Symbol Int) r)", "expected `(FrozenTable Symbol Int)`"),
        // A table that cannot change would be written through an `Any`.
        ("(define: (f [t (FrozenTable Symbol Int)]) -> Void (table-set! t 'a 1))", "got `(FrozenTable Symbol Int)`"),
        ("(struct: P ([x Int])) (define: (f [p P]) -> (Table Any Any) p)", "expected `(Table Any Any)`, got `P`"),
        ("(struct: P ([v (Vector Int)])) (define: (f [p P]) -> Any p)", "expected `Any`, got `P`"),
        ("(define: [v (Vector Int)] (vector 1)) (define (f) (vector-set! v 0 \"a\"))", "untyped code cannot use `v`"),
    ] {
        assert_refused(&[(program, message)]);
    }
}

/// Two containers that differ become one that can be read, with the narrowest parts that fit.
#[test]
fn branches_with_different_containers() {
    let library = Library::load().expect("the library");
    let definitions = Definitions::standard().expect("the definition files");
    for (first, second, joined) in [
        ("(Table Symbol Int)", "(FrozenTable Symbol Int)", "(ReadTable Symbol Int)"),
        ("(FrozenTable Symbol Int)", "(Table Symbol Int)", "(ReadTable Symbol Int)"),
        ("(Table Symbol Int)", "(Table Symbol Number)", "(ReadTable Symbol Number)"),
        ("(Table Symbol Number)", "(Table Symbol Int)", "(ReadTable Symbol Number)"),
        ("(Table Symbol Int)", "(FrozenTable Symbol String)", "(ReadTable Any Any)"),
        ("(Vector Int)", "(FrozenVector Int)", "(ReadVector Int)"),
        ("(Box Int)", "(Box Number)", "(ReadBox Number)"),
        // Two frozen ones can still go to untyped code.
        ("(FrozenTable Symbol Int)", "(FrozenTable Symbol String)", "(FrozenTable Any Any)"),
        ("(FrozenVector Int)", "(FrozenVector Number)", "(FrozenVector Number)"),
        ("(Table Symbol Int)", "(Table Symbol Int)", "(Table Symbol Int)"),
    ] {
        let program = format!("(define: (f [c Bool] [x {first}] [y {second}]) (if c x y))");
        let module = library.read(&program).expect("a module");
        let confirmed = library.confirm(&module, &definitions).unwrap_or_else(|problems| panic!("{program}\n{problems}"));
        let ty = confirmed.types[0].clone().expect("a type");
        assert!(ty.ends_with(&format!(" {joined})")), "{program}\n{ty}");
    }
    assert_confirmed(&[
        "(define: (f [c Bool] [t (Table Symbol Int)] [u (FrozenTable Symbol Int)]) -> Int (let ((w (if c t u))) (table-ref w 'a 0)))",
        "(define: (f [t (Table Symbol Int)] [u (FrozenTable Symbol Int)]) -> (List (ReadTable Symbol Int)) (list t u))",
    ]);
    assert_refused(&[
        ("(define: (f [c Bool] [t (Table Symbol Int)] [u (FrozenTable Symbol Int)]) -> Void (let ((w (if c t u))) (table-set! w 'a 0)))", "got `(ReadTable Symbol Int)`"),
        ("(define: (f [c Bool] [t (Table Symbol Int)] [u (FrozenTable Symbol Int)]) -> Any (let ((w (if c t u))) w))", "expected `Any`, got `(ReadTable Symbol Int)`"),
        ("(define: (f [c Bool] [t (Table Symbol Int)] [v (Vector Int)]) (if c t v))", "expected `(Table Symbol Int)`, got `(Vector Int)`"),
    ]);
}
