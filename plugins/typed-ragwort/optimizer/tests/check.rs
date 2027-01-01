//! Modules that go through the real runtime.

use std::sync::OnceLock;

use ragwort_optimizer::{Compiled, Session, Verdict};
use ragwort_typechk::confirm_source;

fn session() -> Session {
    static COMPILED: OnceLock<Compiled> = OnceLock::new();
    let compiled = COMPILED.get_or_init(|| {
        let asset = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../assets/ragwort_wasm_gc.wasm");
        let asset = std::fs::read(asset).expect("the runtime asset: build it with scripts/build-wasm-gc.sh");
        Compiled::new(&asset).expect("the compiled runtime")
    });
    Session::start(compiled).expect("a session")
}

fn typed(source: &str) -> String {
    format!("(require scheme scheme/typed) {source}")
}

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

/// The programs of the checker's tests get the same verdict here, where the real expander reads them, as there.
#[test]
fn the_programs_of_the_checker_get_the_same_verdict() {
    let mut session = session();
    let sources = [
        include_str!("../../checker/tests/basics.rs"),
        include_str!("../../checker/tests/soundness.rs"),
        include_str!("../../checker/tests/spec.rs"),
        include_str!("../../checker/tests/accepted.rs"),
    ];
    let (mut compared, mut skipped, mut different) = (0, Vec::new(), Vec::new());
    for program in sources.into_iter().flat_map(programs) {
        let report = session.check("main", "main.rg", &typed(&program)).expect("a report");
        let there = match confirm_source(&program) {
            Ok(_) => "right",
            Err(problems) if problems.0.iter().all(|problem| problem.is_unsupported()) => "right, unconfirmed",
            Err(_) => "wrong",
        };
        let here = match &report.verdict {
            Verdict::Untyped | Verdict::Confirmed => "right",
            Verdict::Unconfirmed(_) => "right, unconfirmed",
            Verdict::Wrong(problems) => {
                // The library `scheme/typed` does not have these forms yet, and some tests are about programs that ragwort does not read.
                if problems.iter().any(|problem| ["undefined identifier", "bad syntax", "both defined and required"].iter().any(|text| problem.message.contains(text))) {
                    skipped.push(program);
                    continue;
                }
                "wrong"
            }
        };
        compared += 1;
        // Real expansion shows the kernel what `match` does, which it does not know as a form.
        if here != there && (here, there) != ("right", "right, unconfirmed") {
            different.push(format!("{program}\n  there: {there}\n  here: {here}\n{report}"));
        }
    }
    // The others use forms that `scheme/typed` does not have yet, such as `enum:`, or are templates.
    assert!(compared > 280, "only {compared} programs were compared, and {} skipped: {skipped:?}", skipped.len());
    assert!(different.is_empty(), "{} of {compared} differ:\n\n{}", different.len(), different.join("\n\n"));
}

/// Checks that `source`, a module that can require `lib`, gets a report that contains each of `parts`.
#[track_caller]
fn reports(session: &mut Session, source: &str, parts: &[&str]) {
    let report = session.check("main", "main.rg", source).expect("a report").to_string();
    for part in parts {
        assert!(report.contains(part), "expected `{part}`:\n{source}\n\n{report}");
    }
}

const LIBRARY: &str = "(require scheme scheme/typed)
(provide (all-defined-out))
(struct: Inner ([n Int]))
(struct: Point ([x Int] [y Int #:mutable] [in (Nullable Inner)]))
(struct: Loose ([a Any]))
(define: (scale [p Point] [by Int]) -> Point (Point (* p.x by) p.y p.in))
(define: (inc [n Int]) -> Int (+ n 1))
(define: (pass [n Any]) -> Any n)
(define: start 0)
(define: [limit Int] 10)
(define: (sized [n Int]) -> Int (apply + (list n 1)))
(define (plain x) x)
(define-syntax-rule (scaled p) (scale p 2))";

#[test]
fn types_go_between_modules() {
    let mut session = session();
    let report = session.add("lib", "lib.rg", LIBRARY).expect("a report");
    assert!(matches!(report.verdict, Verdict::Unconfirmed(_)), "{report}");
    let without_apply = LIBRARY.replace("(define: (sized [n Int]) -> Int (apply + (list n 1)))", "");
    let report = session.add("lib2", "lib2.rg", &without_apply).expect("a report");
    assert_eq!(report.verdict, Verdict::Confirmed, "{report}");
    let head = "(require scheme scheme/typed lib2)";
    for source in [
        "(define: (f [p Point]) -> Int (let* ([q (scale p 2)] [in q.in]) (if (nil? in) (inc q.y) (+ in.n q.x))))",
        "(define: (f [p Point]) -> Point (scaled p))",
        "(define: (f) -> Any (plain (pass 5)))",
        "(define: (f [v Any]) -> Int (if (Inner? v) v.n 0))",
        "(define: (f [v Any]) -> Int (match v [(Inner n) (inc n)] [_ 0]))",
        "(define: (f) -> Int (inc start))",
    ] {
        reports(&mut session, &format!("{head} {source}"), &["main.rg: ok"]);
        let report = session.check("main", "main.rg", &format!("{head} {source}")).expect("a report");
        assert_eq!(report.verdict, Verdict::Confirmed, "{source}\n{report}");
    }
    for (source, message) in [
        ("(define: (f [p Point]) -> Int (scale p 2))", "expected `Int`, got `Point`"),
        ("(define: (f) -> Point (Point 1 \"a\" #nil))", "expected `Int`, got `String`"),
        ("(define: (f) -> Int (plain 5))", "expected `Int`"),
        ("(define: (f [p Point]) -> Void (set! p.x 5))", "p.x"),
        // The same name is another type.
        ("(struct: Inner ([n Int])) (define: (f) -> Point (Point 1 2 (Inner 5)))", "defined"),
    ] {
        let report = session.check("main", "main.rg", &format!("{head} {source}")).expect("a report");
        assert!(report.is_wrong(), "{source}\n{report}");
        if message != "p.x" {
            assert!(report.to_string().contains(message), "expected `{message}`:\n{source}\n{report}");
        }
    }
    // No `Any` is a `Point`, which has a typed field that can change, so the first branch never runs.
    let report = session.check("main", "main.rg", &format!("{head} (define: (f [v Any]) -> Int (if (Point? v) v.x 0))")).expect("a report");
    assert_eq!(report.verdict, Verdict::Confirmed, "{report}");
    // A part of `lib` was not checked, so its types are those that are written.
    reports(&mut session, "(require scheme scheme/typed lib) (define: (f) -> Int (inc (sized 1)))", &["main.rg: ok"]);
    reports(&mut session, "(require scheme scheme/typed lib) (define: (f) -> Int start)", &["the type of `start` is not known here: write it in the module `lib`"]);
}

/// Several values, as the expander writes `let-values`.
#[test]
fn several_values() {
    let mut session = session();
    let lib = typed("(provide two halves) (define: (two [a Int]) -> (Values Int String) (values a \"a\")) (define: (halves [n Int]) -> (Values Int Int) (truncate/ n 2))");
    assert_eq!(session.add("lib", "lib.rg", &lib).expect("a report").to_string(), "lib.rg: ok");
    for body in [
        "(define: (f) -> Int (let-values (((a s) (two 1)) ((q r) (halves 7)) ((c) 5)) (+ a (string-length s) (- q r) c)))",
        "(define: (f) -> Int (let*-values (((a s) (two 1)) ((q r) (halves a))) (+ q r)))",
        "(define: (f) -> Int (let-values (((q . rest) (halves 7))) (+ q (length rest))))",
        "(define: (f) -> (List Int) (let-values ((all (halves 7))) all))",
        "(define: (f) -> Int (call-with-values (lambda () (halves 7)) -))",
        "(define (plain) (values 1 2)) (define: (f) -> Int (let-values (((a b) (plain))) (if (int? a) a 0)))",
        "(define: (pair [x Any]) -> (Values Int Any) (values 1 x)) (define (plain) (let-values (((a b) (pair 1))) a)) (define-values (p q) (pair 7)) (define: (f) -> Any (list p q))",
    ] {
        reports(&mut session, &format!("(require scheme scheme/typed lib) {body}"), &["main.rg: ok"]);
    }
    // `define-values` in a typed procedure
    for body in [
        "(define: (f [n Int]) -> Int (define m 2) (define-values (q r) (truncate/ n m)) (define: (h [x Int]) -> Int (+ q x)) (define-values (a s) (two r)) (+ q r (h 1) a (string-length s)))",
        "(define: (f [n Int]) -> Int (define-values (q . rest) (halves n)) (define-values all (halves q)) (+ q (length rest) (length all)))",
        "(define (plain) (values 1 2)) (define: (f) -> Int (define-values (a b) (plain)) (let ((x a)) (if (int? x) x 0)))",
        "(define: (f [n Int]) -> Int (define-values (q r) (halves n)) (set! q (+ r 1)) q)",
        // Nothing calls `later` before `q` has its value.
        "(define: (f [n Int]) -> Int (define: (later) -> Int (other)) (define: (other) -> Int q) (define x 5) (define-values (q r) (halves x)) (+ q (later)))",
        // These read `q` too early, which the runtime catches. See `a_read_that_comes_too_early_raises_an_error`.
        "(define: (f [n Int]) -> Int (define (early) q) (define x (early)) (define-values (q r) (halves n)) q)",
        "(define: (f [n Int]) -> Int (define-values (q r) (begin (list q) (halves n))) q)",
        // A procedure without types can mention a later variable without one.
        "(define: (f [n Int]) -> Int (define (later) q) (define q 5) (later))",
    ] {
        reports(&mut session, &format!("(require scheme scheme/typed lib) {body}"), &["main.rg: ok"]);
    }
    for (body, message) in [
        ("(define: (f [n Int]) -> String (define-values (q r) (halves n)) q)", "expected `String`, got `Int`"),
        ("(define: (f [n Int]) -> Int (define-values (q r) (halves n)) (set! q \"a\") q)", "expected `Int`, got `String`"),
    ] {
        reports(&mut session, &format!("(require scheme scheme/typed lib) {body}"), &[message]);
    }
    for (body, message) in [
        ("(define: (f) -> Int (let-values (((a s) (two 1))) s))", "expected `Int`, got `String`"),
        ("(define: (f) -> Int (let-values (((a b c) (halves 1))) a))", "expected 3 values, got 2"),
        ("(define: (f) -> Int (let-values (((q . rest) (two 7))) (+ q (car rest))))", "got `String`"),
        ("(define: (f) -> Any (let ((x (halves 1))) x))", "`(Values Int Int)` is several values"),
    ] {
        reports(&mut session, &format!("(require scheme scheme/typed lib) {body}"), &[message]);
    }
}

/// `define-values:` has the types of its variables, also at the top level.
#[test]
fn define_values_with_types() {
    let mut session = session();
    let lib = typed("(provide q rest halves) (define: (halves [n Int]) -> (Values Int Int) (truncate/ n 2)) (define: (use) -> Int (+ q r)) (define-values: ([q Int] r) (halves 7)) (define-values: (a . #^(type Int) rest) (halves 5)) (define: (f) -> Int (+ a (car rest) (use)))");
    assert_eq!(session.add("lib", "lib.rg", &lib).expect("a report").to_string(), "lib.rg: ok");
    for body in [
        "(define: (f) -> Int (+ q (length rest)))",
        "(define: (f [n Int]) -> Int (define-values: ([a Int] [b Int]) (halves n)) (set! a 5) (- a b))",
        "(define: (f [n Int]) -> Number (define-values: ([a Number] b) (halves n)) (set! a 1.5) a)",
        "(define (plain) (values 1 2)) (define-values: ([a Any] b) (plain)) (define: (f) -> Any (list a b))",
        "(define (plain) (values 1 2)) (define-values: (a . others) (plain)) (define: (f) -> Int (length others))",
        "(define-values: ([a Int] [b Int]) (halves 7)) (set! a 5) (define: (f) -> Int a)",
    ] {
        reports(&mut session, &format!("(require scheme scheme/typed lib) {body}"), &["main.rg: ok"]);
    }
    for (body, message) in [
        ("(define-values: ([a String] b) (halves 7))", "expected `String`, got `Int`"),
        ("(define-values: ([a Int] b c) (halves 7))", "expected 3 values, got 2"),
        ("(define (plain) (values 1 2)) (define-values: ([a Int] b) (plain))", "expected `Int`, got `Any`"),
        ("(define-values: ([a Int] b) (halves 7)) (define: (f) -> String a)", "expected `String`, got `Int`"),
        ("(define-values: ([a Int] b) (halves 7)) (set! a \"a\")", "expected `Int`, got `String`"),
        ("(define-values: ([a Int] b) (halves 7)) (define (plain) (set! a \"a\"))", "untyped code cannot `set!` typed binding `a`"),
    ] {
        reports(&mut session, &format!("(require scheme scheme/typed lib) {body}"), &[message]);
    }
}

/// The types do not show that code reads a variable before its definition. The proofs rely on the runtime, which has to raise an error.
#[test]
fn a_read_that_comes_too_early_raises_an_error() {
    let mut session = session();
    for body in [
        "(define: (f) -> Int (define: (early) -> Int q) (define: x Int (early)) (define: q Int 5) x) (f)",
        "(define: (f) -> Int (define (early) q) (define x (early)) (define q 5) x) (f)",
        "(define: (f) -> Int (define: (early) -> Int a) (define: x Int (early)) (define-values: ([a Int] b) (values 1 2)) x) (f)",
        "(define: (early) -> Int a) (define-values: ([a Int] b) (values (early) 2))",
        "(define: (early) -> Int a) (define: hook (Box (-> () Int)) (box early)) (define-values: ([a Int] b) (begin ((unbox hook)) (values 1 2)))",
    ] {
        let source = typed(body);
        reports(&mut session, &source, &["main.rg: ok"]);
        let report = session.add("lib", "lib.rg", &source).expect("a report").to_string();
        assert!(report.contains("raised an error") && report.contains("undefined variable"), "{source}\n\n{report}");
    }
}

/// A test narrows a variable of a `define` in a procedure, as it does for one of a `let`.
#[test]
fn tests_narrow_the_variables_of_definitions() {
    let mut session = session();
    let untyped = "(define (untyped) 5)";
    for body in [
        "(define x (untyped)) (if (int? x) x 0)",
        // Nothing runs `helper` before `x` has its value.
        "(define (helper) (list x)) (define x (untyped)) (helper) (if (int? x) x 0)",
        "(define x (untyped)) (define y (untyped)) (define s (if (int? x) x 0)) (if (int? y) (+ s y) s)",
        "(define-values (a b) (values (untyped) 1)) (define x a) (if (int? x) x b)",
        "(define: x (Nullable Int) (if (int? (untyped)) 1 #nil)) (if x x 0)",
        "(letrec ((x (untyped))) (if (int? x) x 0))",
    ] {
        reports(&mut session, &typed(&format!("{untyped} (define: (f) -> Int {body})")), &["main.rg: ok"]);
    }
    for body in ["(define (early) x) (define y (early)) (define x (untyped)) (if (int? x) x 0)", "(define x (untyped)) (set! x 6) (if (int? x) x 0)"] {
        reports(&mut session, &typed(&format!("{untyped} (define: (f) -> Int {body})")), &["expected `Int`, got `Any`"]);
    }
}

/// A branch learns from a test that other tests are in, also in the form that the macros of a real module give it.
#[test]
fn stored_tests_narrow_in_real_modules() {
    let mut session = session();
    let source = typed(
        "(define: (sum [x Any] [y Any]) -> Int
           (define both (and (int? x) (int? y)))
           (let ([small (and both (< x y))]) (cond [small (+ x y)] [both (- x y)] [else -1])))
         (define: (size [x Any]) -> Int (let ([other (not (or (string? x) (symbol? x)))] [text (and (string? x) #t)]) (cond [other 0] [text (string-length x)] [else 1])))
         (if (equal? (list (sum 1 2) (sum 5 2) (sum 1 \"a\") (size \"abc\") (size 'a) (size 5)) '(3 3 -1 3 1 0)) (void) (error \"wrong\"))",
    );
    let report = session.add("lib", "lib.rg", &source).expect("a report");
    assert_eq!(report.verdict, Verdict::Confirmed, "{report}");
    reports(&mut session, &typed("(define: (f [x Any] [y Any]) -> Int (let ([ok (or (int? x) (int? y))]) (if ok x 0)))"), &["expected `Int`, got `Any`"]);
}

/// A variable that a test narrows must keep its value, also if a continuation gives its definition another one. That holds for a variable of a `let`, so the checker and the
/// compiler have to agree on which definitions are one: `Module::letrec` here, and `entangled` in the compiler.
#[test]
fn a_narrowed_definition_keeps_its_value() {
    let mut session = session();
    let untyped = "(define saved #f) (define first #f) (define count 0) (define (never) #f)
        (define (capture) (call/cc (lambda (k) (set! saved k) 1)))
        (define (finish read) (set! count (+ count 1)) (if (= count 1) (begin (set! first read) (saved \"changed\")) (first)))";
    let mut random = 1_u32;
    let mut narrowed = 0;
    for number in 0..120 {
        let mut next = |limit: u32| {
            random = random.wrapping_mul(1_103_515_245).wrapping_add(12_345);
            (random >> 16) % limit
        };
        let place = next(6);
        let mut body = String::new();
        for position in 0..6 {
            if position == place {
                body.push_str("(define x (capture)) ");
            }
            // The mentions never run, so no read comes too early.
            let mut mentioned = [next(8), next(8)].map(|number| format!("d{number}"));
            if next(4) == 0 {
                mentioned[0] = "x".to_string();
            }
            let mention = mentioned.iter().filter(|name| !["d6", "d7"].contains(&name.as_str())).cloned().collect::<Vec<_>>().join(" ");
            body.push_str(&match next(5) {
                0 | 1 => format!("(define: d{position} Any (lambda () (if (never) (list 0 {mention}) 1))) "),
                2 => format!("(define: d{position} Any (begin (if (never) (set! d{} 1) 2) 3)) ", next(6)),
                _ => format!("(define: d{position} Any (if (never) (list 0 {mention}) 1)) "),
            });
        }
        let source = typed(&format!("{untyped} (define: (f) -> Any {body} (if (int? x) (finish (lambda () (+ x 1))) (finish #f))) (f)"));
        let report = session.check("main", "main.rg", &source).expect("a report").to_string();
        if report.contains("main.rg: ok") {
            narrowed += 1;
            let report = session.add(&format!("lib{number}"), "lib.rg", &source).expect("a report").to_string();
            assert!(report.contains("lib.rg: ok"), "{source}\n\n{report}");
        } else {
            assert!(report.contains("got `Any`") || report.contains("got `(Nullable Any)`"), "{source}\n\n{report}");
        }
    }
    assert!((20..100).contains(&narrowed), "{narrowed} programs were narrowed");
}

/// A part that the checker does not know hides no mistake in the other parts.
#[test]
fn what_was_not_checked_is_reported() {
    let mut session = session();
    let part = "(define: (f) -> Int (apply + (list 1 2)))";
    reports(&mut session, &typed(part), &["main.rg: no mistakes found, but some of it was not checked", "not supported yet: this procedure"]);
    let report = session.check("main", "main.rg", &typed(&format!("{part} (define: (g) -> Int \"a\")"))).expect("a report");
    assert!(report.is_wrong() && report.to_string().contains("expected `Int`, got `String`") && !report.to_string().contains("not supported"), "{report}");
}

/// Types that are not written, and types that only the kernel's checker knows, reach the modules that import them.
#[test]
fn generic_types_and_records_go_between_modules() {
    let mut session = session();
    let lib = typed(
        "(provide (all-defined-out)) (struct: P ([x Int] [y Int]))
         (define: first (forall (a) (-> (a a) a)) (lambda (x y) x))
         (define: (x-of [r (Record [x Int])]) -> Int r.x)
         (define: (maybe [n Int]) -> (Nullable (List Int)) (if (< n 0) #nil (list n)))
         (define: origin (P 0 0))",
    );
    let report = session.add("lib", "lib.rg", &lib).expect("a report");
    assert_eq!(report.verdict, Verdict::Confirmed, "{report}");
    let head = "(require scheme scheme/typed lib)";
    for source in [
        "(define: (f) -> Int (+ (first 1 2) (string-length (first \"a\" \"b\"))))",
        "(define: (f) -> Int (+ (x-of origin) (x-of (P 1 2))))",
        "(define: (f) -> Int (let ([xs (maybe 1)]) (if (nil? xs) 0 (length xs))))",
        "(define: (f [x (Nullable Int)]) -> Any (and (not (nil? x)) (or (< x 1) (+ x 1))))",
    ] {
        let report = session.check("main", "main.rg", &format!("{head} {source}")).expect("a report");
        assert_eq!(report.verdict, Verdict::Confirmed, "{source}\n{report}");
    }
    for (source, message) in [
        ("(define: (f) -> Int (first 1 \"a\"))", "expected `Int`"),
        ("(define: (f) -> Int (length (maybe 1)))", "got `(Nullable (List Int))`"),
        ("(define: (f) -> Any origin) (define (g) (x-of 1))", "untyped code cannot use `x-of`"),
        ("(define: (f [r (Record [x Int])]) -> Any r)", "expected `Any`, got `(Record [x Int])`"),
        ("(define: (f [x Int?]) -> Int 1)", "unknown type `Int?`: write `(Nullable Int)`"),
        ("(define: (f [p P?]) -> Int 1)", "unknown type `P?`: write `(Nullable P)`"),
    ] {
        let report = session.check("main", "main.rg", &format!("{head} {source}")).expect("a report");
        assert!(report.is_wrong() && report.to_string().contains(message), "expected `{message}`:\n{source}\n{report}");
    }
}

/// Programs with mutable containers, through the real expander.
#[test]
fn containers_go_between_modules() {
    let mut session = session();
    let lib = typed(
        "(provide (all-defined-out))
         (define: [names (Table Symbol Int)] {'a 1 'b 2})
         (define: [open (Vector Any)] (vector 1 \"a\"))
         (define: (sum [v (Vector Int)]) -> Int (let loop ((i 0) (s 0)) (if (< i (vector-length v)) (loop (+ i 1) (+ s (vector-ref v i))) s)))
         (define: (count [t (Table Symbol Int)] [key Symbol]) -> Void (table-set! t key (+ 1 (table-ref t key 0))))
         (define: (total [v (Vector Int)]) -> Int (let (([b (Box Int)] (box 0))) (vector-for-each (lambda ([x Int]) (set-box! b (+ x (unbox b)))) v) (unbox b)))",
    );
    let report = session.add("lib", "lib.rg", &lib).expect("a report");
    assert_eq!(report.verdict, Verdict::Confirmed, "{report}");
    let head = "(require scheme scheme/typed lib)";
    for source in [
        "(define: (f) -> Int (begin (count names 'c) (sum (vector 1 2 3 4 5 6 7 8 9 10))))",
        "(define: (f) -> Int (let ((a names.a)) (if (nil? a) 0 a)))",
        "(define: (f) -> (Table String Int) {\"a\" 1 \"b\" 2})",
        "(define (f) (vector-set! open 0 'x)) (define: [x Int] 1)",
    ] {
        let report = session.check("main", "main.rg", &format!("{head} {source}")).expect("a report");
        assert_eq!(report.verdict, Verdict::Confirmed, "{source}\n{report}");
    }
    for (source, message) in [
        ("(define: (f) -> Int names.a)", "expected `Int`, got `(Nullable Int)`"),
        ("(define: (f) -> Int (sum (vector 1 \"a\")))", "expected `(Vector Int)`, got `(Vector Any)`"),
        ("(define (f) (table-set! names 'a \"x\"))", "untyped code cannot use `names`"),
        ("(define: (f) -> Any names)", "expected `Any`, got `(Table Symbol Int)`"),
    ] {
        let report = session.check("main", "main.rg", &format!("{head} {source}")).expect("a report");
        assert!(report.is_wrong() && report.to_string().contains(message), "expected `{message}`:\n{source}\n{report}");
    }
}

#[test]
fn procedures_with_several_numbers_of_arguments_go_between_modules() {
    let mut session = session();
    let lib = typed(
        "(provide (all-defined-out))
         (define: (step [x Int] [by Int 1] [twice Int (* by 2)]) -> Int (+ x by twice))
         (define: (sum . #^(type Int) xs) -> Int (foldl + 0 xs))
         (define: [both (case-> ((Int) -> Int) ((Int #:rest Int) -> Int))] (case-lambda ((x) x) ((x . xs) (foldl + x xs))))
         (define: pick (case-lambda (([x Int]) -> Int x) (([x Int] [s String]) -> String s)))
         (define: (report [message Any] [level Int 1]) -> Any (+ level 1))
         (define: (show [message Any] . more) -> Any message)",
    );
    let report = session.add("lib", "lib.rg", &lib).expect("a report");
    assert_eq!(report.verdict, Verdict::Confirmed, "{report}");
    let head = "(require scheme scheme/typed lib)";
    for source in [
        "(define: (f) -> Int (+ (step 1) (step 1 2) (step 1 2 3) (sum) (sum 1 2 3) (pick 4)))",
        "(define: (f [xs (List Int)]) -> (List Int) (append (map step xs) (list (both 1) (both 1 2 3))))",
        "(define: (f) -> String (pick 1 \"a\"))",
        "(define (f) (show 1 2 \"a\")) (define: [x Any] show)",
    ] {
        let report = session.check("main", "main.rg", &format!("{head} {source}")).expect("a report");
        assert_eq!(report.verdict, Verdict::Confirmed, "{source}\n{report}");
    }
    for (source, message) in [
        ("(define: (f) -> Int (step))", "takes 1 or 2 or 3 arguments, got 0"),
        ("(define: (f) -> Int (sum 1 \"a\"))", "expected `Int`, got `String`"),
        ("(define: (f) -> Int (pick 1 \"a\"))", "expected `Int`, got `String`"),
        ("(define (f) (report 1 \"a\"))", "untyped code cannot use `report`"),
        ("(define: (f) -> Any (the (-> (Any) Any) report))", "untyped code could pass it more arguments"),
    ] {
        let report = session.check("main", "main.rg", &format!("{head} {source}")).expect("a report");
        assert!(report.is_wrong() && report.to_string().contains(message), "expected `{message}`:\n{source}\n{report}");
    }
}

#[test]
fn effects_of_real_modules() {
    let ask = "(require scheme/effect) (define: Ask (Effect Void Int) (make-effect 'Ask)) ";
    let mut session = session();
    for source in [
        "(define: (f [n Int]) -> Int (handle (+ 1 (perform Ask (void))) ((Ask v k) (k n))))",
        "(define: (f [n Int]) -> Int (handle (perform Ask (void)) ((Ask _ k) 7)))",
        "(define: (f [n Int]) -> Int (handle (perform Ask (void)) ((Ask _ _) 7)))",
        "(define: (f [n Int]) -> Int (handle (+ 1 2)))",
        "(define: Put (Effect Int Void) (make-effect))
         (define: (f [n Int]) -> Int
           (let (([state (Box Int)] (box n)))
             (handle (let () (perform Put (+ (perform Ask (void)) 1)) (perform Ask (void)))
               ((Ask _ k) (k (unbox state)))
               ((Put n k) (set-box! state n) (k (void))))))",
        "(define: (f [n Int]) -> Int (handle (perform Ask (void)) ((Ask _ k) (let ((other (effect/copy k))) (+ (k 1) (other 2))))))",
        "(define: (f [n Int]) -> Int (handle (perform Ask (void)) ((Ask _ k) (effect/cancel k) 1)))",
        "(define: (f [n Int]) -> Int (handle (handle (perform Ask (void)) ((Ask _ k) (k (perform Ask (void))))) ((Ask _ k) (k n))))",
        // The arms can use names that the library uses too.
        "(define: (f [value Int]) -> Int (let ((handler 1)) (handle (perform Ask (void)) ((Ask performed k) (k (+ value handler))))))",
    ] {
        let report = session.check("main", "main.rg", &typed(&format!("{ask}{source}"))).expect("a report");
        assert_eq!(report.verdict, Verdict::Confirmed, "{source}\n{report}");
    }
    for (source, message) in [
        ("(define: (f [n Int]) -> Int (handle (perform Ask (void)) ((Ask v k) (k \"s\"))))", "expected `Int`, got `String`"),
        ("(define: (f [n Int]) -> Int (handle (perform Ask (void)) ((Ask _ k) \"s\")))", "expected `Int`, got `String`"),
        ("(define: (f [n Int]) -> Int (handle (perform Ask n) ((Ask _ k) 1)))", "expected `Void`, got `Int`"),
        ("(define: (f [n Int]) -> Int (handle (perform Ask (void)) ((n _ k) 1)))", "expected an effect, got `Int`"),
        ("(define: (f [n Int]) -> Int (handle (perform Ask (void)) ((Ask _ k) (+ (k 1) (k 2)))))", "`k` may be used up here"),
        ("(define (f) (perform Ask 1))", "untyped code cannot use `Ask`"),
    ] {
        let report = session.check("main", "main.rg", &typed(&format!("{ask}{source}"))).expect("a report");
        assert!(report.is_wrong() && report.to_string().contains(message), "expected `{message}`:\n{source}\n{report}");
    }
}

/// A module can handle an effect of another one.
#[test]
fn effects_go_between_modules() {
    let mut session = session();
    let asks = typed("(require scheme/effect) (provide Ask ask) (define: Ask (Effect String Int) (make-effect 'Ask)) (define: (ask [text String]) -> Int (perform Ask text))");
    let report = session.add("asks", "asks.rg", &asks).expect("a report");
    assert_eq!(report.verdict, Verdict::Confirmed, "{report}");
    let right = typed("(require scheme/effect asks) (define: (f) -> Int (handle (ask \"a\") ((Ask text k) (k (string-length text)))))");
    let report = session.check("main", "main.rg", &right).expect("a report");
    assert_eq!(report.verdict, Verdict::Confirmed, "{report}");
    let wrong = typed("(require scheme/effect asks) (define: (f) -> Int (handle (ask \"a\") ((Ask text k) (k text))))");
    let report = session.check("main", "main.rg", &wrong).expect("a report");
    assert!(report.is_wrong() && report.to_string().contains("expected `Int`, got `String`"), "{report}");
}

#[test]
fn guards_of_real_modules() {
    let mut session = session();
    for source in [
        "(define: (f [x Int]) -> Int (guard (e ((int? e) e) ((string? e) (string-length e)) (else 0)) (if (< x 0) (raise x) x)))",
        "(define: (f [x Int]) -> String (guard (e ((string? e) e)) (raise x)))",
        "(define: (f [x Int]) -> String (guard (e #:no-traceback ((string? e) e)) (raise x)))",
        "(define: (f [x Any]) -> Any (guard (e ((error-object? e) (error-object-message e))) (error \"no\" x)))",
        "(define: (f [v (Vector Int)] [i Int]) -> (Nullable Int) (guard (e (#t #nil)) (vector-ref v i)))",
        "(define: (f [x Int] [cb (Nullable (-> (Int) Int)) #nil]) -> Int (if cb (cb x) x))",
        "(define: (f [n (Nullable Int)] [m (Nullable Int)]) -> Int (cond ((and n m) (+ n m)) (n n) (else (or m 0))))",
        "(define: (f [n (Nullable Int)]) -> Void (when n (vector-set! (vector 1) 0 n)))",
    ] {
        let report = session.check("main", "main.rg", &typed(source)).expect("a report");
        assert_eq!(report.verdict, Verdict::Confirmed, "{source}\n{report}");
    }
    for (source, message) in [
        ("(define: (f [x Int]) -> Int (guard (e (#t e)) x))", "expected `Int`, got `Any`"),
        ("(define: (f [x Int]) -> Int (guard (e ((string? e) e)) x))", "expected `Int`, got `String`"),
    ] {
        let report = session.check("main", "main.rg", &typed(source)).expect("a report");
        assert!(report.is_wrong() && report.to_string().contains(message), "expected `{message}`:\n{source}\n{report}");
    }
}

/// A failed `vector-ref` puts the vector into its error, so `error-object-irritants` can give a typed vector to code that breaks its type.
#[test]
fn dangerous_places_are_reported() {
    let mut session = session();
    let catch = "(define (catch thunk) (guard (e (#t (for-each (lambda (x) (vector-set! x 0 \"boom\")) (error-object-irritants e)) 0)) (thunk)))";
    let give = "can give out a typed vector, table or procedure";
    for (source, line) in [
        (format!("{catch} (define: (f) -> Int (let (([v (Vector Int)] (vector 42))) (begin (catch (lambda () (vector-ref v 9))) (vector-ref v 0))))"), format!("`error-object-irritants` {give}")),
        ("(define: (f [e Error]) -> Any (rg/danger (error-object-irritants e)))".to_string(), format!("`error-object-irritants` {give}")),
        ("(define: (f [e Error]) -> Any #^(danger) (error-object-irritants e))".to_string(), format!("`error-object-irritants` {give}")),
        ("(define (f e) (rg/intr error-object-irritants e)) (define: [x Int] 1)".to_string(), format!("`error-object-irritants` {give}")),
        ("(define f error-object-irritants) (define: [x Int] 1)".to_string(), format!("`error-object-irritants` {give}")),
    ] {
        let report = session.check("main", "main.rg", &typed(&source)).expect("a report");
        assert_eq!(report.verdict, Verdict::Confirmed, "{source}\n{report}");
        assert!(report.dangers.len() == 1 && report.dangers[0].message.contains(&line) && report.dangers[0].place.is_some(), "expected `{line}`:\n{source}\n{report}");
    }
    let outside = "write it in `rg/danger`";
    for (source, message) in [
        ("(define: (f [e Error]) -> Any (error-object-irritants e))", outside),
        ("(define: (f [e Error]) -> Any (list (rg/danger 1) (error-object-irritants e)))", outside),
        // `rg/unsafe` is about memory, and says nothing about types.
        ("(define: (f [e Error]) -> Any (rg/unsafe (error-object-irritants e) 1))", outside),
        ("(define: (f [e Error]) -> Any (rg/unsafe 1 (error-object-irritants e)))", outside),
        // Both versions are typed, and a block turns no check off.
        ("(define: (f [x Int]) -> Int (rg/unsafe (rg/intr dummy-unsafe x) \"a\"))", "expected `Int`, got `String`"),
        ("(define: (f [x Int]) -> Int (rg/unsafe \"a\" x))", "expected `Int`, got `String`"),
        ("(define: (f [x Int]) -> Int (rg/danger \"a\"))", "expected `Int`, got `String`"),
        ("(define: (f [x Int]) -> String (rg/unsafe (rg/intr dummy-unsafe x) \"a\"))", "expected `String`, got `Int`"),
        ("(define: (f [x Int]) -> Int (rg/intr dummy-unsafe x))", "unsafe intrinsic outside of rg/unsafe"),
    ] {
        let report = session.check("main", "main.rg", &typed(source)).expect("a report");
        assert!(report.is_wrong() && report.to_string().contains(message), "expected `{message}`:\n{source}\n{report}");
    }
    for source in ["(define (f x) (rg/danger (car x))) (define: [x Int] 1)", "(define: (f [x Int]) -> Int (rg/unsafe (rg/intr dummy-unsafe x) x))"] {
        let report = session.check("main", "main.rg", &typed(source)).expect("a report");
        assert!(report.verdict == Verdict::Confirmed && report.dangers.is_empty(), "{report}");
    }
}

/// The two versions of an `rg/unsafe` are checked and get a common type as the branches of an `if` do.
#[test]
fn unsafe_versions_are_like_the_branches_of_an_if() {
    let mut session = session();
    // `RAW` is an unsafe intrinsic that gives `x`, which can only be in the block.
    for (program, fast, safe, right) in [
        ("(define: (f [b Bool] [x Int]) -> Int CHOICE)", "RAW", "x", true),
        ("(define: (f [b Bool] [x Int]) -> Number CHOICE)", "1", "2.5", true),
        ("(define: (f [b Bool] [x Int]) -> Int CHOICE)", "1", "2.5", false),
        ("(define: (f [b Bool] [x Int]) -> Any (let ((y CHOICE)) y))", "1", "\"a\"", true),
        ("(define: (f [b Bool] [x Int]) -> Int (let ((y CHOICE)) y))", "1", "\"a\"", false),
        ("(define: (f [b Bool] [x Int]) -> (Nullable Int) CHOICE)", "x", "#nil", true),
        ("(define: (f [b Bool] [x (List Int)]) -> (List Number) CHOICE)", "RAW", "'()", true),
        ("(define: (f [b Bool] [x (Table Symbol Int)] [y (FrozenTable Symbol Int)]) -> (Nullable Int) (table-ref CHOICE 'a))", "RAW", "y", true),
        ("(define: (f [b Bool] [x (-> (Int) Int)]) -> Int (CHOICE 5))", "RAW", "(lambda ([y Int]) y)", true),
        ("(define: (f [b Bool] [x (-> (Int) Int)]) -> Int (CHOICE 5))", "RAW", "(lambda ([y Int]) \"a\")", false),
        // Everything else inside is checked as usual.
        ("(define: (f [b Bool] [x Int]) -> Int CHOICE)", "(+ x \"a\")", "x", false),
        ("(define: (f [b Bool] [x Int]) -> Int CHOICE)", "x", "(string-length x)", false),
        ("(define: (f [b Bool] [x (Vector Int)]) -> Void CHOICE)", "(vector-set! x 0 \"a\")", "(void)", false),
    ] {
        for (form, raw) in [("if b", "x"), ("rg/unsafe", "(rg/intr dummy-unsafe x)")] {
            let source = program.replace("CHOICE", &format!("({form} {} {safe})", fast.replace("RAW", raw)));
            let report = session.check("main", "main.rg", &typed(&source)).expect("a report");
            assert_eq!(report.verdict == Verdict::Confirmed, right, "{source}\n{report}");
            assert!(right || report.is_wrong(), "{source}\n{report}");
        }
    }
    let generic = "(define-syntax-rule (raw x) (rg/unsafe (rg/intr dummy-unsafe x) x)) (define: (g [xs (List Int)] [s String]) -> String (begin (map (lambda (x) (+ 1 (raw x))) xs) (string-append s (raw s))))";
    let report = session.check("main", "main.rg", &typed(generic)).expect("a report");
    assert_eq!(report.verdict, Verdict::Confirmed, "{report}");
}

/// A `match` arrives as tests, or as a jump table if it names three variants or more.
#[test]
fn enums_go_between_modules() {
    let mut session = session();
    let lib = typed(
        "(provide (all-defined-out))
         (enum: Shape (Circle [r Int]) (Rect [w Int] [h Int]) Empty)
         (enum: Tree (Leaf [n Int]) (Node [l Tree] [r Tree]))
         (enum: Fun (Of [f (-> (Int) Int)]) Id)
         (define: (area [s Shape]) -> Int (match s [(Shape:Circle r) (* 3 r r)] [(Shape:Rect w h) (* w h)] [Shape:Empty 0]))
         (define: (sum [t Tree]) -> Int (match t [(Tree:Node l r) (+ (sum l) (sum r))] [(Tree:Leaf n) n]))
         (define: (pick [n Int]) -> Shape (if (< n 0) Shape:Empty (Shape:Circle n)))",
    );
    let report = session.add("lib", "lib.rg", &lib).expect("a report");
    assert_eq!(report.verdict, Verdict::Confirmed, "{report}");
    let head = "(require scheme scheme/typed lib)";
    for source in [
        "(define: (f) -> Int (+ (area (Shape:Rect 1 2)) (area (pick 3)) (area Shape:Empty)))",
        "(define: (f [s Shape]) -> Int (match s [(Shape:Rect w _) w] [(Shape:Circle r) r] [Shape:Empty 1]))",
        "(define: (f [s Shape]) -> Int (match s [(Shape:Rect w _) w] [_ 1]))",
        "(define: (f [s Shape]) -> Int (cond [(Shape:Rect? s) s.w] [(equal? s Shape:Empty) 0] [(Shape:Empty? s) 0] [else s.r]))",
        "(define: (f [s Shape]) -> Int (if (Shape:Circle? s) s.r 0))",
        "(define: (f [v Any]) -> Int (match v [(Shape:Rect w h) (+ w h)] [(Tree:Leaf n) n] [_ 0]))",
        "(define: (f) -> Int (sum (Tree:Node (Tree:Leaf 1) (Tree:Leaf 2))))",
        // An enum with the same name is another one.
        "(enum: Own (A [s Shape]) B) (define: (f [o Own]) -> Int (match o [(Own:A s) (area s)] [Own:B 0]))",
    ] {
        let report = session.check("main", "main.rg", &format!("{head} {source}")).expect("a report");
        assert_eq!(report.verdict, Verdict::Confirmed, "{source}\n{report}");
    }
    let report = session.check("main", "main.rg", &format!("{head} (define (f v) (list Shape:Empty (Shape? v) (Shape:Circle? v)))")).expect("a report");
    assert_eq!(report.verdict, Verdict::Untyped, "{report}");
    for (source, message) in [
        ("(define: (f) -> Shape (Shape:Circle \"a\"))", "expected `Int`, got `String`"),
        ("(define: (f [s Shape]) -> Int (match s [(Shape:Circle r) r]))", "Shape:Rect"),
        ("(define: (f [s Shape]) -> Int (match s [(Shape:Circle r) \"a\"] [_ 0]))", "expected `Int`, got `String`"),
        ("(define: (f [s Shape]) -> Int (sum s))", "expected `Tree`, got `Shape`"),
        ("(define (f v) (Shape:Circle v))", "untyped code cannot use `Shape:Circle`"),
        ("(define (f) Shape:Circle-type)", "the type of `Shape:Circle` cannot be used as a value"),
        ("(define: (f [x Fun]) -> Any x)", "expected `Any`, got `Fun`"),
        ("(define: (f) -> Any (f)) (define (g v) (struct-copy Shape:Circle v (r \"a\")))", "the type of `Shape:Circle` cannot be used as a value"),
    ] {
        let report = session.check("main", "main.rg", &format!("{head} {source}")).expect("a report");
        assert!(report.is_wrong() && report.to_string().contains(message), "expected `{message}`:\n{source}\n{report}");
    }
}

/// A `match` on a large enum is one step for the kernel, and only the tests that a module uses are defined.
#[test]
fn large_enums() {
    let mut session = session();
    let count = 300;
    let arms = |changed: usize, arm: &str| {
        let mut text = String::new();
        for index in 0..count {
            if index == changed {
                text += arm;
            } else {
                text += &format!(" [(E:V{index} x) (+ x {index})]");
            }
        }
        text
    };
    let mut head = "(require scheme scheme/typed) (struct: P ([x Int])) (enum: E".to_string();
    for index in 0..count {
        head += &format!(" (V{index} [x{index} Int])");
    }
    head += ")";
    for source in [
        format!("(define: (f [e E]) -> Int (match e {}))", arms(count, "")),
        format!("(define: (f [e E]) -> Int (match e {}))", arms(250, " [(E:V250 _) e.x250]")),
        format!("(define: (f [v Any]) -> Int (match v {} [_ 0]))", arms(count, "")),
        "(define: (f [e E]) -> Int (cond [(E:V3? e) e.x3] [(E:V299? e) e.x299] [else 0]))".to_string(),
    ] {
        let report = session.check("main", "main.rg", &format!("{head} {source}")).expect("a report");
        assert_eq!(report.verdict, Verdict::Confirmed, "{report}");
    }
    for (source, message) in [
        (format!("(define: (f [e E]) -> Int (match e {}))", arms(250, " [(E:V250 _) \"a\"]")), "expected `Int`, got `String`"),
        (format!("(define: (f [e E]) -> Int (match e {}))", arms(250, " [(E:V250 _) e.x249]")), "has no field `x249`"),
        (format!("(define: (f [v Any]) -> Int (match v {} [_ \"a\"]))", arms(count, "")), "expected `Int`, got `String`"),
        (format!("(define: (f [p P]) -> Int (match p {} [_ p.y]))", arms(count, "")), "P"),
    ] {
        let report = session.check("main", "main.rg", &format!("{head} {source}")).expect("a report");
        assert!(report.is_wrong() && report.to_string().contains(message), "expected `{message}`:\n{report}");
    }
}

/// A procedure without parameters that is called once is read at the call, where more is known about the variables.
#[test]
fn procedures_that_are_called_once() {
    let mut session = session();
    let head = "(require scheme scheme/typed) (struct: P ([x Int]))";
    for source in [
        "(define: (f [v Any]) -> Int (match v [(P 1) 0] [(P x) x] [_ 2]))",
        "(define: (f [v Any]) -> Int (let ((go (lambda () v.x))) (if (P? v) (go) 0)))",
    ] {
        let report = session.check("main", "main.rg", &format!("{head} {source}")).expect("a report");
        assert_eq!(report.verdict, Verdict::Confirmed, "{source}\n{report}");
    }
    for source in [
        // The call is where nothing is known.
        "(define: (f [v Any]) -> Int (let ((go (lambda () v.x))) (if (P? v) 0 (go))))",
        // With two calls, or as a value, it is a procedure like any other.
        "(define: (f [v Any]) -> Int (let ((go (lambda () v.x))) (if (P? v) (go) (go))))",
        "(define: (f [v Any]) -> (-> () Int) (let ((go (lambda () \"a\"))) go))",
        "(define: (f [v Any]) -> Int (let ((go (lambda () \"a\"))) (go)))",
        "(define: (f [v Any]) -> Int (let ((go (lambda () 1))) (go 2)))",
    ] {
        let report = session.check("main", "main.rg", &format!("{head} {source}")).expect("a report");
        assert_ne!(report.verdict, Verdict::Confirmed, "{source}\n{report}");
    }
}

/// Two modules can have a struct of the same name.
#[test]
fn structs_of_the_same_name_are_different() {
    let mut session = session();
    for name in ["one", "two"] {
        let source = typed(&format!("(provide Box: get-{name} make-{name}) (struct: Box: ([n Int])) (define: (make-{name}) -> Box: (Box: 1)) (define: (get-{name} [b Box:]) -> Int b.n)"));
        assert_eq!(session.add(name, "lib.rg", &source).expect("a report").verdict, Verdict::Confirmed);
    }
    let head = "(require scheme scheme/typed (only-in one get-one make-one) (only-in two get-two make-two))";
    reports(&mut session, &format!("{head} (define: (f) -> Int (+ (get-one (make-one)) (get-two (make-two))))"), &["main.rg: ok"]);
    reports(&mut session, &format!("{head} (define: (f) -> Int (get-one (make-two)))"), &["expected `Box:", "got `Box:"]);
}

/// Code that looks like a form that the translation knows, but is another.
#[test]
fn similar_shapes_are_told_apart() {
    let mut session = session();
    for source in [
        "(define: (g [b Bool]) -> Bool b) (define: (f [b Bool]) -> Bool (let ([t b]) (if t (g t) t)))",
        "(define: (g [b Bool]) -> Bool b) (define: (f [b Bool]) -> Bool (let ([t b]) (if t t (g t))))",
        "(define: (f [n Int]) -> Int (let ([unused \"a\"]) n))",
    ] {
        reports(&mut session, &typed(source), &["main.rg: ok"]);
    }
    // Nothing reads the variable, but it has a type.
    reports(&mut session, &typed("(define: (f) -> Int (let (([x Int] \"a\")) 1))"), &["expected `Int`, got `String`"]);
    reports(&mut session, &typed("(define: (f) -> Int (define: [x Int] \"a\") 1)"), &["main.rg:1:"]);
}

/// A pattern has the type of the struct as a constant, whose name does not tell which struct it is.
#[test]
fn patterns_know_the_struct_and_not_only_its_name() {
    let mut session = session();
    let typed_one = typed("(provide Inner) (struct: Inner ([n Int]))");
    assert_eq!(session.add("typed-one", "lib.rg", &typed_one).expect("a report").verdict, Verdict::Confirmed);
    let untyped = "(require scheme) (provide Inner make) (struct Inner (n)) (define (make) (Inner \"text\"))";
    assert_eq!(session.add("untyped", "lib.rg", untyped).expect("a report").verdict, Verdict::Untyped);
    let adds = "(define: (f [v Any]) -> Int (match v [(Inner n) (+ n 1)] [_ 0]))";
    // The field of the typed struct is an `Int`, and that of the other can be anything.
    reports(&mut session, &format!("(require scheme scheme/typed typed-one) {adds}"), &["main.rg: ok"]);
    for required in ["untyped", "(only-in typed-one) untyped", "(rename-in typed-one [Inner Other]) untyped"] {
        let report = session.check("main", "main.rg", &format!("(require scheme scheme/typed {required}) {adds} (f (make))")).expect("a report");
        assert!(report.is_wrong(), "accepted with {required}\n{report}");
    }
    // The module's own struct is a third one.
    let report = session.check("main", "main.rg", &typed(&format!("(struct Inner (n)) {adds}"))).expect("a report");
    assert!(report.is_wrong(), "{report}");
    reports(&mut session, &typed(&format!("(struct: Inner ([n Int])) {adds}")), &["main.rg: ok"]);
    // It can also be the typed one of the two.
    let both = format!("(require scheme scheme/typed (rename-in untyped [Inner Other])) (struct: Inner ([n Int])) {}", adds.replace("(Inner n)", "(Other n)"));
    let report = session.check("main", "main.rg", &both).expect("a report");
    assert!(report.is_wrong(), "{report}");
    // The type of an untyped struct is an ordinary value, also if a typed one has its name.
    reports(&mut session, "(require scheme untyped) (define (f p) (struct-copy Inner p (n 1)))", &["main.rg: ok"]);
}

#[test]
fn each_module_has_a_name_of_its_own() {
    let mut session = session();
    assert!(!session.add("lib", "lib.rg", "(require scheme)").expect("a report").is_wrong());
    assert!(session.add("lib", "lib.rg", "(require scheme)").is_err());
    assert!(session.check("lib", "lib.rg", "(require scheme)").is_err());
}

/// Untyped code cannot get at anything with which it could break a type, wherever it is.
#[test]
fn untyped_code_cannot_break_types() {
    let mut session = session();
    session.add("lib", "lib.rg", LIBRARY).expect("a report");
    session.add("between", "between.rg", "(require scheme lib) (provide (all-from-out lib))").expect("a report");
    for head in ["(require scheme lib)", "(require scheme between)", "(require scheme scheme/typed lib)"] {
        for source in ["(define x (plain 5))", "(define (f v) (pass (Loose v)))", "(define (f v) (list (Point? v) (Loose? v)))", "(pass 1)"] {
            reports(&mut session, &format!("{head} {source}"), &["main.rg: ok"]);
        }
        for (source, message) in [
            ("(define (f) (inc \"a\"))", "untyped code cannot use `inc`"),
            ("(define g inc)", "untyped code cannot use `inc`"),
            ("(define (f v) (map scale v))", "untyped code cannot use `scale`"),
            ("(define (f v) (scaled v))", "untyped code cannot use `scale`"),
            ("(define (f) (Point \"a\" 1 2))", "untyped code cannot use `Point`"),
            ("(define (f) (rg/intr make-typed-table Point-type \"a\" 1 2))", "the type of `Point` cannot be used as a value"),
            ("(define t (list Point-type))", "the type of `Point` cannot be used as a value"),
            ("(define (f p) (struct-copy Point p (x \"a\")))", "the type of `Point` cannot be used as a value"),
            ("(let ((f (lambda (x) (lambda () (inc x))))) (f 1))", ""),
        ] {
            let report = session.check("main", "main.rg", &format!("{head} {source}")).expect("a report");
            // A top-level expression with typed code is checked as typed code, which can be right.
            assert!(report.is_wrong() || message.is_empty(), "accepted: {source}\n{report}");
            assert!(report.to_string().contains(message), "expected `{message}`:\n{source}\n{report}");
        }
    }
    // The same in the module that has the types.
    for (source, message) in [
        ("(define (f) (inc \"a\"))", "`inc`"),
        ("(define (f) (set! limit \"a\"))", "`limit`"),
        ("(define t Point-type)", "the type of `Point` cannot be used as a value"),
        ("(define (f) (Point 1 2 3))", "`Point`"),
        ("(set! inc car)", "`car`"),
    ] {
        let report = session.check("main", "main.rg", &format!("{LIBRARY} {source}")).expect("a report");
        assert!(report.is_wrong() && report.to_string().contains(message), "expected `{message}`: {source}\n{report}");
    }
    // Code before the definition reads the variable, and has no constant.
    reports(&mut session, &typed("(define (f) (list P-type)) (struct: P ([x Int]))"), &["the type of `P` cannot be used as a value"]);
}

#[test]
fn problems_have_their_places() {
    let mut session = session();
    session.add("lib", "lib.rg", LIBRARY).expect("a report");
    for (source, report) in [
        ("(require scheme scheme/typed)\n\n(define: (f [n Int]) -> Int\n  (+ n \"é\" ))", "main.rg:4:8: `+` takes numbers"),
        ("(require scheme scheme/typed)\n(define s \"éé\") (define: (f) -> Int \"a\")", "main.rg:2:37: expected `Int`, got `String`"),
        // The macro is in another module, so the place is that of its use.
        ("(require scheme scheme/typed lib)\n(define: (f) -> Point\n   (scaled 5))", "main.rg:3:"),
        ("(require scheme)\n(define x", "main.rg:2:1: "),
        ("(require scheme)\n(f 1)", "main.rg:2:2: "),
    ] {
        reports(&mut session, source, &[report]);
    }
}

#[test]
fn modules_that_do_not_load() {
    let mut session = session();
    let report = session.add("lib", "lib.rg", "(require scheme) (car 5)").expect("a report");
    assert!(report.to_string().contains("lib.rg:the module raised an error when it ran") || report.to_string().contains("raised an error"), "{report}");
    let report = session.add("lib", "lib.rg", "(require scheme) (define (f) (f)) (f)");
    assert!(report.is_err() || report.expect("a report").is_wrong(), "an endless loop ends");
    assert!(session.add("scheme/list", "lib.rg", "(require scheme)").is_err());
    // The session goes on.
    let report = session.add("lib", "lib.rg", LIBRARY).expect("a report");
    assert!(!report.is_wrong(), "{report}");
}

/// Code nested too deeply for the checker is an error, and does not overflow the stack.
#[test]
fn deep_code_is_an_error() {
    let mut session = session();
    for depth in [100, 3_000] {
        let source = typed(&format!("(define: (f [n Int]) -> Int {}n{})", "(+ 1 ".repeat(depth), ")".repeat(depth)));
        let report = session.check("main", "main.rg", &source).expect("a report");
        assert_eq!(report.is_wrong(), depth > 1_000, "{report}");
    }
}
