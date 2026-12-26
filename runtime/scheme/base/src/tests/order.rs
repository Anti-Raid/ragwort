//! Tests of the order in which a load compiles its forms: callees first, whatever their place in the source, while the forms still
//! run in source order.

use ragwort::host::{CompilerOptions, Cp0Passes, Passes};

use super::*;

#[test]
fn a_procedure_is_inlined_wherever_it_is_defined() {
    // An inlined call keeps a trace entry marked `[inlined]`. `outer` is called through a vector, so only `helper` is inlined.
    let after = "(define (outer x)\n  (+ 1 (helper x)))\n(define (helper y)\n  (car y))\n((vector-ref (vector outer) 0) 5)";
    assert_eq!(reported(after), "error: car: wrong type of argument: 5\n  in helper [inlined] (main:4)\n  in outer (main:2)");
    let before = "(define (helper y)\n  (car y))\n(define (outer x)\n  (+ 1 (helper x)))\n((vector-ref (vector outer) 0) 5)";
    assert_eq!(reported(before), "error: car: wrong type of argument: 5\n  in helper [inlined] (main:2)\n  in outer (main:4)");
    // `middle` waits for `helper` and `outer` for `middle`. `middle` compiles first, so its template exists for `outer`.
    let chain = "(define (outer x)\n  (+ 1 (middle x)))\n(define (middle y)\n  (+ 2 (helper y)))\n(define (helper z)\n  (car z))\n((vector-ref (vector outer) 0) 5)";
    let rendered = reported(chain);
    assert_eq!(rendered, "error: car: wrong type of argument: 5\n  in helper [inlined] (main:6)\n  in middle [inlined] (main:4)\n  in outer (main:2)");
    // Across files too.
    let files = [("one", "(define (outer x)\n  (+ 1 (helper x)))"), ("two", "(define (helper y)\n  (car y))\n((vector-ref (vector outer) 0) 5)")];
    let mut repl = arena();
    let Outcome::Raised(raised) = repl.load("main", &files, LOAD_FUEL).expect("a load") else { panic!("it raises") };
    assert_eq!(repl.runtime.report(&raised), "error: car: wrong type of argument: 5\n  in helper [inlined] (two:2)\n  in outer (one:2)");
}

#[test]
fn a_call_before_the_definition_still_fails() {
    // The inlined call reads the variable first, so it fails as the call would.
    assert_eq!(reported("(+ 1 (f 1))\n(define (f x) x)"), "error: undefined variable\n  at main:1");
    assert_eq!(reported("(define (g x) (+ 1 (f x)))\n(+ 1 ((vector-ref (vector g) 0) 1))\n(define (f x) x)"), "error: undefined variable\n  in g (main:1)\n  at main:2");
    assert_eq!(reported("(define (g x) (+ 1 (f x)))\n(+ 1 (g 1))\n(define (f x) x)"), "error: undefined variable\n  in g [inlined] (main:1)\n  at main:2");
    // A form that reads a frozen table compiles after every assignment is known; its call of a later procedure is checked too.
    let frozen = "(define colors (table-freeze! {'a 1}))\n(+ (table-ref colors 'a) (f 1))\n(define (f x) x)";
    assert_eq!(reported(frozen), "error: undefined variable\n  at main:2");
    // Once the definition has run, the same calls work.
    assert_eq!(eval("(define (g x) (+ 1 (f x))) (define (f x) (* x 2)) (g 4)"), "9");
}

#[test]
fn forms_run_in_source_order() {
    let text = "(define out '())
                (define (note x) (set! out (cons x out)))
                (note 1)
                (define (a) (note 'a) (b))
                (note 2)
                (define (b) (note 'b) (c 3))
                (define (c n) (note n))
                (a)
                (note 4)
                (c 5)
                (reverse out)";
    assert_eq!(eval(text), "(1 2 a b 3 4 5)");
    // A form that fails stops the load where it is: the forms after it do not run.
    let stopped = "(define out '())
                   (define (note x) (set! out (cons x out)))
                   (define (later) (note 'later))
                   (note 1)
                   (car out)
                   (car (cdr out))
                   (later)";
    assert_eq!(reported(stopped), "error: car: wrong type of argument: ()\n  at main:6");
}

#[test]
fn mutually_recursive_procedures_inline_into_each_other() {
    let text = "(define (ev? n)\n  (if (eqv? n 0) (car n) (od? (- n 1))))\n(define (od? n)\n  (if (eqv? n 0) (car n) (ev? (- n 1))))\n(+ 1 (od? 1))";
    assert_eq!(reported(text), "error: car: wrong type of argument: 0\n  in ev? [inlined] (main:2)\n  in od? [inlined] (main:4)\n  at main:5");
    let counted = "(define (ev? n) (if (eqv? n 0) #t (od? (- n 1))))
                   (define (od? n) (if (eqv? n 0) #f (ev? (- n 1))))
                   (list (ev? 10) (od? 7) (ev? 100001) (od? 0))";
    assert_eq!(eval(counted), "(#t #t #f #f)");
    // Three procedures in a cycle, and one that calls into it from before.
    let cycle = "(define (start n) (one n '()))
                 (define (one n acc) (if (eqv? n 0) acc (two (- n 1) (cons 1 acc))))
                 (define (two n acc) (if (eqv? n 0) acc (three (- n 1) (cons 2 acc))))
                 (define (three n acc) (if (eqv? n 0) acc (one (- n 1) (cons 3 acc))))
                 (start 7)";
    assert_eq!(eval(cycle), "(1 3 2 1 3 2 1)");
}

#[test]
fn an_assigned_procedure_is_called_wherever_it_is_defined() {
    // The assignment is known when `f` compiles, so `f` calls `sq` through the variable and sees the new value.
    let after = "(define (f y) (sq y)) (define (sq x) (* x x)) (define before (f 5)) (set! sq (lambda (x) (+ x 1))) (list before (f 5))";
    assert_eq!(eval(after), "(25 6)");
    let before = "(define (sq x) (* x x)) (define (f y) (sq y)) (define before (f 5)) (set! sq (lambda (x) (+ x 1))) (list before (f 5))";
    assert_eq!(eval(before), "(25 6)");
    // An assignment in a later file counts too.
    let files = [("one", "(define (f y) (sq y)) (define (sq x) (* x x)) (define before (f 5))"), ("two", "(set! sq (lambda (x) (+ x 1))) (list before (f 5))")];
    let mut repl = arena();
    let Outcome::Ran { last, .. } = repl.load("main", &files, LOAD_FUEL).expect("a load") else { panic!("it runs") };
    assert_eq!(repl.runtime.print(&last, true), "(25 6)");
}

#[test]
fn frozen_tables_still_fold_in_forms_that_wait() {
    let text = "(define colors (table-freeze! {'red 1 'blue 2}))
                (define (red) (+ (table-ref colors 'red) (one)))
                (define (one) 1)
                (list (red) (table-ref colors 'blue) (table-frozen? colors))";
    assert_eq!(eval(text), "(2 2 #t)");
    // A later assignment of the variable keeps its reads from folding.
    let assigned = "(define colors (table-freeze! {'red 1}))
                    (define (red) (+ (table-ref colors 'red) (one)))
                    (define (one) 1)
                    (set! colors (table-freeze! {'red 5}))
                    (red)";
    assert_eq!(eval(assigned), "6");
}

#[test]
fn an_inlined_loop_runs_in_its_caller_s_frame() {
    // The shape of the last clause of `apply`. Inlined, its two loops are still contified: they run in the caller's frame, with no
    // closure of their own, so a raise in them has no entry for `each` or `onto`.
    let splice = "(define (splice more)
  (letrec ((onto (lambda (backwards acc) (if (null? backwards) acc (onto (cdr backwards) (cons (car backwards) acc)))))
           (each (lambda (ys backwards) (if (null? (cdr ys)) (onto backwards (car ys)) (each (cdr ys) (cons (car ys) backwards))))))
    (each more '())))
(define (use x)
  (+ 1 (length (splice x))))";
    assert_eq!(eval(&format!("{splice}\n(list (use (list 5 '(6))) (use (list 1 2 3 4 5 '(6))))")), "(3 7)");
    let rendered = reported(&format!("{splice}\n((vector-ref (vector use) 0) 7)"));
    assert_eq!(rendered, "error: cdr: wrong type of argument: 7\n  in splice [inlined] (main:3)\n  in use (main:6)");
}

/// The default options: calls of a module's own procedures may be inlined without limit.
const ON: CompilerOptions = CompilerOptions::DEFAULT;
/// Options that inline no call of a module's own procedures.
const OFF: CompilerOptions = capped(0);

/// Returns the default options with an own-inline limit of `limit` template nodes.
const fn capped(limit: u32) -> CompilerOptions {
    CompilerOptions { own_inline_limit: Some(limit), ..CompilerOptions::DEFAULT }
}

/// Loads `text` as `main` with `own`, seeing the libraries.
fn load_own(repl: &mut Repl, text: &str, own: CompilerOptions) -> Outcome {
    let implicit: Vec<&Root> = repl.prelude.iter().collect();
    repl.runtime.load_source_with("main", &[("main", text)], &repl.libraries, &implicit, LOAD_FUEL, &own).expect("a load")
}

/// Returns the report of what `text` raises, loaded with `own`.
fn reported_own(repl: &mut Repl, text: &str, own: CompilerOptions) -> String {
    match load_own(repl, text, own) {
        Outcome::Raised(raised) => repl.runtime.report(&raised),
        Outcome::Ran { .. } => panic!("{text} raised nothing"),
        Outcome::Failed(error) => panic!("{text} did not load: {}", repl.runtime.problem(&error)),
    }
}

/// Returns the written value of the last form of `text`, loaded with `own`.
fn eval_own(repl: &mut Repl, text: &str, own: CompilerOptions) -> String {
    match load_own(repl, text, own) {
        Outcome::Ran { last, .. } => repl.runtime.print(&last, true),
        Outcome::Raised(raised) => panic!("{text} raised: {}", repl.runtime.report(&raised)),
        Outcome::Failed(error) => panic!("{text} did not load: {}", repl.runtime.problem(&error)),
    }
}

#[test]
fn with_own_inlining_off_no_own_call_is_inlined() {
    let mut repl = arena();
    let off = OFF;
    let after = "(define (outer x)\n  (+ 1 (helper x)))\n(define (helper y)\n  (car y))\n((vector-ref (vector outer) 0) 5)";
    assert_eq!(reported_own(&mut repl, after, off), "error: car: wrong type of argument: 5\n  in helper (main:4)\n  in outer (main:2)");
    let before = "(define (helper y)\n  (car y))\n(define (outer x)\n  (+ 1 (helper x)))\n((vector-ref (vector outer) 0) 5)";
    assert_eq!(reported_own(&mut repl, before, off), "error: car: wrong type of argument: 5\n  in helper (main:2)\n  in outer (main:4)");
    let chain = "(define (outer x)\n  (+ 1 (middle x)))\n(define (middle y)\n  (+ 2 (helper y)))\n(define (helper z)\n  (car z))\n((vector-ref (vector outer) 0) 5)";
    let rendered = reported_own(&mut repl, chain, off);
    assert_eq!(rendered, "error: car: wrong type of argument: 5\n  in helper (main:6)\n  in middle (main:4)\n  in outer (main:2)");
    // Without the `own` part of cp0, it is the same.
    let without = CompilerOptions { cp0: Cp0Passes::all() - Cp0Passes::OWN, ..ON };
    assert_eq!(reported_own(&mut repl, after, without), "error: car: wrong type of argument: 5\n  in helper (main:4)\n  in outer (main:2)");
    // A later load with the default inlines again: the setting is the load's.
    let Outcome::Raised(raised) = repl.load("main", &[("main", after)], LOAD_FUEL).expect("a load") else { panic!("it raises") };
    assert_eq!(repl.runtime.report(&raised), "error: car: wrong type of argument: 5\n  in helper [inlined] (main:4)\n  in outer (main:2)");
}

#[test]
fn with_own_inlining_off_the_results_are_the_same() {
    let mut repl = arena();
    let programs = [
        (
            "(define out '()) (define (note x) (set! out (cons x out))) (note 1) (define (a) (note 'a) (b)) (note 2)
             (define (b) (note 'b) (c 3)) (define (c n) (note n)) (a) (note 4) (c 5) (reverse out)",
            "(1 2 a b 3 4 5)",
        ),
        (
            "(define (ev? n) (if (eqv? n 0) #t (od? (- n 1)))) (define (od? n) (if (eqv? n 0) #f (ev? (- n 1))))
             (list (ev? 10) (od? 7) (ev? 100001) (od? 0))",
            "(#t #t #f #f)",
        ),
        ("(define (f y) (sq y)) (define (sq x) (* x x)) (define before (f 5)) (set! sq (lambda (x) (+ x 1))) (list before (f 5))", "(25 6)"),
        (
            "(define colors (table-freeze! {'red 1 'blue 2})) (define (red) (+ (table-ref colors 'red) (one))) (define (one) 1)
             (list (red) (table-ref colors 'blue) (table-frozen? colors))",
            "(2 2 #t)",
        ),
        (
            "(define colors (table-freeze! {'red 1})) (define (red) (+ (table-ref colors 'red) (one))) (define (one) 1)
             (set! colors (table-freeze! {'red 5})) (red)",
            "6",
        ),
        ("(define (g x) (+ 1 (f x))) (define (f x) (* x 2)) (g 4)", "9"),
    ];
    for (text, expected) in programs {
        assert_eq!(eval_own(&mut repl, text, OFF), expected, "{text}");
        assert_eq!(eval_own(&mut repl, text, ON), expected, "{text}");
    }
}

#[test]
fn with_own_inlining_off_a_call_before_the_definition_still_fails() {
    let mut repl = arena();
    let off = OFF;
    assert_eq!(reported_own(&mut repl, "(+ 1 (f 1))\n(define (f x) x)", off), "error: undefined variable\n  at main:1");
    let called = "(define (g x) (+ 1 (f x)))\n(+ 1 (g 1))\n(define (f x) x)";
    assert_eq!(reported_own(&mut repl, called, off), "error: undefined variable\n  in g (main:1)\n  at main:2");
    // A form that reads a frozen table still waits, and its call of a later procedure still fails.
    let frozen = "(define colors (table-freeze! {'a 1}))\n(+ (table-ref colors 'a) (f 1))\n(define (f x) x)";
    assert_eq!(reported_own(&mut repl, frozen, off), "error: undefined variable\n  at main:2");
}

/// Three procedures, each calling a helper defined after it, and a last line that calls `outer{which}` through a vector.
fn three_outers(which: u32) -> String {
    let mut text = String::new();
    for index in 1..=3 {
        text.push_str(&format!("(define (outer{index} x)\n  (+ 1 (h{index} x)))\n"));
    }
    for index in 1..=3 {
        text.push_str(&format!("(define (h{index} y)\n  (car y))\n"));
    }
    text.push_str(&format!("((vector-ref (vector outer{which}) 0) 5)"));
    text
}

#[test]
fn a_capped_load_inlines_calls_until_the_templates_fill_the_cap() {
    let mut repl = arena();
    // The template of each `h` has two nodes. The outers compile in source order, as none reads another, so a cap of four nodes
    // inlines the first two calls, and one of three only the first.
    let inlined = [
        "error: car: wrong type of argument: 5\n  in h1 [inlined] (main:8)\n  in outer1 (main:2)",
        "error: car: wrong type of argument: 5\n  in h2 [inlined] (main:10)\n  in outer2 (main:4)",
        "error: car: wrong type of argument: 5\n  in h3 [inlined] (main:12)\n  in outer3 (main:6)",
    ];
    let called = [
        "error: car: wrong type of argument: 5\n  in h1 (main:8)\n  in outer1 (main:2)",
        "error: car: wrong type of argument: 5\n  in h2 (main:10)\n  in outer2 (main:4)",
        "error: car: wrong type of argument: 5\n  in h3 (main:12)\n  in outer3 (main:6)",
    ];
    let cases: [(CompilerOptions, [bool; 3]); 5] = [
        (capped(4), [true, true, false]),
        (capped(3), [true, false, false]),
        (capped(5), [true, true, false]),
        (capped(0), [false, false, false]),
        (ON, [true, true, true]),
    ];
    // Twice, as the same source always inlines the same calls.
    for _ in 0..2 {
        for (own, expected) in cases {
            for index in 0..3 {
                let wanted = if expected[index] {
                    inlined[index]
                } else {
                    called[index]
                };
                let which = u32::try_from(index + 1).expect("a small number");
                assert_eq!(reported_own(&mut repl, &three_outers(which), own), wanted, "{own:?}");
            }
        }
    }
    // A try that aborts keeps its count: `big`'s template of 58 nodes is tried and given up, which leaves no room for `h`.
    let list = "(list y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y y)";
    let aborted = format!("(define (outer x)\n  (+ (length (big x)) (h x)))\n(define (big y)\n  {list})\n(define (h y)\n  (car y))\n((vector-ref (vector outer) 0) 5)");
    let rendered = reported_own(&mut repl, &aborted, capped(59));
    assert_eq!(rendered, "error: car: wrong type of argument: 5\n  in h (main:6)\n  in outer (main:2)");
    let rendered = reported_own(&mut repl, &aborted, capped(60));
    assert_eq!(rendered, "error: car: wrong type of argument: 5\n  in h [inlined] (main:6)\n  in outer (main:2)");
}

#[test]
fn every_compiler_option_gives_the_same_results() {
    let mut repl = arena();
    let text = "(define out '()) (define (note x) (set! out (cons x out)))
                (define (sum xs) (let loop ([xs xs] [acc 0]) (if (null? xs) acc (loop (cdr xs) (+ acc (car xs))))))
                (define (pick n) (case n [(1) 'one] [(2) 'two] [else 'many]))
                (define p (table-freeze! {'a 1 'b 2}))
                (note (sum (map (lambda (x) (* x x)) '(1 2 3 4))))
                (note (pick 2)) (note (table-ref p 'b))
                (note (call/cc (lambda (k) (+ 1 (k 10)))))
                (note (apply + 1 2 '(3 4)))
                (reverse out)";
    let expected = "(30 two 2 10 10)";
    assert_eq!(eval_own(&mut repl, text, ON), expected);
    for (name, pass) in Passes::all().iter_names() {
        let options = CompilerOptions { passes: Passes::all() - pass, ..ON };
        assert_eq!(eval_own(&mut repl, text, options), expected, "without the pass {name}");
    }
    for (name, part) in Cp0Passes::all().iter_names() {
        let options = CompilerOptions { cp0: Cp0Passes::all() - part, ..ON };
        assert_eq!(eval_own(&mut repl, text, options), expected, "without the cp0 part {name}");
    }
    assert_eq!(eval_own(&mut repl, text, CompilerOptions { abort_trials: true, ..ON }), expected);
    let none = CompilerOptions { passes: Passes::empty(), cp0: Cp0Passes::empty(), abort_trials: false, own_inline_limit: Some(0), ..CompilerOptions::DEFAULT };
    assert_eq!(eval_own(&mut repl, text, none), expected);
}

/// Returns the reports of `programs`, each of which calls a procedure of the module `lib` with a wrong argument. `lib` is loaded with
/// `options`, and the programs with the default options.
fn reported_through(options: CompilerOptions, programs: &[&str]) -> Vec<String> {
    let lib = "(provide helper own-call twice point point-x set-point-y!)
        (define (helper x)
          (+ 1 (car x)))
        (define (own-call x)
          (+ 1 (helper x)))
        (define-syntax twice (syntax-rules () ((_ x) (list (hidden x) 1))))
        (define (hidden x)
          (list (cdr x)))
        (struct point (x (y integer? #:mutable)))";
    let mut repl = arena();
    let implicit: Vec<&Root> = repl.prelude.iter().collect();
    let Outcome::Ran { module, .. } = repl.runtime.load_source_with("lib", &[("lib", lib)], &repl.libraries, &implicit, LOAD_FUEL, &options).expect("a load") else {
        panic!("lib does not run")
    };
    repl.runtime.add_to_libraries(&repl.libraries, "lib", &module);
    let mut reports = Vec::new();
    for program in programs {
        reports.push(reported_own(&mut repl, &format!("(require lib)\n{program}"), ON));
    }
    reports
}

#[test]
fn without_exported_templates_only_struct_procedures_are_inlined_in_other_modules() {
    let without = CompilerOptions { cp0: Cp0Passes::all() - Cp0Passes::EXPORT, ..ON };
    let calls = ["(list (helper 5))", "(list (own-call 5))", "(twice 5)"];
    let with = [
        "error: car: wrong type of argument: 5\n  in helper [inlined] (lib:3)\n  at main:2",
        "error: car: wrong type of argument: 5\n  in helper [inlined] (lib:3)\n  in own-call [inlined] (lib:5)\n  at main:2",
        "error: cdr: wrong type of argument: 5\n  in hidden [inlined] (lib:8)\n  at main:2",
    ];
    assert_eq!(reported_through(ON, &calls), with);
    // `own-call` still has `helper` inlined, since they are in one module.
    let called = [
        "error: car: wrong type of argument: 5\n  in helper (lib:3)\n  at main:2",
        "error: car: wrong type of argument: 5\n  in helper [inlined] (lib:3)\n  in own-call (lib:5)\n  at main:2",
        "error: cdr: wrong type of argument: 5\n  in hidden (lib:8)\n  at main:2",
    ];
    assert_eq!(reported_through(without, &calls), called);
    let structs = ["(list (point-x 5))", "(list (point 1 'a))", "(list (set-point-y! (point 1 2) 'a))"];
    let reports = reported_through(ON, &structs);
    assert!(reports[1].contains("in point [inlined]"), "{reports:?}");
    assert_eq!(reported_through(without, &structs), reports);
}

#[test]
fn a_bit_that_names_no_option_fails_the_load() {
    let mut repl = arena();
    let implicit: Vec<&Root> = repl.prelude.iter().collect();
    let unknown = [
        CompilerOptions { passes: Passes::from_bits_retain(1 << 15), ..ON },
        CompilerOptions { cp0: Cp0Passes::from_bits_retain(Cp0Passes::all().bits() | 1 << 12), ..ON },
    ];
    for options in unknown {
        let loaded = repl.runtime.load_source_with("main", &[("main", "1")], &repl.libraries, &implicit, LOAD_FUEL, &options);
        assert!(loaded.is_err(), "{options:?}");
    }
    // The runtime goes on.
    assert_eq!(eval_own(&mut repl, "(+ 1 2)", ON), "3");
}
