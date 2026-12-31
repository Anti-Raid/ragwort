//! Programs on the lite tier, compared with the full tier.

use ragwort::host::{CompilerOptions, Cp0Passes, Passes};

use super::*;

pub(super) const LITE: CompilerOptions = CompilerOptions { tier: ragwort::host::Tier::Bytecode, ..CompilerOptions::DEFAULT };

/// Creates a runtime with a heap of `bytes` bytes whose libraries are loaded on the lite tier.
pub(super) fn lite_arena(bytes: usize) -> Repl {
    let mut runtime = TestRuntime::new(bytes);
    let libraries = runtime.make_libraries();
    let mut prelude = Vec::new();
    for (name, source) in ragwort::host::modules::MODULES {
        match runtime.load_source_with(name, &[(name, source)], &libraries, &[], LOAD_FUEL, &LITE).expect("the library loads") {
            Outcome::Ran { module, .. } => {
                runtime.add_to_libraries(&libraries, name, &module);
                // Its `let` and `lambda` would replace those of every test.
                if name != "scheme/typed" {
                    prelude.push(module);
                }
            }
            Outcome::Raised(raised) => panic!("{name}: {}", runtime.report(&raised)),
            Outcome::Failed(error) => panic!("{name}: {}", runtime.problem(&error)),
        }
    }
    Repl { runtime, libraries, prelude, loaded: Vec::new() }
}

/// Loads `text` as the module `name` with `options`, and returns the written value of its last form, or the first line of the report of
/// what it raised.
pub(super) fn written(repl: &mut Repl, name: &str, text: &str, options: &CompilerOptions) -> String {
    let (raised, text) = ended(repl, name, text, options);
    if raised {
        return text.lines().next().unwrap_or_default().to_string();
    }
    text
}

/// Loads `text` as [`written`] does. Returns whether it raised, and the written value of its last form or the whole report.
fn ended(repl: &mut Repl, name: &str, text: &str, options: &CompilerOptions) -> (bool, String) {
    let implicit: Vec<&Root> = repl.prelude.iter().collect();
    match repl.runtime.load_source_with(name, &[(name, text)], &repl.libraries, &implicit, LOAD_FUEL, options).expect("a load") {
        Outcome::Ran { module, last, .. } => {
            repl.runtime.add_to_libraries(&repl.libraries, name, &module);
            repl.loaded.push(module);
            (false, repl.runtime.print(&last, true))
        }
        Outcome::Raised(raised) => (true, repl.runtime.report(&raised)),
        Outcome::Failed(error) => panic!("{text} did not load: {}", repl.runtime.problem(&error)),
    }
}

/// Runs `text` on both tiers, which must agree, and returns what they wrote.
pub(super) fn on_both(text: &str) -> String {
    let lite = written(&mut lite_arena(1 << 24), "main", text, &LITE);
    let full = written(&mut arena(), "main", text, &CompilerOptions::DEFAULT);
    assert_eq!(lite, full, "{text}");
    lite
}

/// The results of a call or a resume are passed on after other values, with no list in between. Their number is known only at run time.
#[test]
fn results_are_passed_on_after_other_values() {
    let written = on_both(
        r#"
        (define count-up #f)
        (set! count-up (lambda (n) (let loop ((n n) (items '())) (if (= n 0) (apply values items) (loop (- n 1) (cons n items))))))
        (define after-two #f)
        (set! after-two (lambda (a b n) (rg/intr/apply values (car a) (cdr b) (rg/intr collect count-up n))))
        (define in-guard #f)
        (set! in-guard (lambda (a n) (guard (e (#t (values 'caught e a))) (rg/intr/apply values a a (rg/intr collect count-up n)))))
        (define to-call #f)
        (set! to-call (lambda (f a n) (rg/intr apply f a (rg/intr collect count-up n))))
        (define to-call-later #f)
        (set! to-call-later (lambda (f a n) (cons a (rg/intr apply f a (rg/intr collect count-up n)))))
        (define resumed #f)
        (set! resumed (lambda (n . more) (rg/intr/apply co/resume (make-coroutine (lambda all all)) n (rg/intr collect count-up n))))
        (define yielded #f)
        (set! yielded (lambda (n) (co/resume (make-coroutine (lambda () (rg/intr/apply co/yield 'first (rg/intr collect count-up n)))))))
        (define nested #f)
        (set! nested (lambda (n) (rg/intr/apply values 'outer (rg/intr collect (lambda () (rg/intr/apply values 'inner (rg/intr collect count-up n)))))))
        (define seen '())
        (define show (lambda (thunk) (call-with-values thunk (lambda all (set! seen (cons (if (< (length all) 8) all (list (length all) (car all) (cadr all) (caddr all) (list-ref all (- (length all) 1)))) seen))))))
        (for-each
          (lambda (n)
            (show (lambda () (after-two '(x . y) '(z . w) n)))
            (show (lambda () (in-guard 'a n)))
            (show (lambda () (to-call list 'b n)))
            (show (lambda () (to-call-later list 'c n)))
            (show (lambda () (resumed n)))
            (show (lambda () (yielded n)))
            (show (lambda () (nested n))))
          '(0 1 2 3 40 700))
        (show (lambda () (in-guard 'raises 'x)))
        (reverse seen)
        "#,
    );
    for part in [
        "(x w 1 2 3) (a a 1 2 3)",
        "(702 x w 1 700)",
        "(702 a a 1 700)",
        "(701 first 1 2 700)",
        "(702 outer inner 1 700)",
    ] {
        assert!(written.contains(part), "{part} in {written}");
    }
    assert!(written.starts_with("((x w) (a a) ((b)) ((c c)) ((0)) (first) (outer inner)"), "{written}");
    assert!(written.contains("(caught "), "{written}");
}

/// `co/try-resume` returns any number of values, takes any number of arguments, and catches what the coroutine raises.
#[test]
fn a_caught_resume_passes_on_any_number_of_values() {
    let written = on_both(
        r#"
        (define try (lambda (co . args) (call-with-values (lambda () (apply co/try-resume co args)) list)))
        (define echo (make-coroutine (lambda args (let loop ((args args)) (loop (call-with-values (lambda () (apply co/yield args)) list))))))
        (define fails (make-coroutine (lambda (x) (co/yield x x) (raise 'boom))))
        (define ends (make-coroutine (lambda () (values 1 2 3))))
        (list
          (try echo) (try echo 1) (try echo 1 2) (try echo 1 2 3 4 5)
          (call-with-values (lambda () (co/try-resume echo)) list)
          (call-with-values (lambda () (co/try-resume echo 'a)) list)
          (call-with-values (lambda () (co/try-resume echo 'a 'b 'c)) list)
          (length (apply try echo (vector->list (make-vector 500 0))))
          (try fails 7) (try fails) (car (try fails))
          (try ends) (car (try ends)))
        "#,
    );
    assert_eq!(written, "((#t) (#t 1) (#t 1 2) (#t 1 2 3 4 5) (#t) (#t a) (#t a b c) 501 (#t 7 7) (#f boom) #f (#t 1 2 3) #f)");
}

/// The operands are variables that the program assigns, so the optimizer cannot decide a comparison.
#[test]
fn a_comparison_takes_the_branch_that_the_full_tier_takes() {
    let program = "
        (define a 0) (define b 0)
        (define (branches)
          (list (if (= a b) 1 0) (if (< a b) 1 0) (if (<= a b) 1 0) (if (> a b) 1 0) (if (>= a b) 1 0) (if (eq? a b) 1 0)
                (if (= a 2) 1 0) (if (< a 2) 1 0) (if (<= a 2) 1 0) (if (> a 2) 1 0) (if (>= a 2) 1 0) (if (eq? a 2) 1 0)
                (if (not (< a b)) 1 0) (if (< a -32768) 1 0) (if (< a 32767) 1 0) (if (< a 32768) 1 0) (< a b) (>= a 2)))
        (define numbers (list 0 1 2 3 -5 2.0 2.5 -0.0 +nan.0 +inf.0 1/2 32767 32768 -32768 -32769 100000000000000000000))
        (map (lambda (x) (map (lambda (y) (set! a x) (set! b y) (branches)) numbers)) numbers)";
    assert!(on_both(program).contains("(1 0 1 0 1 1 "));
}

/// A call through a variable runs a procedure that calls nothing without a frame. Its raises, faults and wrong numbers of values reach the caller's guard, and
/// the values that the caller still needs survive.
#[test]
fn a_small_procedure_in_a_variable_raises_into_the_guard_of_its_caller() {
    let program = "
        (define f #f)
        (define (try g . given)
          (set! f g)
          (let ((before (list 'kept given)))
            (list (guard (e ((symbol? e) (list 'raised e before)) (#t (list (error-object-kind e) before))) (let ((made (f (car given)))) (list made before))) before)))
        (define (two g) (set! f g) (guard (e (#t (error-object-kind e))) (call-with-values (lambda () (f 1)) (lambda (a b) (list a b)))))
        (define (one g) (set! f g) (guard (e (#t (error-object-kind e))) (call-with-values (lambda () (f 1)) (lambda (a) (list a)))))
        (define (ignored g) (set! f g) (f 1) 'done)
        (list (try (lambda (x) (+ x 1)) 5) (try (lambda (x) (raise 'oops)) 5) (try (lambda (x) (car x)) 5) (try (lambda (x) (values x x)) 5) (try (lambda (x) (values)) 5)
              (try (lambda (x y) x) 5) (try (lambda (x . more) more) 5) (try 7 5) (try (case-lambda ((x) 'one) ((x y) 'two)) 5)
              (two (lambda (x) (values x 2))) (two (lambda (x) x)) (one (lambda (x) (values x 2))) (one (lambda (x) x)) (ignored (lambda (x) (values 1 2 3))) (ignored (lambda (x) (values))))";
    assert_eq!(
        on_both(program),
        "(((6 (kept (5))) (kept (5))) ((raised oops (kept (5))) (kept (5))) ((wrong-type (kept (5))) (kept (5))) ((value-count (kept (5))) (kept (5))) \
         ((value-count (kept (5))) (kept (5))) ((arity (kept (5))) (kept (5))) ((() (kept (5))) (kept (5))) ((not-procedure (kept (5))) (kept (5))) ((one (kept (5))) (kept (5))) \
         (1 2) arity arity (1) done done)"
    );
}

/// One call site sees procedures with and without a frame in turn, a continuation, and a procedure that captures the rest of the caller.
#[test]
fn a_call_site_takes_procedures_of_every_kind_in_turn() {
    let program = "
        (define seen '()) (define again #f) (define count 0)
        (define (note x) (set! seen (cons x seen)) x)
        (define small (lambda (x) (* x 2)))
        (define (large x) (note x) (+ x 1))
        (define (capture x) (call/cc (lambda (k) (set! again k) x)))
        (define (run kinds) (let loop ((left kinds) (sum 0)) (if (null? left) sum (loop (cdr left) (+ sum ((car left) (+ sum 1)))))))
        (list
          (let ((first (run (list small large small capture small large))))
            (set! count (+ count 1))
            (if (< count 4) (again count) (list first count (length seen))))
          (call/cc (lambda (k) (+ 1 (run (list small k large))))))";
    assert_eq!(on_both(program), "((144 4 5) 3)");
}

/// The count of spread arguments is not an error of the call after it.
#[test]
fn a_call_after_a_spread_one_runs_any_procedure() {
    let program = "
        (define f #f)
        (define (joined g parts) (set! f g) (let ((text (rg/intr/apply string-append parts))) (list (f text) text)))
        (define parts '(\"a\" \"b\" \"c\"))
        (list (joined (lambda (x) x) parts) (joined (case-lambda ((x) 'one) ((x y) 'two)) parts) (joined (lambda (x) (map string-length (list x x))) parts)
              (joined (lambda all (length all)) parts) (call/cc (lambda (k) (joined k parts))))";
    assert_eq!(on_both(program), "((\"abc\" \"abc\") (one \"abc\") ((3 3) \"abc\") (1 \"abc\") \"abc\")");
}

/// The callee collects while the values that its caller still needs are in no frame. `make` is assigned, so that no call of it is inlined.
#[test]
fn values_of_the_caller_survive_a_collection_in_a_small_procedure() {
    let program = "
        (define make #f) (set! make (lambda (n) (make-vector 60 n)))
        (define (check a b n) (and (equal? a (list n 'a)) (equal? b (string-append \"b\" (number->string n)))))
        (define (round n)
          (let* ((a (list n 'a)) (b (string-append \"b\" (number->string n))) (first (make n)) (c (vector a b)) (second (make (+ n 1))))
            (and (check a b n) (eq? (vector-ref c 0) a) (eqv? (vector-ref first 59) n) (eqv? (vector-ref second 0) (+ n 1)))))
        (let loop ((n 0)) (cond ((= n 20000) 'fine) ((round n) (loop (+ n 1))) (else n)))";
    assert_eq!(on_both(program), "fine");
}

/// The compiler does not see how many arguments a spread call has, so the runtime checks the number.
#[test]
fn a_spread_call_of_an_intrinsic_with_a_wrong_number_of_arguments_raises() {
    let program = "
        (define args #f)
        (define (try call given) (set! args given) (guard (e (#t (error-object-kind e))) (call)))
        (define (quotient-of) (rg/intr/apply quotient args)) (define (car-of) (rg/intr/apply car args))
        (define (upcase-of) (rg/intr/apply char-upcase args)) (define (table-of) (rg/intr/apply table args))
        (list (try quotient-of '(7 2)) (try quotient-of '(7)) (try quotient-of '(7 2 1)) (try quotient-of '()) (try car-of '((1))) (try car-of '((1) (2))) (try car-of '())
              (try upcase-of '(#\\a)) (try upcase-of '(#\\a #\\b)) (try table-of '(a)) (try quotient-of '(1 2 3 4 5 6 7 8 9 10)))";
    assert_eq!(on_both(program), "(3 arity arity arity 1 arity arity #\\A arity arity arity)");
}

#[test]
fn a_test_of_a_pair_or_the_empty_list_takes_the_right_branch() {
    let program = "
        (define v 0)
        (define (kinds) (list (if (null? v) 'null 'other) (if (pair? v) 'pair 'other) (if (not (pair? v)) 'other 'pair)))
        (map (lambda (x) (set! v x) (kinds)) (list '() '(1) 0 #f #nil \"text\" (vector)))";
    let expected = "((null other other) (other pair pair) (other other other) (other other other) (other other other) (other other other) \
                    (other other other))";
    assert_eq!(on_both(program), expected);
}

#[test]
fn a_failed_test_can_go_on_with_the_next_round_of_a_loop() {
    let program = "
        (define limit 0) (set! limit 1000)
        (define (count n sum) (if (>= n limit) sum (count (+ n 1) (+ sum n))))
        (define (search n) (if (> (* n n) limit) n (search (+ n 1))))
        (list (count 0 0) (search 0))";
    assert_eq!(on_both(program), "(499500 32)");
}

#[test]
fn a_comparison_of_something_else_names_the_procedure_that_failed() {
    for (test, blamed) in [("(< a 1)", "<"), ("(>= 1 a)", ">="), ("(= a 1)", "="), ("(> a b)", ">"), ("(<= b a)", "<=")] {
        let report = on_both(&format!("(define a 'x) (define b 5) (set! a 'y) (set! b 6) (if {test} 1 2)"));
        assert!(report.starts_with(&format!("error: {blamed}: wrong type of argument")), "{report}");
    }
}

/// The usual operands of the common operations take the small loop, and the others go through the big one. The variables are assigned, so the optimizer
/// knows none of the operands.
#[test]
fn common_operations_take_usual_and_unusual_operands() {
    let numbers = "
        (define x 0) (define y 0)
        (define (fixnum) (rg/intr fixnum? x))
        (define (results)
          (list (fixnum) (eq? x y) (= x y) (< x y) (<= x y) (> x y) (>= x y) (+ x y) (+ x 1) (- x y) (- x 1)))
        (define (branches)
          (list (if (rg/intr fixnum? x) 1 0) (if (eq? x y) 1 0) (if (eq? x 7) 1 0) (if (= x y) 1 0) (if (< x y) 1 0) (if (<= x y) 1 0) (if (> x y) 1 0)
                (if (>= x y) 1 0) (if (= x 7) 1 0) (if (< x 7) 1 0) (if (<= x 7) 1 0) (if (> x 7) 1 0) (if (>= x 7) 1 0)))
        (define operands (list 0 7 -7 7.0 7.5 4611686018427387903 -4611686018427387904 9223372036854775808 1/2))
        (map (lambda (a) (map (lambda (b) (set! x a) (set! y b) (list (results) (branches))) operands)) operands)";
    let objects = "
        (define x 0)
        (define (kinds) (list (null? x) (pair? x) (not x) (if (null? x) 1 0) (if (pair? x) 1 0) (if x 1 0) (if (not x) 1 0) (or x 'none) \"text\" 5))
        (define (parts) (list (guard (e (#t (error-object-message e))) (car x)) (guard (e (#t (error-object-message e))) (cdr x))
                              (guard (e (#t (error-object-message e))) (unbox x))))
        (map (lambda (value) (set! x value) (list (kinds) (parts))) (list '() '(1 . 2) #f #t #nil 0 \"text\" (vector 1) (box 3)))";
    let variables = "
        (define (later) soon)
        (define before (guard (e (#t (error-object-kind e))) (later)))
        (define soon 5)
        (define (counter) (let ((n 0)) (lambda () (set! n (+ n 1)) n)))
        (define count (counter)) (count) (count)
        (define named #f)
        (set! named (lambda (k) (letrec ((self (lambda (n) (if (= n k) (list self) (list n))))) self)))
        (define again (named 3))
        (list before (later) (count) (eq? again (car (again 3))) (again 4))";
    let fields = "
        (define t #f)
        (define (reads) (list (guard (e (#t (error-object-kind e))) t.a) (guard (e (#t (error-object-kind e))) (table-ref t 'a 'none))))
        (define grown {'b 1}) (table-set! grown 1 2) (table-set! grown 'a 3)
        (define frozen {'a 4 'b 5}) (table-freeze! frozen)
        (define emptied {'a 6 'b 7}) (table-delete! emptied 'a)
        (define tables (list {'a 1 'b 2} {'a 8 'b 9} {'b 3} {'b 4} {} grown frozen emptied {'a #f 'b #nil} 5))
        (map (lambda (table) (set! t table) (list (reads) (reads) (reads))) (append tables tables))";
    let calls = "
        (define f #f)
        (define (several) (values 1 2))
        (define (calls) (list (guard (e (#t (error-object-kind e))) (f 1)) (guard (e (#t (error-object-kind e))) (+ (f 1) 1))))
        (define (sum n total) (if (= n 0) total (sum (- n 1) (+ total n))))
        (define (deep n) (if (= n 0) 0 (+ 1 (deep (- n 1)))))
        (list (map (lambda (procedure) (set! f procedure) (list (calls) (calls)))
                   (list (lambda (a) a) (lambda (a) (list a)) (lambda (a b) a) (lambda all all) (lambda (a) (several)) car 5))
              (call-with-values several list) (sum 1000 0) (deep 2000))";
    for (program, expected) in [
        (numbers, "(((#t #t #t #f #t #f #t 0 1 0 -1) (1 1 0 1 0 1 0 1 0 1 1 0 0))"),
        (objects, "(((#t #f #f 1 0 1 0 () \"text\" 5) "),
        (variables, "(unbound 5 3 #t (4))"),
        (fields, "(((1 1) (1 1) (1 1)) ((8 8) (8 8) (8 8)) ((#nil none) (#nil none) (#nil none))"),
        (calls, "(((("),
    ] {
        let found = on_both(program);
        assert!(found.contains(expected), "{found}");
    }
}

/// A conditional jump reaches about 32,000 operations. A function that needs more skips a far jump with the opposite test.
#[test]
fn a_condition_can_skip_any_number_of_operations() {
    let steps = format!("(set! y (list {})) ", "x ".repeat(200)).repeat(200);
    let program = format!("(define x #f) (define y 0) (define (f) (if x (begin {steps} (length y)) 'skipped)) (list (f) (begin (set! x 1) (f)) (begin (set! x #f) (f)))");
    assert_eq!(on_both(&program), "(skipped 200 skipped)");
}

/// Each site remembers where the last table had its key.
#[test]
fn a_field_site_follows_the_table_that_it_meets() {
    let program = "
        (define (name-of t) (table-ref t 'name 'none))
        (define (rename! t name) (table-set! t 'name name))
        (define first {'name 1 'id 2})
        (define second {'id 3 'kind 4 'name 5})
        (define bare {'id 6})
        (define numbered (make-table))
        (table-set! numbered 10 'ten) (table-set! numbered 'name 7)
        (define all (list first second bare numbered))
        (define (names) (map name-of all))
        (define before (list (names) (names) (map (lambda (t) (list (name-of t) (name-of t) (name-of t))) all)))
        (for-each (lambda (t) (rename! t 'a) (rename! t 'b)) all)
        (define renamed (names))
        (for-each (lambda (t) (table-delete! t 'name)) all)
        (define deleted (names))
        (for-each (lambda (t) (rename! t 'c)) all)
        (list before renamed deleted (names) (map table-length all))";
    let expected = "(((1 5 none 7) (1 5 none 7) ((1 1 1) (5 5 5) (none none none) (7 7 7))) (b b b b) (none none none none) (c c c c) (2 3 2 2))";
    assert_eq!(on_both(program), expected);
}

/// `look` is assigned, so each of its reads is one site that meets every kind of table.
#[test]
fn a_key_is_looked_up_in_the_meta_table_of_any_table() {
    let program = "
        (define-table-type typed (x) #:meta {'who 'typed})
        (define key 'who)
        (define look #f)
        (set! look (lambda (t) (list (table-meta-ref t 'who) (table-meta-ref t 'who 'default) (table-meta-ref t key) (table-meta-ref t key 'default))))
        (define (with t meta) (table-set-meta! t meta) t)
        ; Tables with one shape and many meta tables: the later ones keep theirs in a field of their own.
        (define many (map (lambda (n) (with {'a 1} (table 'who n))) '(0 1 2 3 4 5 6 7 8 9 10 11)))
        (define grown (with {'a 1} {'who 'grown}))
        (table-set! grown \"no symbol\" 1)
        (define plain-grown {'a 1})
        (table-set! plain-grown 5 1)
        (define filled (make-table 40))
        (table-set! filled 7 7)
        (define changing {'who 'before})
        (define changed (with {'a 1} changing))
        (define first (look changed))
        (table-set! changing 'who 'after)
        (list (look {'a 1}) (look {}) (look (with {'a 1} {'other 1})) (look (with {'a 1} {'who 'shaped})) (look (table-freeze! (with {'a 1} {'who 'frozen})))
              (look (table-freeze! (with {'a 1 'b 2} {'who 'read-only}) 'a)) (look (typed 1)) (look (table-freeze! (typed 1))) (look grown) (look plain-grown)
              (look (with filled {'who 'filled})) (look (table-copy grown)) (map (lambda (t) (car (look t))) many) first (look changed)
              ; Only the meta table itself counts, not the one of the meta table.
              (look (with {'a 1} (with {'b 1} {'who 'far}))))";
    let absent = "(#nil default #nil default)";
    let mut expected = vec![absent.to_string(), absent.to_string(), absent.to_string()];
    for found in ["shaped", "frozen", "read-only", "typed", "typed", "grown"] {
        expected.push(format!("({found} {found} {found} {found})"));
    }
    expected.push(absent.to_string());
    for found in ["filled", "grown"] {
        expected.push(format!("({found} {found} {found} {found})"));
    }
    expected.push("(0 1 2 3 4 5 6 7 8 9 10 11)".to_string());
    for found in ["before", "after"] {
        expected.push(format!("({found} {found} {found} {found})"));
    }
    expected.push(absent.to_string());
    assert_eq!(on_both(program), format!("({})", expected.join(" ")));
    for wrong in ["5", "\"text\"", "'()", "#f"] {
        let report = on_both(&format!("(define v #f) (set! v {wrong}) (table-meta-ref v 'who 1)"));
        assert!(report.starts_with("error: table-meta: wrong type"), "{report}");
    }
}

/// Each site first learns tables that grew past their compact form, then meets tables that differ from them in one way. The first eight meta tables of a
/// shape are part of the shape, and a table that gets a later one grows.
#[test]
fn a_site_that_knows_a_grown_table_reads_and_writes_the_right_field() {
    let program = "
        (define read #f) (define absent #f) (define write #f)
        (set! read (lambda (t) (table-ref t 'b 'none)))
        (set! absent (lambda (t) (table-ref t 'z 'none)))
        (set! write (lambda (t v) (table-set! t 'b v)))
        (define (with t meta) (table-set-meta! t meta) t)
        (define many (map (lambda (n) (with {'a n 'b (* n 10)} (table 'who n))) '(0 1 2 3 4 5 6 7 8 9 10 11)))
        (define (all) (map (lambda (t) (list (read t) (absent t))) many))
        (define first (all))
        (for-each (lambda (round) (for-each (lambda (t) (write t (+ (read t) 1)) (read t) (absent t)) many)) '(1 2 3 4 5 6 7 8 9 10))
        (define late (list-ref many 11))
        (define (settle) (for-each (lambda (n) (read late) (absent late) (write late 5)) '(1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16)))
        (settle)
        (define with-z (with {'a 1 'b 2} (table 'who 'z))) (table-set! with-z 'z 3)
        (define keyed (with {'a 1 'b 2} (table 'who 'keyed))) (table-set! keyed 7 8)
        (define gone (with {'a 1 'b 2} (table 'who 'gone))) (table-delete! gone 'b)
        (define frozen (table-freeze! (with {'a 1 'b 2} (table 'who 'frozen))))
        (define (try t) (settle) (guard (e (#t (error-object-kind e))) (write t 99) 'wrote))
        (list first (all)
              (map (lambda (t) (settle) (list (read t) (absent t))) (list with-z keyed gone frozen {'b 4} {'a 1 'b 2}))
              (map try (list with-z keyed gone frozen)) (map read (list with-z keyed gone frozen late)))";
    let row = |step: i64| (0..12).map(|n| format!("({} none)", n * 10 + step)).collect::<Vec<_>>().join(" ");
    let settled = row(10).replace("(120 none)", "(5 none)");
    let expected = format!(
        "(({}) ({settled}) ((2 3) (2 none) (none none) (2 none) (4 none) (2 none)) (wrote wrote wrote immutable) (99 99 99 2 5))",
        row(0)
    );
    assert_eq!(on_both(program), expected);
}

/// A site first learns which shape an ordinary table gets when it adds a key. Then it meets tables that must not get that shape, or not in that way.
#[test]
fn a_site_that_knows_which_shape_a_new_key_leads_to_adds_it_only_to_tables_of_the_shape_before() {
    let program = "
        (define add #f)
        (set! add (lambda (t v) (table-set! t 'b v)))
        (define (entries t) (vector->list (table->vector t)))
        (define (settle) (for-each (lambda (n) (add {'a 1} n) (let ((t {})) (table-set! t 'a 0) (add t n))) '(1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16)))
        (define (grown) (let ((t {})) (table-set! t 'a 1) t))
        (define (try t) (settle) (let ((what (guard (e (#t (error-object-kind e))) (add t 7) 'added))) (list what (entries t) (table-length t))))
        (define-table-type kind (a b))
        (define-table-type open (a (b #:mutable)))
        (define mapped (grown)) (table-set! mapped 5 6)
        (define gone (grown)) (table-set! gone 'b 3) (table-delete! gone 'b)
        (define first-gone (grown)) (table-delete! first-gone 'a)
        (define other {}) (table-set! other 'z 1)
        (define locked (grown)) (table-freeze! locked 'a)
        (define with-meta (grown)) (table-set-meta! with-meta {'who 1})
        (define strict (table-strict! (grown)))
        (define results (map try (list (grown) mapped gone first-gone other locked with-meta strict (table-seal! (grown)) (table-freeze! (grown)) (kind 1 2) (open 1 2) {})))
        (list results
              (guard (e (#t (error-object-kind e))) (table-set! locked 'a 9))
              (guard (e (#t (error-object-kind e))) (table-ref strict 'missing))
              (table-ref (table-meta with-meta) 'who))";
    let results = "((added (a 1 b 7) 2) (added (a 1 5 6 b 7) 3) (added (a 1 b 7) 2) (added (b 7) 1) (added (z 1 b 7) 2) (added (a 1 b 7) 2) \
        (added (a 1 b 7) 2) (added (a 1 b 7) 2) (no-field (a 1) 1) (immutable (a 1) 1) (immutable (a 1 b 2) 2) (added (a 1 b 7) 2) (added (b 7) 1))";
    assert_eq!(on_both(program), format!("({results} immutable no-field 1)"));
}

/// The first four fields go into an entries array that the site allocates, and later ones into arrays that the runtime makes.
#[test]
fn objects_built_field_by_field_keep_every_field_while_others_are_made() {
    let program = "
        (define class {'who 'class})
        (define build #f)
        (set! build (lambda (n) (let ((t {}))
            (table-set-meta! t class)
            (table-set! t 'a (list n)) (table-set! t 'b (vector n)) (table-set! t 'c n) (table-set! t 'd (list n n)) (table-set! t 'e (list 'e n)) (table-set! t 'f n)
            t)))
        (define (right? t n)
            (and (equal? (table-ref t 'a) (list n)) (equal? (table-ref t 'b) (vector n)) (eqv? (table-ref t 'c) n) (equal? (table-ref t 'd) (list n n))
                 (equal? (table-ref t 'e) (list 'e n)) (eqv? (table-ref t 'f) n) (eqv? (table-length t) 6) (eq? (table-meta t) class)))
        (define kept (make-vector 50 #f))
        (define (fill n) (if (< n 3000) (begin (vector-set! kept (modulo n 50) (cons n (build n))) (fill (+ n 1))) #t))
        (fill 0)
        (define (check n) (if (< n 50) (and (right? (cdr (vector-ref kept n)) (car (vector-ref kept n))) (check (+ n 1))) #t))
        (check 0)";
    assert_eq!(on_both(program), "#t");
}

/// The tables survive collections before they get a field, a first field or a meta table that nothing else refers to. The site learns each shape from a
/// table that is garbage right after, so only the old tables keep the shape.
///
/// The tables lie apart from their entries and at uneven distances, the values are large, and garbage surrounds the shapes. Otherwise the write barrier of
/// one store covers for another one nearby, or a live neighbor keeps the memory of a lost object.
#[test]
fn old_tables_keep_the_new_objects_that_a_site_gives_them() {
    let program = "
        (define (churn n) (if (> n 0) (begin (make-vector 500 n) (churn (- n 1))) #t))
        (define count 1000)
        (define (tables make) (let ((all (make-vector count #f))) (let loop ((n 0)) (if (< n count) (begin (vector-set! all n (make n)) (loop (+ n 1))) all))))
        (define (each all f) (let loop ((n 0)) (if (< n count) (begin (f (vector-ref all n) n) (loop (+ n 1))) #t)))
        (define (every all right?) (let loop ((n 0)) (if (< n count) (and (right? (vector-ref all n) n) (loop (+ n 1))) #t)))
        (define (fresh) (let ((t {})) (table-set! t 'a 1) t))
        (define add #f) (set! add (lambda (t v) (table-set! t 'b v)))
        (define start #f) (set! start (lambda (t v) (table-set! t 'first v)))
        (define set #f) (set! set (lambda (t m) (table-set-meta! t m)))
        (define filled (tables (lambda (n) {})))
        (define junk #f)
        (define empty (tables (lambda (n) (set! junk (list n)) {})))
        (churn 10)
        (each filled (lambda (t n) (table-set! t 'a 1)))
        (define plain (tables (lambda (n) (fresh))))
        (churn 3000)
        (add (fresh) 0) (start {} 0) (churn 10)
        (each filled (lambda (t n) (add t (list n 'b))))
        (each empty (lambda (t n) (start t (make-vector 40 n))))
        (each plain (lambda (t n) (set t (let ((m {})) (table-set! m 'who (list n 'meta)) m))))
        (churn 3000)
        (each (tables (lambda (n) (list n n))) (lambda (item n) (list item)))
        (list (every filled (lambda (t n) (and (equal? (table-ref t 'b) (list n 'b)) (eqv? (table-ref t 'a) 1) (eqv? (table-length t) 2))))
              (every empty (lambda (t n) (and (equal? (table-ref t 'first) (make-vector 40 n)) (eqv? (table-length t) 1))))
              (every plain (lambda (t n) (equal? (table-ref (table-meta t) 'who) (list n 'meta)))))";
    assert_eq!(on_both(program), "(#t #t #t)");
}

/// Each round has its own few tables, which are old when they get the field. If one of them got it from the runtime, that write alone would keep the shape
/// for all of them, so there are many rounds.
#[test]
fn a_shape_that_only_old_tables_have_stays() {
    let program = "
        (define (churn n) (if (> n 0) (begin (make-vector 500 n) (churn (- n 1))) #t))
        (define (fresh) (let ((t {})) (table-set! t 'a 1) t))
        (define add #f) (set! add (lambda (t v) (table-set! t 'b v)))
        (define (round n)
          (let ((one (fresh)) (two (fresh)) (three (fresh)))
            (churn 700)
            (add (fresh) 0)
            (churn 1)
            (add one n) (add two n) (add three n)
            (churn 700)
            (let ((others (list {'a 1 'c 2} {'a 1 'd 2} {'a 1 'e 2})))
              (and (equal? (map (lambda (t) (vector->list (table->vector t))) (list one two three)) (list (list 'a 1 'b n) (list 'a 1 'b n) (list 'a 1 'b n)))
                   (eqv? (length others) 3)))))
        (let loop ((n 0)) (if (< n 40) (and (round n) (loop (+ n 1))) #t))";
    assert_eq!(on_both(program), "#t");
}

/// The shape that the site knows is garbage after each round, and shapes with other keys take its memory.
#[test]
fn a_site_forgets_the_shape_that_a_new_key_led_to_once_it_is_gone() {
    let program = "
        (define (churn n) (if (> n 0) (begin (make-vector 500 n) (churn (- n 1))) #t))
        (define (fresh) (let ((t {})) (table-set! t 'a 1) t))
        (define add #f) (set! add (lambda (t v) (table-set! t 'b v)))
        (define (other n) (let ((t (fresh))) (table-set! t (string->symbol (string-append \"other-\" (number->string n))) n) t))
        (define (round n)
          (add (fresh) n) (add (fresh) n)
          (churn 700)
          (let* ((others (list (other (* n 4)) (other (+ (* n 4) 1)) (other (+ (* n 4) 2)) (other (+ (* n 4) 3)))) (t (fresh)))
            (add t n)
            (and (equal? (vector->list (table->vector t)) (list 'a 1 'b n)) (eqv? (length others) 4))))
        (let loop ((n 0)) (if (< n 40) (and (round n) (loop (+ n 1))) #t))";
    assert_eq!(on_both(program), "#t");
}

/// The key is not the last one of the shape that the site knows, and the table has the shape before that one.
#[test]
fn a_site_that_overwrites_a_key_adds_no_other_key_to_a_table_that_has_fewer() {
    let program = "
        (define write #f) (set! write (lambda (t v) (table-set! t 'a v)))
        (define (settle) (for-each (lambda (n) (let ((t {})) (table-set! t 'a 0) (table-set! t 'b 0) (write t n))) '(1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20)))
        (define (try t) (settle) (write t 7) (list (table-length t) (vector->list (table->vector t)) (table-has? t 'b)))
        (list (try (let ((t {})) (table-set! t 'a 0) t)) (try {}) (try (let ((t {})) (table-set! t 'a 0) (table-set! t 'b 1) (table-set! t 'c 2) t)))";
    assert_eq!(on_both(program), "((1 (a 7) #f) (1 (a 7) #f) (3 (a 7 b 1 c 2) #t))");
}

#[test]
fn a_meta_table_is_set_on_every_kind_of_table_that_can_have_one() {
    let program = "
        (define set #f)
        (set! set (lambda (t meta) (table-set-meta! t meta)))
        (define (try t meta) (guard (e (#t (error-object-kind e))) (set t meta) (let ((now (table-meta t))) (if now (table-ref now 'who) now))))
        (define-table-type kind (a))
        (define plain {}) (table-set! plain 'a 1)
        (define mapped {}) (table-set! mapped 5 6)
        (define mapped-strict {}) (table-set! mapped-strict 5 6) (table-strict! mapped-strict)
        (define mapped-frozen {}) (table-set! mapped-frozen 5 6) (table-freeze! mapped-frozen)
        (define frozen {}) (table-set! frozen 'a 1) (table-freeze! frozen)
        (define strict {}) (table-set! strict 'a 1) (table-strict! strict)
        (define locked {}) (table-set! locked 'a 1) (table-freeze! locked 'a)
        (define all (list plain mapped mapped-strict mapped-frozen frozen strict locked {} {'a 1} (kind 1) 5 '(1)))
        (define (each meta) (map (lambda (t) (try t meta)) all))
        (list (each {'who 'record}) (each (let ((m {})) (table-set! m 'who 'table) m)) (each 5) (map (lambda (t) (guard (e (#t 'none)) (table-ref (table-meta t) 'who))) (list plain mapped strict locked)))";
    let row = |name: &str| format!("({name} {name} {name} immutable immutable {name} {name} {name} {name} immutable wrong-type wrong-type)");
    let refused = "(wrong-type wrong-type wrong-type wrong-type wrong-type wrong-type wrong-type wrong-type wrong-type wrong-type wrong-type wrong-type)";
    assert_eq!(on_both(program), format!("({} {} {refused} (table table table table))", row("record"), row("table")));
}

/// `(make-table)` and `{}` make a new table each time they run, which starts without a meta table and takes any key.
#[test]
fn empty_tables_are_new_each_time() {
    let program = "
        (define make #f) (define literal #f)
        (set! make (lambda () (make-table)))
        (set! literal (lambda () {}))
        (define (use t) (table-set! t 'a 1) (table-set! t 5 2) (table-set! t \"text\" 3) (list (table-length t) (table-ref t 5) (table-ref t \"text\") (table-meta t)))
        (list (eq? (make) (make)) (eq? (literal) (literal)) (use (make)) (use (literal)) (table-length (make)) (table-length (literal))
              (table-frozen? (table-freeze! {})) (table-length (table-copy {})) (let ((t (table-seal! {}))) (guard (e (#t (error-object-kind e))) (table-set! t 'a 1))))";
    assert_eq!(on_both(program), "(#f #f (3 2 3 #f) (3 2 3 #f) 0 0 #t 0 no-field)");
}

#[test]
fn a_frozen_table_refuses_a_write_at_a_site_that_knows_its_shape() {
    let program = "
        (define (rename! t name) (table-set! t 'name name))
        (define open {'name 1})
        (define frozen (table-freeze! {'name 2}))
        (rename! open 3) (rename! open 4)
        (define refused (guard (e (#t (error-object-kind e))) (rename! frozen 5) 'written))
        (list refused (table-ref open 'name) (table-ref frozen 'name))";
    assert_eq!(on_both(program), "(immutable 4 2)");
}

/// Every site first remembers that a table has no `value`. That table dies with its shape, and the shape of the site's next table, which
/// has one, can get the same address.
#[test]
fn sites_that_remember_an_absent_key_forget_dead_shapes() {
    let sites = "(lambda (t) (table-ref t 'value 'none)) ".repeat(100);
    let program = format!("
        (define sites (list {sites}))
        (define next 0)
        (define (fresh!) (set! next (+ next 1)) (string->symbol (number->string next)))
        (define (table-without) (let ((t (make-table))) (table-set! t (fresh!) 1) (table-set! t (fresh!) 1) t))
        (define (table-with) (let ((t (make-table))) (table-set! t (fresh!) 1) (table-set! t 'value 'found) t))
        (define (garbage n) (if (> n 0) (begin (make-vector 100 n) (garbage (- n 1)))))
        (define (count-wrong make expected)
          (let loop ((left sites) (wrong 0))
            (if (null? left) wrong (loop (cdr left) (if (eq? ((car left) (make)) expected) wrong (+ wrong 1))))))
        (define (go n wrong)
          (if (= n 0)
              wrong
              (let ((absent (count-wrong table-without 'none)))
                (garbage 3000)
                (let ((present (count-wrong table-with 'found)))
                  (garbage 3000)
                  (go (- n 1) (+ wrong absent present))))))
        (go 20 0)");
    assert_eq!(written(&mut lite_arena(1 << 23), "main", &program, &LITE), "0");
}

/// The tables die with their shapes, and the garbage between the rounds makes room for new shapes at the same addresses.
#[test]
fn a_site_forgets_a_shape_that_a_collection_freed() {
    let program = "
        (define (value-of t) (table-ref t 'value 'none))
        (define (garbage n) (if (> n 0) (begin (make-vector 100 n) (garbage (- n 1)))))
        (define (round n)
          (let ((t (make-table)))
            (table-set! t (string->symbol (number->string n)) 'wrong)
            (if (even? n) (table-set! t 'value n))
            (value-of t)
            (value-of t)))
        (define (go n wrong)
          (if (= n 600)
              wrong
              (let ((found (round n)))
                (garbage 200)
                (go (+ n 1) (if (eqv? found (if (even? n) n 'none)) wrong (+ wrong 1))))))
        (go 0 0)";
    assert_eq!(written(&mut lite_arena(1 << 23), "main", program, &LITE), "0");
}

#[test]
fn an_import_that_its_module_assigns_is_read_anew() {
    let mut repl = lite_arena(1 << 24);
    written(&mut repl, "counter", "(provide other count bump!) (define other 'other) (define count 0) (define (bump!) (set! count (+ count 1)) (set! other 'changed))", &LITE);
    let program = "(require counter) (define before (list other count)) (bump!) (bump!) (list before other count)";
    assert_eq!(written(&mut repl, "main", program, &LITE), "((other 0) changed 2)");
}

/// The stack grows many times and collections run while the calls are open.
#[test]
fn deep_calls_survive_collections_and_a_growing_stack() {
    let program = "
        (define (build n) (if (= n 0) '() (let ((item (vector n (number->string n)))) (cons item (build (- n 1))))))
        (define (check items n)
          (cond ((null? items) n)
                ((equal? (vector-ref (car items) 1) (number->string (vector-ref (car items) 0))) (check (cdr items) (+ n 1)))
                (else 'broken)))
        (list (check (build 20000) 0) (check (build 20000) 0) (check (build 20000) 0))";
    assert_eq!(written(&mut lite_arena(1 << 23), "main", program, &LITE), "(20000 20000 20000)");
}

#[test]
fn calls_with_every_kind_of_parameters_agree() {
    let program = "
        (define (fixed a b) (list a b))
        (define (rest a . more) (list a more))
        (define clauses (case-lambda ((a) (list 'one a)) ((a b) (list 'two a b)) ((a . more) (list 'many a more))))
        (define (attempt f . args) (guard (e (#t (error-object-kind e))) (apply f args)))
        (list (attempt fixed 1 2) (attempt fixed 1) (attempt fixed 1 2 3) (attempt rest 1) (attempt rest 1 2 3) (attempt rest)
              (attempt clauses 1) (attempt clauses 1 2) (attempt clauses 1 2 3) (attempt clauses) (attempt 5 1))";
    let expected = "((1 2) arity arity (1 ()) (1 (2 3)) arity (one 1) (two 1 2) (many 1 (2 3)) arity not-procedure)";
    assert_eq!(on_both(program), expected);
}

#[test]
fn an_endless_loop_runs_out_of_fuel() {
    let mut repl = lite_arena(1 << 24);
    let implicit: Vec<&Root> = repl.prelude.iter().collect();
    for text in ["(let loop () (loop))", "(define (f n) (f (+ n 1))) (f 0)", "(define (f n) (if (< n 0) n (f (+ n 1)))) (f 0)"] {
        match repl.runtime.load_source_with("main", &[("main", text)], &repl.libraries, &implicit, 3_000_000, &LITE) {
            Err(fault) => assert_eq!(fault, Fault::OutOfFuel, "{text}"),
            Ok(_) => panic!("{text} ended"),
        }
    }
}

/// Runs each of `programs` as a module of its own on both tiers, which must agree, and returns what they wrote.
pub(super) fn each_on_both(programs: &[&str]) -> Vec<String> {
    let (mut on_lite, mut on_full) = (lite_arena(1 << 24), arena());
    let mut results = Vec::new();
    for (index, text) in programs.iter().enumerate() {
        let name = format!("main{index}");
        let lite = written(&mut on_lite, &name, text, &LITE);
        let full = written(&mut on_full, &name, text, &CompilerOptions::DEFAULT);
        assert_eq!(lite, full, "{text}");
        results.push(lite);
    }
    results
}

#[test]
fn coroutines_pass_any_number_of_values_both_ways() {
    let results = each_on_both(&[
        "(define co (make-coroutine (lambda (a b) (list a b (co/yield (+ a b)) (co/yield 'second)))))
         (let* ((x (co/resume co 1 2)) (y (co/resume co 'to-first)) (z (co/resume co 'to-second))) (list x y z (co/status co)))",
        "(define (iota n) (let loop ((n (- n 1)) (all '())) (if (< n 0) all (loop (- n 1) (cons n all)))))
         (define (gives n) (apply values (iota n)))
         (define co (make-coroutine (lambda all
           (let loop ((got all)) (loop (call-with-values (lambda () (call-with-values (lambda () (gives (length got))) co/yield)) list))))))
         (map (lambda (n) (call-with-values (lambda () (apply co/resume co (iota n))) list)) '(0 1 2 3 40 300 0 1))",
        "(define (iota n) (let loop ((n (- n 1)) (all '())) (if (< n 0) all (loop (- n 1) (cons n all)))))
         (define co (make-coroutine (lambda () (apply values (iota 100)))))
         (call-with-values (lambda () (co/resume co)) +)",
        "(define co (make-coroutine (lambda (x) (co/yield 1 2) (co/yield 1) 5)))
         (list (guard (e (#t (error-object-kind e))) (+ 1 (co/resume co 0))) (co/status co)
               (guard (e (#t (error-object-kind e))) (let-values (((a b) (co/resume co))) a)) (co/status co) (co/resume co) (co/status co))",
        "(define co (make-coroutine (lambda () (guard (e (#t (list 'inside (error-object-kind e)))) (+ 1 (co/yield 1))))))
         (co/resume co) (co/resume co 1 2)",
        "(define co (make-coroutine (lambda () (values 1 2)))) (guard (e (#t (list (error-object-kind e) (co/status co)))) (+ 1 (co/resume co)))",
        "(define co (make-coroutine (lambda () (begin (co/yield 1 2 3) (co/yield) 'end)))) (begin (co/resume co) (co/resume co 7 8 9) (co/resume co))",
    ]);
    assert_eq!(results[0], "(3 second (1 2 to-first to-second) dead)");
    assert_eq!(results[3], "(value-count suspended arity suspended 5 dead)");
    assert_eq!(results[4], "(inside value-count)");
}

/// The marks and winders of each program change while the others are away.
#[test]
fn every_program_keeps_its_marks_and_winders_while_it_is_away() {
    let marks = "
        (define (who) (mark-value 'who 'none))
        (define (body name)
          (lambda (x)
            (let loop ((x x) (n 0))
              (let* ((plain (co/yield (list (who) x)))
                     (marked (call-with-mark 'who (list name n) (lambda () (let ((got (co/yield (list (who) plain)))) (list got (who)))))))
                (loop (list marked (who)) (+ n 1))))))
        (define a (make-coroutine (body 'a))) (define b (make-coroutine (body 'b)))
        (define (both x) (let* ((first (co/resume a x)) (between (who)) (second (co/resume b x))) (list first between second (who))))
        (define (round n)
          (let* ((outside (both n)) (inside (call-with-mark 'who (list 'main n) (lambda () (let ((got (both n))) (list got (who)))))))
            (list outside inside (who))))
        (let* ((first (round 1)) (second (round 2)) (third (round 3))) (list first second third))";
    let result = on_both(marks);
    assert!(result.contains("((((a 0) 1) (main 1) ((b 0) 1) (main 1)) (main 1)) none)"), "{result}");

    let winders = "
        (define log '())
        (define (note! x) (set! log (cons x log)))
        (define (wound name thunk) (dynamic-wind (lambda () (note! (list name 'in))) thunk (lambda () (note! (list name 'out)))))
        (define (body name)
          (lambda (x)
            (let loop ((n 0))
              (co/yield n)
              (call/ec (lambda (leave) (wound (list name n) (lambda () (if (co/yield n) (leave 'early)) (co/yield 'late)))))
              (loop (+ n 1)))))
        (define a (make-coroutine (body 'a))) (define b (make-coroutine (body 'b)))
        (define (round n)
          (co/resume a #f) (co/resume b #f)
          (call/ec (lambda (leave) (wound (list 'main n) (lambda () (note! (list (co/resume a #f) (co/resume b #t))) (if (odd? n) (leave n)) (co/resume a #t)))))
          (co/resume b #t))
        (let loop ((n 0)) (if (< n 6) (begin (round n) (loop (+ n 1)))))
        (reverse log)";
    let result = on_both(winders);
    assert!(result.contains("((main 0) in)") && result.contains("((b 0) out)") && result.contains("((main 5) out)"), "{result}");
}

#[test]
fn a_coroutine_that_cannot_go_on_raises_in_its_resumer() {
    let results = each_on_both(&[
        "(define (kind thunk) (guard (e (#t (if (error-object? e) (error-object-kind e) e))) (thunk)))
         (define dead (make-coroutine (lambda () 1))) (co/resume dead)
         (define failed (make-coroutine (lambda () (raise 'boom))))
         (define own #f) (set! own (make-coroutine (lambda () (co/resume own))))
         (define outer #f) (define inner (make-coroutine (lambda () (co/resume outer))))
         (set! outer (make-coroutine (lambda () (co/resume inner))))
         (list (kind (lambda () (co/resume dead))) (kind (lambda () (co/resume failed))) (kind (lambda () (co/resume failed)))
               (kind (lambda () (co/resume own))) (kind (lambda () (co/resume outer))) (kind (lambda () (co/resume 5)))
               (kind (lambda () (co/yield 1))) (kind (lambda () (co/resume (co/running)))) (map co/status (list dead failed own outer inner))
               (kind (lambda () (co/status 5))) (kind (lambda () (co/resume (make-coroutine 5) 1 2))) (kind (lambda () (co/resume (make-coroutine car)))))",
        "(co/resume (make-coroutine (lambda () (car 5))))",
        "(define (f n) (if (= n 0) (raise 'deep) (+ 1 (f (- n 1)))))
         (define (nest n) (if (= n 0) (f 50) (+ 1 (co/resume (make-coroutine (lambda () (nest (- n 1))))))))
         (guard (e (#t (list 'caught e))) (nest 200))",
        "(define (nest n) (if (= n 0) (raise 'deep) (co/resume (make-coroutine (lambda () (guard (e ((number? e) 'no)) (nest (- n 1))))))))
         (list (call-with-values (lambda () (co/try-resume (make-coroutine (lambda () (nest 20))))) list)
               (call-with-values (lambda () (co/try-resume (make-coroutine (lambda (x) (values x 2 3))) 1)) list))",
    ]);
    assert_eq!(
        results[0],
        "(not-pending boom not-pending not-pending not-pending wrong-type no-coroutine not-pending (dead error error error error) wrong-type \
         wrong-type arity)"
    );
    assert_eq!(results[2], "(caught deep)");
}

#[test]
fn a_raise_enters_a_coroutine_where_it_yielded() {
    let results = each_on_both(&[
        "(define co (make-coroutine (lambda () (let loop ((n 0)) (loop (guard (e (#t (co/yield (list 'caught e n)) (+ n 1))) (co/yield n) n))))))
         (list (co/resume co) (co/resume-error co 'a) (co/resume co) (co/resume co) (co/resume-error co 'b))",
        "(define co (make-coroutine (lambda () (co/yield 1) 2))) (co/resume co)
         (list (guard (e (#t (list 'out e))) (co/resume-error co 'x)) (co/status co))",
        "(define ran #f) (define co (make-coroutine (lambda () (set! ran #t))))
         (list (guard (e (#t (list 'out e))) (co/resume-error co 'x)) (co/status co) ran)",
        "(define (kind thunk) (guard (e (#t (error-object-kind e))) (thunk)))
         (define co (make-coroutine (lambda () 1))) (co/resume co)
         (list (kind (lambda () (co/resume-error co 1))) (kind (lambda () (co/resume-error 'no 1))))",
    ]);
    assert_eq!(results[0], "(0 (caught a 0) 1 1 (caught b 1))");
    assert_eq!(results[1], "((out x) error)");
    assert_eq!(results[2], "((out x) error #f)");
}

#[test]
fn coroutines_close_and_start_again() {
    each_on_both(&[
        "(define (body) (co/yield 1) (co/yield 2) 3) (define co (make-coroutine body)) (co/resume co)
         (let* ((closed (co/close co)) (status (co/status co)) (same (eq? co (co/reset co (lambda (x) (co/yield (* x 2)) 'again)))))
           (list closed status same (co/status co) (co/resume co 21) (co/resume co) (co/status co) (co/close co)))",
        "(define (kind thunk) (guard (e (#t (error-object-kind e))) (thunk)))
         (define co (make-coroutine (lambda () (kind (lambda () (co/close (co/running)))))))
         (list (co/resume co) (kind (lambda () (co/close 5))) (kind (lambda () (co/reset co 5))) (kind (lambda () (co/close (co/running))))
               (co/status (co/running)))",
        "(define co (make-coroutine (lambda () 1)))
         (let loop ((n 0) (sum 0)) (if (= n 5000) sum (begin (co/reset co (lambda (x) (co/yield x) 'never)) (loop (+ n 1) (+ sum (co/resume co n))))))",
    ]);
}

#[test]
fn finalizers_run_when_their_coroutine_ends() {
    let results = each_on_both(&[
        "(define log '()) (define (note name) (lambda args (set! log (cons (cons name args) log))))
         (define (ended body . first) (let ((co (make-coroutine body))) (co/finally co (note 'a)) (co/finally co (note 'b)) co))
         (define one (ended (lambda () 1))) (define many (ended (lambda () (values 1 2 3)))) (define none (ended (lambda () (values))))
         (define failed (ended (lambda () (raise 'boom)))) (define closed (ended (lambda () 1))) (define reset (ended (lambda () (co/yield 5))))
         (co/resume reset)
         (let* ((one (co/resume one)) (many (call-with-values (lambda () (co/resume many)) list)) (none (call-with-values (lambda () (co/resume none)) list))
                (failed (guard (e (#t (list 'raised e))) (co/resume failed))) (closed (co/close closed)) (same (eq? reset (co/reset reset (lambda () 'new)))))
           (list one many none failed closed same (co/resume reset) (reverse log)))",
        "(define log '()) (define co (make-coroutine (lambda () 'done)))
         (co/finally co (lambda args (set! log (cons 'first log)))) (co/finally co (lambda args (raise 'finalizer)))
         (list (guard (e (#t (list 'raised e))) (co/resume co)) log (co/status co))",
        "(define co (make-coroutine (lambda () (values 1 2)))) (co/finally co (lambda args (apply co/yield args)))
         (define outer (make-coroutine (lambda () (call-with-values (lambda () (co/resume co)) list))))
         (let ((yielded (call-with-values (lambda () (co/resume outer)) list))) (list yielded (co/resume outer 'back) (co/status outer)))",
        "(define co (make-coroutine (lambda () (raise 'body)))) (co/finally co (lambda () 'no-parameters))
         (guard (e (#t (if (error-object? e) (error-object-kind e) e))) (co/resume co))",
        "(define co (make-coroutine (lambda () (values 1 2)))) (co/finally co (lambda args 0))
         (guard (e (#t (error-object-kind e))) (+ 1 (co/resume co)))",
        "(define (kind thunk) (guard (e (#t (error-object-kind e))) (thunk))) (define co (make-coroutine (lambda () 1)))
         (list (kind (lambda () (co/finally co 5))) (kind (lambda () (co/finally 5 car))) (kind (lambda () (co/finally (co/running) car)))
               (begin (co/resume co) (kind (lambda () (co/finally co car)))))",
        "(define (iota n) (let loop ((n (- n 1)) (all '())) (if (< n 0) all (loop (- n 1) (cons n all)))))
         (define count 0) (define co (make-coroutine (lambda () (apply values (iota 50)))))
         (let loop ((n 0)) (if (< n 300) (begin (co/finally co (lambda all (set! count (+ count (length all))))) (loop (+ n 1)))))
         (list (call-with-values (lambda () (co/resume co)) +) count)",
        "(define order '()) (define (make n) (let ((co (make-coroutine (lambda () n)))) (co/finally co (lambda args (set! order (cons n order)))) co))
         (define a (make 1)) (define b (make 2)) (co/finally a (lambda args (co/resume b))) (list (co/resume a) order)",
    ]);
    assert!(results[0].starts_with("(1 (1 2 3) () (raised boom) "), "{}", results[0]);
    assert_eq!(results[1], "((raised finalizer) () dead)");
    assert_eq!(results[2], "((finished 1 2) (1 2) dead)");
    assert_eq!(results[7], "(1 (1 2))");
}

/// Coroutines wait with values on their stacks while others fill the heap, and some have grown stacks.
#[test]
fn coroutines_keep_their_values_through_collections() {
    let program = "
        (define (iota n) (let loop ((n (- n 1)) (all '())) (if (< n 0) all (loop (- n 1) (cons n all)))))
        (define (walk n) (if (= n 0) (co/yield 'bottom) (let ((kept (list n (number->string n)))) (walk (- n 1)) (co/yield (car (cdr kept))))))
        (define cos (map (lambda (n) (make-coroutine (lambda () (walk (+ n 1)) 'end))) (iota 60)))
        (define (fill n) (if (> n 0) (begin (make-vector 200 n) (fill (- n 1)))))
        (define (round) (map (lambda (co) (if (eq? (co/status co) 'dead) '- (co/resume co))) cos))
        (let loop ((n 0) (all '())) (if (= n 70) all (begin (fill 2000) (loop (+ n 1) (cons (round) all)))))";
    let result = on_both(program);
    assert!(result.contains("bottom bottom bottom") && result.contains("\"59\""), "{result}");
}

#[test]
fn an_endless_exchange_with_a_coroutine_runs_out_of_fuel() {
    for body in ["(let loop () (co/yield 1) (loop))", "(let loop () (co/resume (make-coroutine (lambda () 1))) (loop))"] {
        let mut repl = lite_arena(1 << 24);
        let text = format!("(define co (make-coroutine (lambda () {body}))) (let loop () (co/resume co) (loop))");
        let implicit: Vec<&Root> = repl.prelude.iter().collect();
        let ended = repl.runtime.load_source_with("main", &[("main", &text)], &repl.libraries, &implicit, 3_000_000, &LITE);
        assert!(matches!(ended, Err(Fault::OutOfFuel)), "{body}");
        // The coroutines that ran are dead, and the runtime goes on.
        assert_eq!(written(&mut repl, "after", "(co/resume (make-coroutine (lambda () (co/yield 5))))", &LITE), "5");
    }
}

#[test]
fn a_program_can_tell_that_it_runs_on_the_lite_tier() {
    let text = "(list (cond-expand (ragwort-lite 'lite) (else 'full)) (if (memq 'ragwort-lite (features)) #t #f) (cond-expand (ragwort 'both)))";
    assert_eq!(written(&mut lite_arena(1 << 24), "main", text, &LITE), "(lite #t both)");
    assert_eq!(written(&mut arena(), "main", text, &CompilerOptions::DEFAULT), "(full #f both)");
}

#[test]
fn dynamic_wind_runs_its_thunks_in_order() {
    let results = each_on_both(&[
        "(define log '()) (define (note x) (set! log (cons x log)))
         (let ((got (call-with-values (lambda () (dynamic-wind (lambda () (note 'in)) (lambda () (note 'body) (values 1 2)) (lambda () (note 'out)))) list)))
           (list got (reverse log)))",
        "(define log '()) (define (note x) (set! log (cons x log)))
         (let ((got (guard (e (#t (note 'guard) e)) (dynamic-wind (lambda () (note 'in)) (lambda () (raise 'x)) (lambda () (note 'out))))))
           (list got (reverse log)))",
        "(define log '()) (define (note x) (set! log (cons x log)))
         (guard (e (#t (list e (reverse log)))) (dynamic-wind (lambda () (note 'in)) (lambda () (raise 'x)) (lambda () (note 'out) (raise 'y))))",
        "(define log '()) (define (note x) (set! log (cons x log)))
         (define co (make-coroutine (lambda () (dynamic-wind (lambda () (note 'in)) (lambda () (co/yield 1) (note 'on) 2) (lambda () (note 'out))))))
         (let* ((a (co/resume co)) (b (co/resume co))) (list a b (reverse log)))",
    ]);
    assert_eq!(results[0], "((1 2) (in body out))");
    assert_eq!(results[1], "(x (in out guard))");
    assert_eq!(results[3], "(1 2 (in on out))");
}

/// A pause does not leave the thunk of a `dynamic-wind`. A close or a reset does, and the coroutine itself runs each `after`.
#[test]
fn a_closed_coroutine_runs_the_afters_that_it_waits_in() {
    const LOG: &str = "(define log '()) (define (note x) (set! log (cons x log))) (define (noted) (reverse log))
        (define (kind thunk) (guard (e (#t (if (error-object? e) (error-object-kind e) (list 'raised e)))) (thunk)))
        (define (wound name thunk) (dynamic-wind (lambda () (note (list 'in name))) thunk (lambda () (note (list 'out name)))))";
    let programs = [
        // A yield and a resume run neither thunk. A close runs the inner `after` first, and the finalizers last.
        "(define co (make-coroutine (lambda () (wound 'a (lambda () (wound 'b (lambda () (co/yield 1) (co/yield 2))))))))
         (co/finally co (lambda how (note how)))
         (let* ((one (co/resume co)) (two (co/resume co)) (before (noted)) (closed (co/close co))) (list one two before closed (noted) (co/status co)))",
        // One that has left the thunk, or never got to it, has nothing to run.
        "(define left (make-coroutine (lambda () (wound 'a (lambda () 1)) (co/yield 2)))) (define new (make-coroutine (lambda () (wound 'b void))))
         (define ended (make-coroutine (lambda () (wound 'c (lambda () 3)))))
         (co/resume left) (co/resume ended) (co/close left) (co/close new) (co/close ended) (co/close left) (noted)",
        // The coroutine runs them, and cannot yield, close itself or get finalizers meanwhile.
        "(define co #f)
         (set! co (make-coroutine (lambda () (dynamic-wind void (lambda () (co/yield 1)) (lambda ()
           (note (list (eq? co (co/running)) (co/status co) (kind (lambda () (co/yield 5))) (kind (lambda () (co/resume co))) (kind (lambda () (co/close co)))
                       (kind (lambda () (co/finally co car))))))))))
         (co/resume co) (co/close co) (noted)",
        // An `after` that raises replaces the outcome, and the outer ones still run.
        "(define co (make-coroutine (lambda () (dynamic-wind void (lambda () (dynamic-wind void (lambda () (wound 'in co/yield)) (lambda () (raise 'first))))
           (lambda () (note 'outer) (raise 'second))))))
         (co/finally co (lambda how (note how))) (co/resume co)
         (let ((closed (kind (lambda () (co/close co))))) (list closed (noted) (co/status co)))",
        "(define co (make-coroutine (lambda () (dynamic-wind void co/yield (lambda (needs one) 1))))) (co/resume co)
         (let ((closed (kind (lambda () (co/close co))))) (list closed (co/status co)))",
        // A guard in the body is not there any more.
        "(define co (make-coroutine (lambda () (guard (e (#t (note 'caught))) (dynamic-wind void co/yield (lambda () (raise 'x))))))) (co/resume co)
         (list (kind (lambda () (co/close co))) (noted))",
        // A reset does the same, also when it raises.
        "(define (body) (wound 'a (lambda () (co/yield 1)))) (define co (make-coroutine body)) (co/resume co)
         (let* ((same (eq? co (co/reset co (lambda (x) (wound 'new (lambda () (co/yield x))) 'end)))) (got (co/resume co 7))) (list same got (co/resume co) (noted)))",
        "(define co (make-coroutine (lambda () (dynamic-wind void co/yield (lambda () (raise 'x)))))) (co/finally co (lambda how (note how))) (co/resume co)
         (let ((reset (kind (lambda () (co/reset co (lambda () 'fresh)))))) (list reset (co/status co) (co/resume co) (noted)))",
        // An `after` can use other coroutines, close them too, and return any number of values.
        "(define (make name) (let ((co (make-coroutine (lambda () (wound name (lambda () (co/yield 1))))))) (co/finally co (lambda how (note (cons name how)))) (co/resume co) co))
         (define one (make 1)) (define two (make 2))
         (define co (make-coroutine (lambda () (dynamic-wind void co/yield (lambda () (co/close one) (note (co/status one)) (co/close two) (values 1 2 3))))))
         (co/resume co) (co/close co) (noted)",
        // A coroutine that another one resumed is paused, not left. Nothing runs in it until it is closed itself.
        "(define inner (make-coroutine (lambda () (wound 'inner (lambda () (co/yield 1))))))
         (define outer (make-coroutine (lambda () (wound 'outer (lambda () (co/resume inner) (co/yield 2))))))
         (co/resume outer) (co/close outer) (let ((so-far (noted))) (co/close inner) (list so-far (noted)))",
        // A raise from outside enters the thunk, so it leaves it as any raise does, once.
        "(define co (make-coroutine (lambda () (wound 'a (lambda () (co/yield 1)))))) (co/resume co)
         (let ((raised (kind (lambda () (co/resume-error co 'late))))) (co/close co) (list raised (noted)))",
        // Many of them, with collections and stacks that grow on both sides.
        "(define count 0) (define (deep n) (if (= n 0) (co/yield 'deep) (dynamic-wind void (lambda () (deep (- n 1))) (lambda () (set! count (+ count (length (vector->list (make-vector 50 n)))))))))
         (define (closes n) (if (= n 0) 0 (let ((co (make-coroutine (lambda () (deep 200))))) (co/resume co) (co/close co) (+ 1 (closes (- n 1))))))
         (list (closes 60) count)",
        // What an `after` raises is kept while the coroutine gets its new body.
        "(define (fresh n) (list n (list n) (number->string n))) (define co (make-coroutine (lambda () (dynamic-wind void co/yield (lambda () (raise (fresh 0)))))))
         (co/resume co)
         (let loop ((n 1) (right 0))
           (if (= n 2000) right
             (let ((raised (guard (e (#t e)) (co/reset co (lambda () (dynamic-wind void co/yield (lambda () (raise (fresh n)))))))))
               (co/resume co)
               (loop (+ n 1) (if (equal? raised (fresh (- n 1))) (+ right 1) right)))))",
    ];
    let programs: Vec<String> = programs.iter().map(|program| format!("{LOG} {program}")).collect();
    let programs: Vec<&str> = programs.iter().map(String::as_str).collect();
    let results = each_on_both(&programs);
    assert_eq!(results[0], "(1 2 ((in a) (in b)) #<void> ((in a) (in b) (out b) (out a) (cancelled)) dead)");
    assert_eq!(results[2], "((#t running not-pending not-pending not-pending not-pending))");
    assert_eq!(results[3], "((raised second) ((in in) (out in) outer (error second)) error)");
    assert_eq!(results[11], "(60 600000)");
    assert_eq!(results[12], "1999");
}

/// A raise runs the winders between it and its guard, also those that a program sets without `dynamic-wind`.
#[test]
fn a_raise_runs_winders() {
    let start = "(define log '()) (define (note x) (set! log (cons x log)))
        (define (wind name thunk)
          (let ((outside (rg/intr winders)))
            (rg/intr set-winders! (rg/intr cons (rg/intr make-winder void (lambda () (note name))) outside))
            (let ((result (thunk))) (rg/intr set-winders! outside) result)))
        (define (depth) (length (rg/intr winders)))
        (define call #f) (set! call (lambda (f) (f)))";
    let programs = [
        "(let ((got (guard (e (#t (note 'handler) (list e (depth)))) (wind 'outer (lambda () (wind 'inner (lambda () (raise 'x)))))))) (list got (reverse log)))",
        // The guard is inside one winder and outside the other one.
        "(let ((got (wind 'outer (lambda () (guard (e (#t (note 'handler) (list e (depth)))) (wind 'inner (lambda () (raise 'x)))))))) (list got (reverse log) (depth)))",
        // No clause holds, so the value goes on to the next guard.
        "(let ((got (guard (e (#t (list 'last e))) (wind 'outer (lambda () (guard (e ((eq? e 'y) 'wrong)) (wind 'inner (lambda () (raise 'x))))))))) (list got (reverse log)))",
        // A fault, in a function of its own and in the one with the guard.
        "(let ((got (guard (e (#t (error-object-kind e))) (wind 'a (lambda () (car (call (lambda () 5)))))))) (list got (reverse log)))",
        "(define (f x) (guard (e (#t (list (error-object-kind e) (depth)))) (car x))) (list (wind 'a (lambda () (f 5))) (reverse log))",
        // The function changes the winders itself.
        "(define (f) (guard (e (#t (list e (depth)))) (rg/intr set-winders! (list (rg/intr make-winder void (lambda () (note 'own))))) (call (lambda () (raise 'x)))))
         (list (f) (reverse log))",
        // The thunk of a winder raises: that value replaces the first one.
        "(let ((got (guard (e (#t e)) (rg/intr set-winders! (list (rg/intr make-winder void (lambda () (raise 'second))))) (raise 'first)))) (list got (depth)))",
        // The handler is entered again with the winders of its guard.
        "(define again #f) (define count 0)
         (define (f) (guard (e (#t (set! count (+ count 1)) (list e count (depth)))) (wind 'a (lambda () (raise (call/cc (lambda (k) (set! again k) 0)))))))
         (define (run) (let ((got (f))) (if (< count 3) (again count) (list got (reverse log)))))
         (run)",
        "(define co (make-coroutine (lambda () (guard (e (#t (list e (depth)))) (wind 'co (lambda () (co/yield (depth)) (raise 'x)))))))
         (wind 'main (lambda () (let* ((first (co/resume co)) (second (co/resume co))) (list first second (depth) log))))",
        "(define (loop n) (if (= n 0) 'done (begin (guard (e (#t e)) (wind 'a (lambda () (raise (make-vector 20 n))))) (set! log '()) (loop (- n 1))))) (list (loop 20000) (depth))",
    ];
    let programs: Vec<String> = programs.iter().map(|program| format!("{start} {program}")).collect();
    let programs: Vec<&str> = programs.iter().map(String::as_str).collect();
    let results = each_on_both(&programs);
    assert_eq!(results[0], "((x 0) (inner outer handler))");
    assert_eq!(results[1], "((x 1) (inner handler) 0)");
    assert_eq!(results[2], "((last x) (inner outer))");
    assert_eq!(results[5], "((x 0) (own))");
    assert_eq!(results[6], "(second 0)");
    assert_eq!(results[8], "(1 (x 0) 1 (co))");
}

/// A jump leaves the inner guard of a function before the thunk of a winder raises, so the outer guard of the function catches the value.
#[test]
fn an_outer_guard_catches_what_a_jump_out_of_the_inner_one_raises() {
    let program = "(define (f k) (guard (e (#t (list 'outer e (length (rg/intr winders)))))
           (rg/intr set-winders! (list (rg/intr make-winder void (lambda () (raise 'late)))))
           (guard (e (#t (list 'inner e))) (k 1) 'back)))
         (call/ec (lambda (k) (f k)))";
    assert_eq!(written(&mut lite_arena(1 << 24), "main", program, &LITE), "(outer late 0)");
}

/// A continuation leaves the thunk of a `dynamic-wind`, and `after` raises. The nearest guard around the `dynamic-wind` catches that, also when
/// all of it is in one function.
#[test]
fn guards_catch_what_an_after_thunk_raises() {
    let late = "(lambda () (raise 'late))";
    let results = each_on_both(&[
        &format!("(define (f k) (guard (e (#t (list 'outer e))) (dynamic-wind void (lambda () (k 1) 2) {late}))) (call/ec (lambda (k) (f k)))"),
        &format!("(define (f k) (guard (e (#t (list 'outer e))) (dynamic-wind void (lambda () (k 1) 2) {late}))) (call/cc (lambda (k) (f k)))"),
        &format!("(define (f k) (guard (e (#t (list 'outer e))) (dynamic-wind void (lambda () (guard (e (#t (list 'inner e))) (k 1) 2)) {late}))) (call/ec (lambda (k) (f k)))"),
        &format!("(define (f k) (guard (e (#t (list 'outer e))) (guard (e ((eq? e 'no) 'wrong)) (dynamic-wind void (lambda () (k 1) 2) {late})))) (call/ec (lambda (k) (f k)))"),
        &format!("(define (f) (guard (e (#t (list 'outer e))) (dynamic-wind void (lambda () (guard (e ((eq? e 'no) 'wrong)) (raise 'x))) {late}))) (f)"),
    ]);
    assert_eq!(results, ["(outer late)"; 5]);
}

/// The capture takes the segment over, and the records come back into a new one, which has no room yet for all registers of `wide`. A value
/// that is written past the end is lost once the memory there is used for something else.
#[test]
fn a_return_after_a_capture_makes_room_for_the_caller() {
    for count in [10, 600, 900] {
        let (bindings, names) = (wide_bindings(count), wide_names(count));
        let program = format!(
            "(define step #f) (set! step (lambda (n) (make-vector 50 n) (list (+ n 1)))) (define saved #f) (define entered 0)
             (define (narrow n) (if (= n 0) (call/cc (lambda (k) (set! saved k) 0)) (+ 1 (narrow (- n 1)))))
             (define (wide) (let ((x (narrow 300))) (let ({bindings}) (list x (apply + (append {names}))))))
             (define (run) (let ((got (wide))) (set! entered (+ entered 1)) (if (< entered 3) (saved (* entered 1000)) (list got entered))))
             (run)"
        );
        assert_eq!(each_on_both(&[&program]), [format!("((2300 {}) 3)", count * (count + 1) / 2)], "{count}");
    }
}

/// `winders` and the operations around it are the same on both tiers.
#[test]
fn winders_are_checked_and_belong_to_their_coroutine() {
    let results = each_on_both(&[
        "(define (kind thunk) (guard (e (#t (error-object-kind e))) (thunk)))
         (define winder (rg/intr make-winder void void))
         (list (kind (lambda () (rg/intr set-winders! 5))) (kind (lambda () (rg/intr set-winders! (list 1)))) (kind (lambda () (rg/intr set-winders! (cons winder 5)))) (rg/intr winders))",
        "(define (depth) (length (rg/intr winders))) (define co (make-coroutine (lambda () (dynamic-wind void (lambda () (co/yield (depth))) void) (depth))))
         (dynamic-wind void (lambda () (let* ((first (co/resume co)) (outside (depth)) (last (co/resume co))) (list first outside last))) void)",
        // A raise leaves the thunk before `after` runs.
        "(define (depth) (length (rg/intr winders))) (define during #f)
         (guard (e (#t 'caught)) (dynamic-wind void (lambda () (raise 'x)) (lambda () (set! during (depth))))) (list during (depth))",
    ]);
    assert_eq!(results, ["(wrong-type wrong-type wrong-type ())", "(1 1 0)", "(0 0)"]);
}

/// A statement and a binding that nothing reads take any number of values.
#[test]
fn values_that_nothing_reads_are_dropped() {
    let results = each_on_both(&[
        "(define (none) (values)) (define (two) (values 1 2)) (define later #f) (set! later (lambda () (values 1 2 3)))
         (define (f) (none) (two) (later) (values) (values 1 2) (apply later '()) (let ((unused (two))) (begin (later) 5))) (f)",
        "(define (two) (values 1 2)) (define (f) (let ((x (two))) (lambda () x))) (guard (e (#t (error-object-kind e))) (f))",
        "(define two #f) (set! two (lambda () (values 1 2))) (guard (e (#t (error-object-kind e))) (let-values (((a) (two))) a))",
    ]);
    assert_eq!(results, ["5", "value-count", "arity"]);
}

/// A coroutine starts with a small segment. Here it is the resumer that gets more values than that has room for.
#[test]
fn a_coroutine_can_get_many_values_from_another_one() {
    let results = each_on_both(&["
        (define many (let loop ((i 0) (all '())) (if (= i 400) all (loop (+ i 1) (cons (cons i 'x) all)))))
        (define (gets kept)
          (define inner (make-coroutine (lambda () (apply co/yield many) (apply values many))))
          (let* ((yielded (call-with-values (lambda () (co/resume inner)) list)) (returned (call-with-values (lambda () (co/resume inner)) list)))
            (list kept (equal? yielded many) (equal? returned many))))
        (co/resume (make-coroutine gets) \"kept\")"]);
    assert_eq!(results, ["(\"kept\" #t #t)"]);
}

/// The optimizer removes some forms that the emitter must still know.
#[test]
fn programs_run_the_same_without_the_optimizer() {
    let plain = CompilerOptions { passes: Passes::empty(), cp0: Cp0Passes::empty(), ..LITE };
    let mut repl = lite_arena(1 << 24);
    for (index, (program, expected)) in [
        ("(define (f) (let ((x 1)) (set! x 2) 3)) (f)", "3"),
        ("(define (f y) (let ((x 1) (z y)) (set! x (list z y)) (set! z 5) y)) (f 'a)", "a"),
        ("(define (f) (let ((n 0)) (lambda () (set! n (+ n 1)) n))) (define g (f)) (g) (list (g) ((f)))", "(2 1)"),
        ("(define (two) (values 1 2)) (define (f) (two) (let-values (((a b) (two)) (all (two))) (list a b all))) (f)", "(1 2 (1 2))"),
        ("(define (f n) (let loop ((i 0) (all '())) (if (= i n) all (loop (+ i 1) (cons (lambda () i) all))))) (map (lambda (g) (g)) (f 4))", "(3 2 1 0)"),
        ("(define (f x) (case x ((1 2) 'low) ((a) 'letter) (else (guard (e (#t (list 'caught e))) (raise x))))) (map f '(1 a z))", "(low letter (caught z))"),
        ("(define (even n) (if (= n 0) #t (odd (- n 1)))) (define (odd n) (if (= n 0) #f (even (- n 1)))) (even 50001)", "#f"),
        ("(define co (make-coroutine (lambda (a) (let ((b (co/yield a))) (co/yield (+ a b)) 'end)))) (list (co/resume co 1) (co/resume co 5) (co/resume co))", "(1 6 end)"),
    ].into_iter().enumerate() {
        assert_eq!(written(&mut repl, &format!("plain{index}"), program, &plain), expected, "{program}");
    }
}

/// Sums and differences with a small constant have operations of their own.
#[test]
fn small_constants_are_added_and_subtracted_as_written() {
    let results = each_on_both(&[
        "(define (each x) (list (+ x 0) (- x 0) (- 0 x) (- x 1) (+ -1 x) (+ x 127) (- x 128) (- x -128) (- x -129)))
         (define all #f) (set! all (list 5 -0.0 0.0 1.5 4611686018427387903 -4611686018427387904 1/3)) (map each all)",
        "(define (f x) (guard (e (#t (list (error-object-message e) (error-object-irritants e)))) (- x 1))) (list (f 5) (f 'a))",
    ]);
    assert!(results[1].contains("(a 1)"), "{results:?}");
}

/// Statements need no registers of their own, and what one leaves behind is not kept.
#[test]
fn a_body_can_have_any_number_of_statements() {
    let calls = "(note 1) ".repeat(1000);
    let sums = "(set! sum (+ big 1)) ".repeat(60);
    let results = each_on_both(&[
        &format!("(define all 0) (define (note n) (set! all (+ all n))) (define (f) {calls} all) (f)"),
        &format!("(define big (expt 2 4194304)) (define sum 0) (define (f) {sums} (> sum big)) (f)"),
    ]);
    assert_eq!(results, ["1000", "#t"]);
}

/// Returns the bindings `(v0 (step 0)) (v1 (step 1)) ...` of a `let`, `count` of them.
fn wide_bindings(count: usize) -> String {
    let mut bindings = String::new();
    for index in 0..count {
        bindings.push_str(&format!("(v{index} (step {index})) "));
    }
    bindings
}

/// Returns `v0 v1 ...`, `count` names.
fn wide_names(count: usize) -> String {
    let mut names = String::new();
    for index in 0..count {
        names.push_str(&format!("v{index} "));
    }
    names
}

/// Returns the program that runs `body` in a function that has `count` variables, and gives its value with the sum of all variables. `step`
/// is a procedure that the compiler knows nothing about.
fn wide_program(count: usize, body: &str) -> String {
    let (bindings, names) = (wide_bindings(count), wide_names(count));
    format!(
        "(define step #f) (set! step (lambda (n) (+ n 1)))
         (define (wide a b) (let ({bindings}) (let ((result {body})) (list result a b (+ {names})))))
         (wide 'first 'second)"
    )
}

/// Checks that each of `bodies` gives in a function of `count` variables what it gives on the full tier in one of 10, and returns that. A body
/// uses only the first six and the last four variables, which it calls `w6` to `w9`.
fn in_a_wide_function(count: usize, bodies: &[&str]) -> Vec<String> {
    let mut on_lite = lite_arena(1 << 25);
    let mut results = Vec::new();
    for (index, body) in bodies.iter().enumerate() {
        let mut wide = body.to_string();
        let mut few = body.to_string();
        for last in 6..10 {
            wide = wide.replace(&format!("w{last}"), &format!("v{}", count - 10 + last));
            few = few.replace(&format!("w{last}"), &format!("v{last}"));
        }
        // The numbers of the variables differ, so each body gives them back relative to the last one.
        let near = written(&mut on_lite, &format!("few{index}"), &wide_program(10, &few), &LITE);
        let far = written(&mut on_lite, &format!("wide{index}"), &wide_program(count, &wide), &LITE);
        let (near, far) = (near.strip_suffix(" first second 55)"), far.strip_suffix(&format!(" first second {})", count * (count + 1) / 2)));
        assert!(near.is_some() && far.is_some(), "{body}: {near:?} {far:?}");
        assert_eq!(near, far, "{body}");
        results.push(far.unwrap_or_default().to_string());
    }
    results
}

/// The variables are on both sides of each place where the window has to move.
#[test]
fn a_function_can_have_any_number_of_variables() {
    for count in [230, 235, 238, 239, 240, 241, 245, 250, 255, 256, 257, 260, 320, 600, 2000] {
        let results = in_a_wide_function(count, &[
            "(list v0 (- w9 w8) (< v0 w9) (if (eq? v0 w9) 'same v1))",
            "(let loop ((n 0) (sum v0)) (if (= n v5) sum (loop (+ n 1) (+ sum (- w9 w7)))))",
        ]);
        assert_eq!(results, ["((1 1 #t 2)", "(13"], "{count}");
    }
}

#[test]
fn everything_works_past_the_first_registers() {
    let bodies = [
        // Closures capture variables that are far apart, one of them assigned.
        "(let ((get (lambda () (list v0 v5 (- w9 w8) a))) (put (lambda (x) (set! v3 x)))) (put 5) (let ((got (list (get) v3))) (put 4) got))",
        "(letrec ((even (lambda (n) (if (= n 0) v0 (odd (- n 1))))) (odd (lambda (n) (if (= n 0) (- w9 w7) (even (- n 1)))))) (list (even 5) (even 6)))",
        // Variables on either side are assigned, in a loop too.
        "(let ((before v1) (last w9)) (set! v1 (step last)) (set! w9 (step v1)) (let ((got (list (- v1 last) (- w9 last)))) (set! v1 before) (set! w9 last) got))",
        "(let loop ((a v0) (b w9) (n 0)) (if (< n 5) (loop b a (+ n 1)) (list (- a w9) b n)))",
        // A raise goes to a handler in the frame, from the function and from one that it calls.
        "(guard (e (#t (list e v0 (- w9 w6)))) (raise (list v1 (- w8 w9))))",
        "(let ((fail (lambda (x) (car x)))) (guard (e ((error-object? e) (list (error-object-kind e) v2 (- w9 w7)))) (+ 1 (fail v5))))",
        "(guard (e ((symbol? e) (list 'outer e v4))) (guard (e ((string? e) 'inner)) (raise 'other)))",
        "(list (guard (e (#t (- e w9))) (- (step w9) w9)) (guard (e (#t (- e w9))) (raise w8)))",
        // Several values, and a coroutine.
        "(let-values (((x y) (values v0 (- w9 w8))) ((z) (step v5)) (rest (values v1 v2 v3))) (list x y z rest))",
        "(call-with-values (lambda () (values v0 (- w9 w8) (step 1))) list)",
        "(let ((co (make-coroutine (lambda (x) (let ((y (co/yield (+ x (- w9 w8))))) (co/yield v0 y) v5)))))
           (let* ((x (co/resume co 1)) (y (call-with-values (lambda () (co/resume co 2)) list))) (list x y (co/resume co) (co/status co))))",
        // Branches of each kind.
        "(map (lambda (x) (case x ((1 2 3) v0) ((a b) (- w9 w8)) ((\"s\") 's) (else v5))) (list 1 'b 9 2))",
        "(let ((x (step v0))) (case x ((1) 'one) ((2) (if (> w9 v0) (list (- w9 w8) x) v0)) (else 'none)))",
        "(let ((x (or (and (null? v0) v1) (and (pair? v2) v3) (- w9 w8))) (y (cond ((assv v0 '((1 . one))) => cdr) (else v0)))) (list x y))",
        // The result of a branch stays where its call left it, so only the jump moves the window back.
        "(list v0 (if (> w9 v0) (step v1) (step v2)) (if (null? v0) (step v3) (step v4)) (- w9 w8) (if (pair? v0) 1 (step v5)))",
        // Data.
        "(let ((v (vector v0 (- w9 w8) 3)) (t {'x v5})) (vector-set! v 2 (- w8 w6)) (table-set! t 'y v4)
           (list v t.x (table-ref t 'y #f) (table-ref t 'z v0) (vector-ref v 1) (vector-length v)))",
        "(apply step (list v4))",
        "(list (apply + v0 (- w9 w8) (list v1 v2)) (apply values (list v3)))",
        "(let ((get (lambda all all))) (list (get) (get v5) (apply get v0 (get v1 v3))))",
        "(string-append (number->string v5) \"-\" (number->string (- w9 w8)))",
        "(begin (step w9) (vector-for-each step (vector w9)) (list (debug/info 0 \"n\") v0))",
    ];
    for count in [250, 400] {
        let results = in_a_wide_function(count, &bodies);
        assert_eq!(results[0], "(((1 6 1 first) 5)");
        assert_eq!(results[4], "(((2 -1) 1 3)");
    }
    for body in bodies {
        let mut body = body.to_string();
        for last in 6..10 {
            body = body.replace(&format!("w{last}"), &format!("v{last}"));
        }
        each_on_both(&[&wide_program(10, &body)]);
    }
}

/// The tables come after the other variables, so the tests of their types read far registers, and so does a `match` that jumps by the variant.
#[test]
fn types_of_tables_work_past_the_first_registers() {
    let body = "(let ((p (keep (point v0 v1))) (c (keep (Shape:Rect v1 v2))) (d (keep Shape:Empty)) (kind (keep Shape:Rect-type)))
        (set! p.y v5)
        (list (point? p) (point? c) (Shape? c) (Shape? p) (variant-index c Shape) (table-of-type? c kind) (table-of-type? d kind) p.x p.y (name c) (name d)
              (match c [(Shape:Circle r) r] [(Shape:Rect w h) (list w h)] [(Shape:Dot a) a] [Shape:Empty 'empty])
              (match d [(Shape:Circle r) r] [(Shape:Rect w h) (list w h)] [(Shape:Dot a) a] [Shape:Empty 'empty])
              (- p.y v0)))";
    for count in [10, 250, 257, 400] {
        let text = format!(
            "(struct point (x (y #:mutable))) (enum Shape (Circle r) (Rect w h) (Dot a) Empty)
             (define keep #f) (set! keep (lambda (x) x))
             (define (name s) (match s [(Shape:Circle _) 'circle] [(Shape:Rect _ _) 'rect] [(Shape:Dot _) 'dot] [Shape:Empty 'none]))
             {}", wide_program(count, body)
        );
        let sum = count * (count + 1) / 2;
        assert_eq!(each_on_both(&[&text]), [format!("((#t #f #t #f 1 #t #f 1 6 rect none (2 3) empty 5) first second {sum})")], "{count}");
    }
}

/// The loop's own variables come before those of its body, so they are far away when the next round sets them.
#[test]
fn the_body_of_a_loop_can_have_any_number_of_variables() {
    let mut repl = lite_arena(1 << 25);
    for count in [10, 250, 257, 400, 2000] {
        let (mut bindings, names) = (String::new(), wide_names(count));
        for index in 0..count {
            bindings.push_str(&format!("(v{index} (step (+ n {index}))) "));
        }
        let program = format!(
            "(define step #f) (set! step (lambda (n) (+ n 1)))
             (define (rounds end)
               (let loop ((n 0) (sum 0) (before 'none))
                 (if (= n end) (list n sum before) (let ({bindings}) (loop (+ n 1) (+ sum n {names}) n)))))
             (rounds 3)"
        );
        // Variable `v` of round `n` is `n + v + 1`.
        let sum = 6 * count + 3 * count * (count - 1) / 2 + 3;
        assert_eq!(written(&mut repl, &format!("main{count}"), &program, &LITE), format!("(3 {sum} 2)"), "{count}");
    }
}

/// A call counts its arguments with 8 bits. Any more of them are open values.
#[test]
fn a_call_can_have_any_number_of_arguments() {
    for count in [249, 250, 251, 255, 256, 257, 400, 2000] {
        let (names, last) = (wide_names(count), count - 1);
        let mut numbers = String::new();
        for index in 0..count {
            numbers.push_str(&format!("(step {index}) "));
        }
        let programs = [
            &format!("(all {numbers})"),
            &format!("(define (tail x) (all {numbers})) (list (tail 1) 'end)"),
            &format!("(define (f) (guard (e (#t e)) (all {numbers}))) (f)"),
            &format!("(let ((v (vector {numbers}))) (list (vector-length v) (vector-ref v 0) (vector-ref v {last})))"),
            &format!("(let ((xs (list {numbers}))) (list (length xs) (car xs)))"),
            &format!("(call-with-values (lambda () (values {numbers})) all)"),
            &format!("(apply all {numbers} (list (step 0) (step 1)))"),
            &format!("(define (many {names}) (list v0 v{last} (+ {names}))) (many {numbers})"),
            &format!("(define (many {names} . more) (list v0 v{last} more)) (many {numbers} 'a 'b)"),
            &format!("(define (many {names}) v0) (guard (e (#t (error-object-kind e))) (many {numbers} 1))"),
            &format!("(define co (make-coroutine all)) (list (co/resume co {numbers}) (co/status co))"),
            &format!("(define co (make-coroutine (lambda () (co/yield {numbers}) 'end))) (list (call-with-values (lambda () (co/resume co)) all) (co/resume co))"),
            &format!("(string-length (string-append {}))", "(number->string (step 5)) ".repeat(count)),
        ];
        let sum = count * (count + 1) / 2;
        let mut repl = lite_arena(1 << 25);
        let mut results = Vec::new();
        for (index, program) in programs.iter().enumerate() {
            let text = format!(
                "(define step #f) (set! step (lambda (n) (+ n 1)))
                 (define all #f) (set! all (lambda xs (list (length xs) (car xs) (apply + xs))))
                 {program}"
            );
            results.push(written(&mut repl, &format!("main{index}"), &text, &LITE));
        }
        let all = format!("({count} 1 {sum})");
        let expected = [
            all.clone(),
            format!("({all} end)"),
            all.clone(),
            format!("({count} 1 {count})"),
            format!("({count} 1)"),
            all.clone(),
            format!("({} 1 {})", count + 2, sum + 3),
            format!("(1 {count} {sum})"),
            format!("(1 {count} (a b))"),
            "arity".to_string(),
            format!("({all} dead)"),
            format!("({all} end)"),
            count.to_string(),
        ];
        assert_eq!(results, expected);
    }
}

/// Each clause starts with the window at its first register, wherever the one before it ended.
#[test]
fn each_clause_can_have_any_number_of_variables() {
    let (bindings, names) = (wide_bindings(300), wide_names(300));
    let wide = format!("(let ({bindings}) (list a (+ {names}) (step a)))");
    let results = each_on_both(&[&format!(
        "(define step #f) (set! step (lambda (n) (+ n 1)))
         (define f #f) (set! f (case-lambda ((a) {wide}) ((a b) (step b)) ((a b . more) {wide})))
         (list (f 1) (f 1 2) (f 3 4 5))"
    ), &format!(
        // Both clauses have so many parameters that their first operation needs the same window.
        "(define f #f) (set! f (case-lambda (({names}) (- v299 v0)) (({names} last) (- last v0))))
         (define (numbers n) (let loop ((n n) (all '())) (if (= n 0) all (loop (- n 1) (cons n all)))))
         (list (apply f (numbers 300)) (apply f (numbers 301)))"
    )]);
    assert_eq!(results, ["((1 45150 2) 3 (3 45150 4))", "(299 300)"]);
}

/// The window is part of where a run goes on after a collection.
#[test]
fn a_wide_function_survives_collections() {
    let (bindings, names) = (wide_bindings(500), wide_names(500));
    let text = format!(
        "(define step #f) (set! step (lambda (n) (list n)))
         (define (wide n) (let ({bindings}) (let loop ((i 0) (kept '()))
           (if (< i n) (loop (+ i 1) (list i v0 (vector i v499) (cons v250 v499))) (list kept (length (append {names})))))))
         (wide 200000)"
    );
    let mut repl = lite_arena(8 << 20);
    assert_eq!(written(&mut repl, "main", &text, &LITE), "((199999 (0) #(199999 (499)) ((250) 499)) 500)");
}

/// A register number has 16 bits at most. The runtime reports a form that is too large as it reports one that needs too much memory.
#[test]
fn a_function_with_too_many_registers_is_refused() {
    let mut repl = lite_arena(1 << 25);
    let implicit: Vec<&Root> = repl.prelude.iter().collect();
    for (count, fits) in [(60_000, true), (70_000, false), (60_000, true)] {
        let text = format!("(define (f x) (list {})) (length (f 1))", "x ".repeat(count));
        match repl.runtime.load_source_with("main", &[("main", &text)], &repl.libraries, &implicit, LOAD_FUEL, &LITE) {
            Ok(Outcome::Ran { last, .. }) => assert_eq!((fits, repl.runtime.print(&last, true)), (true, count.to_string())),
            Ok(_) => panic!("{count}: neither a value nor a fault"),
            Err(fault) => assert_eq!((fits, fault), (false, Fault::OutOfMemory), "{count}"),
        }
    }
}

/// An index or a value that the operation does not handle itself fails as on the full tier.
#[test]
fn a_vector_is_written_and_measured_as_on_the_full_tier() {
    let results = each_on_both(&[
        "(define v (vector 1 2 3)) (define (put! i x) (vector-set! v i x)) (put! 0 'a) (put! 2 v) (list (vector-ref v 0) (eq? (vector-ref v 2) v) (put! 1 5) (vector-ref v 1))",
        "(define (kind thunk) (guard (e (#t (error-object-kind e))) (thunk)))
         (define (put v i) (kind (lambda () (vector-set! v i 'x))))
         (list (put (vector 1) 1) (put (vector 1) -1) (put (vector 1) 0.0) (put '#(1 2) 0) (put '(1) 0) (put (vector) 0))",
        "(define (size v) (guard (e (#t (error-object-kind e))) (vector-length v))) (map size (list (vector) (vector 1 2) '#(1 2 3) '(1) \"ab\" 5))",
        "(define (f v) (vector-set! v 1 2)) (f (vector 1))",
        "(define (f v) (vector-length v)) (f '(1))",
    ]);
    assert_eq!(results[1], "(out-of-range out-of-range wrong-type immutable wrong-type out-of-range)");
    assert_eq!(results[2], "(0 2 3 wrong-type wrong-type wrong-type)");
}

/// The vector is old and its items are new, so only the write barrier keeps them.
#[test]
fn a_new_item_of_an_old_vector_survives_collections() {
    let program = "
        (define v (make-vector 50 0))
        (define (garbage n) (if (> n 0) (begin (make-vector 100 n) (garbage (- n 1)))))
        (define (fill! i round) (if (< i 50) (begin (vector-set! v i (list i round)) (garbage 20) (fill! (+ i 1) round))))
        (define (right? i round) (or (= i 50) (and (equal? (vector-ref v i) (list i round)) (right? (+ i 1) round))))
        (define (go round) (cond ((= round 60) 'kept) (else (fill! 0 round) (garbage 500) (if (right? 0 round) (go (+ round 1)) (list 'lost round)))))
        (garbage 5000)
        (go 0)";
    assert_eq!(written(&mut lite_arena(1 << 23), "main", program, &LITE), "kept");
}

/// The operands are variables, constants and other reads, in any mix, and the read needs no register for its name.
#[test]
fn a_dot_reads_any_operand_into_any_place() {
    let results = each_on_both(&[
        "(define (sum t) (+ t.a t.b.c (table-ref (table-ref t 'b) 'c))) (define (last t) t.b.c) (define t {'a 1 'b {'c 20}}) (list (sum t) (sum t) (last t))",
        "(define (swap t) (let loop ((n 3) (seen '()) (at t)) (if (= n 0) seen (loop (- n 1) (cons at.name seen) at.next))))
         (define t {'name 'one}) (table-set! t 'next {'name 'two 'next t}) (list (swap t) (swap t))",
        "(define t {'a 1}) (define (f) t.a) (define (g x) (set! x t) x.a) (list (f) (g 0) (begin (set! t {'b 2}) (f)) (g 0))",
    ]);
    assert_eq!(results, ["(41 41 20)", "((one two one) (one two one))", "(1 1 #nil #nil)"]);
}

/// Only a read or a write that can run before the definition is checked.
#[test]
fn a_variable_that_has_no_value_yet_is_refused() {
    let results = each_on_both(&[
        "(define (kind thunk) (guard (e (#t (error-object-kind e))) (thunk)))
         (define (read) later) (define (write!) (set! later 5))
         (define early (list (kind read) (kind write!)))
         (define later 1)
         (define now (read)) (write!) (list early now (read) later)",
        "(define (f) (g 1)) (define early (guard (e (#t 'too-early)) (f))) (define (g x) (+ x 1)) (list early (f))",
        "(define (f) later) (f) (define later 1)",
    ]);
    assert_eq!(results[..2], ["((unbound unbound) 1 5 5)", "(too-early 2)"]);
}

#[test]
fn a_finalizer_can_be_added_from_any_expression() {
    let results = each_on_both(&[
        "(define log '()) (define (note! x) (set! log (cons x log)))
         (define (watch co name) (co/finally co (lambda got (note! (cons name got)))))
         (define co (make-coroutine (lambda () (co/yield 1) 2)))
         (define added (list (watch co 'a) (co/finally (begin (note! 'first) co) (let ((name 'b)) (lambda got (note! (cons name got)))))))
         (co/resume co) (co/resume co) (list added (reverse log))",
        "(define co (make-coroutine (lambda () 1))) (co/resume co) (guard (e (#t (error-object-kind e))) (co/finally co car))",
    ]);
    assert!(results[0].contains("(b finished 2) (a finished 2)"), "{results:?}");
}

/// Runs each of `programs` as [`each_on_both`] does, and returns what they wrote or the whole reports, which must agree too.
fn reports_on_both(programs: &[&str]) -> Vec<String> {
    let (mut on_lite, mut on_full) = (lite_arena(1 << 24), arena());
    let mut results = Vec::new();
    for (index, text) in programs.iter().enumerate() {
        let name = format!("main{index}");
        let lite = ended(&mut on_lite, &name, text, &LITE);
        let full = ended(&mut on_full, &name, text, &CompilerOptions::DEFAULT);
        assert_eq!(lite, full, "{text}");
        results.push(lite.1);
    }
    results
}

/// The procedures are assigned variables, so the optimizer does not inline them. Those that `define` binds are inlined, and a report
/// shows them too.
#[test]
fn a_report_has_the_calls_that_led_to_the_error() {
    let results = reports_on_both(&[
        "(define f #f) (define g #f)
         (set! f (lambda (x) (+ 1 (car x))))
         (set! g (lambda (x)
           (+ 1 (f x))))
         (+ 1 (g 5))",
        "(define (f x) (+ 1 (car x))) (define (g x)
           (+ 1 (f x)))
         (+ 1 (g 5))",
        "(define (inner x) (car x)) (define call #f)
         (set! call (lambda (f . a) (guard (e ((eq? e call) #f)) (apply f a))))
         (define (middle f x) (f x))
         (define (top) (let ((r (call middle inner 5))) r))
         (+ 1 (top))",
        "(define f #f) (set! f (lambda (a b) a)) (+ 1 (f 1))",
        "(define f #f) (set! f (case-lambda ((a) a) ((a b c) b))) (define (g) (+ 1 (f 1 2))) (g)",
        "(define f #f) (set! f (lambda (x) (+ 1 (raise (list x 2))))) (define g #f) (set! g (lambda () (+ 1 (f 1)))) (g)",
        "(define f #f) (set! f (lambda (n) (if (= n 0) (car 'deep) (+ 1 (f (- n 1)))))) (f 100)",
        "(define (g) later) (define h #f) (set! h (lambda () (+ 1 (g)))) (h) (define later 1)",
        "(define f #f) (set! f (lambda (x) (let loop ((i 0)) (if (< i 10) (loop (+ i 1)) (+ 1 (vector-ref x i)))))) (f (vector 1))",
        "(define f #f) (set! f (lambda (xs) (for-each (lambda (x) (vector-ref x 3)) xs) 1)) (f (list (vector 1)))",
        "(list car (lambda (x) x))",
        "(define f #f)
         (set! f (lambda (x)
           (car x)
           (list later)))
         (list (f '(1)))
         (define later 1)",
    ]);
    assert_eq!(results[0], "error: car: wrong type of argument: 5\n  in f (main0:2)\n  in g (main0:4)\n  at main0:5");
    assert_eq!(results[1], "error: car: wrong type of argument: 5\n  in f [inlined] (main1:1)\n  in g [inlined] (main1:2)\n  at main1:3");
    assert_eq!(
        results[2],
        "error: car: wrong type of argument: 5\n  in inner (main2:1)\n  (...tail calls...)\n  in call (main2:2)\n  in top [inlined] (main2:4)\n  at main2:5"
    );
    assert!(results[3].starts_with("error: f: wrong number of arguments (expected 2, got 1)"), "{results:?}");
    assert_eq!(results[6].matches("in f").count(), 64);
    assert_eq!(results[11], "error: undefined variable\n  in f (main11:4)\n  at main11:5");
}

/// A guard that does not take a value raises it again, and the report has the calls of the first raise. The calls of an error object are
/// recorded at its first raise, unless the guard asks for none.
#[test]
fn a_value_that_is_raised_again_keeps_its_calls() {
    let f = "(define f #f) (define g #f)
         (set! f (lambda (x) (+ 1 (raise x))))
         (set! g (lambda (x) (+ 1 (guard (e ((string? e) 1)) (+ 2 (f x))))))";
    let results = reports_on_both(&[
        &format!("{f} (g 'boom)"),
        &format!("{f} (set! f (lambda (x) (+ 1 (car x)))) (g 'boom)"),
        "(define f #f) (define g #f)
         (set! f (lambda (x) (+ 1 (car x))))
         (set! g (lambda () (+ 1 (guard (e #:no-traceback ((string? e) 1)) (+ 2 (f 'boom))))))
         (g)",
        "(call-with-exception-handler (lambda (e) 1) (lambda () (+ 1 (raise 'again))))",
        "(define f #f) (set! f (lambda () (guard (e (#t (car e))) (raise 'x)))) (+ 1 (f))",
        "(define f #f) (set! f (lambda (x) (+ 1 (car x))))
         (guard (e (#t (list (error-object-who e) (error-object-traceback e)))) (+ 1 (f 5)))",
        "(define f #f) (set! f (lambda (x) x)) (guard (e (#t (list (error-object-who e) (length (error-object-irritants e))))) (f))",
    ]);
    assert_eq!(results[0], "uncaught: boom\n  in f (main0:2)\n  in g (main0:3)");
    assert!(results[1].contains("in f"), "{results:?}");
    assert!(!results[2].contains("in f"), "{results:?}");
    assert_eq!(results[5], "(car ((f \"main5\" 1) (#f \"main5\" 2)))");
}

#[test]
fn a_report_goes_on_in_the_program_that_resumed_a_coroutine() {
    let f = "(define f #f) (define g #f)
         (set! f (lambda (x) (+ 1 (raise x))))
         (define co (make-coroutine (lambda (x) (+ 1 (f x)))))
         (set! g (lambda () (+ 1 (co/resume co 5))))";
    let results = reports_on_both(&[
        &format!("{f} (g)"),
        &format!("{f} (set! f (lambda (x) (+ 1 (car x)))) (g)"),
        &format!("{f} (co/finally co (lambda args 1)) (g)"),
        "(define f #f) (define g #f)
         (set! f (lambda (x) (+ 1 (co/yield x))))
         (define co (make-coroutine (lambda (x) (+ 1 (f x))))) (co/resume co 5)
         (set! g (lambda () (+ 1 (co/resume-error co 'bad))))
         (g)",
        "(define last #f) (define g #f)
         (set! last (lambda args (+ 1 (raise 'from-finalizer))))
         (define co (make-coroutine (lambda (x) x))) (co/finally co last)
         (set! g (lambda () (+ 1 (co/resume co 5))))
         (g)",
        "(define after #f) (define g #f)
         (set! after (lambda () (+ 1 (raise 'from-after))))
         (define co (make-coroutine (lambda (x) (dynamic-wind void (lambda () (co/yield 1)) after)))) (co/resume co 1)
         (set! g (lambda () (+ 1 (co/close co))))
         (g)",
        "(define after #f) (define g #f)
         (set! after (lambda () (+ 1 (raise 'from-after))))
         (define co (make-coroutine (lambda (x) (dynamic-wind void (lambda () (co/yield 1)) after)))) (co/resume co 1)
         (co/finally co (lambda args 1))
         (set! g (lambda () (+ 1 (co/reset co void))))
         (g)",
    ]);
    assert_eq!(results[0], "uncaught: 5\n  in f (main0:2)\n  in (anonymous) (main0:3)\n  in g (main0:4)");
    for (result, procedure) in results.iter().zip(["f", "f", "f", "f", "last", "after", "after"]) {
        assert!(result.contains(&format!("in {procedure} ")) && result.contains("in g "), "{result}");
    }
}

/// The full tier leaves the function out here, since a raise in tail position takes the place of its frame.
#[test]
fn a_report_has_the_function_that_raises_in_tail_position() {
    let program = "(define f #f) (define g #f)
         (set! f (lambda (x) (raise x)))
         (set! g (lambda () (+ 1 (f 'here))))
         (g)";
    assert_eq!(ended(&mut lite_arena(1 << 24), "main", program, &LITE).1, "uncaught: here\n  in f (main:2)\n  in g (main:3)");
}

#[test]
fn the_debug_library_sees_what_it_sees_on_the_full_tier() {
    let results = reports_on_both(&[
        "(define f #f) (define g #f) (define h #f)
         (set! f (lambda (k) (let ((r (debug/info k \"n\"))) r)))
         (set! g (lambda (k) (let ((r (f k))) r)))
         (set! h (lambda (k) (g k)))
         (map (lambda (k) (h k)) '(0 1 2 3 4 5 6 7 8 9 10))",
        "(define f #f) (define g #f)
         (set! f (lambda (k) (rg/intr debug-info k \"n\")))
         (set! g (lambda (k) (let ((r (f k))) r)))
         (list (g 0) (g 1) (g 2) (g 3) (g 4))",
        "(define f #f) (set! f (lambda (a b . c) (let ((r (call-with-values (lambda () (debug/info 2 \"slna\")) list))) r))) (list (f 1 2))",
        "(define c #f)
         (set! c (case-lambda ((x) (let ((r (call-with-values (lambda () (rg/intr debug-info 2 \"na\")) list))) r))
                              ((x y . z) (let ((r (call-with-values (lambda () (rg/intr debug-info 2 \"na\")) list))) r))))
         (list (c 1) (c 1 2))",
        "(define (named a b . c) a)
         (define either (case-lambda ((x) x) ((x y) y)))
         (map (lambda (p) (call-with-values (lambda () (debug/info p \"slna\")) list)) (list named either (lambda () 1)))",
        "(define f #f) (define g #f)
         (set! f (lambda () (let ((r (debug/traceback \"message\"))) r)))
         (set! g (lambda () (let ((r (f))) r)))
         (g)",
        "(define f #f) (define g #f)
         (set! f (lambda () (debug/traceback)))
         (set! g (lambda () (let ((r (f))) r)))
         (g)",
        "(define f #f) (set! f (lambda (x) (+ 1 (co/yield x))))
         (define co (make-coroutine (lambda (x) (+ 1 (f x)))))
         (define before (list (debug/traceback co) (debug/info co 0 \"n\")))
         (co/resume co 1)
         (list before (debug/traceback co) (debug/info co 0 \"n\") (debug/info co 1 \"l\") (debug/info co 9 \"n\"))",
        "(define f #f)
         (define co (make-coroutine (lambda () (list (f)))))
         (define main (co/running))
         (set! f (lambda () (debug/traceback main)))
         (define g #f) (set! g (lambda () (let ((r (co/resume co))) r)))
         (list (g))",
        "(debug/info 1 \"f\")",
        "(debug/info 'x \"s\")",
        "(debug/traceback 5)",
        "(define f #f) (set! f (lambda () (let ((r (debug/info 1 \"sl\"))) r))) (f)",
        "(begin (debug/info 1 \"slna\") 5)",
    ]);
    assert_eq!(results[1], "(\"info\" #nil \"g\" #nil #nil)");
    assert_eq!(results[3], "((\"c\" 1 #f) (\"c\" 2 #t))");
    assert!(results[4].starts_with("((\"main4\" 1 \"named\" 2 #t) (\"main4\" 2 \"either\" 1 #f) "), "{results:?}");
}

/// Compiled code reported such a coroutine as malformed code before.
#[test]
fn a_coroutine_that_has_ended_has_no_calls() {
    let results = reports_on_both(&["(define co (make-coroutine (lambda (x) x))) (co/resume co 1) (list (debug/traceback co) (debug/info co 0 \"n\"))"]);
    assert_eq!(results, ["(\"\" #nil)"]);
}

/// A stress build collects at the start of each raise.
#[test]
fn a_raise_goes_on_after_a_collection() {
    let program = "
        (define f #f) (define g #f)
        (set! f (lambda (n x) (if (= n 0) (+ 1 (raise x)) (+ 1 (f (- n 1) x)))))
        (define (inside x)
          (define co (make-coroutine (lambda () (+ 1 (f 3 x)))))
          (co/finally co (lambda args 1))
          (guard (e ((string? e) 1)) (co/resume co)))
        (let loop ((i 0)) (if (< i 300) (begin (guard (e ((equal? e (list i)) 1)) (inside (list i))) (loop (+ i 1))) 1))
        (set! g (lambda (x) (+ 1 (inside x))))
        (g 'last)";
    let report = ended(&mut lite_arena(1 << 21), "main", program, &LITE);
    assert_eq!(report, ended(&mut arena(), "main", program, &CompilerOptions::DEFAULT));
    assert_eq!(report.1.matches("in f (main:3)").count(), 4);
    assert!(report.1.starts_with("uncaught: last\n  in f") && report.1.contains("in g (main:9)"), "{report:?}");
}

/// `every` is a list of values of every kind, `try` returns the result of a procedure or what it raised, and `each` and `pairs` list the
/// results for every value and for every two values.
const EVERY_VALUE: &str = "(define (try f) (guard (e (#t (list 'raised (error-object-kind e) (error-object-message e) (length (error-object-irritants e))))) (f)))
    (define-table-type point (x y)) (define-table-type place (x y z))
    (define every (list 0 1 -1 3 7 -7 255 (expt 2 40) (- (expt 2 60) 1) (- (expt 2 60)) (expt 2 100) (- (expt 2 100)) 1/2 1.0 0.5 0.0 -0.0 (/ 0.0 0.0) 1e300
        #\\a #\\b #\\é \"\" \"a\" \"abcdefg\" \"abcdefgh\" (string-append \"abcd\" \"efgh\") \"héllo wörld, longer\" (make-string 600 #\\x) 'a 'b '#:a '#:b
        '() '(1 2 3) '(1 2 3) '(1 . 2) (list 'a (list \"b\")) #t #f #nil #none (void) (vector) (vector 1 \"a\") (vector 1 \"a\") {'a 1 'b 2} {\"a\" 1 7 'seven #\\a 'char 1.0 'one}
        (point 1 2) (place 1 2 3) (box 1) car (lambda (x) x) (make-coroutine void) (string->utf8 \"abc\")))
    (define (each f) (map (lambda (value) (try (lambda () (f value)))) every))
    (define (pairs f) (map (lambda (left) (map (lambda (right) (try (lambda () (f left right)))) every)) every))";

/// Checks that each of `results` is the same on both tiers after [`EVERY_VALUE`].
fn agree_on_every_value(results: &[&str]) {
    let programs: Vec<String> = results.iter().map(|result| format!("{EVERY_VALUE} {result}")).collect();
    let programs: Vec<&str> = programs.iter().map(String::as_str).collect();
    for (written, result) in each_on_both(&programs).iter().zip(results) {
        assert!(written.starts_with('('), "{result}: {written}");
    }
}

#[test]
fn a_short_intrinsic_agrees_on_every_kind_of_argument() {
    agree_on_every_value(&[
        "(each (lambda (x) (list (try (lambda () (length x))) (try (lambda () (string-length x))) (try (lambda () (table-length x))) (try (lambda () (char->integer x))))))",
        "(each (lambda (x) (list (point? x) (place? x) (try (lambda () x.x)) (try (lambda () (table-ref x 'z))))))",
        "(each (lambda (x) (list (vector-ref (vector x 1 x) 2) (unbox (box x)) (table-ref (point 1 x) 'y) (try (lambda () (vector x x x x x x x x x x))))))",
        "(pairs (lambda (x y) (quotient x y)))",
        "(pairs (lambda (x y) (remainder x y)))",
        "(pairs (lambda (x y) (bitwise-and x y)))",
        "(pairs (lambda (x y) (char=? x y)))",
        "(pairs (lambda (x y) (string-ref x y)))",
    ]);
}

#[test]
fn equality_agrees_on_every_two_values() {
    agree_on_every_value(&[
        "(pairs (lambda (x y) (string=? x y)))",
        "(pairs (lambda (x y) (list (eqv? x y) (equal? x y))))",
        // `case` compares with `eqv?`, or with `equal?` for a key such as a string.
        "(each (lambda (x) (case x ((0 1.0) 'number) ((a #\\a) 'a) ((#f ()) 'nothing) ((1267650600228229401496703205376) 'large) (else 'other))))",
        "(each (lambda (x) (list (member x every) (memv x every))))",
    ]);
}

#[test]
fn a_table_agrees_on_every_key() {
    agree_on_every_value(&[
        "(pairs (lambda (table key) (list (table-ref table key 'none) (table-has? table key))))",
        "(each (lambda (key) (let ((t {'a 1})) (table-set! t key 'new) (table-set! t key 'newer) (list (table-length t) (table-ref t key 'none) (table-ref t 'a)))))",
        "(each (lambda (table) (table-set! table 'a 1) (table-length table)))",
        "(let ((t {'a 1 \"b\" 2})) (table-freeze! t) (each (lambda (key) (table-set! t key 1))))",
        // Collections move the keys that a table is indexed by.
        "(define t (make-table)) (define keys (map (lambda (n) (list n)) '(1 2 3 4 5 6 7 8 9)))
         (define (fill n) (for-each (lambda (key) (table-set! t key n)) keys) (map (lambda (key) (table-ref t key 'lost)) keys))
         (define (go n) (if (= n 0) (list (fill 1)) (begin (make-vector 1000 n) (go (- n 1))))) (append (go 5000) (go 5000))",
    ]);
}

/// More functions than the loop remembers the code of, which call each other in turn.
#[test]
fn many_functions_call_each_other() {
    let mut program = String::from("(define calls '()) ");
    for number in 0..40 {
        let (next, far) = ((number + 1) % 40, (number * 7 + 3) % 40);
        program.push_str(&format!(
            "(define (f{number} n) (if (< n 1) {number} (let ((a (f{next} (- n 1))) (b (f{far} (- n 3)))) (set! calls (+ 1 0)) (remainder (+ (* a 31) b {number}) 1000003)))) "
        ));
    }
    program.push_str("(define (go n all) (if (= n 0) all (go (- n 1) (cons (f0 n) (cons (f17 n) all))))) (go 16 '())");
    assert!(on_both(&program).starts_with('('));
}

/// Events with optional fields: every site meets several shapes, tables that lack the field, and tables that change while it runs.
#[test]
fn sites_that_meet_many_shapes_read_and_write_every_table() {
    let program = "
        (define (event i)
          (let ((kind (remainder i 5)))
            (cond ((= kind 0) {'id i 'text \"a\"})
                  ((= kind 1) {'text \"a\" 'id i 'reply 1})
                  ((= kind 2) {'id i 'reply 2 'seen 0})
                  ((= kind 3) {'author 'ann 'pinned #t 'id i})
                  (else (let ((t (make-table))) (table-set! t i 'number) (table-set! t 'id i) t)))))
        (define (reply e) e.reply) (define (seen! e) (set! e.seen (+ 1 (table-ref e 'seen 0))))
        (define (walk i total replies none)
          (if (= i 4000)
              (list total replies none)
              (let ((e (event i)))
                (seen! e) (seen! e)
                (table-set! e 'id (+ (table-ref e 'id) 1))
                (walk (+ i 1) (+ total (table-ref e 'id) e.seen) (if (nil? (reply e)) replies (+ replies (reply e))) (if (table-ref e 'reply #f) none (+ none 1))))))
        (walk 0 0 0 0)";
    // The ids 0 to 3999 plus one each, and two for each event that was seen twice.
    assert_eq!(on_both(program), format!("({} 2400 2400)", 3999 * 4000 / 2 + 4000 + 8000));
}

/// Compiled code allocates a table of up to 16 keys itself, also one that is frozen from the start.
#[test]
fn a_table_literal_is_a_whole_table() {
    let mut fields = String::new();
    for key in 0..16 {
        fields.push_str(&format!("'k{key} (list n {key}) "));
    }
    let program = format!(
        "(define (three n) {{'a n 'b (list n) 'c \"x\"}})
        (define (fixed n) (table-freeze! {{'a n 'b (list n)}}))
        (define (sixteen n) {{{fields}}}) (define (seventeen n) {{{fields} 'k16 (list n 16)}})
        (define (kind-of thunk) (guard (e (#t (error-object-kind e))) (thunk)))
        (define (fill n acc) (if (= n 0) acc (fill (- n 1) (cons (list (three n) (fixed n) (sixteen n)) (if (= 0 (remainder n 200)) '() acc)))))
        (define kept (fill 3000 '()))
        (define (sum-of row) (+ (table-ref (car row) 'a) (car (table-ref (cadr row) 'b)) (cadr (table-ref (caddr row) 'k15))))
        (define t (three 1)) (define f (fixed 2))
        (table-set! t 'd 4) (table-set! t 'a 9) (table-delete! t 'b)
        (list t f (table-frozen? f) (table-frozen? t) (table-length f) (length kept) (apply + (map sum-of kept))
              (kind-of (lambda () (table-set! f 'a 1))) (kind-of (lambda () (table-set! f 'z 1))) (kind-of (lambda () (table-delete! f 'a)))
              (kind-of (lambda () (set! f.a 1))) (table-frozen? (table-copy f)) (equal? f (fixed 2)) (equal? f {{'b (list 2) 'a 2}})
              (table-length (sixteen 1)) (table-length (seventeen 1)) (table-ref (seventeen 5) 'k16)
              (let ((c (table-copy f))) (table-set! c 'a 7) (list c.a f.a)))"
    );
    let expected = "(#table((a . 9) (c . \"x\") (d . 4)) #table((a . 2) (b . (2))) #t #f 2 200 43200 immutable immutable immutable immutable #f #t #t 16 17 (5 16) (7 2))";
    assert_eq!(on_both(&program), expected);
}

/// Every way to write refuses a read-only key and takes the others, whatever kind of table it is and however often a site runs.
#[test]
fn read_only_keys_cannot_be_written() {
    let program = "
        (define (kind-of thunk) (guard (e (#t (error-object-kind e))) (thunk)))
        (define (fill! t keys) (for-each (lambda (key) (table-set! t key 1)) keys) t)
        (define (put! t v) (table-set! t 'id v)) (define (dot! t v) (set! t.id v)) (define (any! t key v) (table-set! t key v))
        (define (other! t v) (table-set! t 'name v) (set! t.name (+ t.name 1)) (any! t 'name (+ (table-ref t 'name) 1)))
        (define many (let loop ((n 0) (keys '())) (if (= n 80) keys (loop (+ n 1) (cons n keys)))))
        (define tables (list {'id 1 'name 1} (fill! (make-table) '(id name)) (fill! (make-table 8) '(id name)) (fill! (fill! (make-table) '(name id)) many)
                             (table-freeze! {'id 1 'name 1} 'id)))
        (define free (map table-copy tables))
        (define (writes t n)
          (let loop ((n n) (refused 0))
            (if (= n 0) (list refused (table-ref t 'id) t.name)
              (begin (other! t n)
                     (loop (- n 1) (+ refused (length (filter (lambda (kind) (eq? kind 'immutable))
                       (list (kind-of (lambda () (put! t n))) (kind-of (lambda () (dot! t n))) (kind-of (lambda () (any! t 'id n)))
                             (kind-of (lambda () (table-delete! t 'id))) (kind-of (lambda () (table-clear! t))))))))))))
        (for-each (lambda (t) (put! t 5) (dot! t 5) (any! t 'id 1)) (cdr (reverse free)))
        (for-each (lambda (t) (table-freeze! t 'id)) tables)
        (list (map (lambda (t) (writes t 100)) tables)
              (map (lambda (t) (list (table-frozen? t) (table-frozen? t 'id) (table-frozen? t 'name) (table-frozen? t 'absent))) tables)
              (map (lambda (t) (let ((c (table-copy t))) (table-set! c 'new 1) (list (kind-of (lambda () (put! c 2))) (table-frozen? c 'id) c.new))) tables)
              (kind-of (lambda () (table-freeze! {'a 1} 'b))) (kind-of (lambda () (table-freeze! 5 'b)))
              (let ((t {'a 1 'b 2 'c 3 'd 4 'e 5})) (table-freeze! t 'a 'b 'c 'd) (map (lambda (key) (table-frozen? t key)) '(a b c d e)))
              (let ((t (table-freeze! {'a 1 'b 2} 'a))) (table-freeze! t) (list (table-frozen? t) (table-frozen? t 'b) (kind-of (lambda () (table-set! t 'b 1))))))";
    let written = "(500 1 3)";
    let state = "(#f #t #f #f)";
    let copied = "(immutable #t 1)";
    let expected = format!(
        "(({written} {written} {written} {written} {written}) ({state} {state} {state} {state} {state}) ({copied} {copied} {copied} {copied} {copied}) \
         no-field wrong-type (#t #t #t #t #f) (#t #t immutable))"
    );
    assert_eq!(on_both(program), expected);
}

/// The compiler gives a literal its shape with the read-only keys, and replaces a table that stays local by variables. Neither may lose a refusal.
#[test]
fn a_literal_with_read_only_keys_refuses_to_change_them() {
    let program = "
        (define (kind-of thunk) (guard (e (#t (error-object-kind e))) (thunk)))
        (define (made n) (table-freeze! {'id n 'name \"x\"} 'id))
        (define (inside n) (let ((t (table-freeze! {'id n 'name 1} 'id))) (table-set! t 'name (+ n 1)) (set! t.name (+ t.name 1)) (+ t.id t.name)))
        (define (wrong n) (let ((t (table-freeze! {'id n 'name 1} 'id))) (table-set! t 'id 5) t.id))
        (define (dotted n) (let ((t (table-freeze! {'id n 'name 1} 'id))) (set! t.id 5) t.id))
        (define a (made 1)) (define b (made 2))
        (list a (inside 10) (kind-of (lambda () (wrong 1))) (kind-of (lambda () (dotted 1))) (kind-of (lambda () (set! a.id 3)))
              (begin (set! b.name \"y\") b) (table-frozen? a 'id) (table-frozen? a 'name)
              (kind-of (lambda () (table-freeze! {'id 1} 'nmae))))";
    let expected = "(#table((id . 1) (name . \"x\")) 22 immutable immutable immutable #table((id . 2) (name . \"y\")) #t #f no-field)";
    assert_eq!(on_both(program), expected);
}

/// Sealed and strict tables behave the same in every form a table can have, at sites that run once or often, and with keys that are constants or
/// computed.
#[test]
fn sealed_and_strict_tables_catch_wrong_keys() {
    let program = "
        (define (kind-of thunk) (guard (e (#t (error-object-kind e))) (thunk)))
        (define (fill! t keys) (for-each (lambda (key) (table-set! t key 1)) keys) t)
        (define many (let loop ((n 0) (keys '())) (if (= n 80) keys (loop (+ n 1) (cons n keys)))))
        (define (tables) (list {'x 1 'y 1} (fill! (make-table) '(x y)) (fill! (make-table 8) '(x y)) (fill! (fill! (make-table) '(y x)) many)))
        (define (reads t key)
          (list t.x (table-ref t 'x) (table-ref t 'x 5) (kind-of (lambda () t.z)) (kind-of (lambda () (table-ref t 'z))) (table-ref t 'z 5)
                (kind-of (lambda () (table-ref t key))) (table-ref t key 5) (table-has? t key) (table-has? t 'z)))
        (define (often t n) (let ((last (reads t 'nope))) (if (= n 0) last (often t (- n 1)))))
        (define (writes t) (list (kind-of (lambda () (set! t.z 5))) (kind-of (lambda () (table-set! t 'z 5))) (kind-of (lambda () (table-delete! t 'x)))
                                 (kind-of (lambda () (table-clear! t))) (begin (set! t.x (+ t.x 1)) (table-set! t 'x (+ t.x 1)) t.x)))
        (define plain (tables))
        (define strict (map table-strict! (tables)))
        (define sealed (map table-seal! (tables)))
        (for-each (lambda (t) (often t 80)) plain)
        (list (map (lambda (t) (often t 80)) plain) (map (lambda (t) (often t 80)) strict) (map (lambda (t) (often t 80)) plain)
              (map writes sealed) (map (lambda (t) (list (table-strict? t) (table-sealed? t) (table-strict? (table-copy t)) (table-sealed? (table-copy t)))) (append strict sealed))
              (map (lambda (t) (table-set! t 'z 3) (list t.z (table-strict? t))) strict)
              (kind-of (lambda () (let/tbl (nope) (car strict) nope))) (let/tbl (nope (other 'nope 7)) (car plain) (list nope other)) (let/tbl ((other 'nope 7)) (car strict) other))";
    let plain = "(1 1 1 #nil #nil 5 #nil 5 #f #f)";
    let strict = "(1 1 1 no-field no-field 5 no-field 5 #f #f)";
    let written = "(no-field no-field immutable immutable 3)";
    let expected = format!(
        "(({plain} {plain} {plain} {plain}) ({strict} {strict} {strict} {strict}) ({plain} {plain} {plain} {plain}) ({written} {written} {written} {written}) \
         ((#t #f #t #f) (#t #f #t #f) (#t #f #t #f) (#t #f #t #f) (#f #t #f #f) (#f #t #f #f) (#f #t #f #f) (#f #t #f #f)) ((3 #t) (3 #t) (3 #t) (3 #t)) no-field (#nil 7) 7)"
    );
    assert_eq!(on_both(program), expected);
}

/// The compiler makes sealed and strict literals with their shape, and replaces those that stay local by variables. Neither loses an error.
#[test]
fn sealed_and_strict_literals_catch_wrong_keys() {
    let program = "
        (define (kind-of thunk) (guard (e (#t (error-object-kind e))) (thunk)))
        (define (made n) (table-seal! (table-strict! {'x n 'y 2})))
        (define (sum n) (let ((t (table-seal! (table-strict! {'x n 'y 2})))) (set! t.x (+ t.x 1)) (+ t.x (table-ref t 'y) (table-ref t 'z 100))))
        (define (dot n) (let ((t (table-strict! {'x n}))) t.nope))
        (define (get n) (let ((t (table-strict! {'x n}))) (table-ref t 'nope)))
        (define (add n) (let ((t (table-seal! {'x n}))) (set! t.nope 1) t.x))
        (define fixed (table-freeze! (table-strict! {'x 1})))
        (define a (made 1)) (define b (made 5))
        (set! a.x 9)
        (list a b (table-sealed? b) (table-strict? b) (sum 1) (kind-of (lambda () (dot 1))) (kind-of (lambda () (get 1))) (kind-of (lambda () (add 1)))
              fixed.x (kind-of (lambda () fixed.y)) (kind-of (lambda () (table-ref fixed 'y))) (table-ref fixed 'y 3)
              (guard (e (#t (error-object-message e))) a.nope) (guard (e (#t (error-object-message e))) (table-ref a 'nope)))";
    let expected = "(#table((x . 9) (y . 2)) #table((x . 5) (y . 2)) #t #t 104 no-field no-field no-field 1 no-field no-field 3 \"no such field\" \"no such field\")";
    assert_eq!(on_both(program), expected);
}

#[test]
fn continuations_agree_on_both_tiers() {
    let written = each_on_both(&[
        "(+ 1 (call/cc (lambda (k) (k 1) 5)))",
        "(+ 1 (call/cc (lambda (k) 5)))",
        "(call-with-values (lambda () (call/cc (lambda (k) (k 1 2 3)))) list)",
        // A continuation that is entered three times.
        "(define saved #f) (define count 0)
         (define (run) (let ((x (call/cc (lambda (k) (set! saved k) 0)))) (set! count (+ count 1)) (if (< x 3) (saved (+ x 1)) (list x count))))
         (run)",
        // Each part of the recursion goes on once more with its old variables.
        "(define saved #f) (define again #t)
         (define (sum n) (if (= n 0) (call/cc (lambda (k) (set! saved k) 0)) (+ n (sum (- n 1)))))
         (define (run) (let ((total (sum 50))) (if again (begin (set! again #f) (saved 1000)) total)))
         (run)",
        "(define (find wanted items) (call/ec (lambda (return) (for-each (lambda (item) (if (eq? item wanted) (return 'found) #f)) items) 'missing)))
         (list (find 'b '(a b c)) (find 'd '(a b c)))",
        "(define late #f) (call/ec (lambda (k) (set! late k))) (guard (e (#t (error-object-message e))) (late 1))",
        "(define trail '()) (define (note x) (set! trail (cons x trail)))
         (define saved #f)
         (define (run) (let ((x (dynamic-wind (lambda () (note 'in)) (lambda () (call/cc (lambda (k) (set! saved k) 1))) (lambda () (note 'out))))) (if (< x 3) (saved (+ x 1)) (reverse trail))))
         (run)",
        // A tail call of `call/cc` leaves no record behind.
        "(define (loop n) (if (= n 0) 'done (call/cc (lambda (k) (loop (- n 1)))))) (loop 100000)",
        "(define (loop n) (if (= n 0) 'done (begin (call/cc (lambda (k) (k n))) (loop (- n 1))))) (loop 20000)",
        "(guard (e (#t (list 'caught e))) (call/cc (lambda (k) (raise 'inside))))",
        "(guard (e (#t (error-object-message e))) (call/cc 5))",
        "(guard (e (#t (error-object-message e))) (call/cc (lambda () 1)))",
        "(define co (make-coroutine (lambda () (+ 1 (call/cc (lambda (k) (co/yield 'paused) (k 41))))))) (list (co/resume co) (co/resume co))",
    ]);
    assert_eq!(written[4], "2275");
}

#[test]
fn marks_and_parameters_agree_on_both_tiers() {
    each_on_both(&[
        "(define p (make-parameter 5 (lambda (x) (* x 2)))) (list (p) (parameterize ((p 1)) (p)) (p))",
        "(define p (make-parameter 1)) (define q (make-parameter 2))
         (define (both) (list (p) (q)))
         (list (both) (parameterize ((p 10) (q 20)) (list (both) (parameterize ((q 30)) (both)) (both))) (both))",
        "(define p (make-parameter 1)) (guard (e (#t (list e (p)))) (parameterize ((p 2)) (raise (p))))",
        "(define p (make-parameter 1)) (define saved #f) (define again #t)
         (define (run) (let ((x (parameterize ((p 2)) (call/cc (lambda (k) (set! saved k) 0)) (p)))) (if again (begin (set! again #f) (saved 0)) (list x (p)))))
         (run)",
        "(define p (make-parameter 1))
         (define co (parameterize ((p 2)) (make-coroutine (lambda () (co/yield (p)) (parameterize ((p 3)) (co/yield (p))) (p)))))
         (list (co/resume co) (p) (co/resume co) (co/resume co) (p))",
        // The mark of a tail call takes the place of the one before it.
        "(define p (make-parameter 0)) (define (loop n) (if (= n 0) (p) (parameterize ((p n)) (loop (- n 1))))) (loop 50000)",
        "(define p (make-parameter 0)) (define (f) (values (p) 2)) (call-with-values (lambda () (parameterize ((p 1)) (f))) list)",
        "(define p (make-parameter 0)) (guard (e (#t (list (error-object-message e) (p)))) (parameterize ((p 1)) (5)))",
    ]);
}

/// Loads `library` as the module `lib` and then each of `programs`, on every pair of tiers and with the libraries of both tiers. A program
/// must write the same each time, and with `reports` also raise with the same report. Returns what they wrote.
fn on_every_mix(library: &str, programs: &[&str], reports: bool) -> Vec<String> {
    let tiers = [CompilerOptions::DEFAULT, LITE];
    let mut expected: Vec<String> = Vec::new();
    for setup in 0..8 {
        let mut repl = if setup & 1 == 0 {
            arena()
        } else {
            lite_arena(1 << 24)
        };
        let (first, second) = (&tiers[setup >> 1 & 1], &tiers[setup >> 2]);
        written(&mut repl, "lib", library, first);
        for (index, program) in programs.iter().enumerate() {
            let (raised, mut result) = ended(&mut repl, &format!("main{index}"), &format!("(require lib)\n{program}"), second);
            if raised && !reports {
                result.truncate(result.find('\n').unwrap_or(result.len()));
            }
            if setup == 0 {
                expected.push(result);
            } else {
                assert_eq!(result, expected[index], "lite libraries: {}, lite library: {}, lite program: {}\n{program}", setup & 1, setup >> 1 & 1, setup >> 2);
            }
        }
    }
    expected
}

#[test]
fn the_tiers_call_each_other_with_any_arguments() {
    let library = "(provide none one three six seven many optional either apply-it)
        (define (none) 'none) (define (one a) (list a)) (define (three a b c) (list c b a))
        (define (six a b c d e f) (list a b c d e f)) (define (seven a b c d e f g) (list g f e d c b a))
        (define (many a . rest) (list a rest)) (define (optional a (b 'b) (c (list a b)) . rest) (list a b c rest))
        (define either (case-lambda (() 0) ((a) (list 1 a)) ((a b . rest) (list 2 a b rest))))
        (define (apply-it f . args) (apply f args))";
    let program = "(define (gather . all) all) (define (two a b) (cons a b)) (define (last a b c d e f g h) h)
        (list (none) (one 1) (three 1 2 3) (six 1 2 3 4 5 6) (seven 1 2 3 4 5 6 7) (many 1) (many 1 2) (many 1 2 3 4 5 6 7 8 9)
              (optional 1) (optional 1 2) (optional 1 2 3) (optional 1 2 3 4 5 6 7 8) (either) (either 1) (either 1 2) (either 1 2 3 4 5 6 7 8)
              (apply-it gather) (apply-it gather 1 2 3 4 5 6 7 8) (apply-it two 1 2) (apply-it last 1 2 3 4 5 6 7 8)
              (apply seven '(1 2 3 4 5 6 7)) (map one '(1 2 3)) (map (lambda (x) (apply-it one x)) '(1 2)))";
    let mut programs = vec![program.to_string()];
    for wrong in ["(none 1)", "(three 1 2)", "(seven 1)", "(many)", "(optional)", "(apply-it (lambda (a b) a) 1)", "(apply-it 5 1)", "(5)"] {
        programs.push(format!("(guard (e (#t (error-object-message e))) {wrong})"));
    }
    let programs: Vec<&str> = programs.iter().map(String::as_str).collect();
    on_every_mix(library, &programs, false);
}

#[test]
fn control_crosses_the_tiers() {
    let library = "(provide call pass count-down twice in-order raises guarded co-of resume-it param with-param)
        (define (call f . args) (let ((result (apply f args))) result))
        (define (pass f . args) (apply f args))
        (define (count-down f n) (if (= n 0) 'done (f count-down (- n 1))))
        (define (twice f) (+ (f 1) (f 2)))
        (define (in-order before f after) (dynamic-wind before f after))
        (define (raises x) (raise x))
        (define (guarded f) (guard (e (#t (list 'library e))) (f)))
        (define (co-of f) (make-coroutine (lambda (x) (let ((y (f x))) (co/yield y) (f y)))))
        (define (resume-it co . args) (let ((result (apply co/resume co args))) result))
        (define param (make-parameter 'first))
        (define (with-param x f) (parameterize ((param x)) (f)))";
    let programs = [
        // Tail calls between the tiers use no stack.
        "(count-down (lambda (f n) (f (lambda (g m) (count-down (lambda (h k) 'end) m)) n)) 5)",
        "(define (bounce f n) (count-down bounce n)) (count-down bounce 200000)",
        "(define (deep n) (if (= n 0) 0 (+ 1 (call deep (- n 1))))) (deep 20000)",
        "(define (deep n) (if (= n 0) (raise 'bottom) (+ 1 (call deep (- n 1))))) (guard (e (#t (list 'main e))) (deep 2000))",
        "(call-with-values (lambda () (pass (lambda () (values 1 2 3)))) list)",
        "(guard (e (#t (list 'main e))) (raises 'a))",
        "(guarded (lambda () (raises 'b)))",
        "(guarded (lambda () (guard (e ((eq? e 'other) 'wrong)) (raise 'c))))",
        "(+ 1 (call/cc (lambda (k) (twice (lambda (x) (k x))))))",
        "(define saved #f) (define count 0)
         (define (run) (let ((x (twice (lambda (n) (call/cc (lambda (k) (if (= n 1) (set! saved k) #f) n)))))) (set! count (+ count 1)) (if (< count 3) (saved (* 10 count)) (list x count))))
         (run)",
        "(define trail '()) (define (note x) (lambda () (set! trail (cons x trail))))
         (call/ec (lambda (k) (in-order (note 'in) (lambda () (k 1)) (note 'out)))) (guard (e (#t #f)) (in-order (note 'in) (lambda () (raise 1)) (note 'out))) (reverse trail)",
        "(define co (co-of (lambda (x) (co/yield (list 'inner x)) (list 'end x)))) (list (resume-it co 1) (resume-it co 2) (resume-it co 3) (resume-it co))",
        "(define co (make-coroutine (lambda () (twice (lambda (x) (co/yield x)))))) (list (resume-it co) (resume-it co 5) (resume-it co 6))",
        "(define co (co-of (lambda (x) (raise (list 'failed x))))) (guard (e (#t e)) (resume-it co 1))",
        "(define seen '()) (define co (co-of (lambda (x) (in-order void (lambda () (co/yield x)) (lambda () (set! seen 'closed)))))) (resume-it co 1) (co/close co) seen",
        "(list (param) (with-param 'second (lambda () (list (param) (call param)))) (parameterize ((param 'third)) (call (lambda () (param)))) (param))",
        "(guard (e (#t (list e (param)))) (with-param 'second (lambda () (raise (param)))))",
        "(let loop ((n 0) (kept '())) (if (< n 3000) (loop (+ n 1) (call cons (make-vector 20 n) (if (= 0 (remainder n 50)) '() kept))) (length kept)))",
    ];
    on_every_mix(library, &programs, false);
}

#[test]
fn reports_cross_the_tiers() {
    let library = "(provide middle)\n(define (middle f)\n  (+ 1 (f 5)))";
    let reports = on_every_mix(library, &["(define (inner x)\n  (+ 1 (car x)))\n(define (outer)\n  (+ 1 (middle inner)))\n(+ 1 (outer))"], true);
    for name in ["inner", "middle", "outer"] {
        assert!(reports[0].contains(name), "{}", reports[0]);
    }
}

#[test]
fn a_macro_of_one_tier_is_used_on_the_other() {
    let library = "(provide twice swap)
        (define-syntax twice (syntax-rules () ((_ x) (let ((y x)) (list y y)))))
        (define-syntax swap (lambda (stx) (syntax-case stx () ((_ a b) (syntax (list b a))))))";
    assert_eq!(on_every_mix(library, &["(list (twice (+ 1 2)) (swap 1 2))"], false), ["((3 3) (2 1))"]);
}

#[test]
fn slots_of_functions_that_are_gone_are_used_again() {
    let mut repl = lite_arena(1 << 24);
    // Each module has the name of the one before it, so nothing uses that one any more.
    for round in 0..300 {
        let text = format!("(define kept (map (lambda (x) (lambda () (+ x {round}))) '(1 2 3))) (define (f) ((car kept))) (f)");
        repl.loaded.clear();
        assert_eq!(written(&mut repl, "again", &text, &LITE), (round + 1).to_string());
    }
}

#[test]
fn a_procedure_without_clauses_refuses_every_call_on_both_tiers() {
    let written = each_on_both(&[
        "(define none (case-lambda)) (list (procedure? none) (guard (e (#t (error-object-message e))) (none)) (guard (e (#t (error-object-message e))) (none 1 2)))",
    ]);
    assert_eq!(written, ["(#t \"wrong number of arguments\" \"wrong number of arguments\")"]);
}

/// A raise looks at all guards of each function that it passes, so it pays for them.
#[test]
fn a_raise_pays_for_the_guards_that_it_looks_at() {
    let depth = 1000;
    let mut left = Vec::new();
    for count in [1, 200] {
        let mut repl = lite_arena(1 << 24);
        let guards = "(guard (e (#t 0)) (f)) ".repeat(count);
        let deep = format!(
            "(provide deep) (define f #f) (set! f (lambda () 1))
             (define (deep n) (cond ((= n 0) (raise 1)) ((< n 0) (list {guards})) (else (+ 1 (deep (- n 1))))))"
        );
        written(&mut repl, "deep", &deep, &LITE);
        let program = format!("(require deep) (guard (e (#t e)) (deep {depth}))");
        assert_eq!(written(&mut repl, "main", &program, &LITE), "1");
        left.push(repl.runtime.work_left());
    }
    // A load pays for its compile in units of 1,024, rounded up, and the arena's random hash seed changes what a compile costs a little.
    assert!(left[0] - left[1] >= 199 * depth - 2 * 1024, "{left:?}");
}

/// Only the call has the arguments that compiled code passes to a bytecode function. They stay alive if the call has to make room on the
/// stack first, for which a stress build collects.
#[test]
fn a_call_from_compiled_code_that_grows_the_stack_keeps_its_arguments() {
    let mut repl = arena();
    // An assigned variable keeps the compiler from inlining `call`.
    let library = "(provide call) (define call #f) (set! call (lambda (f n) (let ((result (f (list n) (vector n 'b) (list n 'c)))) (+ result 1))))";
    written(&mut repl, "library", library, &CompilerOptions::DEFAULT);
    let program = "(require library)
        (define (deep a b . c) (let ((n (car a))) (if (= n 0) 0 (let ((below (call deep (- n 1)))) (if (equal? (list a b c) (list (list n) (vector n 'b) (list (list n 'c)))) below 'lost)))))
        (call deep 5000)";
    assert_eq!(written(&mut repl, "main", program, &LITE), "5001");
}

/// The larger stack fits only once the garbage is gone, so the call has to collect first.
#[test]
fn a_call_from_compiled_code_collects_to_make_room_on_the_stack() {
    let mut repl = lite_arena(12 << 20);
    let library = "(provide call) (define call #f) (set! call (lambda (f n) (let ((result (f n))) (+ result 1))))";
    written(&mut repl, "library", library, &CompilerOptions::DEFAULT);
    let count = 900;
    let (bindings, names) = (wide_bindings(count), wide_names(count));
    let program = format!(
        "(require library) (define step #f) (set! step (lambda (n) (+ n 1))) (define kept (make-vector 600000 0))
         (define (wide n) (let ({bindings}) (make-vector 1000 0) (if (= n 0) 0 (+ (call wide (- n 1)) (- (+ {names}) {})))))
         (wide 300)",
        count * (count + 1) / 2
    );
    assert_eq!(written(&mut repl, "main", &program, &LITE), "300");
}

/// Each function needs another number of registers, and a new coroutine starts with a small stack, so that some call finds room for the
/// arguments but not for all registers.
#[test]
fn a_call_from_compiled_code_makes_room_for_all_registers() {
    let mut repl = arena();
    // An assigned variable keeps the compiler from inlining `call`.
    let library = "(provide call) (define call #f) (set! call (lambda (f n) (let ((result (f n))) (+ result 1))))";
    written(&mut repl, "library", library, &CompilerOptions::DEFAULT);
    for count in 1..40 {
        let (bindings, names) = (wide_bindings(count), wide_names(count));
        let program = format!(
            "(require library) (define step #f) (set! step (lambda (n) (+ n 1)))
             (define (wide n) (let ({bindings}) (if (= n 0) 0 (+ (call wide (- n 1)) (- (+ {names}) {})))))
             (co/resume (make-coroutine wide) 100)",
            count * (count + 1) / 2
        );
        assert_eq!(written(&mut repl, &format!("main{count}"), &program, &LITE), "100", "{count} variables");
    }
}

/// What a called function did with the marks, or that it made a tail call, is over once it has returned.
#[test]
fn a_return_across_the_tiers_leaves_nothing_behind() {
    let library = "(provide p marked two none same fails)
        (define p (make-parameter 0)) (define marked #f) (define two #f) (define none #f) (define same #f) (define fails #f) (define id #f)
        (set! id (lambda (x) x)) (set! marked (lambda (x) (parameterize ((p x)) (id (p))))) (set! same (lambda (x) (id x)))
        (set! two (lambda () (values 1 2))) (set! none (lambda () (values))) (set! fails (lambda () (+ 1 (car 5))))";
    let programs = [
        "(define (f) (let* ((before (marked 1)) (inside (parameterize ((p 2)) (let* ((x (marked 3)) (y (p))) (list x y (marked 4) (p)))))) (list before inside (p)))) (f)",
        "(define (f) (let ((before (marked 1))) (parameterize ((p 2)) (let* ((x (marked 3)) (y (p))) (list before x y))))) (list (f) (p))",
        "(define (kind f) (guard (e (#t (error-object-kind e))) (+ 1 (f)))) (list (kind two) (kind none))",
        "(define (f) (let ((x (two))) x)) (guard (e (#t (error-object-kind e))) (f))",
        "(call-with-values two list)",
    ];
    let results = on_every_mix(library, &programs, false);
    assert_eq!(results, ["(1 (3 2 4 2) 0)", "((1 3 2) 0)", "(value-count value-count)", "value-count", "(1 2)"]);
    let reports = on_every_mix(library, &["(define (f)\n  (+ (same 1) (fails)))\n(+ 1 (f))"], true);
    assert!(!reports[0].contains("tail"), "{}", reports[0]);
}

#[test]
fn a_case_compares_its_keys_as_eqv_does() {
    let results = each_on_both(&[
        "(define (pick x) (case x ((100000000000000000000) 'big) ((1/3) 'third) ((1.5) 'flonum) ((one) 'symbol) ((#:one) 'keyword) (else 'none)))
         (map pick (list (expt 10 20) (+ 1 (expt 10 20)) (/ 2 6) (/ 3.0 2) 1 (string->symbol \"one\") 'two '#:one '#:two \"one\" #f))",
    ]);
    assert_eq!(results, ["(big none third flonum none symbol none keyword none none none)"]);
}

/// Compiled code answers most comparisons without the runtime. Each value is compared with each other one, and what is the same is known from
/// how the values are grouped.
#[test]
fn values_compare_alike_with_and_without_the_runtime() {
    // The values of a group are `equal?`, and no value of another group is.
    let groups = "(define big (expt 10 30)) (define long (make-string 600 #\\a)) (define zero (- 1.0 1.0))
         (define groups (list
           (list 5 (+ 2 3)) (list -5) (list 5.0 (/ 10.0 2)) (list big (* big 1)) (list (/ 1 3) (/ 2 6)) (list 0.0) (list -0.0)
           (list (/ zero zero) (- (/ zero zero)) (string->number \"+nan.0\") (sqrt (/ zero zero)))
           (list #t) (list #f) (list #nil) (list #none) (list '()) (list #\\a) (list 'one (string->symbol \"one\")) (list 'two) (list '#:one)
           (list \"\" (string-append)) (list \"short\" (string-append \"sh\" \"ort\")) (list \"one\") (list \"a longer text\" (string-append \"a longer\" \" text\"))
           (list \"a longer tex_\") (list \"été\" (string-append \"ét\" \"é\"))
           (list long  (string-append long \"\") (make-string 600 #\\a) (string-append (make-string 599 #\\a) \"a\")) (list (string-append (make-string 599 #\\a) \"b\"))
           (list (make-string 500 #\\a) (substring long 0 500) (substring (string-append \"b\" long) 1 501)) (list (make-string 100 #\\a) (substring (make-string 150 #\\a) 7 107))
           (list (list 1 \"two\")  (list 1 (string-append \"t\" \"wo\"))) (list (vector 1 2)  (vector 1 2)) (list (make-table)) (list car)))";
    let results = each_on_both(&[
        &format!("{groups}
         (define wrong '())
         (define (check first second same)
           (if (eq? (equal? first second) same) #t (set! wrong (cons (list 'equal? first second) wrong)))
           (if (and (eqv? first second) (not same)) (set! wrong (cons (list 'eqv? first second) wrong)) #t)
           (if (and same (number? first) (not (eqv? first second))) (set! wrong (cons (list 'eqv? first second) wrong)) #t)
           (if (and (string? first) (string? second) (not (eq? (string=? first second) same))) (set! wrong (cons (list 'string=? first second) wrong)) #t))
         (for-each (lambda (group) (for-each (lambda (other)
             (for-each (lambda (first) (for-each (lambda (second) (check first second (eq? group other))) other)) group)) groups)) groups)
         wrong"),
        "(define (kind name) (case name ((\"ban\" \"unban\") 1) ((\"a longer command name\") 2) ((\"kick\") 3) (else 4)))
         (map kind (list \"ban\" (string-append \"un\" \"ban\") (string-append \"a longer \" \"command name\") \"kick\" \"kicks\" 'ban 5 (make-string 600 #\\k)))",
        "(define (same a b) (string=? a b)) (list (guard (e (#t (error-object-kind e))) (same 'a \"a\")) (guard (e (#t (error-object-kind e))) (same \"a\" 1)) (guard (e (#t (error-object-kind e))) (same 1 1)))",
    ]);
    assert_eq!(results, ["()", "(1 1 2 3 4 4 4 4)", "(wrong-type wrong-type wrong-type)"]);
}

/// The word of a number can be as far from a first key that is no number as a value is, and that value may be the same number. The last value of a
/// table with a full array is at the end of the array.
#[test]
fn a_number_key_is_not_mistaken_for_a_value() {
    let program = "
        (define twin 2147483655)
        (define (make n)
          (let ((t (make-table)))
            (table-set! t #t twin)
            (let loop ((i 1)) (if (< i n) (begin (table-set! t (- i) (+ twin i)) (loop (+ i 1))) t))))
        (define (try n)
          (let* ((t (make n)) (k (+ twin (- n 1))) (last (if (= n 1) #t (- 1 n))) (found (table-ref t k)) (other (table-ref t k 'none)))
            (table-set! t k 'new)
            (list found other (table-ref t k) (table-ref t last) (table-length t))))
        (let loop ((n 1) (wrong '()))
          (if (> n 40) wrong
              (let ((result (try n)))
                (loop (+ n 1) (if (equal? result (list #nil 'none 'new (+ twin (- n 1)) (+ n 1))) wrong (cons (cons n result) wrong))))))";
    assert_eq!(on_both(program), "()");
}

/// The small loop does the arithmetic of flonums whose results need no memory. Anything else goes to the runtime.
#[test]
fn arithmetic_agrees_for_every_pair_of_numbers() {
    let program = "
        (define x 0) (define y 0)
        (define (kind-of thunk) (guard (e (#t (error-object-kind e))) (thunk)))
        (define (results)
          (list (+ x y) (- x y) (* x y) (kind-of (lambda () (bitwise-and x y)))
                (= x y) (< x y) (<= x y) (> x y) (>= x y) (branches x y)))
        ; A condition on parameters jumps without a boolean in between.
        (define branches #f)
        (set! branches (lambda (x y) (list (if (= x y) 1 0) (if (< x y) 1 0) (if (<= x y) 1 0) (if (> x y) 1 0) (if (>= x y) 1 0))))
        (define operands
          (list 0 1 -3 0.0 -0.0 0.1 -2.5 1e300 -1e300 1e-310 (/ 1.0 0.0) (/ 0.0 0.0) 2147483647 2147483648 -2147483648 -2147483649
                9007199254740992 9007199254740993 4611686018427387903 -4611686018427387904 9223372036854775808 1/3))
        (map (lambda (a) (map (lambda (b) (set! x a) (set! y b) (results)) operands)) operands)";
    let found = on_both(program);
    // An exact 0 times a flonum is an exact 0, and a sum of flonums can be -0.0.
    assert!(found.contains("(0.1 -0.1 0 "), "{found}");
    assert!(found.contains("(-0.0 0.0 0.0 "), "{found}");
}

/// A step at the end of a round and the jump back are one operation.
#[test]
fn a_loop_steps_in_every_direction_and_past_the_fixnums() {
    let program = "
        (define (up from to) (let loop ((sum 0) (i from)) (if (< i to) (loop (+ sum i) (+ i 1)) (list i sum))))
        (define (down from) (let loop ((count 0) (i from)) (if (> i 0) (loop (+ count 1) (+ i -3)) (list i count))))
        (define (past from) (let loop ((left 3) (i from)) (if (= left 0) i (loop (- left 1) (+ i 100)))))
        (define (same n) (let loop ((i 0)) (if (< i n) (loop (+ i 1)) i)))
        (define (nested n) (let outer ((all 0) (i 0)) (if (= i n) all (outer (let inner ((s all) (j 0)) (if (= j i) s (inner (+ s 1) (+ j 1)))) (+ i 1)))))
        (list (up 0 3000) (up 0.5 4) (down 10) (down 10.5) (past 4611686018427387800) (past 1/2) (same 100000) (nested 30)
              (guard (e (#t (error-object-kind e))) (past 'one)))";
    assert_eq!(
        on_both(program),
        "((3000 4498500) (4.5 8.0) (-2 4) (-1.5 4) 4611686018427388100 601/2 100000 435 wrong-type)"
    );
}

/// The program of the tests of computed keys: `(try table keys)` reads each key, writes it, and reads it again.
const KEYED: &str = "
    (define (get t k) (guard (e (#t (error-object-kind e))) (table-ref t k)))
    (define (put! t k v) (guard (e (#t (error-object-kind e))) (table-set! t k v) 'set))
    (define (try t keys) (map (lambda (k) (let* ((before (get t k)) (put (put! t k (list k)))) (list before put (get t k)))) keys))
    (define (filled first count) (let ((t (make-table))) (let loop ((i 0)) (if (< i count) (begin (table-set! t (+ first i) (* i i)) (loop (+ i 1))) t))))
    (define (without t . keys) (for-each (lambda (k) (table-delete! t k)) keys) t)
    (define (frozen t . keys) (apply table-freeze! t keys) t)
    (define keys (list 1 2 5 0 -1 6 1000 4611686018427387903 -4611686018427387904 1.0 'name \"text\" #t))";

#[test]
fn a_computed_key_finds_its_entry_in_every_table() {
    let program = format!(
        "{KEYED}
        (define gaps (make-table)) (table-set! gaps 1 'one) (table-set! gaps 5 'five) (table-set! gaps 2 'two)
        (define mixed (make-table)) (table-set! mixed 'name 'a) (table-set! mixed 1 'one) (table-set! mixed 2 'two)
        (list (try (filled 1 5) keys) (try (filled -1 9) keys) (try gaps keys) (try mixed keys) (try (without (filled 1 5) 1) keys)
              (try (without (filled 1 5) 2 5) keys) (try (frozen (filled 1 5)) keys) (try (frozen (filled 1 5) 2) keys)
              (try {{'name 1 'id 2}} keys) (try (make-table) keys) (try 5 keys))"
    );
    let found = on_both(&program);
    assert!(found.starts_with("(((0 set (1)) (1 set (2)) (16 set (5)) (#nil set (0)) "), "{found}");
    assert!(found.contains("(0 immutable 0)"), "{found}");
}

/// A write to an old table has to tell the collector about a new value. The long list keeps full collections busy while the program goes on.
#[test]
fn old_tables_keep_what_is_written_under_computed_and_constant_keys() {
    let program = "
        (define (long n all) (if (= n 0) all (long (- n 1) (cons (list n) all))))
        (define ballast (long 40000 '()))
        (define rows (make-table))
        (define (fill i) (if (< i 200) (begin (table-set! rows i (list i)) (fill (+ i 1)))))
        (fill 0)
        (define fields {'left 0 'right 0})
        (define (churn n) (if (= n 0) 0 (begin (list n n n) (churn (- n 1)))))
        (define (round! n)
          (let loop ((i 0)) (if (< i 200) (begin (table-set! rows i (list n i)) (loop (+ i 1)))))
          (table-set! fields 'left (list n 'left)) (table-set! fields 'right (list n 'right)))
        (define (right? n)
          (let loop ((i 0))
            (if (= i 200) (and (equal? fields.left (list n 'left)) (equal? fields.right (list n 'right)))
                (and (equal? (table-ref rows i) (list n i)) (loop (+ i 1))))))
        (define kept (let loop ((n 0) (good 0)) (if (= n 60) good (begin (churn 5000) (round! n) (churn 5000) (loop (+ n 1) (if (right? n) (+ good 1) good))))))
        (list (length ballast) kept)";
    assert_eq!(on_both(program), "(40000 60)");
}

/// A step also runs the comparison that its loop begins with. It must end each loop where that comparison does.
#[test]
fn a_step_ends_its_loop_where_the_comparison_does() {
    let mut loops = String::new();
    let mut names = String::new();
    for (index, test) in ["(= i n)", "(< i n)", "(<= i n)", "(> i n)", "(>= i n)", "(= i 5)", "(< i 5)", "(<= i 5)", "(> i 5)", "(>= i 5)"].iter().enumerate() {
        for (step, next) in ["(+ i 1)", "(- i 1)", "(+ i -2)", "(- i -2)", "(+ i 127)", "(- i 127)", "(- i -128)"].iter().enumerate() {
            // One loop goes on while the test holds, and the other one until it does.
            for (kind, body) in [format!("(if (and {test} (< c 12)) (loop (+ c 1) {next}) (list i c))"), format!("(if {test} (list i c) (if (< c 12) (loop (+ c 1) {next}) 'more))"),
                format!("(if {test} (if (< c 12) (loop (+ c 1) {next}) 'more) (list i c))")].iter().enumerate()
            {
                let name = format!("loop-{index}-{step}-{kind}");
                loops += &format!("(define ({name} from n) (let loop ((c 0) (i from)) {body}))\n");
                names += &format!(" {name}");
            }
        }
    }
    let program = format!(
        "{loops}
        (define starts (list 0 5 9 -3 2.5 4611686018427387903 -4611686018427387904 9223372036854775808 1/2))
        (define limits (list 5 0 7.0 4.5 4611686018427387904 -4611686018427387904))
        (map (lambda (f) (map (lambda (from) (map (lambda (n) (f from n)) limits)) starts)) (list{names}))"
    );
    let found = on_both(&program);
    assert!(found.contains("more") && found.contains("(5 5)") && found.contains("4611686018427387904"), "{}", &found[..400]);
}

#[test]
fn a_loop_reads_its_limit_anew_in_every_round() {
    let program = "
        (define (shrinking n) (let loop ((n n) (i 0)) (if (< i n) (loop (- n 2) (+ i 1)) (list n i))))
        (define (assigned) (let ((limit 10) (seen 0)) (let loop ((i 0)) (if (< i limit) (begin (set! seen (+ seen 1)) (if (= i 3) (set! limit 6) #f) (loop (+ i 1))) (list i seen)))))
        (define (turning) (let loop ((i 0) (limit 3)) (if (= i limit) (if (= limit 3) (loop i 8.0) (list i limit)) (loop (+ i 1) limit))))
        ; The last step before the jump is not the one that the loop tests, or not one of its variables.
        (define five #f) (define step #f) (set! five 5) (set! step 1)
        (define (halved end) (let loop ((j 40) (i 0)) (if (= j end) i (loop (quotient j 2) (+ i 1)))))
        (define (restarted n k) (let loop ((c 0) (i 0)) (if (< c 4) (loop (+ c k) (+ n 1)) i)))
        (define (inner n) (let outer ((i n) (all '())) (if (> i 0) (outer (- i 1) (cons (let loop ((j i)) (if (> j 1) (loop (- j 1)) j)) all)) (list i all))))
        (define (by-name) (rg/loop next ([i 10] [c 0]) (if (<= i 0) (rg/break next (list i c)) (rg/continue next (- i 3) (+ c 1)))))
        (define (fails from) (guard (e (#t (list (error-object-message e) (error-object-irritants e)))) (let loop ((i from)) (if (= i 0) i (loop (- i 1))))))
        ; Here the step itself fails.
        (define (up from) (guard (e (#t (error-object-irritants e))) (let loop ((i from)) (if (null? i) i (loop (+ i 1))))))
        (define (down from) (guard (e (#t (error-object-irritants e))) (let loop ((i from)) (if (null? i) i (loop (- i 1))))))
        (list (shrinking 10) (assigned) (turning) (halved five) (restarted five step) (inner 4) (by-name) (fails 'one) (fails \"text\") (fails 7) (up 'one) (down 'one))";
    let found = on_both(program);
    assert!(found.starts_with("((2 4) (6 6) (8 8.0) 3 6 (0 (1 1 1 1)) (-2 4) ") && found.ends_with(" 0 (one 1) (one 1))"), "{found}");
}

/// The counter of a loop may change after the other variables. No program can tell, whatever the other arguments do.
#[test]
fn a_counter_that_changes_last_cannot_be_told_apart() {
    let program = "
        (define seen '())
        (define (note x) (set! seen (cons x seen)) x)
        (define (calls n) (let loop ((i 0) (all '())) (if (< i n) (loop (+ i 1) (cons (note i) all)) (list i all))))
        (define (both n) (let loop ((i 0) (j n)) (if (< i j) (loop (+ i 1) (- j (note 1))) (list i j))))
        (define (crossed n) (let loop ((i 0) (last 'none)) (if (= i n) (list i last) (loop (+ i 1) (note (+ i 1))))))
        (define (set) (let loop ((i 0) (all '())) (if (< i 9) (loop (+ i 1) (begin (set! i (+ i 2)) (cons i all))) (list i all))))
        (define (captured) (let loop ((i 0) (all '())) (if (< i 3) (loop (+ i 1) (cons (lambda () i) all)) (map (lambda (f) (f)) all))))
        (define saved #f)
        (define rounds 0)
        (define (again)
          (let ((found (let loop ((i 0) (all '())) (if (< i 4) (loop (+ i 1) (cons (call/cc (lambda (k) (if (= i 1) (set! saved k) #f) i)) all)) (list i all)))))
            (set! rounds (+ rounds 1))
            (if (< rounds 3) (saved (* rounds 10)) (list rounds found))))
        ; The counter is no number, so the step fails, and it comes before the call.
        (define (fails from) (guard (e (#t (error-object-message e))) (let loop ((i from) (all '())) (if (null? i) all (loop (+ i 1) (note 'late))))))
        (define (compared from) (guard (e (#t (error-object-message e))) (let loop ((i from) (all '())) (if (< i 3) (loop (+ i 1) (note 'late)) all))))
        (define results (list (calls 3) (both 5) (crossed 3) (set) (captured) (again) (compared 'one)))
        ; Nothing says that the variable which the step reads holds a number.
        (define (other from) (guard (e (#t 'failed)) (let loop ((i from) (n 0)) (if (= n 3) n (loop (+ i 1) (note 'late))))))
        (define (crossing from) (guard (e (#t 'failed)) (let loop ((i 0) (j from)) (if (< i 3) (loop (+ j 1) (note 'late)) j))))
        (define (changed) (guard (e (#t 'failed)) (let loop ((i 0) (all '())) (if (< i 3) (begin (set! i 'one) (loop (+ i 1) (note 'late))) all))))
        (define before (length seen))
        (fails 'one)
        (list results before (list (other 'one) (crossing 'one) (changed)) (length seen))";
    let found = on_both(program);
    assert!(found.starts_with("(((3 (2 1 0)) (3 2) (3 3) (9 (10 9 8 7 6 5 4 3 2)) (2 1 0) (3 (4 (3 2 20 0)))") && found.ends_with(" 9 (failed failed failed) 9)"), "{found}");
}

/// Compiled code makes no boolean for a test that only its branch reads. The branch must go where the value would send it.
#[test]
fn a_test_decides_the_same_as_a_branch_and_as_a_value() {
    let mut program = String::from("(define (caught f a b) (guard (e (#t (error-object-irritants e))) (f a b)))\n");
    let mut names = String::new();
    let tests = ["(< a b)", "(<= a b)", "(> a b)", "(>= a b)", "(= a b)", "(= a 5)", "(< 5 a)", "(eq? a b)", "(eq? a 5)", "(null? a)", "(pair? a)", "(not a)", "(rg/intr fixnum? a)", "(string? a)", "(symbol? a)", "(boolean? b)", "(procedure? a)", "(number? a)"];
    for (index, test) in tests.iter().enumerate() {
        for (place, body) in [
            format!("(let ((held {test})) (list held (if held 'yes 'no)))"),
            format!("(if {test} 'yes 'no)"),
            format!("(if (not {test}) 'no 'yes)"),
            // The arms meet again, and go on with a value that they changed.
            format!("(let ((c 1)) (if {test} (set! c (list a c)) #f) (list c b))"),
            format!("(and {test} (or (eq? a b) {test}) (list b))"),
            // The jump back is in one arm, and then in the other.
            format!("(let loop ((n 0) (a a)) (if {test} (if (= n 3) (list n a) (loop (+ n 1) a)) (list 'out n)))"),
            format!("(let loop ((n 0) (a a)) (if {test} (list 'out n) (if (= n 3) (list n a) (loop (+ n 1) a))))"),
            // An error goes to the guard around the branch.
            format!("(let ((kept (list a b))) (guard (e (#t (list 'inner kept))) (if {test} (list 'yes kept) (list 'no kept))))"),
        ].iter().enumerate()
        {
            program += &format!("(define (test-{index}-{place} a b) {body})\n");
            names += &format!(" test-{index}-{place}");
        }
    }
    program += &format!("
        (define values (list 5 -5 0 5.0 4.5 -0.0 4611686018427387904 1/2 \"s\" 'x '() '(1) #t #f #nil car))
        (define tests (vector{names}))
        (define (all f) (map (lambda (a) (map (lambda (b) (caught f a b)) values)) values))
        (let loop ((n 0) (found '())) (if (= n (vector-length tests)) found (loop (+ n 1) (cons (all (vector-ref tests n)) found))))");
    let found = on_both(&program);
    for part in ["yes", "no", "(out 0)", "(3 5)", "(inner (5 x))", "(x 5)"] {
        assert!(found.contains(part), "nothing gives {part}");
    }
}

/// A `receive` that takes all results as a list makes the list in place, or none at all if it only passes the results on. What the program does with the
/// list, and in which order things run, stays the same.
#[test]
fn the_list_of_a_receive_is_made_in_place() {
    let written = on_both(
        r#"
        (define many #f) (set! many (lambda (n) (if (= n 0) (values) (if (= n 1) 'one (values n 'more 'values)))))
        (define seen '())
        (define note (lambda (x) (set! seen (cons x seen)) x))
        (define echo (lambda () (make-coroutine (lambda all (let loop ((all all)) (loop (call-with-values (lambda () (apply co/yield all)) list)))))))
        (define kept #f) (set! kept 'kept)
        (define call #f) (set! call (lambda (thunk) (thunk)))
        (define (results thunk) (call-with-values thunk (lambda all all)))
        (define tests (list
          (lambda (n) (rg/intr receive (lambda all all) (lambda () (many n))))
          (lambda (n) (rg/intr receive (lambda all (list all all (length all))) (lambda () (many n))))
          (lambda (n) (rg/intr receive (lambda all (set! all (cons 'first all)) all) (lambda () (many n))))
          (lambda (n) (rg/intr receive (lambda all (lambda () all)) (lambda () (many n))))
          (lambda (n) (results (lambda () (rg/intr receive (lambda all (rg/intr/apply values 'a kept all)) (lambda () (many n))))))
          ; The lambda that gets the results reads the list too.
          (lambda (n) (results (lambda () (rg/intr receive (lambda all (rg/intr apply (lambda more (list all more)) all)) (lambda () (many n))))))
          (lambda (n) (results (lambda () (rg/intr receive (lambda all (rg/intr apply list all all)) (lambda () (many n))))))
          ; The producer changes a variable that is read after it, and the operands have effects of their own.
          (lambda (n) (let ((x 1)) (results (lambda () (rg/intr receive (lambda all (rg/intr/apply values x all)) (lambda () (set! x 2) (many n)))))))
          (lambda (n) (let ((x 1)) (results (lambda () (rg/intr receive (lambda all (rg/intr/apply values x all)) (lambda () (call (lambda () (set! x 2) (many n)))))))))
          (lambda (n) (results (lambda () (rg/intr receive (lambda all (rg/intr/apply values (note 'after) all)) (lambda () (note 'before) (many n))))))
          (lambda (n) (results (lambda () (rg/intr receive (lambda all (rg/intr/apply values 'r all)) (lambda () (rg/intr co/resume (echo) n n))))))
          (lambda (n) (results (lambda () (rg/intr receive (lambda all (rg/intr/apply values 'r all)) (lambda () (rg/intr/apply co/resume (echo) (list n 'x)))))))
          (lambda (n) (results (lambda () (guard (e (#t (values 'caught e))) (rg/intr receive (lambda all (rg/intr/apply values 'g all)) (lambda () (if (= n 1) (raise 'boom) (many n))))))))))
        (define (show x) (if (procedure? x) (x) x))
        (list (map (lambda (test) (map (lambda (n) (show (test n))) '(0 1 3))) tests) seen)
        "#,
    );
    let expected = [
        "(() (one) (3 more values))",
        "((() () 0) ((one) (one) 1) ((3 more values) (3 more values) 3))",
        "((first) (first one) (first 3 more values))",
        "(() (one) (3 more values))",
        "((a kept) (a kept one) (a kept 3 more values))",
        "(((() ())) (((one) (one))) (((3 more values) (3 more values))))",
        "(((())) (((one) one)) (((3 more values) 3 more values)))",
        "((2) (2 one) (2 3 more values))",
        "((2) (2 one) (2 3 more values))",
        "((after) (after one) (after 3 more values))",
        "((r 0 0) (r 1 1) (r 3 3))",
        "((r 0 x) (r 1 x) (r 3 x))",
        "((g) (caught boom) (g 3 more values))",
    ];
    assert_eq!(written, format!("(({}) (after before after before after before))", expected.join(" ")));
}

/// Compiled code computes an expression on flonums without making the flonums in between, and gives up if a number is something else or a result does not
/// fit in a word. Bytecode computes each operation alone.
#[test]
fn an_expression_on_flonums_gives_what_its_operations_give() {
    let bodies = [
        "(+ (* a b) c)",
        "(- (* a a) (* b b))",
        "(/ (+ a b) (- c a))",
        "(/ 1.0 (/ 1.0 a))",
        "(* 0 (+ a 1.5))",
        "(* (+ a 0) (- 0 b))",
        "(+ (* a 9007199254740993) 0.5)",
        "(if (< (* a 2.0) (+ b c)) (- a b) (- b a))",
        "(if (= (+ a b) 9007199254740993) 'large (if (= (+ a b) 4.5) 'same 'other))",
        "(if (> a 0.5) (if (<= b 0.5) (list a b) (+ b 0.25)) (- a 0.25))",
        // The results in between are read later, and so are the constants and the variables of the module.
        "(let* ((d (* a 1.5)) (e (+ d b)) (f (- e 2.5))) (list d e f a b 1.5 2.5))",
        "(let* ((d (+ held a)) (e (* d held))) (list e held d))",
        "(let* ((d (* a b)) (e (+ d c)) (t (< e d))) (list t e))",
        // The run reads the variable of the module after its first operation.
        "(let* ((d (+ (* a b) held)) (e (- d 0.5))) (list held d e))",
        "(* (* a b) (* a 0.5))",
        // An integer that no `f64` is, next to one that is.
        "(if (= (* c 18014398509481984.0) 9007199254740993) 'same-integer (if (= (* c 18014398509481984.0) 9007199254740992) 'next-integer a))",
        // With 0.5 for `c`, the result is one of the few whose word means something else.
        "(+ (* c 3.454467422037778e-77) 0.0)",
        // More than one run has locals for.
        "(+ (* a 1.5) (+ (* b 2.5) (+ (* c 3.5) (+ (* a b) (+ (* b c) (+ (* a c) (+ (* a 4.5) (+ (* b 5.5) (+ (* c 6.5) (* a (* b c)))))))))))",
        "(guard (e (#t (list 'caught a b (error-object-irritants e)))) (let ((d (* a 2.0))) (if (< (+ d b) 1.0) (list d) (+ d c))))",
        "(let loop ((n 0) (x a) (y b)) (if (= n 5) (list x y) (loop (+ n 1) (+ (* x 0.5) y) (- (* y 0.5) x))))",
    ];
    let mut program = String::from("(define held #f)\n");
    let mut names = String::new();
    for (index, body) in bodies.iter().enumerate() {
        program += &format!("(define (compute-{index} a b c) {body})\n");
        names += &format!(" compute-{index}");
    }
    program += &format!(
        "(define values (list 0.0 -0.0 1.5 -2.25 3 0 1e70 1e-70 1e-320 1.7e308 +inf.0 -inf.0 +nan.0 1/3 4611686018427387903 'x))
         (define (caught f a b c) (guard (e (#t (error-object-irritants e))) (f a b c)))
         (map (lambda (f) (map (lambda (a) (map (lambda (b) (map (lambda (c) (set! held c) (caught f a b c)) '(0.5 -3.0 2 1e300))) values)) values)) (list{names}))"
    );
    let found = on_both(&program);
    for part in ["next-integer", "+inf.0", "+nan.0", "-0.0", "same", "caught", "(x "] {
        assert!(found.contains(part), "nothing gives {part}");
    }
}

/// An error of an operation on flonums is reported where that operation is, also if the code for flonums gave up before it.
#[test]
fn an_error_in_an_expression_on_flonums_is_reported_at_its_operation() {
    let bodies = ["(if (<\n (* a 2.0)\n b)\n 1 2)", "(+\n (* a 2.0)\n b)", "(-\n (+\n (* a 2.0)\n b)\n 1.5)"];
    for body in bodies {
        let program = format!("(define f #f)\n(set! f (lambda (a b)\n (list {body})))\n(f 1.5 'x)");
        let (raised, lite) = ended(&mut lite_arena(1 << 24), "main", &program, &LITE);
        let (_, full) = ended(&mut arena(), "main", &program, &CompilerOptions::DEFAULT);
        assert!(raised && lite.contains("main:"), "{lite}");
        assert_eq!(lite, full, "{program}");
    }
}

/// Compiled code leaves flonums unpacked across branches and in the variables of loops. Whatever reads such a value as a word must pack it first.
#[test]
fn an_unpacked_flonum_is_packed_wherever_its_word_is_read() {
    // In each body, `x` and `y` are results of arithmetic that more arithmetic reads later.
    let bodies = [
        // A return, a call, and the values that wait during a call.
        "(let loop ((n 0) (x a) (y b)) (if (= n 4) x (loop (+ n 1) (+ (* x 0.5) y) (- y (* x 0.25)))))",
        "(let loop ((n 0) (x a) (y b)) (if (= n 4) (keep x y) (loop (+ n 1) (+ (* x 0.5) y) (- y (* x 0.25)))))",
        "(let loop ((n 0) (x a) (y b) (all '())) (if (= n 4) all (let ((seen (keep x))) (loop (+ n 1) (+ (* x 0.5) y) (- y (* x 0.25)) (cons seen all)))))",
        "(let loop ((n 0) (x a) (y b)) (if (= n 4) (list x y) (begin (co/yield 'round) (loop (+ n 1) (+ (* x 0.5) y) (- y (* x 0.25))))))",
        // Data structures, closures, module variables, and tests of the value itself.
        "(let loop ((n 0) (x a) (all '())) (if (= n 4) all (loop (+ n 1) (+ (* x 0.5) 1.5) (cons x all))))",
        "(let loop ((n 0) (x a) (all '())) (if (= n 4) (map (lambda (f) (f)) all) (loop (+ n 1) (+ (* x 0.5) 1.5) (cons (lambda () x) all))))",
        "(let loop ((n 0) (x a)) (if (= n 4) held (begin (set! held x) (loop (+ n 1) (+ (* x 0.5) 1.5)))))",
        "(let ((v (make-vector 4 #f))) (let loop ((n 0) (x a)) (if (= n 4) v (begin (vector-set! v n x) (loop (+ n 1) (- (* x 0.5) 1.5))))))",
        "(let loop ((n 0) (x a)) (if (if x (= n 4) #t) (list (number? x) (eq? x 'x) (eqv? x x) (case x ((1 2 3) 'small) (else 'other))) (loop (+ n 1) (+ (* x 0.5) 1.5))))",
        // A guard whose handler reads what the body had, after an error inline and after one in a call.
        "(let loop ((n 0) (x a)) (if (= n 3) (guard (e (#t (list 'caught x))) (car (if (< x 1e300) n x))) (loop (+ n 1) (+ (* x 0.5) 1.5))))",
        "(let* ((x (+ (* a 0.5) 1.5)) (t (< x b))) (guard (e (#t (list e x (- x 0.5)))) (if t (fails x) (fails 'not))))",
        "(let loop ((n 0) (x a)) (let ((next (+ (* x 0.5) 1.5))) (if (= n 3) (list x next) (guard (e (#t (list 'caught n x next))) (if (> next 50.0) (vector-ref (vector 1) next) (void)) (loop (+ n 1) next)))))",
        // Arms that agree on a value or not, and variables that change places.
        "(let* ((x (* a 1.5)) (y (if (< x b) (+ x 0.25) 'other))) (list x y (if (number? y) (- y x) y)))",
        "(let* ((x (* a 1.5)) (y (if (< x b) (+ x 0.25) b)) (z (- y x))) (if (< z 0.5) (list z) (* z 2.0)))",
        "(let loop ((n 0) (x (* a 1.5)) (y (* b 0.5)) (z 0.25)) (if (= n 5) (list x y z) (loop (+ n 1) y z (+ x 0.5))))",
        "(let loop ((n 0) (x a) (y b)) (if (= n 5) (list x y) (if (< x y) (loop (+ n 1) (+ x 1.5) y) (loop (+ n 1) y (- x 0.5)))))",
        // Exact numbers that become flonums, and flonums that become too large or too small for a word.
        "(let loop ((n 0) (x 0)) (if (= n 4) x (loop (+ n 1) (+ x (* a 2)))))",
        "(let loop ((n 0) (x a) (y b)) (if (= n 7) (list x y) (loop (+ n 1) (* (+ x 0.0) x) (* (* y 0.5) y))))",
        "(let loop ((n 0) (x a)) (if (= n 3) x (let ((y (/ x 0.0))) (loop (+ n 1) (if (= n 1) (+ y 1.0) (- x 1.0))))))",
        // A value that more arithmetic in the same part of the function reads, and that goes on into a loop, into a join as it is, and into a handler.
        "(let* ((x (* a 1.5)) (z (if (< x b) (- x 0.25) (+ x 2.0)))) (let loop ((n 0) (y x)) (if (= n 3) (list x y z) (loop (+ n 1) (+ y z)))))",
        "(let* ((x (* a 1.5)) (z (if (< x b) (- x 0.25) (+ x 2.0)))) (let loop ((n 0) (y x)) (if (= n 3) (list y z) (loop (+ n 1) (+ y z)))))",
        "(let* ((x (* a 1.5)) (z (if (< x b) (- x 0.25) (+ x 2.0)))) (let loop ((n 0) (y 0.5)) (if (= n 3) (list x y z) (loop (+ n 1) (+ y z)))))",
        "(let* ((x (* a 1.5)) (y (if (< x b) x 'other)) (z (- x 0.25))) (list y z))",
        "(let* ((x (* a 1.5))) (guard (e (#t (list e x))) (if (< x b) (rg/intr raise 'up) (- x 0.25))))",
        "(let* ((x (* a 1.5))) (guard (e (#t (list 'deep x))) (if (< x b) (car (deep b)) (- x 0.25))))",
        "(let* ((x (* a 1.5)) (t (< x b))) (guard (e (#t (list e x (- x 0.5)))) (if t (raise (list 'raised b)) (- x 0.25))))",
        // Results at the ends of the range that fits in a word.
        "(let* ((x (* a 0.5)) (y (* a 2.0)) (z (if (< x b) (- x y) 'other))) (list x y z (+ y 0.5)))",
        // Two loops, the second with what the first leaves, and more live flonums than there are locals for.
        "(let outer ((m 0) (x a)) (if (= m 3) x (let inner ((n 0) (y (+ x 0.5))) (if (= n 3) (outer (+ m 1) (- y 0.25)) (inner (+ n 1) (* y 0.75))))))",
    ];
    let mut many = String::from("(let loop ((n 0)");
    let (mut next, mut last) = (String::new(), String::new());
    for number in 0..40 {
        many += &format!(" (v{number} (+ a {number}.5))");
        next += &format!(" (+ (* v{number} 0.5) v{})", (number + 1) % 40);
        last += &format!(" v{number}");
    }
    many += &format!(") (if (= n 3) (list{last}) (loop (+ n 1){next})))");
    let mut program = String::from(
        "(define held #f) (set! held #f)
         (define (deep v) (let ((w (cdr v))) (list (car w) (car (cdr w)) (car (cdr (cdr w))) (cdr (cdr (cdr w))) (cdr (car w)) w v (list v w) (list w v))))
         (define keep #f) (set! keep (lambda all (list 'kept all)))
         (define fails #f) (set! fails (lambda (x) (raise (list 'raised x))))\n",
    );
    let mut names = String::new();
    for (index, body) in bodies.iter().copied().chain([many.as_str()]).enumerate() {
        program += &format!("(define (compute-{index} a b) {body})\n");
        names += &format!(" compute-{index}");
    }
    program += &format!(
        "(define values (list 0.0 -0.0 1.5 -2.25 100.75 3 1e70 -1e-70 1.1579208923731618e77 1.727233711018889e-77 3.454467422037778e-77 1e-320 1.7e308 +inf.0 +nan.0 1/3 'x))
         (define (finish co) (let loop ((got (list (co/resume co)))) (if (and (eq? (car got) 'round) (not (eq? (co/status co) 'dead))) (loop (list (co/resume co))) (car got))))
         (define (caught f a b) (guard (e (#t (if (error-object? e) (error-object-irritants e) e))) (finish (make-coroutine (lambda () (f a b))))))
         (map (lambda (f) (map (lambda (a) (map (lambda (b) (caught f a b)) values)) values)) (list{names}))"
    );
    let found = on_both(&program);
    for part in ["(kept (", "(caught ", "(raised ", "(deep ", "+inf.0", "+nan.0", "other", "(x "] {
        assert!(found.contains(part), "nothing gives {part}");
    }
}

/// A loop pauses with its variables in a record, so they are packed there. The pauses come at any round, and a collection moves what it can.
#[test]
fn a_loop_on_flonums_goes_on_after_a_pause() {
    let program = "
        (define spin #f)
        (set! spin (lambda (rounds) (let loop ((n 0) (x 0.5) (y 1.25) (z 0.0)) (if (= n rounds) (list n x y z) (loop (+ n 1) (+ (* x 0.5) y) (- 1.75 (* y 0.25)) (+ z (* x y)))))))
        (list (spin 3000000) (spin 10))";
    let found = on_both(program);
    assert!(found.starts_with("((3000000 "), "{found}");
}

/// The short code for numbers in both tiers gives what the runtime's own functions give, for operands at the ends of what the short code takes.
#[test]
fn number_operations_without_the_runtime_give_what_the_runtime_gives() {
    let two = ["*", "quotient", "remainder", "modulo", "floor-quotient", "bitwise-and", "bitwise-ior", "bitwise-xor", "arithmetic-shift", "max", "min", "+", "-", "/"];
    let one = ["-", "abs", "bitwise-not", "floor", "ceiling", "truncate", "round", "exact", "inexact", "sqrt"];
    let constants = ["0", "1", "-1", "2", "-2", "3", "-7", "8", "61", "62", "-62", "-70", "4096", "-4096", "1000003", "2147483648", "4611686018427387903", "-4611686018427387904", "1.5", "-0.0"];
    let mut programs = Vec::new();
    for op in two {
        // A shift by a large number makes a number that does not fit in memory.
        let shifts = op == "arithmetic-shift";
        let mut others = "numbers";
        if shifts {
            others = "counts";
        }
        let mut checks = format!("(check '{op} (lambda (a b) (rg/intr {op} a b)) (lambda (a b) (rg/intr/apply {op} (list a b))) {others})\n");
        for constant in constants {
            if shifts && constant.len() > 5 && !constant.starts_with('-') {
                continue;
            }
            checks += &format!("(check '({op} a {constant}) (lambda (a b) (rg/intr {op} a {constant})) (lambda (a b) (rg/intr/apply {op} (list a {constant}))) '(0))\n");
            if shifts {
                continue;
            }
            checks += &format!("(check '({op} {constant} a) (lambda (a b) (rg/intr {op} {constant} a)) (lambda (a b) (rg/intr/apply {op} (list {constant} a))) '(0))\n");
        }
        programs.push(checks);
    }
    let mut checks = String::new();
    for op in one {
        checks += &format!("(check '{op} (lambda (a b) (rg/intr {op} a)) (lambda (a b) (rg/intr/apply {op} (list a))) '(0))\n");
    }
    // The third operand comes after a flonum, and after two fixnums.
    for op in ["+", "-", "*", "max", "min"] {
        for third in ["1.5", "-0.0", "3", "'x", "4611686018427387903"] {
            checks += &format!("(check '({op} a b {third}) (lambda (a b) (rg/intr {op} a b {third})) (lambda (a b) (rg/intr/apply {op} (list a b {third}))) '(0 -0.0 2.5 7 x))\n");
            checks += &format!("(check '({op} {third} a b) (lambda (a b) (rg/intr {op} {third} a b)) (lambda (a b) (rg/intr/apply {op} (list {third} a b))) '(0 -0.0 2.5 7 x))\n");
        }
    }
    programs.push(checks);
    for checks in programs {
        let found = on_both(&format!(
            "(define numbers (list 0 1 -1 2 -2 3 7 -8 61 62 63 64 -61 -62 -63 -64 -65 255 46341 -46341 2147483647 2147483648 -2147483648 -2147483649 4294967296
                1125899906842624 1125899839733761 1125899906842625 9007199254740991 9007199254740993 2305843009213693951 2305843009213693952 -2305843009213693952
                4611686018427387903 -4611686018427387903 -4611686018427387904 4611686018427387904 -4611686018427387905 1/2
                0.0 -0.0 0.5 -0.5 1.5 2.5 -2.5 2.0 -7.25 1e15 4611686018427387904.0 -4611686018427387904.0 9.3e18 1e70 1e-70 1e300 5e-324 +inf.0 -inf.0 +nan.0 'x))
             (define counts (list 0 1 -1 2 -2 31 60 61 62 63 64 65 100 -31 -61 -62 -63 -64 -65 -100 -4611686018427387904 1.5 'x))
             (define (result f a b) (guard (e (#t (if (error-object? e) (list 'error (error-object-message e) (error-object-irritants e)) e))) (f a b)))
             ; Bytecode adds a constant as the second operand, which an error shows.
             (define (swapped? x y) (and (pair? x) (pair? y) (eq? (car x) 'error) (eq? (car y) 'error) (equal? (cadr x) (cadr y)) (equal? (reverse (caddr x)) (caddr y))))
             (define (same? x y) (or (equal? x y) (swapped? x y) (and (number? x) (number? y) (string=? (number->string x) (number->string y)))))
             (define wrong #f) (set! wrong '())
             (define count #f) (set! count 0)
             ; Bytecode has the same code for both forms, so its results are compared with those of compiled code.
             (define all #f) (set! all '())
             (define (check name short general others)
                (for-each (lambda (a)
                    (for-each (lambda (b)
                        (let ((found (result short a b)) (wanted (result general a b)))
                            (set! count (+ count 1))
                            (set! all (cons (if (pair? found) (cadr found) found) all))
                            (if (same? found wanted) (void) (set! wrong (cons (list name a b found wanted) wrong)))))
                        others))
                    numbers))
             {checks} (list all count wrong)"
        ));
        assert!(found.ends_with(" ())") && found.len() > 5000, "{}", &found[found.len().saturating_sub(3000)..]);
    }
}

/// Functions such as `sqrt` and `floor`, and exact integers among flonums, do not end an unpacked expression, and change nothing about its result.
#[test]
fn functions_and_integers_in_an_expression_on_flonums_give_what_its_operations_give() {
    let bodies = [
        "(sqrt (+ (* a a) (* b b)))", "(let ((d (- a b))) (sqrt (* d d 1.0)))", "(+ (sqrt (* a 0.5)) 1.0)", "(if (< (sqrt (* a 1.5)) 2.0) 'near 'far)",
        "(floor (* a 0.5))", "(* (ceiling (* a 0.5)) 0.5)", "(- (truncate (/ a 3.0)) (round (* b 0.5)))", "(exact (floor (* a 0.5)))", "(exact (round (/ a 1.5)))",
        "(let ((n (exact (truncate (* a 1.5))))) (list n (+ n 1) (* b 0.5)))", "(let* ((x (* a 1.5)) (n (exact x)) (y (+ x 0.5))) (list n y))", "(exact (/ a 0.0))",
        "(abs (- a 1.5))", "(- (* a 1.5))", "(max (* a 1.5) b)", "(min a (* b 1.5) )", "(max (min (* a 1.0) 10.0) -10.0)", "(* (max a 0.0) 0.5)", "(* (min 0.0 a) 0.5)", "(min (- (* a 0.0)) (* b 0.0))",
        "(max (/ (* a 0.0) (* b 0.0)) (* a 1.0))", "(if (< (max (* a 1.0) (/ (* b 0.0) 0.0)) 1.0) 1 2)", "(if (< (min (/ (* b 0.0) 0.0) (* a 1.0)) 1.0) 1 2)",
        "(+ (* a 1.5) b)", "(* (+ a 1.5) b)", "(/ (* b 1.5) a)", "(/ a (+ b 0.5))", "(+ (* a b) 0.5)", "(- (+ a b) (* a 0.5))", "(if (< (* a 1.5) b) 1 2)", "(if (= (+ a 0.0) b) 1 2)",
        "(* (inexact a) 0.5)", "(let ((x (inexact a))) (+ x a (* x 0.5)))", "(/ (inexact a) (inexact b))", "(* (inexact (exact (floor (* a 0.5)))) b)", "(let* ((t (* a 0.25)) (u (- 1.0 t))) (+ (* u a) (* t b)))",
        "(let loop ((i 0) (s 0.0)) (if (= i 5) s (loop (+ i 1) (+ s (* i a)))))", "(let loop ((i 0) (s b)) (if (= i 5) s (loop (+ i 1) (* 0.5 (+ s i)))))",
        "(let loop ((i 1) (x 0.5)) (if (= i 9) (list x a) (loop (+ i 1) (* 0.5 (+ x i)))))", "(let loop ((n 0) (i a) (x 0.5)) (let ((y (* 0.5 (+ x i)))) (if (= n 5) (list x i) (loop (+ n 1) (+ i 9) y))))",
        "(list (* a 1.5) (+ a 2.5))", "(let loop ((i 0) (x a)) (if (= i 3) x (loop (+ i 1) (+ (* x b) b))))", "(let loop ((i 0) (x a)) (if (= i 3) x (loop (+ i 1) (- (+ x b) x))))",
        "(let loop ((i 0) (x a)) (if (= i 4) (list x (exact (floor x))) (loop (+ i 1) (sqrt (abs (+ x i 0.5))))))",
    ];
    let mut program = String::new();
    let mut names = String::new();
    for (index, body) in bodies.iter().enumerate() {
        program += &format!("(define (compute-{index} a b) {body})\n");
        names += &format!(" compute-{index}");
    }
    program += &format!(
        "(define numbers (list 0 1 -1 3 -4 25 9007199254740992 9007199254740993 4611686018427387903 -4611686018427387904 4611686018427387904 1/3 0.0 -0.0 1.5 -2.25 100.75 1e70 1e-70 1e200 +inf.0 +nan.0 'x))
         (define (caught f a b) (guard (e (#t (if (error-object? e) (list (error-object-message e) (error-object-irritants e)) e))) (f a b)))
         (map (lambda (f) (map (lambda (a) (map (lambda (b) (caught f a b)) numbers)) numbers)) (list{names}))"
    );
    let found = on_both(&program);
    for part in ["near", "far", "+nan.0", "i", "50.375"] {
        assert!(found.contains(part), "nothing gives {part}");
    }
}

/// Several procedures of the library share an intrinsic, or have one with another name. A script knows only the procedures.
#[test]
fn errors_blame_the_procedure_and_not_the_intrinsic() {
    let mut calls = Vec::new();
    for size in ["u8", "s8", "u16le", "u16be", "s16le", "s16be", "u32le", "u32be", "s32le", "s32be", "u64le", "u64be", "s64le", "s64be"] {
        calls.push(format!("(bytevector-{size}-ref 'x 0)"));
        calls.push(format!("(bytevector-{size}-set! 'x 0 1)"));
    }
    calls.extend(["(table-freeze! 5 'a)", "(table-freeze! 5 'a 'b 'c 'd)", "(table-frozen? 5 'a)", "(syntax-property 5 'a 1)", "(table-freeze! 5)", "(vector-ref 5 0)"].map(String::from));
    let (mut programs, mut expected) = (Vec::new(), Vec::new());
    for call in &calls {
        let (name, arguments) = call[1..call.len() - 1].split_once(' ').expect("a call");
        programs.push(format!("(guard (e (#t (list (error-object-who e) (error-object-irritants e) (error-object-kind e)))) {call})"));
        expected.push(format!("({name} ({}) wrong-type)", arguments.replace('\'', "")));
    }
    let programs: Vec<&str> = programs.iter().map(String::as_str).collect();
    assert_eq!(each_on_both(&programs), expected);
}
