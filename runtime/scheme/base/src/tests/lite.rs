//! Programs on the lite tier, compared with the full tier.

use ragwort::host::{CompilerOptions, Cp0Passes, Passes};

use super::*;

const LITE: CompilerOptions = CompilerOptions { lite: true, ..CompilerOptions::DEFAULT };

/// Creates a runtime with a heap of `bytes` bytes whose libraries are loaded on the lite tier.
fn lite_arena(bytes: usize) -> Repl {
    let mut runtime = TestRuntime::new(bytes);
    let libraries = runtime.make_libraries();
    let mut prelude = Vec::new();
    for (name, source) in ragwort::host::modules::MODULES {
        match runtime.load_source_with(name, &[(name, source)], &libraries, &[], LOAD_FUEL, &LITE).expect("the library loads") {
            Outcome::Ran { module, .. } => {
                runtime.add_to_libraries(&libraries, name, &module);
                prelude.push(module);
            }
            Outcome::Raised(raised) => panic!("{name}: {}", runtime.report(&raised)),
            Outcome::Failed(error) => panic!("{name}: {}", runtime.problem(&error)),
        }
    }
    Repl { runtime, libraries, prelude, loaded: Vec::new() }
}

/// Loads `text` as the module `name` with `options`, and returns the written value of its last form, or the first line of the report of
/// what it raised.
fn written(repl: &mut Repl, name: &str, text: &str, options: &CompilerOptions) -> String {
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
fn on_both(text: &str) -> String {
    let lite = written(&mut lite_arena(1 << 24), "main", text, &LITE);
    let full = written(&mut arena(), "main", text, &CompilerOptions::DEFAULT);
    assert_eq!(lite, full, "{text}");
    lite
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

#[test]
fn a_dot_reads_tables_and_structs_at_one_site() {
    let program = "
        (struct point (x y))
        (define (x-of v) v.x)
        (define all (list {'x 1} (point 2 3) {'y 4} {'x 5 'y 6} (point 7 8)))
        (list (map x-of all) (map x-of all))";
    assert_eq!(on_both(program), "((1 2 #nil 5 7) (1 2 #nil 5 7))");
    assert_eq!(on_both("(define (x-of v) v.x) (x-of {'x 1}) (x-of 5)"), "error: dot-ref: wrong type of argument: 5 x #(#f)");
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

#[test]
fn an_operation_that_lite_does_not_have_raises_when_it_runs() {
    let mut repl = lite_arena(1 << 24);
    assert_eq!(written(&mut repl, "one", "(define (escape) (call/cc (lambda (k) (k 1)))) 'loaded", &LITE), "loaded");
    let caught = "(guard (e (#t (error-object-message e))) (call/cc (lambda (k) (k 1))))";
    assert_eq!(written(&mut repl, "two", caught, &LITE), "\"call/cc is not supported by ragwort-lite\"");
}

/// Runs each of `programs` as a module of its own on both tiers, which must agree, and returns what they wrote.
fn each_on_both(programs: &[&str]) -> Vec<String> {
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
    assert_eq!(results[3], "(value-count pending arity pending 5 dead)");
    assert_eq!(results[4], "(inside value-count)");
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

/// The lite tier has no continuation marks, so the value of a parameter never changes there.
#[test]
fn parameterize_is_an_error_on_the_lite_tier() {
    let mut repl = lite_arena(1 << 24);
    let define = "(define p (make-parameter 5 (lambda (x) (* x 2))))";
    assert_eq!(written(&mut repl, "read", &format!("{define} (p)"), &LITE), "10");
    let used = written(&mut repl, "used", &format!("{define} (define ran #f) (guard (e (#t (list (error-object-message e) ran))) (parameterize ((p 1)) (set! ran #t)))"), &LITE);
    assert_eq!(used, "(\"parameterize is not supported by ragwort-lite\" #f)");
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

/// `winders` and the operations around it are the same on both tiers, but only `dynamic-wind` makes a raise run them in lite.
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

/// A frame has 256 registers. Statements need none of their own, and what one leaves behind is not kept.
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

#[test]
fn a_chain_of_type_tests_takes_the_branch_of_the_kind() {
    let program = "
        (struct point (x))
        (define (name x)
          (cond ((string? x) 'string) ((symbol? x) 'symbol) ((pair? x) 'pair) ((vector? x) 'vector) ((char? x) 'char) ((null? x) 'null)
                ((table? x) 'table) ((procedure? x) 'procedure) ((number? x) 'number) ((boolean? x) 'boolean) (else 'other)))
        (map (lambda (x) (list (name x) (type-of x)))
             (list \"a\" \"a longer text\" 'a '(1) (vector) '#(1) #\\a '() {'a 1} car name (lambda () 1) 1 1.5 1/3 100000000000000000000 #t #f #nil #none (void)
                   (point 1) (box 1) (make-bytevector 1) (make-coroutine car)))";
    assert!(on_both(program).starts_with("((string "));
}

/// The operands are variables, constants and other reads, in any mix, and the read needs no register for its name.
#[test]
fn a_dot_reads_any_operand_into_any_place() {
    let results = each_on_both(&[
        "(define (sum t) (+ t.a t.b.c (rg/dot (table-ref t 'b) c))) (define (last t) t.b.c) (define t {'a 1 'b {'c 20}}) (list (sum t) (sum t) (last t))",
        "(define (swap t) (let loop ((n 3) (seen '()) (at t)) (if (= n 0) seen (loop (- n 1) (cons at.name seen) at.next))))
         (define t {'name 'one}) (table-set! t 'next {'name 'two 'next t}) (list (swap t) (swap t))",
        "(define t {'a 1}) (define (f) t.a) (define (g x) (set! x t) x.a) (list (f) (g 0) (begin (set! t {'b 2}) (f)) (g 0))",
    ]);
    assert_eq!(results, ["(41 41 20)", "((one two one) (one two one))", "(1 1 #nil #nil)"]);
}

/// The owner that a dot gives is a constant of the function, and only a read without a hint uses it.
#[test]
fn a_dot_reads_a_private_field_in_its_module_only() {
    let library = "(provide make-user token-of) (struct user (name (token #:private))) (define (make-user) (user \"ann\" \"secret\")) (define (token-of u) u.token)";
    let program = "
        (require lib)
        (define (outside u) (guard (e (#t (error-object-kind e))) u.token))
        (define ann (make-user))
        (list (token-of ann) (outside ann) (token-of ann) (outside ann) ann.name)";
    let mut results = Vec::new();
    for (mut repl, options) in [(lite_arena(1 << 24), LITE), (arena(), CompilerOptions::DEFAULT)] {
        written(&mut repl, "lib", library, &options);
        results.push(written(&mut repl, "main", program, &options));
    }
    assert_eq!(results[0], results[1]);
    assert_eq!(results[0], "(\"secret\" no-field \"secret\" no-field \"ann\")");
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
    (struct point (x y)) (struct place point (z))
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
fn a_type_test_gives_the_same_as_a_value_and_as_a_branch() {
    let tests = ["string?", "symbol?", "number?", "char?", "vector?", "table?", "procedure?", "boolean?", "keyword?", "struct?", "bytevector?", "integer?", "coroutine?"];
    let mut results = vec!["(each (lambda (x) (list (rg/intr fixnum? x) (if (rg/intr fixnum? x) 'yes 'no) (zero? x))))".to_string()];
    for test in tests {
        results.push(format!("(each (lambda (x) (list ({test} x) (if ({test} x) 'yes 'no) (if (not ({test} x)) 'no 'yes))))"));
    }
    let results: Vec<&str> = results.iter().map(String::as_str).collect();
    agree_on_every_value(&results);
}

#[test]
fn a_short_intrinsic_agrees_on_every_kind_of_argument() {
    agree_on_every_value(&[
        "(each (lambda (x) (list (try (lambda () (length x))) (try (lambda () (string-length x))) (try (lambda () (table-length x))) (try (lambda () (char->integer x))))))",
        "(each (lambda (x) (list (point? x) (place? x) (try (lambda () (point-x x))) (try (lambda () (place-z x))))))",
        "(each (lambda (x) (list (vector-ref (vector x 1 x) 2) (unbox (box x)) (point-y (point 1 x)) (try (lambda () (vector x x x x x x x x x x))))))",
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

/// One site meets tables of every form and structs, again and again, so its cell is filled, hit and passed by.
#[test]
fn dots_in_a_loop_read_and_write_what_single_ones_do() {
    let big = "(define (big) (let ((t (make-table))) (let loop ((i 0)) (if (< i 100) (begin (table-set! t i i) (loop (+ i 1))))) (table-set! t 'x 'big) t))";
    let types = "(struct p ((x #:mutable))) (struct q (y (x #:mutable)))";
    let walk = "(define (get o) o.x) (define (put! o v) (set! o.x v)) (define (deep o) o.in.x)";
    let program = format!(
        "{big} {types} {walk}
        (define all (list {{'x 1}} {{'y 2 'x 3}} (big) {{'y 4}} (p 5) {{}} (q 6 7) {{'x #none}} {{'x #f}}))
        (define first (map (lambda (n) (map get all)) '(1 2 3)))
        (define churn (let loop ((i 0) (l '())) (if (< i 60000) (loop (+ i 1) (if (= (remainder i 100) 0) '() (cons {{'x i}} l))) (length l))))
        (define second (map get all))
        (for-each (lambda (n) (for-each (lambda (o) (put! o (list n))) all)) '(1 2 3))
        (define third (map get all))
        (for-each (lambda (o) (if (table? o) (table-delete! o 'x))) all)
        (define gone (map get all))
        (for-each (lambda (o) (put! o 'back)) all)
        (list first second third gone (map get all) (map deep (map (lambda (o) {{'in o}}) all)) (deep {{'in {{'z 1}}}}))"
    );
    assert!(on_both(&program).ends_with("#nil)"));
}

/// The cells of both sites are filled before the access that fails.
#[test]
fn a_dot_that_fails_after_others_worked_is_named_in_the_error() {
    let walk = "(define (get o) o.x) (define (put! o v) (set! o.x v)) (define t {'x 1}) (put! t 2) (put! t 3) (get t) (get t)";
    let frozen = on_both(&format!("{walk} (table-freeze! t) (put! t 4)"));
    assert!(frozen.starts_with("error: dot-set!: "), "{frozen}");
    assert_eq!(on_both(&format!("{walk} (get 5)")), "error: dot-ref: wrong type of argument: 5 x #(#f)");
    assert!(on_both(&format!("{walk} (put! 'a 1)")).starts_with("error: dot-set!: wrong type of argument: a x "));
    assert!(on_both(&format!("{walk} (struct s (x)) (put! (s 1) 1)")).starts_with("error: dot-set!: "));
    assert!(on_both(&format!("{walk} (struct s (y)) (get (s 1))")).starts_with("error: dot-ref: "));
    // The table stays as it was, and the sites go on.
    let caught = on_both(&format!("{walk} (table-freeze! t) (define r (guard (e (#t (error-object-kind e))) (put! t 4))) (define u {{'x 7}}) (put! u 8) (list (symbol? r) (get t) (get u))"));
    assert_eq!(caught, "(#t 3 8)");
}

/// With more values kept than a helper takes, a site does its slow path itself.
#[test]
fn a_dot_keeps_many_values_through_the_runtime() {
    let names: Vec<String> = (0..40).map(|index| format!("v{index}")).collect();
    let bound: Vec<String> = names.iter().map(|name| format!("({name} (list o '{name}))")).collect();
    let used: Vec<String> = names.iter().map(|name| format!("(cadr {name})")).collect();
    let program = format!(
        "(struct s ((x #:mutable))) (define (f o) (let* ({}) (set! o.x (list o.x 1)) (list o.x o.absent? {}))) (define (g o) (set! o.absent? 0) (car (f o)))
        (list (g {{'x 1}}) (g {{'x 2 'y 3}}) (f {{'x 5}}))",
        bound.join(" "),
        used.join(" ")
    );
    assert!(on_both(&program).starts_with("((1 1) (2 1) ((5 1) #nil v0 v1 "));
}

/// One site meets several struct types, whose field has another position in each, so its cell is filled for one type and met by others.
#[test]
fn a_dot_in_a_loop_reads_and_writes_the_fields_of_each_type() {
    let types = "(struct a ((x #:mutable))) (struct b (y (x #:mutable))) (struct sub a (z)) (struct c (w v (x #:mutable)))";
    let walk = "(define (get o) o.x) (define (put! o v) (set! o.x v)) (define (bump! o) (set! o.x (+ o.x 1)))";
    let program = format!(
        "{types} {walk}
        (define (times n f) (if (> n 0) (begin (f n) (times (- n 1) f)) (void)))
        (define one (a 0)) (define all (list (a 1) (b 0 2) (sub 3 0) (c 0 0 4) {{'x 5}} {{'y 6}}))
        (times 1000 (lambda (n) (bump! one)))
        (define first (map (lambda (n) (map get all)) '(1 2 3)))
        (times 50 (lambda (n) (for-each (lambda (o) (put! o (list n o.x))) all)))
        (define churn (let loop ((i 0) (l '())) (if (< i 60000) (loop (+ i 1) (if (= (remainder i 100) 0) '() (cons (a i) l))) (map get l))))
        (list one.x first (map (lambda (o) (car (get o))) all) (length churn) (car churn) (map (lambda (o) (bump! (begin (put! o 1) o)) (get o)) all))"
    );
    assert_eq!(on_both(&program), "(1000 ((1 2 3 4 5 #nil) (1 2 3 4 5 #nil) (1 2 3 4 5 #nil)) (1 1 1 1 1 1) 99 59999 (2 2 2 2 2 2))");
}

/// The cells of both sites know a type before they meet one that refuses the access.
#[test]
fn a_dot_that_worked_on_one_type_still_checks_the_next() {
    let types = "(struct free ((x #:mutable))) (struct fixed (x)) (struct checked ((x number? #:mutable))) (struct none (y))";
    let walk = "(define (get o) o.x) (define (put! o v) (set! o.x v)) (define f (free 1)) (put! f 2) (put! f 3) (get f) (get f)";
    let kind = "(define (kind-of thunk) (guard (e (#t (error-object-kind e))) (thunk) 'worked))";
    let program = format!(
        "{types} {walk} {kind}
        (define (tries) (list (kind-of (lambda () (put! (fixed 1) 2))) (kind-of (lambda () (put! (checked 1) 'no))) (kind-of (lambda () (get (none 1)))) (kind-of (lambda () (put! f 4))) (kind-of (lambda () (get 5)))))
        (list (tries) (tries) (get f))"
    );
    let written = on_both(&program);
    let once = "(immutable checked-field no-field worked wrong-type)";
    assert_eq!(written, format!("({once} {once} 4)"));
    assert!(on_both(&format!("{types} {walk} (get (none 1))")).starts_with("error: dot-ref: "));
    assert!(on_both(&format!("{types} {walk} (put! (fixed 1) 2)")).starts_with("error: dot-set!: "));
}

/// The module of the type and another one read the same objects, each at a site of its own.
#[test]
fn a_private_field_stays_private_however_often_it_is_read() {
    let library = "(provide make inside) (struct user (name (token #:private))) (define (make) (user \"ann\" 7)) (define (inside u) u.token)";
    let program = "(require lib) (define (outside u) (guard (e (#t (error-object-kind e))) u.token)) (define u (make))
        (map (lambda (n) (list (inside u) (outside u) u.name)) '(1 2 3))";
    for options in [&LITE, &CompilerOptions::DEFAULT] {
        let mut arena = arena();
        written(&mut arena, "lib", library, options);
        let row = "(7 no-field \"ann\")";
        assert_eq!(written(&mut arena, "main", program, options), format!("({row} {row} {row})"));
    }
}

#[test]
fn an_accessor_reads_its_type_and_the_types_below_it() {
    let types = "(struct a (x)) (struct b a (y)) (struct c b (z)) (struct other (x)) (enum shape (circle r) (square w h))";
    let program = format!(
        "{types}
        (define all (list (a 1) (b 2 20) (c 3 30 300)))
        (define (kind-of thunk) (guard (e (#t (error-object-kind e))) (thunk)))
        (define (area s) (match s ((shape:circle r) (* r r)) ((shape:square w h) (* w h))))
        (define (sum n total) (if (= n 0) total (sum (- n 1) (+ total (apply + (map a-x all))))))
        (list (sum 1000 0) (map b-y (cdr all)) (c-z (caddr all)) (map area (list (shape:circle 3) (shape:square 4 5)))
              (map (lambda (o) (kind-of (lambda () (b-y o)))) (list (a 1) (other 1) 5 '() (vector 1 2 3) struct:b)))"
    );
    assert_eq!(on_both(&program), "(6000 (20 30) 300 (9 20) (wrong-type wrong-type wrong-type wrong-type wrong-type wrong-type))");
    let refused = on_both(&format!("{types} (define (get o) (b-y o)) (get (b 1 2)) (get (a 1))"));
    assert!(refused.starts_with("error: struct-ref: wrong type of argument: #(struct:a 1)"), "{refused}");
}

#[test]
fn a_mutator_writes_its_type_and_the_types_below_it() {
    let types = "(struct a ((x #:mutable))) (struct b a ((y #:mutable) (n number? #:mutable))) (struct other ((x #:mutable)))";
    let program = format!(
        "{types}
        (define one (a 0)) (define two (b 0 0 0))
        (define (kind-of thunk) (guard (e (#t (error-object-kind e))) (thunk) 'worked))
        (define (fill n) (if (> n 0) (begin (for-each (lambda (o) (set-a-x! o (list n (a-x o)))) (list one two)) (set-b-y! two (list n)) (set-b-n! two n) (if (= 0 (remainder n 10)) (begin (set-a-x! one 0) (set-a-x! two 0)) (void)) (fill (- n 1))) (void)))
        (fill 3000)
        (list (car (a-x one)) (car (a-x two)) (b-y two) (b-n two)
              (map (lambda (o) (kind-of (lambda () (set-b-y! o 1)))) (list two one (other 1) 5 '()))
              (kind-of (lambda () (set-b-n! two 'no))) (b-n two))"
    );
    let written = on_both(&program);
    assert!(written.starts_with("(1 1 (1) 1 (worked wrong-type wrong-type wrong-type wrong-type) "), "{written}");
    assert!(written.ends_with(" 1)"), "{written}");
}

#[test]
fn a_dot_reads_and_writes_inherited_fields_in_a_loop() {
    let types = "(struct a ((x #:mutable))) (struct b a ((y #:mutable))) (struct c b (z)) (struct fixed (x)) (struct under fixed ((y #:mutable))) (struct other (w (x #:mutable)))";
    let program = format!(
        "{types}
        (define (get-x o) o.x) (define (get-y o) o.y) (define (put-x! o v) (set! o.x v))
        (define (kind-of thunk) (guard (e (#t (error-object-kind e))) (thunk) 'worked))
        (define all (list (a 1) (b 2 20) (c 3 30 300) (other 0 4)))
        (define (times n f) (if (> n 0) (begin (f n) (times (- n 1) f)) (void)))
        (times 2000 (lambda (n) (for-each (lambda (o) (put-x! o (list n (get-x o))) (if (= 0 (remainder n 10)) (put-x! o 0) (void))) all)))
        (list (map (lambda (o) (car (get-x o))) all)
              (map (lambda (o) (kind-of (lambda () (get-y o)))) all)
              (map (lambda (o) (kind-of (lambda () (put-x! o 1)))) (list (c 1 2 3) (under 1 2) (fixed 1) (a 1)))
              (map get-x all) (map get-y (list (b 1 5) (c 1 6 7) (under 1 8))))"
    );
    assert_eq!(on_both(&program), "((1 1 1 1) (no-field worked worked no-field) (worked immutable immutable worked) ((1 (2 (3 (4 (5 (6 (7 (8 (9 0))))))))) (1 (2 (3 (4 (5 (6 (7 (8 (9 0))))))))) (1 (2 (3 (4 (5 (6 (7 (8 (9 0))))))))) (1 (2 (3 (4 (5 (6 (7 (8 (9 0)))))))))) (5 6 8))");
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
    let plain = "(1 1 1 #nil #f 5 #f 5 #f #f)";
    let strict = "(1 1 1 no-field no-field 5 no-field 5 #f #f)";
    let written = "(no-field no-field immutable immutable 3)";
    let expected = format!(
        "(({plain} {plain} {plain} {plain}) ({strict} {strict} {strict} {strict}) ({plain} {plain} {plain} {plain}) ({written} {written} {written} {written}) \
         ((#t #f #t #f) (#t #f #t #f) (#t #f #t #f) (#t #f #t #f) (#f #t #f #f) (#f #t #f #f) (#f #t #f #f) (#f #t #f #f)) ((3 #t) (3 #t) (3 #t) (3 #t)) no-field (#f 7) 7)"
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
