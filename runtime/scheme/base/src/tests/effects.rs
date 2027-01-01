//! Tests of `scheme/effect`, and of `co/yield-to` and tagged coroutines, on which it is built. The programs run on both tiers.

use ragwort::host::CompilerOptions;

use super::lite::{LITE, each_on_both, lite_arena, on_both, written};
use super::*;

/// Effects, and `kind-of`, which gives the kind of the error that an expression raises, or the raised value if it is no error object.
const EFFECTS: &str = "(define Ask (make-effect 'Ask)) (define Name (make-effect 'Name)) (define Put (make-effect 'Put))
    (define-syntax kind-of (syntax-rules () ((_ e) (guard (c ((error-object? c) (error-object-kind c)) (#t (list 'raised c))) e))))
    (define notes '()) (define (note x) (set! notes (cons x notes)))
    (define (noted result) (let ((all (reverse notes))) (set! notes '()) (list result all)))";

/// Runs each program after [`EFFECTS`] on both tiers, and compares what it writes with the text next to it.
fn check(cases: &[(&str, &str)]) {
    let mut programs = Vec::with_capacity(cases.len());
    for (program, _) in cases {
        programs.push(format!("{EFFECTS} {program}"));
    }
    let texts: Vec<&str> = programs.iter().map(String::as_str).collect();
    let mut wrong = Vec::new();
    for ((program, expected), found) in cases.iter().zip(each_on_both(&texts)) {
        if found != *expected {
            wrong.push(format!("{program}\n  expected {expected}\n  found    {found}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn a_handler_answers_an_effect() {
    check(&[
        ("(handle 5)", "5"),
        ("(handle 5 ((Ask q k) 'unused))", "5"),
        ("(handle (+ 1 (perform Ask 20)) ((Ask q k) (k (* q 2))))", "41"),
        // `k` returns what the rest of the `handle` returns.
        ("(handle (+ 1 (perform Ask 20)) ((Ask q k) (list 'whole (k q))))", "(whole 21)"),
        // The same arms are in effect again after `k`.
        ("(handle (list (perform Ask 1) (perform Ask 2) (perform Name 'n)) ((Ask q k) (k (* q 10))) ((Name _ k) (k 'bot)))", "(10 20 bot)"),
        // An arm can have definitions and more than one expression.
        ("(handle (perform Ask 1) ((Ask q k) (define twice (* q 2)) (note twice) (noted (k twice))))", "(2 (2))"),
        // State.
        ("(let ((state 0))
            (handle (let loop ((n 0)) (if (= n 1000) (perform Ask 'get) (begin (perform Put (+ n (perform Ask 'get))) (loop (+ n 1)))))
              ((Ask _ k) (k state)) ((Put x k) (set! state x) (k (void)))))", "499500"),
        // The effects are expressions, evaluated once, before the body.
        ("(noted (handle (begin (note 'body) (perform Ask 1)) (((begin (note 'first) Name) _ k) 0) (((begin (note 'second) Ask) q k) (k q))))",
         "(1 (first second body))"),
        // The effect can be a variable of a procedure, and two effects of one procedure differ.
        ("(define (collect body) (let ((emit (make-effect)) (all '())) (handle (body (lambda (x) (perform emit x))) ((emit x k) (set! all (cons x all)) (k (void)))) (reverse all)))
          (collect (lambda (a) (a 1) (a (collect (lambda (b) (b 'in) (a 2) (b 'side)))) (a 3)))", "(1 2 (in side) 3)"),
    ]);
}

#[test]
fn the_nearest_handler_of_an_effect_takes_it() {
    check(&[
        ("(handle (handle (perform Ask 0) ((Ask _ k) (k 'inner))) ((Ask _ k) (k 'outer)))", "inner"),
        ("(handle (handle (perform Ask 0) ((Name _ k) (k 'inner))) ((Ask _ k) (k 'outer)))", "outer"),
        // An arm runs outside its own `handle`.
        ("(handle (handle (perform Ask 1) ((Ask q k) (k (list 'inner (perform Ask q))))) ((Ask q k) (k (list 'outer q))))", "(inner (outer 1))"),
        // Effects of both handlers in turns.
        ("(handle (handle (list (perform Ask 1) (perform Name 2) (perform Ask 3) (perform Name 4)) ((Name x k) (k (list 'name x)))) ((Ask x k) (k (list 'ask x))))",
         "((ask 1) (name 2) (ask 3) (name 4))"),
        // Through procedures of the libraries.
        ("(handle (map (lambda (x) (perform Ask x)) '(1 2 3)) ((Ask x k) (k (* x x))))", "(1 4 9)"),
    ]);
}

#[test]
fn an_effect_passes_through_coroutines() {
    check(&[
        ("(define (numbers) (make-coroutine (lambda () (co/yield (perform Ask 1)) (co/yield (perform Ask 2)) 'end)))
          (define co #f)
          (handle (begin (set! co (numbers)) (list (co/resume co) (co/resume co) (co/status co) (co/resume co) (co/status co)))
            ((Ask q k) (k (* q 5))))", "(5 10 suspended end dead)"),
        // Three coroutines deep. All of them wait while the arm runs.
        ("(define outer #f) (define inner #f)
          (define (build) (set! inner (make-coroutine (lambda () (perform Ask 'deep))))
            (set! outer (make-coroutine (lambda () (list 'outer (co/resume inner))))) (co/resume outer))
          (handle (list (build) (co/status outer) (co/status inner))
            ((Ask q k) (note (list (co/status outer) (co/status inner) (kind-of (co/resume outer)) (kind-of (co/resume inner)) (kind-of (co/close inner))))
                       (list (k q) notes)))",
         "(((outer deep) dead dead) ((waiting waiting not-pending not-pending not-pending)))"),
        // A coroutine made outside the `handle` and resumed inside it.
        ("(define co (make-coroutine (lambda () (perform Ask 1)))) (handle (co/resume co) ((Ask _ k) (k 'found)))", "found"),
        // One made inside a `handle` and resumed after it finds no handler, or another one.
        ("(define co (handle (make-coroutine (lambda () (perform Ask 1))) ((Ask _ k) (k 'first))))
          (handle (co/resume co) ((Ask _ k) (k 'second)))", "second"),
        // Different handlers for the parts of one coroutine.
        ("(define co (make-coroutine (lambda () (let loop () (co/yield (perform Ask 0)) (loop)))))
          (define (with x) (handle (co/resume co) ((Ask _ k) (k x)))) (list (with 1) (with 2) (with 3))", "(1 2 3)"),
    ]);
}

#[test]
fn a_yield_in_a_handled_body_is_one_of_the_program_around_it() {
    check(&[
        ("(define co (make-coroutine (lambda (a) (handle (list a (co/yield 'one) (perform Ask 1) (co/yield 'two)) ((Ask q k) (k 'asked))))))
          (let* ((a (co/resume co 'start)) (b (co/resume co 'to-one))) (list a b (co/status co) (co/resume co 'to-two) (co/status co)))",
         "(one two suspended (start to-one asked to-two) dead)"),
        // Any number of values goes both ways, also through two bodies.
        ("(define co (make-coroutine (lambda () (handle (handle (call-with-values (lambda () (co/yield 1 2 3)) list) ((Name _ k) 0)) ((Ask _ k) 0)))))
          (list (call-with-values (lambda () (co/resume co)) list) (co/resume co 7 8))", "((1 2 3) (7 8))"),
        ("(define co (make-coroutine (lambda () (handle (begin (co/yield) 'done) ((Ask _ k) 0))))) (list (call-with-values (lambda () (co/resume co)) list) (co/resume co))",
         "(() done)"),
        // `co/running` is the coroutine around the body, and resuming that one goes on in the body.
        ("(define co #f) (define seen #f)
          (set! co (make-coroutine (lambda () (handle (begin (set! seen (co/running)) (co/yield 1) 'end) ((Ask _ k) 0)))))
          (co/resume co) (list (eq? seen co) (co/status seen) (co/resume seen))", "(#t suspended end)"),
        ("(eq? (co/running) (handle (co/running) ((Ask _ k) 0)))", "#t"),
        // An error that the resumer raises arrives at the yield.
        ("(define co (make-coroutine (lambda () (handle (guard (e (#t (list 'caught e))) (co/yield 1)) ((Ask _ k) 0)))))
          (co/resume co) (co/resume-error co 'boom)", "(caught boom)"),
        // Without a coroutine around it, the yield raises where it is.
        ("(handle (kind-of (co/yield 1)) ((Ask _ k) 0))", "no-coroutine"),
        // Closing or resetting the coroutine ends the body too.
        ("(define (body) (handle (dynamic-wind void (lambda () (co/yield 1)) (lambda () (note 'after))) ((Ask _ k) 0)))
          (define co (make-coroutine (lambda () (dynamic-wind void body (lambda () (note 'outer))))))
          (co/resume co) (co/close co) (noted (co/status co))", "(dead (after outer))"),
        ("(define co (make-coroutine (lambda () (handle (dynamic-wind void (lambda () (co/yield 1)) (lambda () (note 'after))) ((Ask _ k) 0)))))
          (co/resume co) (co/reset co (lambda () 'new)) (noted (list (co/status co) (co/resume co)))", "((pending new) (after))"),
        // An effect performed after such a yield, with a `k` kept across another one.
        ("(define kept #f)
          (define co (make-coroutine (lambda () (handle (list (co/yield 1) (perform Ask 2) (co/yield 3)) ((Ask q k) (set! kept k) (list 'left q))))))
          (list (co/resume co) (co/resume co 'a) (co/status co) (co/resume (make-coroutine (lambda () (kept 'b)))))", "(1 (left 2) dead 3)"),
    ]);
}

#[test]
fn an_arm_without_k_ends_the_body_first() {
    check(&[
        ("(handle (begin (perform Ask 'why) (note 'never)) ((Ask q k) (noted q)))", "(why ())"),
        ("(handle (dynamic-wind (lambda () (note 'before)) (lambda () (perform Ask 1)) (lambda () (note 'after))) ((Ask q k) (note 'arm) (noted q)))",
         "(1 (before after arm))"),
        // The coroutines in between end too, the innermost first, and their finalizers run.
        ("(define co (make-coroutine (lambda () (dynamic-wind void (lambda () (perform Ask 1)) (lambda () (note 'inner))))))
          (co/finally co (lambda got (note got)))
          (handle (dynamic-wind void (lambda () (co/resume co)) (lambda () (note 'outer))) ((Ask q _) (noted (co/status co))))", "(dead (inner (cancelled) outer))"),
        // An arm that keeps `k` leaves the body as it is.
        ("(define kept #f)
          (define (body) (dynamic-wind (lambda () (note 'before)) (lambda () (perform Ask 1)) (lambda () (note 'after))))
          (define first (noted (handle (body) ((Ask q k) (set! kept k) 'left))))
          (list first (noted (kept 'late)))", "((left (before)) (late (after)))"),
        // `_` is never a use of `k`, and neither is the same name of another variable in a macro.
        ("(handle (dynamic-wind void (lambda () (perform Ask 1)) (lambda () (note 'after))) ((Ask q _) (noted (match q (_ 'any)))))", "(any (after))"),
        ("(define k 'global) (define-syntax other (syntax-rules () ((_) k)))
          (handle (dynamic-wind void (lambda () (perform Ask 1)) (lambda () (note 'after))) ((Ask q k) (noted (other))))", "(global (after))"),
        // Uses inside other forms count.
        ("(handle (+ 1 (perform Ask 1)) ((Ask q k) (let ((go (lambda (x) (map k (list x))))) (go 5))))", "(6)"),
        ("(handle (+ 1 (perform Ask 1)) ((Ask q k) (cond (#f 0) (else `(it is ,(k 1))))))", "(it is 2)"),
        ("(handle (+ 1 (perform Ask 1)) ((Ask q k) {'it (k 1)}))", "#table((it . 2))"),
        // An `after` that raises ends the `handle` with that value.
        ("(kind-of (handle (dynamic-wind void (lambda () (perform Ask 1)) (lambda () (raise 'broken))) ((Ask q k) (note 'arm) 'arm)))", "(raised broken)"),
    ]);
}

#[test]
fn a_body_can_be_cancelled() {
    check(&[
        ("(define kept #f)
          (handle (dynamic-wind void (lambda () (perform Ask 1)) (lambda () (note 'after))) ((Ask q k) (set! kept k)))
          (note 'between) (effect/cancel kept) (noted (list (kind-of (kept 1)) (kind-of (effect/cancel kept))))",
         "((continuation-used continuation-used) (between after))"),
        // A `k` that was used cannot cancel what goes on now.
        ("(define kept #f)
          (handle (list (perform Ask 1) (kind-of (effect/cancel kept))) ((Ask q k) (set! kept k) (k q)))", "(1 continuation-used)"),
    ]);
}

#[test]
fn k_works_once() {
    check(&[
        ("(handle (perform Ask 1) ((Ask q k) (list (k 1) (kind-of (k 2)))))", "(1 continuation-used)"),
        // An old `k` does not answer a later effect of the same body.
        ("(define old #f)
          (handle (list (perform Ask 1) (perform Name 2)) ((Ask _ k) (set! old k) (k 'one)) ((Name _ k) (list (kind-of (old 'stale)) (k 'two))))",
         "(continuation-used (one two))"),
        // Nor one of another body in a coroutine that was reset.
        ("(define rest (lambda (r tag x) r))
          (define co (make-coroutine (lambda (x) (co/yield-to 't x)) '(t)))
          (define first (call-with-values (lambda () (co/resume co 1)) rest))
          (co/reset co (lambda (x) (list 'new (co/yield-to 't x))))
          (define second (call-with-values (lambda () (co/resume co 2)) rest))
          (list (kind-of (co/resume first 'stale)) (kind-of (co/close first)) (co/resume second 'fresh))",
         "(continuation-used continuation-used (new fresh))"),
    ]);
}

#[test]
fn errors_cross_a_handler_in_both_directions() {
    check(&[
        ("(kind-of (handle (raise 'out) ((Ask _ k) 0)))", "(raised out)"),
        ("(handle (guard (e (#t (list 'body e))) (perform Ask 1)) ((Ask q k) (list 'arm (k 'fine))))", "(arm fine)"),
        // What an arm raises belongs to the program around the `handle`, not to the body.
        ("(kind-of (handle (guard (e (#t (list 'body e))) (perform Ask 1)) ((Ask q k) (raise 'arm))))", "(raised arm)"),
        // What the body raises after `k` comes out of `k`.
        ("(handle (begin (perform Ask 1) (raise 'later)) ((Ask q k) (kind-of (k 1))))", "(raised later)"),
        ("(kind-of (perform Ask 1))", "unhandled-effect"),
        ("(kind-of (handle (perform Ask 1) ((Name _ k) 0)))", "unhandled-effect"),
        // It is raised at the `perform`, which can go on.
        ("(handle (list (kind-of (perform Ask 1)) (perform Name 2)) ((Name x k) (k x)))", "(unhandled-effect 2)"),
        ("(guard (e (#t (list (eq? (car (error-object-irritants e)) Ask) (cdr (error-object-irritants e))))) (perform Ask 1))", "(#t (1))"),
        // A continuation from outside cannot leave the body, which has a stack of its own.
        ("(call/ec (lambda (out) (handle (kind-of (out 1)) ((Ask _ k) 0))))", "continuation-used"),
        ("(handle (call/ec (lambda (out) (+ 1 (out (perform Ask 1))))) ((Ask q k) (k (* q 7))))", "7"),
    ]);
}

#[test]
fn an_after_thunk_of_a_body_that_ends_cannot_perform() {
    check(&[
        ("(handle (handle (dynamic-wind void (lambda () (perform Ask 1)) (lambda () (note (kind-of (perform Name 2))))) ((Ask q k) (noted q))) ((Name _ k) (k 'no)))",
         "(1 (not-pending))"),
        ("(define co (make-coroutine (lambda () (dynamic-wind void (lambda () (co/yield 1)) (lambda () (note (kind-of (handle (co/yield 2) ((Ask _ k) 0)))))))))
          (co/resume co) (noted (co/close co))", "(#<void> (not-pending))"),
        // One that runs because the body ends by itself can.
        ("(handle (dynamic-wind void (lambda () 'value) (lambda () (note (perform Ask 1)))) ((Ask q k) (noted (k (* q 3)))))", "(value (3))"),
    ]);
}

#[test]
fn marks_and_parameters_belong_to_the_body() {
    check(&[
        ("(define p (make-parameter 0))
          (parameterize ((p 1)) (handle (parameterize ((p 2)) (list (p) (perform Ask 'x) (p))) ((Ask _ k) (parameterize ((p 3)) (list (p) (k (p)))))))",
         "(3 (2 3 2))"),
        ("(define (who) (mark-value 'who 'none))
          (handle (call-with-mark 'who 'body (lambda () (let ((got (perform Ask 1))) (list got (who))))) ((Ask _ k) (let ((r (k (who)))) (list r (who)))))",
         "((none body) none)"),
    ]);
}

#[test]
fn tagged_coroutines_work_without_the_library() {
    check(&[
        ("(define co (make-coroutine (lambda (a) (list a (co/yield-to 'b 5))) '(a b)))
          (let-values (((r tag x) (co/resume co 'start)))
            (list tag x (co/status co) (kind-of (co/resume co 1)) (co/resume r 'answer) (co/status co)))", "(b 5 waiting not-pending (start answer) dead)"),
        // The answer can be any number of values, or an error.
        ("(define co (make-coroutine (lambda () (call-with-values (lambda () (co/yield-to 'a 1)) list)) '(a)))
          (let-values (((r tag x) (co/resume co))) (co/resume r 1 2 3))", "(1 2 3)"),
        ("(define co (make-coroutine (lambda () (guard (e (#t (list 'caught e))) (co/yield-to 'a 1))) '(a)))
          (let-values (((r tag x) (co/resume co))) (list (co/resume-error r 'boom) (kind-of (co/resume-error r 'again))))", "((caught boom) continuation-used)"),
        ("(define co (make-coroutine void '(a))) (list (co/status co) (kind-of (co/yield-to 'a 1)) (kind-of (co/yield-to 'b 1)))", "(pending unhandled-effect unhandled-effect)"),
        ("(kind-of (make-coroutine void 5))", "wrong-type"),
        ("(kind-of (make-coroutine void '(1 . 2)))", "wrong-type"),
        ("(kind-of (make-coroutine 5 '(a)))", "wrong-type"),
        // Closing through the coroutine uses the resumption up as well.
        ("(define co (make-coroutine (lambda () (dynamic-wind void (lambda () (co/yield-to 'a 1)) (lambda () (note 'after)))) '(a)))
          (let-values (((r tag x) (co/resume co))) (co/close co) (noted (list (co/status co) (kind-of (co/resume r 1)))))", "((dead continuation-used) (after))"),
        // Only `co/resume`, `co/resume-error` and `co/close` take a resumption.
        ("(define co (make-coroutine (lambda () (co/yield-to 'a 1)) '(a)))
          (let-values (((r tag x) (co/resume co))) (list (coroutine? r) (kind-of (co/status r)) (kind-of (co/reset r void)) (kind-of (co/finally r void)) (co/resume r 1)))",
         "(#f wrong-type wrong-type wrong-type 1)"),
    ]);
}

/// A scheduler of tasks that sleep and spawn others, some of them from inside a generator.
#[test]
fn a_scheduler_is_a_handler() {
    let program = "
        (define Sleep (make-effect 'Sleep)) (define Spawn (make-effect 'Spawn))
        (define queue '())
        (define (later at go) (set! queue (sort-in queue at go)))
        (define (sort-in all at go) (if (or (null? all) (< at (car (car all)))) (cons (cons at go) all) (cons (car all) (sort-in (cdr all) at go))))
        (define now 0)
        (define (start task) (handle (task) ((Sleep n k) (later (+ now n) (lambda () (k (void))))) ((Spawn t k) (later now (lambda () (start t))) (k (void)))))
        (define (run) (if (null? queue) (void) (let ((next (car queue))) (set! queue (cdr queue)) (set! now (car next)) ((cdr next)) (run))))
        (define (ticks name n) (make-coroutine (lambda () (let loop ((i 0)) (if (= i n) 'end (begin (perform Sleep 10) (co/yield (list name i)) (loop (+ i 1))))))))
        (define (task name n) (lambda () (let ((co (ticks name n))) (let loop () (let ((x (co/resume co))) (note (list now x)) (if (eq? x 'end) 0 (loop)))))))
        (start (lambda () (perform Spawn (task 'a 2)) (perform Sleep 5) (perform Spawn (task 'b 1)) (note 'started)))
        (run) (noted now)";
    assert_eq!(on_both(&format!("{EFFECTS} {program}")), "(20 (started (10 (a 0)) (15 (b 0)) (15 end) (20 (a 1)) (20 end)))");
}

/// The stack of the program around a `handle` does not grow with the number of effects, and their garbage is freed.
#[test]
fn many_effects_keep_little_memory() {
    let program = format!(
        "{EFFECTS} (define (go n) (if (= n 0) 'end (begin (perform Ask (list n n n)) (go (- n 1)))))
         (define (many n) (if (= n 0) 'end (begin (handle (perform Ask n) ((Ask q k) (if (even? q) q (k q)))) (many (- n 1)))))
         (list (handle (go 300000) ((Ask q k) (k q))) (many 100000))"
    );
    assert_eq!(written(&mut lite_arena(12 << 20), "main", &program, &LITE), "(end end)");
    assert_eq!(written(&mut arena_of(12 << 20), "main", &program, &CompilerOptions::DEFAULT), "(end end)");
}

/// An effect costs work for each coroutine that it passes, on its way out and on the way back.
#[test]
fn a_long_way_to_the_handler_costs_fuel() {
    let mut repl = arena();
    let mut fuel = Vec::new();
    for effects in [0, 1000] {
        fuel.push(repl.fuel_to_load(&format!(
            "{EFFECTS} (define (go n) (if (= n 0) 'end (begin (perform Ask 0) (go (- n 1)))))
             (define (deep n) (if (= n 0) (go {effects}) (handle (deep (- n 1)) ((Name _ k) 0))))
             (handle (deep 1000) ((Ask q k) (k q)))"
        )));
    }
    // 1,000 effects pass 1,000 coroutines twice, and a unit of fuel is 1,024 units of work.
    assert!(fuel[1] - fuel[0] > 1900, "{fuel:?}");
}

#[test]
fn wrong_forms_are_refused() {
    for text in ["(handle)", "(handle 1 (Ask k 0))", "(handle 1 ((Ask q) 0))", "(handle 1 ((Ask q k)))"] {
        let ended = eval_in(&mut arena(), &format!("(define Ask (make-effect)) {text}"));
        assert!(matches!(ended, Err(Error::Expand(_))), "{text}: {ended:?}");
    }
}

/// `(all body)` returns the list of the values of `body` for each answer to its `Flip` effects, `#t` first.
const FLIP: &str = "(define Flip (make-effect 'Flip))
    (define (all body) (handle (list (body)) ((Flip _ k) (let ((again (effect/copy k))) (append (k #t) (again #f))))))";

/// [Checks](check) programs that come after [`FLIP`].
fn check_copies(cases: &[(&str, &str)]) {
    let mut programs = Vec::with_capacity(cases.len());
    for (program, expected) in cases {
        programs.push((format!("{FLIP} {program}"), *expected));
    }
    let cases: Vec<(&str, &str)> = programs.iter().map(|(program, expected)| (program.as_str(), *expected)).collect();
    check(&cases);
}

#[test]
fn a_copied_body_goes_on_more_than_once() {
    check_copies(&[
        ("(all (lambda () (list (perform Flip 0) (perform Flip 0))))", "((#t #t) (#t #f) (#f #t) (#f #f))"),
        ("(all (lambda () (let loop ((i 0) (got '())) (if (= i 2) (reverse got) (loop (+ i 1) (cons (perform Flip i) got))))))", "((#t #t) (#t #f) (#f #t) (#f #f))"),
        ("(handle (* 2 (perform Ask 0)) ((Ask _ k) (let* ((a (effect/copy k)) (b (effect/copy a))) (list (b 1) (a 2) (k 3)))))", "(2 4 6)"),
        // Many frames, also below a link record of `call/cc`.
        ("(define (deep n) (if (= n 0) (perform Ask 0) (+ 1 (deep (- n 1))))) (handle (deep 10000) ((Ask _ k) (list ((effect/copy k) 1) (k 2))))", "(10001 10002)"),
        ("(define (deep n) (if (= n 0) (begin (call/cc (lambda (k) k)) (perform Ask 0)) (+ 1 (deep (- n 1)))))
          (handle (deep 100) ((Ask _ k) (list ((effect/copy k) 1) (k 2))))", "(101 102)"),
        // The four solutions for six queens.
        ("(define Pick (make-effect 'Pick))
          (define (safe? col placed) (let loop ((d 1) (l placed)) (cond ((null? l) #t) ((or (= (car l) col) (= (abs (- (car l) col)) d)) #f) (else (loop (+ d 1) (cdr l))))))
          (define (queens) (let place ((row 0) (placed '())) (if (= row 6) placed (let ((col (perform Pick '(0 1 2 3 4 5)))) (if (safe? col placed) (place (+ row 1) (cons col placed)) (perform Pick '()))))))
          (handle (list (queens)) ((Pick cols k) (let loop ((l cols)) (if (null? l) '() (append ((effect/copy k) (car l)) (loop (cdr l)))))))",
         "((4 2 0 5 3 1) (3 0 4 1 5 2) (2 5 1 4 0 3) (1 3 5 0 2 4))"),
    ]);
}

/// Values of variables are copied. Tables and changed variables are not, as with a continuation of `call/cc` that is called twice.
#[test]
fn copies_share_what_changes() {
    check_copies(&[
        ("(all (lambda () (let ((n 0)) (perform Flip 0) (set! n (+ n 1)) n)))", "(1 2)"),
        ("(all (lambda () (let ((n 0)) (set! n 5) (let ((x (perform Flip 0))) (list n x)))))", "((5 #t) (5 #f))"),
        ("(all (lambda () (let ((t {})) (perform Flip 0) (table-set! t 'n (+ 1 (table-ref t 'n 0))) (table-ref t 'n))))", "(1 2)"),
        ("(all (lambda () (let ((x 1.5)) (let ((f (perform Flip 0))) (if f (* x 2.0) (+ x 1.0))))))", "(3.0 2.5)"),
    ]);
}

#[test]
fn copies_have_the_control_state_of_the_body() {
    check_copies(&[
        ("(noted (all (lambda () (dynamic-wind (lambda () (note 'in)) (lambda () (perform Flip 0)) (lambda () (note 'out))))))", "((#t #f) (in out out))"),
        ("(all (lambda () (guard (e (#t (list 'caught e))) (if (perform Flip 0) (raise 'x) 'fine))))", "((caught x) fine)"),
        ("(all (lambda () (call-with-mark 'key 'marked (lambda () (list (perform Flip 0) (mark-value 'key 'none))))))", "((#t marked) (#f marked))"),
        // Each copy can leave a `call/ec` that it is in.
        ("(all (lambda () (call/ec (lambda (out) (for-each (lambda (x) (if (perform Flip x) (out x) #f)) '(1 2)) 'none))))", "(1 2 none)"),
        ("(all (lambda () (call/ec (lambda (out) (note out) (if (perform Flip 0) (out 1) (out 2))))))", "(1 2)"),
        // Handlers between the effect and its own are copied.
        ("(all (lambda () (handle (let ((f (perform Flip 0))) (list f (perform Name 'n) (perform Flip 0))) ((Name x k) (k x)))))", "((#t n #t) (#t n #f) (#f n #t) (#f n #f))"),
        // One copy ends, and the other goes on.
        ("(noted (handle (dynamic-wind void (lambda () (perform Ask 1)) (lambda () (note 'after))) ((Ask q k) (let ((again (effect/copy k))) (effect/cancel k) (note 'cancelled) (again 'x)))))",
         "(x (after cancelled after))"),
    ]);
}

#[test]
fn what_cannot_be_copied() {
    check_copies(&[
        ("(handle (co/resume (make-coroutine (lambda () (perform Ask 1)))) ((Ask q k) (list (kind-of (effect/copy k)) (k 2))))", "(cannot-copy 2)"),
        ("(handle (perform Ask 1) ((Ask q k) (let ((r (k 1))) (list r (kind-of (effect/copy k))))))", "(1 continuation-used)"),
        ("(handle (perform Ask 1) ((Ask q k) (effect/cancel k) (kind-of (effect/copy k))))", "continuation-used"),
        ("(kind-of (rg/intr copy-resumption 5))", "wrong-type"),
    ]);
}

/// Each copy can use each `k` that the body holds once.
#[test]
fn copies_share_the_continuations_that_the_body_holds() {
    check_copies(&[
        ("(all (lambda () (handle (list 'a (perform Name 0)) ((Name _ k) (let ((f (perform Flip 0))) (k f))))))", "((a #t) (a #f))"),
        ("(all (lambda () (handle (list 'a (perform Name 0)) ((Name _ k) (let ((f (perform Flip 0))) ((effect/copy k) f))))))", "((a #t) (a #f))"),
        // Four branches, two of them made in each of the first two.
        ("(all (lambda () (handle (list 'a (perform Name 0)) ((Name _ k) (let* ((f (perform Flip 0)) (g (perform Flip 0))) (k (list f g)))))))",
         "((a (#t #t)) (a (#t #f)) (a (#f #t)) (a (#f #f)))"),
        // A second use in one branch is a mistake, also if the branch was copied between the two.
        ("(all (lambda () (handle (perform Name 0) ((Name _ k) (let* ((f (perform Flip 0)) (r (k f))) (list r (kind-of (k f))))))))",
         "((#t continuation-used) (#f continuation-used))"),
        ("(all (lambda () (handle (perform Name 0) ((Name _ k) (let* ((f (perform Flip 0)) (r (k 'first)) (g (perform Flip 0))) (list f g r (kind-of (k 'second))))))))",
         "((#t #t first continuation-used) (#t #f first continuation-used) (#f #t first continuation-used) (#f #f first continuation-used))"),
        ("(all (lambda () (handle (perform Name 0) ((Name _ k) (let* ((f (perform Flip 0)) (r (k f))) (list r (kind-of (effect/copy k))))))))",
         "((#t continuation-used) (#f continuation-used))"),
        // The first use is in an inner body that was copied along and has ended since.
        ("(all (lambda () (handle (perform Name 0) ((Name _ k) (let ((r (handle (k (perform Flip 0)) ((Put _ j) 'put)))) (list r (kind-of (k 'again))))))))",
         "((#t continuation-used) (#f continuation-used))"),
        // Used before the copy, so by both.
        ("(all (lambda () (handle (perform Name 0) ((Name _ k) (let* ((r (k 1)) (f (perform Flip 0))) (list f (kind-of (k 2))))))))",
         "((#t continuation-used) (#f continuation-used))"),
        // One made after the copy belongs to its branch.
        ("(all (lambda () (let ((f (perform Flip 0))) (handle (perform Name f) ((Name x k) (let ((r (k x))) (list r (kind-of (k x)))))))))",
         "((#t continuation-used) (#f continuation-used))"),
        // A body that the held `k` wakes can hold another one.
        ("(all (lambda () (handle (handle (list (perform Ask 0) (perform Name 0)) ((Ask _ j) (let ((n (perform Name 1))) (list n (j 'j))))) ((Name _ k) (let ((f (perform Flip 0))) (k f))))))",
         "((#t (j #t)) (#t (j #f)) (#f (j #t)) (#f (j #f)))"),
        // Cancelling in one branch leaves the other alone.
        ("(noted (all (lambda () (handle (dynamic-wind void (lambda () (perform Name 0)) (lambda () (note 'after))) ((Name _ k) (if (perform Flip 0) (begin (effect/cancel k) 'cancelled) (k 'went-on)))))))",
         "((cancelled went-on) (after after))"),
        // One that cannot be copied goes to the first branch, also to be cancelled. The others are told why they cannot use it.
        ("(all (lambda () (handle (co/resume (make-coroutine (lambda () (perform Name 0)))) ((Name _ k) (let* ((f (perform Flip 0)) (r (kind-of (k f)))) (list r (kind-of (k f))))))))",
         "((#t continuation-used) (cannot-copy cannot-copy))"),
        ("(all (lambda () (handle (co/resume (make-coroutine (lambda () (perform Name 0)))) ((Name _ k) (if (perform Flip 0) (begin (effect/cancel k) 'cancelled) (kind-of (k 1)))))))",
         "(cancelled cannot-copy)"),
        ("(all (lambda () (handle (co/resume (make-coroutine (lambda () (perform Name 0)))) ((Name _ k) (if (perform Flip 0) (k 1) (kind-of (effect/copy k)))))))", "(1 cannot-copy)"),
        ("(all (lambda () (handle (co/resume (make-coroutine (lambda () (perform Name 0)))) ((Name _ k) (let ((f (perform Flip 0))) (kind-of (k f)))))))", "(#t cannot-copy)"),
    ]);
}

/// Once the original has ended, only the copy holds what was on its stack.
#[test]
fn a_waiting_copy_keeps_what_its_stack_holds() {
    let program = format!(
        "{EFFECTS} (define (churn n) (if (= n 0) 'end (begin (make-vector 100 n) (churn (- n 1)))))
         (define (deep n) (if (= n 0) (perform Ask 0) (let ((held (list n (number->string n)))) (cons held (deep (- n 1))))))
         (define (inner) (handle (deep 3) ((Name _ k) (k 0))))
         (handle (inner) ((Ask q k) (let ((again (effect/copy k))) (k 'first) (churn 50000) (again '(second)))))"
    );
    let expected = "((3 \"3\") (2 \"2\") (1 \"1\") second)";
    assert_eq!(written(&mut lite_arena(12 << 20), "main", &program, &LITE), expected);
    assert_eq!(written(&mut arena_of(12 << 20), "main", &program, &CompilerOptions::DEFAULT), expected);
}

/// A `k` that was made after the copy belongs to one branch, so nothing is copied when it is called.
#[test]
fn effects_of_a_copied_body_copy_nothing_more() {
    let mut repl = arena();
    let mut fuel = Vec::new();
    for effects in [1, 101] {
        fuel.push(repl.fuel_to_load(&format!(
            "{EFFECTS} {FLIP} (define (go n) (if (= n 0) 0 (begin (perform Ask 0) (go (- n 1)))))
             (define (deep n) (if (= n 0) (go {effects}) (+ 1 (deep (- n 1)))))
             (all (lambda () (perform Flip 0) (handle (deep 10000) ((Ask _ k) (k 1)))))"
        )));
    }
    // 200 copies of 10,000 frames would cost more than 5,000 units.
    assert!(fuel[1] - fuel[0] < 2000, "{fuel:?}");
}

#[test]
fn copies_are_charged_and_freed() {
    let program = format!(
        "{EFFECTS} (define (deep n) (if (= n 0) (perform Ask 0) (+ 1 (deep (- n 1)))))
         (define (many n k) (if (= n 0) 'end (begin (effect/copy k) (many (- n 1) k))))
         (handle (deep 100) ((Ask q k) (many 100000 k)))"
    );
    assert_eq!(written(&mut lite_arena(12 << 20), "main", &program, &LITE), "end");
    assert_eq!(written(&mut arena_of(12 << 20), "main", &program, &CompilerOptions::DEFAULT), "end");
    let mut repl = arena();
    let mut fuel = Vec::new();
    for copies in [1, 101] {
        fuel.push(repl.fuel_to_load(&format!(
            "{EFFECTS} (define (deep n) (if (= n 0) (perform Ask 0) (+ 1 (deep (- n 1)))))
             (define (many n k) (if (= n 0) 'end (begin (effect/copy k) (many (- n 1) k))))
             (handle (deep 10000) ((Ask q k) (many {copies} k)))"
        )));
    }
    // A frame has at least 3 slots, and a unit of fuel is 1,024 units of work.
    assert!(fuel[1] - fuel[0] > 100 * 30_000 / 1024, "{fuel:?}");
}
