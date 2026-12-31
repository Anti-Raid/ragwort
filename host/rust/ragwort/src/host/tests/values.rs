//! Several values, or none, on their way from where they are made to where they are read. Compiled code keeps them on the stack
//! (`docs/wasm-abi/coroutines-records-and-calls.md`, section 4.15). Each program checks many cases and returns the number of the
//! first that failed, or 0.

use super::support::Loader;

/// The heap of the runtimes of these tests.
const HEAP: u32 = 48 << 20;

/// What each program starts with. `(check n ok)` records a failed case, `unknown` hides a procedure from the compiler, and
/// `(churn n)` allocates `n` pairs, for collections.
const START: &str = "(require scheme)
(define failed 0)
(define (check number ok) (if (and (not ok) (= failed 0)) (set! failed number)))
(define hidden (vector #f))
(define (unknown f) (vector-set! hidden 0 f) (vector-ref hidden 0))
(define (churn n) (let loop ((i 0) (last #f)) (if (= i n) last (loop (+ i 1) (cons i last)))))
";

/// Runs `body` after [`START`] and checks that every case held.
fn run(body: &str) {
    let source = format!("{START}{body}\nfailed");
    assert_eq!(Loader::scheme(HEAP).number(&source), 0, "the number of the first failed case");
}

/// The names `a0 a1 ...` and the fresh pairs `(cons 0 seed) (cons 1 seed) ...`, `count` of each.
fn names_and_items(count: usize) -> (String, String) {
    let (mut names, mut items) = (String::new(), String::new());
    for index in 0..count {
        names.push_str(&format!(" a{index}"));
        items.push_str(&format!(" (cons {index} seed)"));
    }
    (names, items)
}

#[test]
fn any_number_of_values_reaches_every_kind_of_receiver() {
    let mut body = String::from("(define seed 0) (set! seed 5)\n");
    for (position, count) in [0, 1, 2, 3, 7, 8, 9, 20, 33].into_iter().enumerate() {
        let (names, items) = names_and_items(count);
        let base = position * 20 + 1;
        let mut with_rest = String::from("rest");
        if count > 0 {
            with_rest = format!("({names} . rest)");
        }
        body.push_str(&format!(
            "(let ()
               (define wanted (list{items}))
               (define (make) (churn 3) (values{items}))
               (define (spread) (apply values (list{items})))
               (define exact (lambda ({names}) (list{names})))
               (define any (lambda all all))
               (define clauses (case-lambda ((x y z u v w) 'six) (({names}) (list{names})) (all 'other)))
               (define optional (lambda {with_rest} (if (null? rest) (list{names}) 'more)))
               (define (receive-by consumer producer) (call-with-values producer consumer))
               (check {base} (equal? (call-with-values make exact) wanted))
               (check (+ {base} 1) (equal? (receive-by (unknown exact) (unknown make)) wanted))
               (check (+ {base} 2) (equal? (receive-by (unknown any) (unknown spread)) wanted))
               (check (+ {base} 3) (equal? (receive-by (unknown clauses) (unknown make)) wanted))
               (check (+ {base} 4) (equal? (receive-by (unknown optional) (unknown spread)) wanted))
               (check (+ {base} 5) (equal? (let-values ((({names}) ((unknown make)))) (list{names})) wanted))
               (check (+ {base} 6) (equal? (let-values ((({names}) (make))) (list{names})) wanted))
               (check (+ {base} 7) (equal? (let-values ((all (spread))) all) wanted))
               (check (+ {base} 8)
                      (equal? (call-with-values (lambda () (guard (e (#t 'raised)) (let ((kept (cons 1 seed))) ((unknown make))))) list) wanted))
               (check (+ {base} 9)
                      (equal? (call-with-values (lambda () (dynamic-wind void (unknown make) (lambda () (values 1 2 3 4)))) list) wanted))
               (check (+ {base} 10)
                      (equal? (call-with-values (lambda () (call/cc (lambda (k) (dynamic-wind void (lambda () (k{items})) (lambda () (churn 5) (values 1 2 3 4))))))
                                                list) wanted))
               (check (+ {base} 11) (equal? (call-with-values (lambda () (call/ec (lambda (k) (make)))) list) wanted))
               (check (+ {base} 12) (equal? (call-with-values (lambda () (call/ec (lambda (k) (churn 2) (k{items}) 1))) list) wanted)))\n",
        ));
    }
    run(&body);
}

#[test]
fn any_number_of_values_crosses_a_coroutine_switch() {
    let mut body = String::from("(define seed 0) (set! seed 5)\n");
    for (position, count) in [0, 1, 2, 3, 8, 9, 40, 300].into_iter().enumerate() {
        let (_, items) = names_and_items(count);
        let base = position * 10 + 1;
        // A coroutine's segment starts small, so the larger counts make it grow while the values move.
        body.push_str(&format!(
            "(let ()
               (define wanted (list{items}))
               (define co (make-coroutine (lambda all
                 (let ((kept (cons 7 seed)))
                   (let ((second (call-with-values (lambda () (co/yield{items})) list)))
                     (let ((third (call-with-values (lambda () (apply co/yield all)) list)))
                       (check {base} (equal? all wanted))
                       (check (+ {base} 1) (equal? second wanted))
                       (check (+ {base} 2) (equal? third wanted))
                       (check (+ {base} 3) (equal? kept (cons 7 5)))
                       (values{items})))))))
               (define (step) (call-with-values (lambda () (co/resume co{items})) list))
               (let ((below (cons 8 seed)))
                 (check (+ {base} 4) (equal? (step) wanted))
                 (check (+ {base} 5) (equal? (step) wanted))
                 (check (+ {base} 6) (equal? (step) wanted))
                 (check (+ {base} 7) (eq? (co/status co) 'dead))
                 (check (+ {base} 8) (equal? below (cons 8 5)))))\n"
        ));
    }
    run(&body);
}

#[test]
fn a_wrong_number_of_values_raises_and_leaves_the_stack_as_it_was() {
    // `two` is small enough for a native call. The loops would run out of stack if a refused return left its values there.
    run("(define seed 0) (set! seed 5)
(define (two x) (values (cons x seed) (cons x seed)))
(define (none) (values))
(define (kind thunk) (guard (e ((error-object? e) (error-object-kind e))) (thunk)))
(define (repeat n thunk wanted) (or (= n 0) (and (eq? (kind thunk) wanted) (repeat (- n 1) thunk wanted))))
(check 1 (repeat 20000 (lambda () (+ 1 ((unknown two) 1))) 'value-count))
(check 2 (repeat 20000 (lambda () (+ 1 ((unknown none)))) 'value-count))
(check 3 (repeat 20000 (lambda () (let-values (((a b c) ((unknown two) 1))) a)) 'arity))
(check 4 (repeat 20000 (lambda () (let-values (((a) ((unknown two) 1))) a)) 'arity))
(check 5 (repeat 20000 (lambda () (let-values ((() ((unknown two) 1))) 1)) 'arity))
(check 6 (repeat 20000 (lambda () (let-values (((a b) (car (list 1)))) a)) 'arity))
(check 7 (repeat 20000 (lambda () (call-with-values (lambda () (two 1)) (unknown (lambda (a) a)))) 'arity))
(check 8 (repeat 20000 (lambda () (let ((kept (cons 1 seed))) (two 1) (none) (car kept) 'fine)) 'fine))
(check 9 (repeat 20000 (lambda () (let ((kept (cons 1 seed))) (let-values (((a b) (two 1))) (if (equal? a b) 'fine (car kept))))) 'fine))
(check 10 (eq? (kind (lambda () (apply values 5))) 'improper-list))
(check 11 (eq? (kind (lambda () (apply values '(1 . 2)))) 'improper-list))");
}

#[test]
fn values_stay_alive_while_collections_run() {
    // About 100 MB of lists in an arena of 48 MB. Each list is made from values that only the stack holds.
    run("(define seed 0) (set! seed 5)
(define (sum xs) (let loop ((xs xs) (total 0)) (if (null? xs) total (loop (cdr xs) (+ total (caar xs))))))
(define (make n) (let loop ((i 0) (xs '())) (if (= i n) (apply values xs) (loop (+ i 1) (cons (cons i seed) xs)))))
(define co (make-coroutine (lambda () (let loop () (call-with-values (lambda () (make 1000)) co/yield) (loop)))))
(define (rounds n) (or (= n 0)
  (and (= (sum (call-with-values (lambda () (make 1000)) list)) 499500)
       (= (sum (call-with-values (lambda () (co/resume co)) list)) 499500)
       (rounds (- n 1)))))
(check 1 (rounds 400))
(check 2 (= (length (call-with-values (lambda () (make 100000)) list)) 100000))");
}

#[test]
fn a_throw_of_many_values_collects_when_it_lists_them() {
    // Each throw makes a list of 200,000 pairs, and the lists of the earlier rounds are garbage. Nothing else allocates.
    run("(define seed 0) (set! seed 5)
(define xs (let loop ((i 0) (xs '())) (if (= i 200000) xs (loop (+ i 1) (cons seed xs)))))
(define (throw) (call-with-values (lambda () (call/cc (lambda (k) (dynamic-wind void (lambda () (apply k xs)) void)))) (lambda all #t)))
(define (rounds n) (or (= n 0) (and (throw) (rounds (- n 1)))))
(check 1 (rounds 60))");
}

#[test]
fn a_loop_through_receivers_runs_in_constant_stack() {
    // Every round calls the next one from a receiver in tail position. Slots that a round left behind would fill the arena.
    run("(define (two) (values 1 2))
(define xs (vector->list (make-vector 1000 1)))
(define (thousand) (apply values xs))
(define (listed n) (if (= n 0) 'done (call-with-values (unknown thousand) (unknown (lambda all (listed (- n 1)))))))
(define (counted n) (if (= n 0) 'done (call-with-values (unknown two) (unknown (lambda (a b) (counted (- n 1)))))))
(define (one n) (if (= n 0) 'done (call-with-values (unknown (lambda () 1)) (unknown (lambda (a) (one (- n 1)))))))
(check 1 (eq? (listed 10000) 'done))
(check 2 (eq? (counted 3000000) 'done))
(check 3 (eq? (one 3000000) 'done))");
}

#[test]
fn a_procedure_that_ends_in_collect_returns_the_list() {
    run("(define seed 0) (set! seed 5)
(define (gather thunk) (rg/intr collect thunk))
(define (below thunk) (let ((kept (cons 1 seed))) (let ((all ((unknown gather) thunk))) (cons kept all))))
(check 1 (equal? (below (unknown (lambda () (churn 3) (values (cons 1 seed) (cons 2 seed) (cons 3 seed))))) '((1 . 5) (1 . 5) (2 . 5) (3 . 5))))
(check 2 (equal? (below (unknown (lambda () (values)))) '((1 . 5))))
(check 3 (equal? (below (unknown (lambda () (cons 7 seed)))) '((1 . 5) (7 . 5))))");
}
