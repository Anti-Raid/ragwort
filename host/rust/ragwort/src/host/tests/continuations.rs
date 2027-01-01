//! `call/cc` over stacks of every size. The runtime copies a few records, moves more into the continuation, and takes over the
//! whole segment of a deep stack, so each program runs at depths that reach each of the three.

use super::support::{Loader, Outcome, runtime};
use crate::host::{Fault, PrintMode};
use ragwort_wasm_engine::layout::WORK_PER_FUEL;

/// The heap of the runtimes of these tests.
const HEAP: u32 = 32 << 20;

/// Depths of the stack below a capture: copied, moved, and a segment taken over.
const DEPTHS: [usize; 4] = [2, 30, 200, 3000];

/// `(deep d f)` calls `f` with `d` records below it, each of which adds 1 to the value that comes back. `(cap)` captures, keeps the
/// continuation in `saved` and gives 0. `(hold f)` captures and calls `f` in tail position.
const DEEP: &str = "(require scheme)
    (define saved #f)
    (define (deep d f) (if (= d 0) (f) (+ 1 (deep (- d 1) f))))
    (define (cap) (call/cc (lambda (k) (set! saved k) 0)))
    (define (hold f) (call/cc (lambda (k) (set! saved k) (f))))
    ";

/// The same names on the same lines without a capture.
const PLAIN: &str = "(require scheme)
    (define saved #f)
    (define (deep d f) (if (= d 0) (f) (+ 1 (deep (- d 1) f))))
    (define (cap) 0)
    (define (hold f) (f))
    ";

fn printed(loader: &mut Loader, source: &str) -> String {
    let loaded = loader.load("main", source);
    match loaded {
        Outcome::Raised(raised) => panic!("{source} raised {}", loader.report(&raised)),
        Outcome::Failed(error) => panic!("{source} does not load: {}", loader.problem(&error)),
        ran => {
            let (_, last) = loader.ran(ran);
            loader.print(&last, PrintMode::Write)
        }
    }
}

/// Checks that `source`, with `DEPTH` replaced by each depth, prints the same with captures as without.
fn same_without_captures(source: &str) {
    let mut loader = Loader::scheme(HEAP);
    for depth in DEPTHS {
        let source = source.replace("DEPTH", &depth.to_string());
        let plain = printed(&mut loader, &format!("{PLAIN}{source}"));
        let captured = printed(&mut loader, &format!("{DEEP}{source}"));
        assert_eq!(captured, plain, "depth {depth}: {source}");
    }
}

#[test]
fn a_continuation_is_reentered_any_number_of_times_at_any_depth() {
    let mut loader = Loader::scheme(HEAP);
    for depth in DEPTHS {
        let source = format!(
            "{DEEP}(let* ([seen '()] [got (deep {depth} cap)])
               (set! seen (cons got seen))
               (if (< (length seen) 4) (saved (* 10000 (length seen))) seen))"
        );
        let expected = format!("({} {} {} {depth})", 30_000 + depth, 20_000 + depth, 10_000 + depth);
        assert_eq!(printed(&mut loader, &source), expected);
        // Again from a stack that is deeper than the one that was captured, and from another coroutine.
        let source = format!(
            "{DEEP}(define count 0)
             (define got (list (deep {depth} cap)))
             (define (again) (set! count (+ count 1)) (saved (* 10000 count)))
             (list (co/resume (make-coroutine (lambda () (deep 500 again)))) (co/resume (make-coroutine again)))"
        );
        assert_eq!(printed(&mut loader, &source), "(#<void> #<void>)");
    }
}

#[test]
fn guards_catch_through_records_that_moved() {
    same_without_captures(
        "(define (fail) (cap) (raise 'boom) 1)
         (define (guarded d) (if (= d 0) (deep DEPTH fail)
                               (guard (e ((eq? e d) (list 'here d)) ((eq? e 'boom) (raise (if (= d 3) 3 'boom)))) (+ 1 (guarded (- d 1))))))
         (list (guard (e (#t (list 'caught e))) (deep DEPTH fail))
               (guard (e (#t (list 'outer e))) (guarded 5))
               (guard (e (#t (error-object-message e))) (deep DEPTH (lambda () (cap) (error \"bad\") 1))))",
    );
}

#[test]
fn an_escape_finds_its_record_after_a_capture_moved_it() {
    same_without_captures(
        "(list (deep DEPTH (lambda () (call/ec (lambda (out) (+ 1 (deep DEPTH (lambda () (cap) (+ 1 (out 7)))))))))
               (call/ec (lambda (out) (deep DEPTH (lambda () (cap) (call/ec (lambda (inner) (+ 1 (deep DEPTH (lambda () (cap) (out 'outer))))))))))
               (deep DEPTH (lambda () (cap) (call/ec (lambda (out) (cap) 5)))))",
    );
    let mut loader = Loader::scheme(HEAP);
    for depth in DEPTHS {
        // An escape works again when a continuation goes back into its call, as in Racket. It is kept in a variable, since the compiler
        // turns one that is only called in place into a jump.
        let source = format!(
            "{DEEP}(define turns 0)
             (define escape #f)
             (guard (e (#t (error-object-kind e)))
               (let ([got (call/ec (lambda (out) (set! escape out) (deep {depth} cap) (set! turns (+ turns 1)) (deep 1 (lambda () (escape turns)))))])
                 (if (= got 1) (saved 0) 'returned)))"
        );
        assert_eq!(printed(&mut loader, &source), "returned", "depth {depth}");
        // One whose call was left by a full continuation still works when another continuation goes back into the call.
        let source = format!(
            "{DEEP}(define turns 0)
             (define escape #f)
             (define leave #f)
             (define (body out)
               (set! escape out)
               (deep {depth} cap)
               (set! turns (+ turns 1))
               (+ 1 (if (= turns 1) (leave 'left) (deep 1 (lambda () (escape 'escaped))))))
             (let ([got (call/cc (lambda (k) (set! leave k) (deep 0 (lambda () (call/ec body)))))])
               (if (eq? got 'left) (deep 50 (lambda () (saved 0))) (list got turns)))"
        );
        assert_eq!(printed(&mut loader, &source), "(escaped 2)", "depth {depth}");
    }
}

#[test]
fn marks_and_winders_come_back_with_their_records() {
    same_without_captures(
        "(define notes '())
         (define (note x) (set! notes (cons x notes)))
         (define (marked d) (if (= d 0) (begin (cap) (mark-value 'key 'none))
                              (call-with-mark 'key d (lambda () (let ([below (marked (- d 1))]) (list (mark-value 'key 'none) (if (> d 8) 'more below)))))))
         ; A mark in tail position after a capture replaces the frame's own mark.
         (define (tail d) (call-with-mark 'key 1 (lambda () (cap) (call-with-mark 'key 2 (lambda () (cap) (mark-value 'key 'none))))))
         (define (wound d) (if (= d 0) (cap)
                             (dynamic-wind (lambda () (note d)) (lambda () (+ 1 (deep (quotient DEPTH 4) (lambda () (wound (- d 1)))))) (lambda () (note (- d))))))
         (list (marked (min DEPTH 200)) (call-with-mark 'key 0 (lambda () (list (tail 0) (mark-value 'key 'none)))) (wound 4) notes)",
    );
    let mut loader = Loader::scheme(HEAP);
    for depth in DEPTHS {
        // Going back in runs the `before` thunks, and going out the `after` ones.
        let source = format!(
            "{DEEP}(define notes '())
             (define (note x) (set! notes (cons x notes)))
             (let ([got (deep {depth} (lambda () (dynamic-wind (lambda () (note 'in)) (lambda () (deep {depth} cap)) (lambda () (note 'out)))))])
               (if (< (length notes) 6) (saved 0) (list got (reverse notes))))"
        );
        assert_eq!(printed(&mut loader, &source), format!("({} (in out in out in out))", 2 * depth));
        // The marks of a frame come back as they were at the capture, also after a later mark in tail position.
        let source = format!(
            "{DEEP}(define seen '())
             (define (frame) (call-with-mark 'key 'first (lambda () (cap) (set! seen (cons (mark-value 'key 'none) seen))
               (call-with-mark 'key 'second (lambda () (mark-value 'key 'none))))))
             (deep {depth} (lambda () (set! seen (cons (frame) seen)) 0))
             (if (< (length seen) 5) (saved 0))
             (reverse seen)"
        );
        // The continuation ends with its form, so the rest of that form ran twice.
        assert_eq!(printed(&mut loader, &source), "(first second first second)", "depth {depth}");
    }
}

/// After a capture in tail position, the link record is the top record of the frame that captured. A mark or a tail call of that
/// frame is then noted on the link alone, not on the record that moved, and must outlive later captures.
#[test]
fn what_a_frame_notes_on_a_link_record_is_kept() {
    same_without_captures(
        "(define (marked) (hold (lambda () (call-with-mark 'key 1 (lambda () (+ 0 (deep 20 (lambda () (cap) (mark-value 'key 'none)))))))))
         (define (frame) (let ([got (marked)]) (list got (mark-value 'key 'none))))
         (define seen #f)
         (deep DEPTH (lambda () (set! seen (frame)) 0))
         seen",
    );
    let mut loader = Loader::scheme(HEAP);
    for depth in DEPTHS {
        // The second capture finds the mark on the link. Its continuation goes back to a frame without the mark.
        let source = format!(
            "{DEEP}(define seen '())
             (define (frame) (let ([got (hold (lambda () (call-with-mark 'key 1 cap)))]) (set! seen (cons (mark-value 'key 'none) seen)) got))
             (deep {depth} frame)
             (if (< (length seen) 3) (saved 0))
             seen"
        );
        assert_eq!(printed(&mut loader, &source), "(none none)", "depth {depth}");
        // Three calls are in tail position: that of `body`, which the `set!` keeps from being inlined, and those of `deep`'s argument.
        // The first one comes after the capture, so only the link can hold its note.
        let source = format!(
            "{DEEP}(define (fail) (+ 1 (error \"bad\")))
             (define body #f)
             (set! body (lambda () (+ 1 (deep 20 (lambda () (cap) (fail))))))
             (define (tailing) (+ 1 (call/cc (lambda (k) (set! saved k) (body)))))
             (define trace (guard (e (#t (error-object-traceback e))) (deep {} (lambda () (+ 1 (tailing))))))
             (length (filter (lambda (call) (equal? (cadr call) \"(...tail calls...)\")) trace))",
            depth.min(30)
        );
        assert_eq!(printed(&mut loader, &source), "3", "depth {depth}");
        // `fail` raises after the records above the marked link returned, so a new link stands for the same record.
        let source = format!(
            "{DEEP}(define (fail) (+ 1 (error \"bad\")))
             (define body #f)
             (set! body (lambda () (+ 1 (begin (deep 20 cap) (fail)))))
             (define (tailing) (+ 1 (call/cc (lambda (k) (set! saved k) (body)))))
             (define trace (guard (e (#t (error-object-traceback e))) (deep {} (lambda () (+ 1 (tailing))))))
             (length (filter (lambda (call) (equal? (cadr call) \"(...tail calls...)\")) trace))",
            depth.min(30)
        );
        assert_eq!(printed(&mut loader, &source), "2", "depth {depth}");
    }
}

/// A full continuation can bring back the record of a `call/ec` that was already escaped from. The escape then works again, as in Racket.
#[test]
fn an_escape_continuation_works_each_time_its_call_comes_back() {
    let mut loader = Loader::scheme(HEAP);
    for depth in DEPTHS {
        let source = format!(
            "{DEEP}(define exit #f)
             (define turns 0)
             (define (body) (call/ec (lambda (k) (set! exit k) (deep {depth} cap) (set! turns (+ turns 1)) (exit 'left) 0)))
             (guard (e (#t (list turns (error-object-kind e))))
               (let ([got (body)]) (if (< turns 3) (saved 0) (list turns got))))"
        );
        assert_eq!(printed(&mut loader, &source), "(3 left)", "depth {depth}");
    }
}

#[test]
fn several_values_go_through_records_that_moved() {
    same_without_captures(
        "(define (many d) (if (= d 0) (begin (cap) (values 1 2 3)) (call-with-values (lambda () (many (- d 1))) (lambda (a b c) (values (+ a 1) b c)))))
         (define (none d) (if (= d 0) (begin (cap) (values)) (begin (cap) (none (- d 1)))))
         (list (call-with-values (lambda () (many (min DEPTH 1000))) list) (call-with-values (lambda () (none 5)) list))",
    );
    let mut loader = Loader::scheme(HEAP);
    let source = format!(
        "{DEEP}(define turns 0)
         (call-with-values (lambda () (deep 1 (lambda () 0)) (call/cc (lambda (k) (set! saved k) (values))))
           (lambda all (set! turns (+ turns 1)) (cond ((= turns 1) (saved 1 2 3)) ((= turns 2) (cons 'again (cons turns all))) (else all))))"
    );
    assert_eq!(printed(&mut loader, &source), "(again 2 1 2 3)");
}

#[test]
fn a_traceback_reads_records_that_moved() {
    // Each capture is made in a call that returned, so it leaves no trace of its own.
    same_without_captures(
        "(define (names e) (map car (error-object-traceback e)))
         (define (fail) (cap) (+ 1 (error \"bad\")))
         (define (hop d) (if (= d 0) (fail) (+ 1 (step (- d 1)))))
         (define (step d) (if (= d 0) (fail) (hop (- d 1))))
         (list (guard (e (#t (names e))) (+ 1 (hop (min DEPTH 30)))) (deep 5 (lambda () (cap) (string-length (debug/traceback)))))",
    );
}

#[test]
fn coroutines_switch_over_records_that_moved() {
    same_without_captures(
        "(define (body) (deep DEPTH (lambda () (cap) (co/yield 'first) (cap) (co/yield 'second) 0)))
         (define co (make-coroutine body))
         (define ended #f)
         (define closed (make-coroutine (lambda () (dynamic-wind (lambda () #f) (lambda () (deep DEPTH (lambda () (cap) (co/yield 1)))) (lambda () (set! ended 'closed))))))
         (define got (co/resume co))
         (co/resume closed)
         (co/close closed)
         (list got (deep DEPTH (lambda () (cap) (co/resume co) 0)) (co/resume co) (co/status co) ended)",
    );
}

/// Walks a tree with a generator that goes back into its own frames for each leaf, with `depth` frames below the walk.
fn generator(depth: usize) -> String {
    format!(
        "(require scheme)
         (define resume #f)
         (define return #f)
         (define (yield x) (call/cc (lambda (k) (set! resume k) (return x))))
         (define (walk tree) (cond ((pair? tree) (walk (car tree)) (walk (cdr tree))) ((null? tree) 0) (else (yield tree))) 0)
         (define (deep d f) (if (= d 0) (f) (+ 1 (deep (- d 1) f))))
         (define (next tree) (call/cc (lambda (r) (set! return r) (if resume (resume 0) (begin (deep {depth} (lambda () (walk tree))) (return 'done))))))
         (define tree '((1 (2 3)) ((4) 5 (((6))))))
         (let loop ([all '()]) (let ([x (next tree)]) (if (eq? x 'done) (reverse all) (loop (cons x all)))))"
    )
}

#[test]
fn a_generator_goes_back_into_its_frames() {
    let mut loader = Loader::scheme(HEAP);
    for depth in DEPTHS {
        assert_eq!(printed(&mut loader, &generator(depth)), "(1 2 3 4 5 6)", "depth {depth}");
    }
}

/// Returns the work that is left after `count` captures, each called once, over `depth` records.
fn work_left_after(loader: &mut Loader, depth: usize, count: usize) -> Result<u64, Fault> {
    let source = format!(
        "{DEEP}(define (jump k) (set! saved k) (k 1))
         (define (many n) (if (= n 0) 0 (begin (+ 1 (call/cc jump)) (many (- n 1)))))
         (deep {depth} (lambda () (many {count})))"
    );
    let loaded = loader.load_with("main", &[("main", &source)], &[], 1 << 40)?;
    assert!(matches!(loaded, Outcome::Ran { .. }));
    loader.runtime.host()?.base().work_left()
}

#[test]
fn a_capture_and_a_throw_cost_the_same_at_any_depth_and_free_their_memory() {
    // So many captures of the whole stack would need more than ten times the heap.
    let mut loader = Loader::over(runtime(12 << 20));
    loader.add_scheme();
    let mut each = Vec::new();
    for depth in [100, 1000, 5000] {
        let few = work_left_after(&mut loader, depth, 100).expect("the captures fit");
        let many = work_left_after(&mut loader, depth, 20_100).expect("the captures fit");
        each.push((few - many) / 20_000);
    }
    assert!(each.iter().all(|&units| units <= each[0] + 5 && each[0] <= units + 5), "units for each capture: {each:?}");
}

#[test]
fn a_loop_that_captures_in_tail_position_runs_in_constant_space() {
    let mut loader = Loader::over(runtime(12 << 20));
    loader.add_scheme();
    for depth in [0, 30, 3000] {
        let source = format!(
            "{DEEP}(define (spin n) (if (= n 0) 0 (call/cc (lambda (k) (set! saved k) (spin (- n 1))))))
             (deep {depth} (lambda () (spin 200000)))"
        );
        assert_eq!(printed(&mut loader, &source), depth.to_string());
    }
}

#[test]
fn records_that_returned_are_not_kept_by_the_next_capture() {
    // Each turn goes 1,500 frames down, captures, and comes back all but one frame. Keeping every stack whole would need more
    // than the heap.
    let mut loader = Loader::over(runtime(12 << 20));
    loader.add_scheme();
    let source = format!(
        "{DEEP}(define (turn n) (if (= n 0) (cap) (begin (deep 1500 cap) (+ 1 (turn (- n 1))))))
         (turn 2000)"
    );
    assert_eq!(printed(&mut loader, &source), "2000");
}

/// A `call/cc` that is only left early becomes a jump, also when the call that leaves it is an operand of a library procedure. It costs no more work than if
/// a variable held that operand.
#[test]
fn an_exit_inside_an_operand_captures_nothing() {
    const FUEL: u64 = 1 << 20;
    const LEAVE: &str = "(if (odd? n) (k n) 1)";
    let mut loader = Loader::scheme(HEAP);
    for operation in ["+", "-", "quotient", "eqv?", "other", "rg/intr +"] {
        let mut spent = Vec::new();
        for step in [format!("({operation} 7 {LEAVE})"), format!("(- 0 ({operation} (* n 2) (k n)))"), format!("(let ((x {LEAVE})) ({operation} 7 x))")] {
            let source = format!("(require scheme) (define (go n) (if (= n 0) 'done (begin (set! kept (call/cc (lambda (k) {step}))) (go (- n 1))))) (define kept #f) (define other #f) (set! other list) go");
            let procedure = loader.last(&source);
            loader.call(&procedure, &[10_000], FUEL).expect("enough fuel");
            let left = loader.runtime.host().expect("memory").base().work_left().expect("memory");
            spent.push(FUEL * WORK_PER_FUEL - left);
        }
        assert!(spent[0].max(spent[1]) <= spent[2] + spent[2] / 10, "{operation}: {spent:?}");
    }
}

/// Compiled code pauses for the collector with any amount of fuel, also with what a new runtime has. The throws of this loop never collect
/// themselves.
#[test]
fn a_loop_of_escapes_frees_its_memory_with_unlimited_fuel() {
    let source = "(define f #f) (set! f (lambda (k) (k 1)))
        (define winder (rg/intr make-winder (lambda () 0) (lambda () 0)))
        (define (round) (rg/intr call/ec (lambda (k) (rg/intr set-winders! (rg/intr cons winder (quote ()))) (f k))))
        (define (go n s) (if (rg/intr = n 0) s (go (rg/intr - n 1) (rg/intr + s (round)))))
        (go 200000 0)";
    for fuel in [Some(1 << 40), Some(u64::MAX), None] {
        let mut runtime = runtime(12 << 20);
        let mut host = runtime.host().expect("a host");
        if let Some(fuel) = fuel {
            host.set_fuel(fuel).expect("room");
        }
        let co = host.main_coroutine().expect("room");
        let libraries = host.push_table().expect("room");
        let outcome = Outcome::of(&mut host, "main", &[("main", source)], libraries, &[], &co);
        assert!(matches!(outcome, Ok(Outcome::Ran { .. })), "{fuel:?}");
    }
}
