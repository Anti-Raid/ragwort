use super::*;
use super::case_lambda::raised;

const TAG: &str = "(define tag (make-continuation-prompt-tag 'test))";

/// Runs `body` under a prompt for `tag` whose handler lists the values it gets.
fn listed(body: &str) -> String {
    eval(&format!("{TAG} (call-with-continuation-prompt (lambda () (+ 1 {body})) tag list)"))
}

#[test]
fn an_abort_passes_its_values_to_the_handler_of_its_prompt() {
    assert_eq!(listed("(abort-current-continuation tag)"), "()");
    assert_eq!(listed("(abort-current-continuation tag 1)"), "(1)");
    assert_eq!(listed("(abort-current-continuation tag 1 2)"), "(1 2)");
    assert_eq!(listed("(abort-current-continuation tag 1 2 3)"), "(1 2 3)");
    assert_eq!(listed("(apply abort-current-continuation tag '(4 5))"), "(4 5)");
    // The handler runs in the continuation of the prompt, and the values of the body return there too.
    let around = format!("{TAG} (define (h . values) (cons 'h values))
                          (list (call-with-continuation-prompt (lambda () (abort-current-continuation tag 1)) tag h)
                                (call-with-continuation-prompt (lambda () 'body) tag h)
                                (call-with-continuation-prompt (lambda (a b) (list a b)) tag h 1 2))");
    assert_eq!(eval(&around), "((h 1) body (1 2))");
    // A handler that does not take the values fails as a call with them would.
    assert!(raised(&format!("{TAG} (call-with-continuation-prompt (lambda () (abort-current-continuation tag 1 2)) tag (lambda (x) x))")).contains("argument"));
}

#[test]
fn an_abort_skips_prompts_of_other_tags_and_the_frames_inside_them() {
    let nested = format!("{TAG} (define other (make-continuation-prompt-tag 'other))
                          (define (deep n) (if (= n 0) (abort-current-continuation tag 'deep) (+ 1 (deep (- n 1)))))
                          (list (call-with-continuation-prompt
                                  (lambda () (+ 1 (call-with-continuation-prompt (lambda () (+ 1 (deep 10))) other (lambda (x) (list 'other x)))))
                                  tag (lambda (x) (list 'outer x)))
                                (call-with-continuation-prompt (lambda () (+ 1 (deep 20000))) tag (lambda (x) (list 'from-deep x))))");
    assert_eq!(eval(&nested), "((outer deep) (from-deep deep))");
    // Many aborts in a loop do not grow the stack, and the loop goes on after each one.
    let looping = format!("{TAG} (define (go i acc) (if (= i 0) acc
                                     (go (- i 1) (+ acc (call-with-continuation-prompt (lambda () (+ 100 (abort-current-continuation tag i))) tag (lambda (x) 1))))))
                          (go 10000 0)");
    assert_eq!(eval(&looping), "10000");
}

#[test]
fn an_abort_runs_the_winders_it_leaves_and_no_others() {
    let winds = format!("{TAG} (define log '())
                         (define (note x) (set! log (cons x log)))
                         (define result
                           (dynamic-wind (lambda () (note 'outer-in))
                                         (lambda () (call-with-continuation-prompt
                                                      (lambda () (dynamic-wind (lambda () (note 'in)) (lambda () (abort-current-continuation tag 'x)) (lambda () (note 'out))))
                                                      tag (lambda (x) (note 'handler) x)))
                                         (lambda () (note 'outer-out))))
                         (list result (reverse log))");
    assert_eq!(eval(&winds), "(x (outer-in in out handler outer-out))");
    // A winder that runs outside the prompt stays out of the way of an abort inside it.
    let outside = format!("{TAG} (define log '())
                           (define result
                             (dynamic-wind (lambda () (set! log (cons 'in log)))
                                           (lambda () (call-with-continuation-prompt (lambda () (abort-current-continuation tag 'y)) tag (lambda (x) x)))
                                           (lambda () (set! log (cons 'out log)))))
                           (list result (reverse log))");
    assert_eq!(eval(&outside), "(y (in out))");
}

#[test]
fn the_handler_of_an_abort_sees_the_marks_of_its_prompt() {
    // `(car (list ...))` keeps each call out of tail position, so each mark has a frame of its own.
    let marks = format!("{TAG} (call-with-mark 'k 1 (lambda ()
                           (car (list (call-with-continuation-prompt
                                        (lambda () (call-with-mark 'k 2 (lambda () (car (list (abort-current-continuation tag (mark-value 'k #f)))))))
                                        tag (lambda (inner) (list inner (mark-value 'k #f))))))))");
    assert_eq!(eval(&marks), "(2 1)");
}

#[test]
fn a_coroutine_aborts_to_a_prompt_of_its_own() {
    let coroutine = format!("{TAG} (define co (make-coroutine (lambda ()
                               (co/yield (call-with-continuation-prompt (lambda () (co/yield 'inside) (abort-current-continuation tag 'aborted)) tag (lambda (x) (list 'caught x))))
                               'done)))
                             (list (co/resume co) (co/resume co) (co/resume co))");
    assert_eq!(eval(&coroutine), "(inside (caught aborted) done)");
}
