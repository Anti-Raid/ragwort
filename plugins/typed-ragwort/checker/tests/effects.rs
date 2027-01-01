//! Effects: `make-effect`, `perform` and `handle`.

mod common;

use common::{accepts, rejects};

#[test]
fn programs_with_effects() {
    accepts(&[
        // A setting that the caller gives.
        "(define: [Ask (Effect Void Int)] (make-effect))
         (define: (add [x Int]) -> Int (+ x (perform Ask (void))))
         (define: (run [setting Int]) -> Int (handle (add 10) [(Ask _ k) (k setting)]))
         (display (run 5))",
        // An early exit: the arm does not resume the body. The type of the whole is written, since body and arm differ.
        "(define: [Fail (Effect String Never)] (make-effect))
         (define: (half [n Int]) -> Int (if (even? n) (quotient n 2) (perform Fail \"odd\")))
         (define: (try-half [n Int]) -> (Nullable Int) (handle (half n) [(Fail message k) #nil]))",
        // State.
        "(define: [Get (Effect Void Int)] (make-effect))
         (define: [Put (Effect Int Void)] (make-effect))
         (define: (count-up) -> Int (perform Put (+ (perform Get (void)) 1)) (perform Get (void)))
         (define: (run [start Int]) -> Int
           (let (([state (Box Int)] (box start)))
             (handle (count-up) [(Get _ k) (k (unbox state))] [(Put n k) (set-box! state n) (k (void))])))",
        // A generic handler with an effect of its own.
        "(define: (collect [a] [body (-> ((Effect a Void)) Void)]) -> (List a)
           (let (([yield (Effect a Void)] (make-effect)) ([acc (Box (List a))] (box '())))
             (handle (body yield) [(yield v k) (set-box! acc (cons v (unbox acc))) (k (void))])
             (reverse (unbox acc))))
         (define: [evens (List Int)]
           (collect (lambda (y) (for-each (lambda (x) (perform y (* x 2))) '(1 2 3)))))",
        // Resuming twice.
        "(define: [Flip (Effect Void Bool)] (make-effect))
         (define: (both) -> (List Int)
           (handle (list (if (perform Flip (void)) 1 2)) [(Flip _ k) (let ((other (effect/copy k))) (append (k #t) (other #f)))]))",
        // An effect of any values is usable from untyped code.
        "(define: [Log (Effect Any Any)] (make-effect)) (define (f) (perform Log 1))",
    ]);
}

#[test]
fn wrong_uses() {
    let ask = "(define: [Ask (Effect Void Int)] (make-effect)) ";
    let cases = [
        ("(define: (f) -> Int (perform Ask 1))", "expected `Void`, got `Int`"),
        ("(define: (f) -> String (perform Ask (void)))", "expected `String`, got `Int`"),
        ("(define: (f) -> Int (handle 1 [(Ask v k) (k \"s\")]))", "expected `Int`, got `String`"),
        ("(define: (f) -> Int (handle 1 [(1 v k) 1]))", "expected an effect, got `Int`"),
        ("(define: (f) -> (Effect Int Int) Ask)", "expected `(Effect Int Int)`, got `(Effect Void Int)`"),
        ("(define (f) (handle 1 [(Ask v k) (k \"s\")]))", "cannot use `Ask`"),
        ("(define: (f) -> Any (let ((e (make-effect))) e))", "expected `Any`, got `(Effect _ _)`"),
        ("(define: (f) -> Any (handle 1 [(Ask v k) k]))", "expected `Any`, got `(Resume Int Any)`"),
    ];
    for (source, message) in cases {
        rejects(&[(&format!("{ask}{source}"), message)]);
    }
}
