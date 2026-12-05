; scheme/cont: continuations, prompts and continuation marks. Most procedures wrap an intrinsic of the VM. A helper procedure is bound with
; letrec around the procedure that uses it, so it is created once and the library does not export it.

(provide (all-var-defined-out))

(define continuation? (lambda (x) (rg/intr continuation? x)))
(define default-continuation-prompt-tag (lambda () (rg/intr default-continuation-prompt-tag)))
(define make-continuation-prompt-tag (lambda args (rg/intr/apply make-continuation-prompt-tag args)))

; Takes `f` and an optional prompt tag. With more arguments than that, the procedure applies itself
; to no arguments. That call raises an arity error that names this procedure.
(define call-with-composable-continuation
  (lambda (f . more)
    (if (rg/intr null? more)
         (rg/req capture (rg/intr default-continuation-prompt-tag) f)
         (if (rg/intr null? (rg/intr cdr more))
              (rg/req capture (rg/intr car more) f)
              (rg/req apply call-with-composable-continuation '())))))
(define call-with-continuation-prompt
  (letrec ((handler (lambda (thunk)
                       (rg/req call-with-prompt (rg/intr default-continuation-prompt-tag) handler thunk))))
    (lambda (proc . more)
      (if (rg/intr null? more)
           (rg/req call-with-prompt (rg/intr default-continuation-prompt-tag) handler proc)
           (let ((tag (rg/intr car more)) (rest (rg/intr cdr more)))
             (if (rg/intr null? rest)
                  (rg/req call-with-prompt tag handler proc)
                  (let ((h (rg/intr car rest)) (args (rg/intr cdr rest)))
                    (rg/req/apply call-with-prompt tag h proc args))))))))

; Continuation marks, as in Racket. `call-with-mark` calls `thunk` with a mark that pairs `key` with `value`.
; A `call-with-mark` in tail position replaces the mark for `key` of its frame. `mark-value` returns the
; value of the nearest mark for `key`, or `default` if there is none.
(define call-with-mark (lambda (key value thunk) (rg/req with-mark key value thunk)))
(define mark-value (lambda (key default) (rg/intr mark-value key default)))
(define abort-current-continuation (lambda (tag . args) (rg/req/apply abort tag args)))
(define call/cc (lambda (f) (rg/req call/cc f)))
(define call-with-current-continuation (lambda (f) (rg/req call/cc f)))
; `call/ec` gives an escape continuation, which works only until `call/ec` returns, as in Racket. `call/1cc` gives a one-shot
; continuation, which works once, as in Chez Scheme. Both cost less than `call/cc`.
(define call/ec (lambda (f) (rg/req call/ec f)))
(define call-with-escape-continuation (lambda (f) (rg/req call/ec f)))
(define call/1cc (lambda (f) (rg/req call/1cc f)))
