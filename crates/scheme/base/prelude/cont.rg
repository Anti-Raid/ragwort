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
; The handler of a prompt that was given none. It calls the thunk that an abort passes, under a prompt for the default tag. It is
; defined at the top, not with letrec, so that a call of `call-with-continuation-prompt` can be inlined.
(define %default-prompt-handler
  (lambda (thunk) (rg/req call-with-prompt (rg/intr default-continuation-prompt-tag) %default-prompt-handler thunk)))
(define call-with-continuation-prompt
  (case-lambda
    ((proc) (rg/req call-with-prompt (rg/intr default-continuation-prompt-tag) %default-prompt-handler proc))
    ((proc tag) (rg/req call-with-prompt tag %default-prompt-handler proc))
    ((proc tag h) (rg/req call-with-prompt tag h proc))
    ((proc tag h . args) (rg/req/apply call-with-prompt tag h proc args))))

; Continuation marks, as in Racket. `call-with-mark` calls `thunk` with a mark that pairs `key` with `value`.
; A `call-with-mark` in tail position replaces the mark for `key` of its frame. `mark-value` returns the
; value of the nearest mark for `key`, or `default` if there is none.
(define call-with-mark (lambda (key value thunk) (rg/req with-mark key value thunk)))
(define mark-value (lambda (key default) (rg/intr mark-value key default)))
(define abort-current-continuation
  (case-lambda
    ((tag) (rg/req abort tag))
    ((tag value) (rg/req abort tag value))
    ((tag . args) (rg/req/apply abort tag args))))
(define call/cc (lambda (f) (rg/req call/cc f)))
(define call-with-current-continuation (lambda (f) (rg/req call/cc f)))
; `call/ec` gives an escape continuation, which works only until `call/ec` returns, as in Racket. `call/1cc` gives a one-shot
; continuation, which works once, as in Chez Scheme. Both cost less than `call/cc`.
(define call/ec (lambda (f) (rg/req call/ec f)))
(define call-with-escape-continuation (lambda (f) (rg/req call/ec f)))
(define call/1cc (lambda (f) (rg/req call/1cc f)))
