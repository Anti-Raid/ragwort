; scheme/cont: continuations and continuation marks. Most procedures wrap an intrinsic of the VM. A helper procedure is bound with
; letrec around the procedure that uses it, so it is created once and the library does not export it.

(provide (all-var-defined-out))

(define continuation? (lambda (x) (rg/intr continuation? x)))

; Continuation marks, as in Racket. `call-with-mark` calls `thunk` with a mark that pairs `key` with `value`.
; A `call-with-mark` in tail position replaces the mark for `key` of its frame. `mark-value` returns the
; value of the nearest mark for `key`, or `default` if there is none.
(define call-with-mark (lambda (key value thunk) (rg/intr with-mark key value thunk)))
(define mark-value (lambda (key default) (rg/intr mark-value key default)))
; Returns a new key whose marks are inherited: a new coroutine starts with the values in effect where it is made, whoever resumes it.
; `name` is a symbol, for printing. A coroutine does not see the marks for any other key that are in effect where it is made.
(define make-inherited-mark-key (lambda (name) (rg/intr make-inherited-mark-key name)))
(define call/cc (lambda (f) (rg/intr call/cc f)))
(define call-with-current-continuation (lambda (f) (rg/intr call/cc f)))
; `call/ec` gives an escape continuation, which works only until `call/ec` returns, as in Racket.
(define call/ec (lambda (f) (rg/intr call/ec f)))
(define call-with-escape-continuation (lambda (f) (rg/intr call/ec f)))
