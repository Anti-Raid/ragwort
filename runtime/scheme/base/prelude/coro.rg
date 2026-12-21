; scheme/coro: coroutines. Most procedures wrap an intrinsic of the VM. A helper procedure is bound with
; letrec around the procedure that uses it, so it is created once and the library does not export it.

(provide (all-var-defined-out))

(define make-coroutine (lambda (f) (rg/intr make-coroutine f)))
(define coroutine? (lambda (x) (rg/intr coroutine? x)))
(define co/resume (lambda (co . args) (rg/intr/apply co/resume co args)))
; Resumes `co` as `co/resume` does, and catches what the coroutine raises: it returns `#t` and the values of the resume, or `#f`
; and the raised value. It is a `guard` around `co/resume`, so a program can write that guard itself.
(define co/try-resume
  (lambda (co . args)
    (rg/intr/apply values
      (guard (e (#t (rg/intr cons #f (rg/intr cons e '()))))
        (rg/intr receive (lambda results (rg/intr cons #t results)) (lambda () (rg/intr/apply co/resume co args)))))))
(define co/yield (lambda args (rg/intr/apply co/yield args)))
(define co/running (lambda () (rg/intr co/running)))

; Returns the status of `co` as a symbol. `coroutine-state` gives the state as an index into the vector:
; 0 is pending, 1 is running, 2 is dead, 3 is failed (reported as `error`), and 4 is closing. A closing
; coroutine is running its `after` thunks for `co/close` or `co/reset`. It is reported as `running`.
; 5 is waiting: a call of a host function in the coroutine, or in a coroutine that it resumed, waits for the host.
(define co/status
  (lambda (co) (rg/intr vector-ref #(pending running dead error running waiting) (rg/intr coroutine-state co))))
(define co/resume-error (lambda (co obj) (rg/intr co/resume-error co obj)))
(define co/close (lambda (co) (rg/intr co/close co)))
(define co/reset (lambda (co thunk) (rg/intr co/reset co thunk)))
