; scheme/coro: coroutines. Most procedures wrap an intrinsic of the VM. A helper procedure is bound with
; letrec around the procedure that uses it, so it is created once and the library does not export it.

(provide (all-var-defined-out))

; Returns a coroutine that calls `f` with the arguments of the first resume. It starts with the inherited marks in effect here: see
; `make-inherited-mark-key` of `scheme/cont`.
;
; With the list `tags`, `co/yield-to` can find the coroutine by each value in it. Such a coroutine is part of the one that resumes it: a
; `co/yield` inside it yields from the nearest coroutine without tags, and `co/running` returns that one.
(define make-coroutine
  (case-lambda
    ((f) (rg/intr make-coroutine f))
    ((f tags) (rg/intr make-tagged-coroutine f tags))))
(define coroutine? (lambda (x) (rg/intr coroutine? x)))
(define co/resume (lambda (co . args) (rg/intr/apply co/resume co args)))
; Resumes `co` as `co/resume` does, and catches what the coroutine raises: it returns `#t` and the values of the resume, or `#f`
; and the raised value. It is a `guard` around `co/resume`, so a program can write that guard itself.
(define co/try-resume
  (case-lambda
    ((co)
     (guard (e (#t (rg/intr values #f e)))
       (rg/intr receive (lambda results (rg/intr/apply values #t results)) (lambda () (rg/intr co/resume co)))))
    ((co x)
     (guard (e (#t (rg/intr values #f e)))
       (rg/intr receive (lambda results (rg/intr/apply values #t results)) (lambda () (rg/intr co/resume co x)))))
    ((co . args)
     (guard (e (#t (rg/intr values #f e)))
       (rg/intr receive (lambda results (rg/intr/apply values #t results)) (lambda () (rg/intr/apply co/resume co args)))))))
(define co/yield (lambda args (rg/intr/apply co/yield args)))
(define co/running (lambda () (rg/intr co/running)))

; Yields to the nearest coroutine around this point that has `tag`, also from inside other coroutines, which then wait too. Its
; `co/resume` returns three values: a resumption, `tag` and `x`.
;
; `co/resume` of the resumption goes on here and returns its other arguments. `co/resume-error` raises here, and `co/close` ends what
; waits here. Each uses up the resumption, and a second use raises `continuation-used`. Nothing else can resume the waiting
; coroutines. Raises `unhandled-effect` if no coroutine has `tag`.
;
; `scheme/effect` is built on this.
(define co/yield-to (lambda (tag x) (rg/intr co/yield-to tag x)))

; Returns the status of `co` as a symbol. `coroutine-state` gives the state as an index into the vector:
; 0 is pending: it has not started. 1 is running, 2 is suspended: it yielded. 3 is dead, 4 is failed (reported as `error`), and 5 is closing. A closing
; coroutine is running its `after` thunks for `co/close` or `co/reset`. It is reported as `running`.
; 6 is waiting: the coroutine, or one that it resumed, waits for the host or for the answer to a `co/yield-to`.
(define co/status
  (lambda (co) (rg/intr vector-ref #(pending running suspended dead error running waiting) (rg/intr coroutine-state co))))
(define co/resume-error (lambda (co obj) (rg/intr co/resume-error co obj)))
(define co/close (lambda (co) (rg/intr co/close co)))
; Gives `co` the new body `thunk`, which starts with the inherited marks in effect here, as in `make-coroutine`.
(define co/reset (lambda (co thunk) (rg/intr co/reset co thunk)))

; Adds `f` to the finalizers of `co`. Once `co` has ended, whoever resumed or closed it calls them, the last one added first, before
; its `co/resume`, `co/close` or `co/reset` returns. `f` gets `'finished` and the values that the body returned, `'error` and the
; raised value, or `'cancelled` for a coroutine that was closed or reset. It may yield, as the code that resumed `co` may. If it
; raises, that value takes the place of the outcome, and the remaining finalizers do not run.
;
; No finalizer runs for a coroutine that is never resumed again, or when the program runs out of fuel or memory.
(define co/finally (lambda (co f) (rg/intr co/finally co f)))
