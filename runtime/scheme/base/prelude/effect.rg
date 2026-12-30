; scheme/effect: effects with handlers. A module requires it by name, since `(require scheme)` leaves it out.
;
; `(perform effect request)` asks for something, and the nearest `handle` around it that names the effect decides what happens. That
; `handle` may be in another procedure, or outside of a coroutine that is running.
;
;   (define Ask (make-effect 'Ask))
;   (handle (+ 1 (perform Ask "how many?"))
;     ((Ask question k) (k 41)))          ; 42
;
; `(handle body ((effect request k) arm ...) ...)` returns the value of `body`. When `body` performs an effect, it stops there, and the
; whole `handle` returns what the arm returns:
;
; - `(k value)` goes on with the body: `perform` returns `value`. The same arms are in effect again. `k` returns what the rest of the
;   `handle` returns, and it works once. After that it raises `continuation-used`.
; - An arm that does not mention `k` ends the body before it runs, as `guard` does: the `after` thunks of each `dynamic-wind` that the
;   body is in run first.
; - An arm that mentions `k` may keep it for later. The body then waits. `(effect/cancel k)` ends it without going on.
;
; `(effect/copy k)` returns another `k` for the same body, so that an arm can go on with it more than once:
;
; - A copy has the values that the variables had at the `perform`. It shares tables, and the variables that `set!` changes.
; - The `after` thunks of a `dynamic-wind` run for each copy that ends.
; - It raises `cannot-copy` if the body performed the effect inside a coroutine that the program made.
; - Each copy can also use another `k` once that the body holds, as an arm does that performs an effect before it calls its own `k`. The
;   exception is a `k` that cannot be copied: only the first copy to call it can use it, and the others
;   raise `cannot-copy`.
;
; The body runs in a coroutine of its own. A `co/yield` in it still yields from the coroutine that the `handle` is in, and `co/running`
; returns that one. A continuation of `call/cc` or `call/ec` from outside the `handle` cannot be called in the body: use an effect or
; `raise` to leave it.
;
; An effect that no `handle` names raises `unhandled-effect`. An effect cannot pass a host function that runs code.

(provide make-effect perform handle effect/cancel effect/copy)

(define-table-type %effect (name))

; Returns a new effect. `name` is for error messages.
(define make-effect
  (case-lambda
    (() (%effect #f))
    ((name) (%effect name))))

(define perform (lambda (effect request) (rg/intr co/yield-to effect request)))

; The argument with which `effect/cancel` calls `k`.
(define %cancel (rg/intr string->uninterned-symbol "cancel"))

; Ends the body that `k` would go on with, without running the rest of it. Its `after` thunks run. `k` is then used up.
(define effect/cancel (lambda (k) (k %cancel)))

; Holds `%branch` once the program has copied a body, and `#f` until then, when no branches can share a `k`. A `k` calls it through this box:
; other modules do not inline a procedure that calls one of this library's own, and a `k` that is not inlined costs half as much again.
(define %copied (rg/intr box #f))

; The argument with which `effect/copy` calls `k`. It returns a pair of the copied resumption and the handler.
(define %copy (rg/intr string->uninterned-symbol "copy"))

; Resumes `body`, the coroutine of a `handle` or the resumption of an effect, with `value`. If the body ends, returns its value, and if
; it performs an effect, what `handler` returns. The body returns three values when it ends: `#f`, `#f` and its value.
(define %run
  (lambda (body value handler)
    (rg/receive (resumption effect result) (rg/intr co/resume body value)
      (if resumption
          (handler resumption effect result)
          result))))

; Does what `k` does once the program has copied a body.
(define %branch
  (lambda (resumption value handler)
    (if (rg/intr eq? value %copy)
        (rg/intr cons (rg/intr copy-resumption resumption) handler)
        (let ((own (rg/intr own-resumption resumption)))
          (if (rg/intr eq? value %cancel)
              (rg/intr co/close own)
              (%run own value handler))))))

; Returns the `k` of an arm.
(define %resume
  (lambda (resumption handler)
    (lambda (value)
      (let ((branch (rg/intr unbox %copied)))
        (cond
          (branch (branch resumption value handler))
          ((rg/intr eq? value %cancel) (rg/intr co/close resumption))
          (else (%run resumption value handler)))))))

; Returns another `k` that goes on with a copy of the same body. Each of the two works once.
(define effect/copy
  (lambda (k)
    (rg/intr set-box! %copied %branch)
    (let ((copy (k %copy)))
      (%resume (rg/intr car copy) (rg/intr cdr copy)))))

; Returns whether the identifier `id` occurs in `form`.
(define-for-syntax (mentions? id form)
  (syntax-case form ()
    ((first . rest) (if (mentions? id #'first) #t (mentions? id #'rest)))
    (_ (if (rg/intr identifier? form) (rg/intr bound-identifier=? id form) #f))))

; Returns the clause of a `cond` for each of `arms`. `tags` are the variables that hold their effects, and `names` the variables of the
; handler that the clauses are for.
(define-for-syntax (clauses names tags arms)
  (syntax-case #`(#,names #,tags . #,arms) ()
    ((names ()) '())
    (((handler resumption performed value) (tag . tags) ((effect request k) arm ...) . arms)
     (rg/intr cons
              (if (if (rg/intr free-identifier=? #'k #'_) #f (mentions? #'k #'(arm ...)))
                  #'((rg/intr eq? performed tag)
                     (let ((request value))
                       (let ((k (%resume resumption handler)))
                         arm ...)))
                  #'((rg/intr eq? performed tag)
                     (rg/intr co/close resumption)
                     (let ((request value)) arm ...)))
              (clauses #'(handler resumption performed value) #'tags #'arms)))))

(define-syntax handle
  (lambda (form)
    (syntax-case form ()
      ((_ body) #'(let () body))
      ((_ body ((effect request k) arm0 arm ...) ...)
       (with-syntax (((tag ...) (rg/intr generate-temporaries #'(effect ...) 'effect)))
         #`(let ((tag effect) ...)
             (letrec ((handler
                        (lambda (resumption performed value)
                          (cond #,@(clauses #'(handler resumption performed value) #'(tag ...) #'(((effect request k) arm0 arm ...) ...))))))
               (%run (rg/intr make-tagged-coroutine (lambda (start) (rg/intr values #f #f (let () body))) `(,tag ...))
                     #f
                     handler))))))))
