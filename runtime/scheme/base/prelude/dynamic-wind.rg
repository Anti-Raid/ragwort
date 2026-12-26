; scheme/dynamic-wind: `dynamic-wind`. Most procedures wrap an intrinsic of the VM. A helper procedure is bound with
; letrec around the procedure that uses it, so it is created once and the library does not export it.

(provide (all-var-defined-out))

; dynamic-wind follows Chez Scheme. It calls `before`, adds a winder to the task's winders while `thunk`
; runs, and then calls `after`. When control jumps out of or into the extent of `thunk`, the VM runs the
; winder's `after` or `before`. call/cc and exceptions are implemented by the VM, and a VM fault is
; raised as an error object.
;
; When `thunk` raises, a guard runs `after`, since a raise in ragwort-lite does not run winders. The winder is for the other ways
; out of `thunk`: a continuation, and a coroutine that is closed while it waits.
(define dynamic-wind
  (lambda (before thunk after)
    (before)
    (let ((outside (rg/intr winders)))
      (rg/intr set-winders! (rg/intr cons (rg/intr make-winder before after) outside))
      ; The clause never holds, so the guard raises the value again with its traceback.
      (let ((results (guard (e ((begin (rg/intr set-winders! outside) (after) #f) #f)) (rg/intr collect thunk))))
        (rg/intr set-winders! outside)
        (after)
        (rg/intr/apply values results)))))
