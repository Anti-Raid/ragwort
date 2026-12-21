; scheme/error: raising and handling errors, and the parts of an error object. Most procedures wrap an intrinsic of the VM. A helper procedure is bound with
; letrec around the procedure that uses it, so it is created once and the library does not export it.

(provide (all-var-defined-out))

(define raise (lambda (obj) (rg/intr raise obj)))
(define error (lambda (message . irritants) (rg/intr raise (rg/intr/apply make-error message irritants))))
(define error-object? (lambda (x) (rg/intr error-object? x)))
(define error-object-message (lambda (c) (rg/intr error-object-message c)))
(define error-object-irritants (lambda (c) (rg/intr error-object-irritants c)))
(define error-object-kind (lambda (c) (rg/intr error-object-kind c)))
(define error-object-traceback (lambda (c) (rg/intr error-object-traceback c)))
(define error-object-who (lambda (c) (rg/intr error-object-who c)))

; `call-with-exception-handler` calls `thunk`. If `thunk` raises, it calls `handler` with the raised value and then raises
; the value again, with its original traceback. So a handler that only logs does not hide the error. Unlike Racket, the
; stack has already unwound when `handler` runs. Use `guard` to catch an error.
(define call-with-exception-handler
  (lambda (handler thunk) (rg/guard e (thunk) (begin (handler e) (rg/intr raise e)))))
