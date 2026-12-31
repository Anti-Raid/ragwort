; scheme/syntax: syntax objects, for macro transformers and for any other code. Most procedures wrap an intrinsic of the VM. A helper procedure is bound with
; letrec around the procedure that uses it, so it is created once and the library does not export it.

(provide (all-var-defined-out))

; Syntax objects, for macro transformers and for any other code. Each identifier that the expander
; creates carries a value that identifies its binding. So these procedures do not need the expander.
(define syntax? (lambda (x) (rg/intr syntax? x)))
(define identifier? (lambda (x) (rg/intr identifier? x)))
(define syntax-e (lambda (stx) (rg/intr syntax-e stx)))
(define syntax->datum (lambda (stx) (rg/intr syntax->datum stx)))
(define datum->syntax (lambda (context datum) (rg/intr datum->syntax context datum)))
(define bound-identifier=? (lambda (a b) (rg/intr bound-identifier=? a b)))
(define syntax->list
  (lambda (stx)
    (let ((e (if (rg/intr syntax? stx) (rg/intr syntax-e stx) stx)))
      (if (rg/intr list? e) e #f))))
(define free-identifier=? (lambda (a b) (rg/intr free-identifier=? a b)))
; Notes say something about a name, such as its written type: `(syntax-note #'x 'type)`. They are syntax. Nothing checks them.
(define syntax-note (lambda (id key) (rg/intr syntax-note id key)))
; `(syntax-with-note #'x 'type #'Int)` is `#'x` with a note, as `#^(type Int) x` in source. The note has no datum if `datum` is `#t`.
(define syntax-with-note (lambda (stx key datum) (rg/intr syntax-with-note stx key datum #'rg/note)))
(define generate-temporaries (lambda (xs) (rg/intr generate-temporaries xs (quote t))))
(define syntax-violation
  (lambda (who message form . subform)
    (rg/intr raise (rg/intr/apply make-syntax-error message form subform))))
