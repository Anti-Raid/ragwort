; scheme/syntax: syntax objects, for macro transformers and for any other code. Most procedures wrap an intrinsic of the VM. A helper procedure is bound with
; letrec around the procedure that uses it, so it is created once and the library does not export it.

(provide (all-var-defined-out) doc-of)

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
; Any syntax can have properties, which say something about it, such as the written type of a name: `(syntax-property #'x 'type)`. They are syntax. Nothing checks them.
; `(syntax-property #'x 'type #'Int)` is `#'x` with a property, as `#^(type Int) x` in source. The property has no datum if `datum` is `#t`.
(define syntax-property
  (case-lambda
    ((stx key) (rg/intr syntax-property stx key))
    ((stx key datum) (rg/intr syntax-with-property stx key datum))))
; Returns the keys of the properties that are written on `stx` itself, each once, with that of the outermost property first. Those on the variable that a name refers to are not among them.
(define syntax-property-symbol-keys
  (lambda (stx)
    (letrec ((each (lambda (properties keys)
                     (if (rg/intr null? properties)
                         (rg/intr reverse keys)
                         (let ((key (rg/intr syntax-e (rg/intr car (syntax->list (rg/intr car properties))))))
                           (each (rg/intr cdr properties) (if (rg/intr memq key keys) keys (rg/intr cons key keys))))))))
      (each (rg/intr syntax-property stx #f) '()))))
; Returns `to` with the properties that are written on `from` in front of its own. A macro that takes a list apart and makes a new one keeps its properties with this:
; `(syntax-copy-properties #'(x ...) #'(y ...))`.
(define syntax-copy-properties
  (lambda (from to)
    (letrec ((each (lambda (properties to)
                     (if (rg/intr null? properties)
                         to
                         (let ((property (syntax->list (rg/intr car properties))))
                           (each (rg/intr cdr properties)
                                 (rg/intr syntax-with-property to (rg/intr syntax-e (rg/intr car property)) (if (rg/intr null? (rg/intr cdr property)) #t (rg/intr car (rg/intr cdr property))))))))))
      (each (rg/intr reverse (rg/intr syntax-property from #f)) to))))
; `(doc-of f)` is the text of the property `#^"text"` on `f`, or `#f`. The expansion holds the text, so nothing looks it up when the code runs. For a name of another
; module, that module has to keep the property: `(provide (properties-out (doc) f))`.
(define-syntax doc-of (lambda (stx) (syntax-case stx () ((_ x) #`(quote #,(rg/intr syntax-property #'x 'doc))))))
(define generate-temporaries (lambda (xs) (rg/intr generate-temporaries xs (quote t))))
(define syntax-violation
  (lambda (who message form . subform)
    (rg/intr raise (rg/intr/apply make-syntax-error message form subform))))
