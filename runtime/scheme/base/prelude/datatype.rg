; scheme/datatype: `define-datatype` and `cases`, as in "Essentials of Programming Languages". They are macros over `enum` and
; `match`, written with `syntax-case`.
;
; `(define-datatype name predicate (variant (field check) ...) ...)` defines the enum `name`, whose variants have a predicate on
; each field. It also defines `predicate`, which is true for a value of the type, and a constructor under each variant's own
; name. A variant without fields is made by a call with no arguments.
;
; `(cases name subject (variant (field ...) body ...) ... (else body ...))` runs the clause of the subject's variant, with the
; fields bound. Without an `else` clause, the variants that have no clause are reported.

(provide define-datatype cases)

; Returns the name of the identifier `id` as a string.
(define-for-syntax (text id) (rg/intr symbol->string (rg/intr syntax->datum id)))

; Returns the identifier named `name`, a string, with the bindings that `context` sees.
(define-for-syntax (named context name) (rg/intr datum->syntax context (rg/intr string->symbol name)))

; Returns the name that the enum `name` gives its variant `variant`, such as `expression:var-exp`. The enum binds it where the
; variant's own name is written.
(define-for-syntax (qualified name variant) (named variant (rg/intr string-append (text name) ":" (text variant))))

; Returns the definition of the constructor of each of `variants`, which is a list of `(variant field ...)`.
(define-for-syntax (constructors name variants)
  (syntax-case variants ()
    (() '())
    (((variant field ...) . rest)
     (let ((full (qualified name #'variant)))
       (rg/intr cons
                (syntax-case #'(field ...) ()
                  (() #`(define (variant) #,full))
                  (_ #`(define (variant field ...) (#,full field ...))))
                (constructors name #'rest))))))

; Returns the `match` clause of each of `clauses`, the clauses of a `cases` on the enum `name`.
(define-for-syntax (matched name clauses)
  (syntax-case clauses (else)
    (() '())
    (((else body ...) . rest) (rg/intr cons #'(_ body ...) (matched name #'rest)))
    (((variant (field ...) body ...) . rest)
     (let ((full (qualified name #'variant)))
       (rg/intr cons
                (syntax-case #'(field ...) ()
                  (() #`(#,full body ...))
                  (_ #`((#,full field ...) body ...)))
                (matched name #'rest))))))

(define-syntax define-datatype
  (lambda (stx)
    (syntax-case stx ()
      ((_ name predicate (variant (field check) ...) ...)
       (let ((own (named #'name (rg/intr string-append (text #'name) "?"))))
         #`(begin
             ; A check is looked up when a value is tested. So a field of the type itself can name the type's predicate.
             (enum name (variant (field (lambda (value) (check value))) ...) ...)
             #,@(if (rg/intr eq? (rg/intr syntax->datum own) (rg/intr syntax->datum #'predicate))
                    '()
                    (rg/intr cons #`(define (predicate value) (#,own value)) '()))
             #,@(constructors #'name #'((variant field ...) ...))))))))

(define-syntax cases
  (lambda (stx)
    (syntax-case stx ()
      ((_ name subject clause ...)
       #`(match subject #,@(matched #'name #'(clause ...)))))))
