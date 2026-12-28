; scheme/datatype: `define-datatype` and `cases`, as in "Essentials of Programming Languages". They are macros over `enum` and
; `match`, written with `syntax-case`.
;
; `(define-datatype name predicate (variant (field check) ...) ...)` defines the enum `name`. It also defines `predicate`, which is
; true for a value of the type, and a constructor under each variant's own name. The constructor applies `check` to the value of
; each field, and raises an error if the result is false. A variant without fields is made by a call with no arguments.
;
; The enum has no constructors of its own: `expression:var-exp` is the type of the variant, and only names it in a pattern.
;
; `(cases name subject (variant (field ...) body ...) ... (else body ...))` runs the clause of the subject's variant, with the
; fields bound. Without an `else` clause, the variants that have no clause are reported.

(provide define-datatype cases)

; Returns `value` if `ok?` is true. `name` is the field in the error message.
(define %checked
  (lambda (value ok? name)
    (if ok?
        value
        (rg/intr raise (rg/intr make-error (rg/intr string-append name ": value rejected by field check") value)))))

; Returns the name of the identifier `id` as a string.
(define-for-syntax (text id) (rg/intr symbol->string (rg/intr syntax->datum id)))

; Returns the identifier named `name`, a string, with the bindings that `context` sees.
(define-for-syntax (named context name) (rg/intr datum->syntax context (rg/intr string->symbol name)))

; Returns the name that the enum `name` gives its variant `variant`, such as `expression:var-exp`. The enum binds it where the
; variant's own name is written.
(define-for-syntax (qualified name variant) (named variant (rg/intr string-append (text name) ":" (text variant))))

; Returns the arguments that a constructor of `variant` passes on: each of `fields`, a list of `(field check)`, with its check.
(define-for-syntax (arguments variant fields)
  (syntax-case fields ()
    (() '())
    (((field check) . rest)
     (rg/intr cons
              #`(%checked field (check field) #,(rg/intr string-append (text variant) "." (text #'field)))
              (arguments variant #'rest)))))

; Returns the definition of the constructor of each of `variants`, which is a list of `(variant (field check) ...)`.
(define-for-syntax (constructors name variants)
  (syntax-case variants ()
    (() '())
    (((variant (field check) ...) . rest)
     (let ((full (qualified name #'variant)))
       (rg/intr cons
                (syntax-case #'(field ...) ()
                  (() #`(define (variant) #,full))
                  (_ #`(define (variant field ...) (rg/intr make-typed-table #,full #,@(arguments #'variant #'((field check) ...))))))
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
             (enum name (variant field ...) ... #:no-constructor)
             #,@(if (rg/intr eq? (rg/intr syntax->datum own) (rg/intr syntax->datum #'predicate))
                    '()
                    (rg/intr cons #`(define (predicate value) (#,own value)) '()))
             #,@(constructors #'name #'((variant (field check) ...) ...))))))))

(define-syntax cases
  (lambda (stx)
    (syntax-case stx ()
      ((_ name subject clause ...)
       #`(match subject #,@(matched #'name #'(clause ...)))))))
