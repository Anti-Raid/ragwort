; scheme/core: equality, booleans, symbols, keywords, boxes, multiple values, and what a program can ask about procedures, structs and external references. Most procedures wrap an intrinsic of the VM. A helper procedure is bound with
; letrec around the procedure that uses it, so it is created once and the library does not export it.

(provide (all-var-defined-out))

(define eq? (lambda (a b) (rg/intr eq? a b)))
(define eqv? (lambda (a b) (rg/intr eqv? a b)))
(define equal? (lambda (a b) (rg/intr equal? a b)))
(define not (lambda (x) (rg/intr not x)))
(define boolean? (lambda (x) (rg/intr boolean? x)))
; `(boolean=? a b ...)` returns `#t` if all arguments are `#t` or all are `#f`. An argument that is no boolean is a wrong type, also
; after two that differ.
(define boolean=?
  (letrec ((same (lambda (first others result)
                   (cond ((rg/intr null? others) result)
                         ((rg/intr not (rg/intr boolean? (rg/intr car others))) (rg/intr wrong-type 'boolean=? (rg/intr car others)))
                         ((rg/intr eq? first (rg/intr car others)) (same first (rg/intr cdr others) result))
                         (else (same first (rg/intr cdr others) #f))))))
    (case-lambda
      ((a b)
       (cond ((rg/intr not (rg/intr boolean? a)) (rg/intr wrong-type 'boolean=? a))
             ((rg/intr not (rg/intr boolean? b)) (rg/intr wrong-type 'boolean=? b))
             (else (rg/intr eq? a b))))
      ((a b . more)
       (if (rg/intr boolean? a)
           (same a (rg/intr cons b more) #t)
           (rg/intr wrong-type 'boolean=? a))))))

; The three false values are #f, #nil and #none. #nil stands where there is no value at all. #none
; is a value that says "none".
(define nil? (lambda (x) (rg/intr nil? x)))
(define none? (lambda (x) (rg/intr none? x)))
(define procedure? (lambda (x) (rg/intr procedure? x)))
(define void (lambda args (rg/intr void)))
(define void? (lambda (x) (rg/intr void? x)))
; `(features)` returns the list of the features that `cond-expand` finds.
(define features (lambda () (rg/features)))
; `(type-of x)` returns the kind of `x` as a symbol, such as `pair`, `string` or `procedure`. Every value has exactly one kind.
(define type-of (lambda (x) (rg/intr type-of x)))
(define box (lambda (x) (rg/intr box x)))
(define box? (lambda (x) (rg/intr box? x)))
(define unbox (lambda (b) (rg/intr unbox b)))
(define set-box! (lambda (b x) (rg/intr set-box! b x)))
; `(apply f a ... xs)` calls `f` with `a ...` and then the elements of the list `xs`. The `apply` request conses the leading
; arguments onto `xs` itself. With more than four, the last clause conses the ones after the fourth onto `xs` first, looping over
; a reversed copy, so a long list costs fuel and needs no deep recursion. The loops are inside the clause, so `apply` captures
; nothing and cp0 can inline it.
(define apply
  (case-lambda
    ((f xs) (rg/intr apply f xs))
    ((f a xs) (rg/intr apply f a xs))
    ((f a b xs) (rg/intr apply f a b xs))
    ((f a b c xs) (rg/intr apply f a b c xs))
    ((f a b c d . more)
     (letrec ((onto (lambda (backwards acc)
                      (if (rg/intr null? backwards)
                          acc
                          (onto (rg/intr cdr backwards) (rg/intr cons (rg/intr car backwards) acc)))))
              (each (lambda (ys backwards)
                      (if (rg/intr null? (rg/intr cdr ys))
                          (onto backwards (rg/intr car ys))
                          (each (rg/intr cdr ys) (rg/intr cons (rg/intr car ys) backwards))))))
       (rg/intr apply f a b c d (each more '()))))))
(define values (lambda xs (rg/intr/apply values xs)))
(define call-with-values
  (lambda (producer consumer)
    (rg/intr receive consumer producer)))
; `(compose f g h)` returns a procedure that calls `h` with its arguments, then `g` with the values of `h`, then `f` with the values
; of `g`, as in Racket. With no procedures it returns `values`, and with one it returns that procedure.
(define compose
  (letrec ((two (lambda (f g)
                  (case-lambda
                    (() (rg/intr receive f g))
                    ((x) (rg/intr receive f (lambda () (g x))))
                    (args (rg/intr receive f (lambda () (rg/intr apply g args)))))))
           (all (lambda (procedures)
                  (if (rg/intr null? (rg/intr cdr procedures))
                      (rg/intr car procedures)
                      (two (rg/intr car procedures) (all (rg/intr cdr procedures)))))))
    (case-lambda
      (() values)
      ((f) f)
      ((f g) (two f g))
      (procedures (all procedures)))))
; `identity` returns its argument. `(const v)` returns a procedure that takes any arguments and returns `v`. `(negate f)` returns a
; procedure that calls `f` with its arguments and returns `#t` if the result is false, and `#f` otherwise. They are as in Racket.
(define identity (lambda (x) x))
(define const (lambda (v) (lambda args v)))
(define negate
  (lambda (f)
    (case-lambda
      ((x) (rg/intr not (f x)))
      (args (let ((result (rg/intr apply f args))) (rg/intr not result))))))
(define keyword? (lambda (x) (rg/intr keyword? x)))
; `(keyword<? a b ...)` is true if each keyword comes before the next: by name, character by character.
(define keyword<?
  (letrec ((ordered (lambda (first others)
                      (cond ((rg/intr null? others) #t)
                            ((rg/intr string<? (rg/intr keyword->string first) (rg/intr keyword->string (rg/intr car others)))
                             (ordered (rg/intr car others) (rg/intr cdr others)))
                            (else #f)))))
    (lambda (first second . others) (ordered first (rg/intr cons second others)))))
(define keyword->string (lambda (k) (rg/intr keyword->string k)))
(define string->keyword (lambda (s) (rg/intr string->keyword s)))
(define symbol? (lambda (x) (rg/intr symbol? x)))
(define symbol->string (lambda (s) (rg/intr symbol->string s)))
(define string->symbol (lambda (s) (rg/intr string->symbol s)))
(define gensym (case-lambda (() (rg/intr gensym)) ((base) (rg/intr gensym base))))
(define string->uninterned-symbol (lambda (s) (rg/intr string->uninterned-symbol s)))
(define symbol-interned? (lambda (s) (rg/intr symbol-interned? s)))
(define external? (lambda (x) (rg/intr external? x)))
(define external-kind (lambda (x) (rg/intr external-kind x)))
(define struct? (lambda (v) (rg/intr struct? v)))
(define struct-type? (lambda (v) (rg/intr struct-type? v)))
(define struct-derived-from? (lambda (v type) (rg/intr struct-derived-from? v type)))
(define struct-type (lambda (s) (rg/intr struct-type s)))
(define struct->list (lambda (s) (rg/intr struct->list s)))
(define struct-meta (lambda (v) (rg/intr struct-meta v)))
(define struct-meta-ref (lambda (v key) (rg/intr struct-meta-ref v key)))
(define struct-fields (lambda (type) (rg/intr struct-fields type)))
(define struct-field-mutable? (lambda (type k) (rg/intr struct-field-mutable? type k)))

; `(or/c pred ...)` returns a predicate that is true for a value if one of the predicates is. `(and/c pred ...)` is true if all are,
; and `(not/c pred)` if `pred` is not. They are for the predicate of a struct field, such as `[nick (or/c string? none?)]`.
(define or/c
  (case-lambda
    ((p) p)
    ((p q) (lambda (v)
             (cond ((p v) #t)
                   ((q v) #t)
                   (else #f))))
    ((p q r) (lambda (v)
               (cond ((p v) #t)
                     ((q v) #t)
                     ((r v) #t)
                     (else #f))))
    ((p . more) (let ((rest (rg/intr apply or/c more))) (lambda (v) (if (p v) #t (rest v)))))))
(define and/c
  (case-lambda
    ((p) p)
    ((p q) (lambda (v) (if (and (p v) (q v)) #t #f)))
    ((p q r) (lambda (v) (if (and (p v) (q v) (r v)) #t #f)))
    ((p . more) (let ((rest (rg/intr apply and/c more))) (lambda (v) (if (p v) (rest v) #f))))))
(define not/c (lambda (p) (lambda (v) (if (p v) #f #t))))
