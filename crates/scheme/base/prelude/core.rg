; scheme/core: equality, booleans, symbols, keywords, boxes, multiple values, and what a program can ask about procedures, structs and external references. Most procedures wrap an intrinsic of the VM. A helper procedure is bound with
; letrec around the procedure that uses it, so it is created once and the library does not export it.

(provide (all-var-defined-out))

(define eq? (lambda (a b) (rg/intr eq? a b)))
(define eqv? (lambda (a b) (rg/intr eqv? a b)))
(define equal? (lambda (a b) (rg/intr equal? a b)))
(define not (lambda (x) (rg/intr not x)))
(define boolean? (lambda (x) (rg/intr boolean? x)))

; The three false values are #f, #nil and #none. #nil stands where there is no value at all. #none
; is a value that says "none".
(define nil? (lambda (x) (rg/intr nil? x)))
(define none? (lambda (x) (rg/intr none? x)))
(define procedure? (lambda (x) (rg/intr procedure? x)))
(define void (lambda args (rg/intr void)))
(define void? (lambda (x) (rg/intr void? x)))
; `(type-of x)` returns the kind of `x` as a symbol, such as `pair`, `string` or `procedure`. Every value has exactly one kind.
(define type-of (lambda (x) (rg/intr type-of x)))
(define box (lambda (x) (rg/intr box x)))
(define box? (lambda (x) (rg/intr box? x)))
(define unbox (lambda (b) (rg/intr unbox b)))
(define set-box! (lambda (b x) (rg/intr set-box! b x)))
(define apply (lambda (f . args) (rg/req/apply apply f args)))
(define keyword-apply (lambda (f kws vals . args) (rg/req/apply keyword-apply f kws vals args)))
(define procedure-keywords
  (lambda (f)
    (let ((both (rg/intr procedure-keywords f)))
      (rg/intr values (rg/intr car both) (rg/intr cdr both)))))
(define values (lambda xs (rg/intr/apply values xs)))
(define call-with-values
  (lambda (producer consumer)
    (rg/req receive consumer producer)))
; `(compose f g h)` returns a procedure that calls `h` with its arguments, then `g` with the values of `h`, then `f` with the values
; of `g`, as in Racket. With no procedures it returns `values`, and with one it returns that procedure.
(define compose
  (letrec ((two (lambda (f g)
                  (case-lambda
                    (() (rg/req receive f g))
                    ((x) (rg/req receive f (lambda () (g x))))
                    (args (rg/req receive f (lambda () (rg/req apply g args)))))))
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
      (args (let ((result (rg/req apply f args))) (rg/intr not result))))))
(define keyword? (lambda (x) (rg/intr keyword? x)))
; `(keyword<? a b ...)` is true if each keyword comes before the next. That is the order that `keyword-apply` wants its keywords in:
; by name, character by character.
(define keyword<?
  (letrec ((ordered (lambda (first others)
                      (if (rg/intr null? others)
                          #t
                          (if (rg/intr string<? (rg/intr keyword->string first) (rg/intr keyword->string (rg/intr car others)))
                              (ordered (rg/intr car others) (rg/intr cdr others))
                              #f)))))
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
(define struct-field-writable? (lambda (type k) (rg/intr struct-field-writable? type k)))

; `(or/c pred ...)` returns a predicate that is true for a value if one of the predicates is. `(and/c pred ...)` is true if all are,
; and `(not/c pred)` if `pred` is not. They are for the predicate of a struct field, such as `[nick (or/c string? none?)]`.
(define or/c
  (case-lambda
    ((p) p)
    ((p q) (lambda (v) (if (p v) #t (if (q v) #t #f))))
    ((p q r) (lambda (v) (if (p v) #t (if (q v) #t (if (r v) #t #f)))))
    ((p . more) (let ((rest (rg/req apply or/c more))) (lambda (v) (if (p v) #t (rest v)))))))
(define and/c
  (case-lambda
    ((p) p)
    ((p q) (lambda (v) (if (p v) (if (q v) #t #f) #f)))
    ((p q r) (lambda (v) (if (p v) (if (q v) (if (r v) #t #f) #f) #f)))
    ((p . more) (let ((rest (rg/req apply and/c more))) (lambda (v) (if (p v) (rest v) #f))))))
(define not/c (lambda (p) (lambda (v) (if (p v) #f #t))))
