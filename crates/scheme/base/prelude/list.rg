; scheme/list: pairs and lists. Most procedures wrap an intrinsic of the VM. A helper procedure is bound with
; letrec around the procedure that uses it, so it is created once and the library does not export it.

(provide (all-var-defined-out))

(define car (lambda (pair) (rg/intr car pair)))
(define cdr (lambda (pair) (rg/intr cdr pair)))
(define cons (lambda (a d) (rg/intr cons a d)))
(define caar (lambda (x) (rg/intr caar x)))
(define cadr (lambda (x) (rg/intr cadr x)))
(define cdar (lambda (x) (rg/intr cdar x)))
(define cddr (lambda (x) (rg/intr cddr x)))
(define caaar (lambda (x) (rg/intr caaar x)))
(define caadr (lambda (x) (rg/intr caadr x)))
(define cadar (lambda (x) (rg/intr cadar x)))
(define caddr (lambda (x) (rg/intr caddr x)))
(define cdaar (lambda (x) (rg/intr cdaar x)))
(define cdadr (lambda (x) (rg/intr cdadr x)))
(define cddar (lambda (x) (rg/intr cddar x)))
(define cdddr (lambda (x) (rg/intr cdddr x)))
(define caaaar (lambda (x) (rg/intr caaaar x)))
(define caaadr (lambda (x) (rg/intr caaadr x)))
(define caadar (lambda (x) (rg/intr caadar x)))
(define caaddr (lambda (x) (rg/intr caaddr x)))
(define cadaar (lambda (x) (rg/intr cadaar x)))
(define cadadr (lambda (x) (rg/intr cadadr x)))
(define caddar (lambda (x) (rg/intr caddar x)))
(define cadddr (lambda (x) (rg/intr cadddr x)))
(define cdaaar (lambda (x) (rg/intr cdaaar x)))
(define cdaadr (lambda (x) (rg/intr cdaadr x)))
(define cdadar (lambda (x) (rg/intr cdadar x)))
(define cdaddr (lambda (x) (rg/intr cdaddr x)))
(define cddaar (lambda (x) (rg/intr cddaar x)))
(define cddadr (lambda (x) (rg/intr cddadr x)))
(define cdddar (lambda (x) (rg/intr cdddar x)))
(define cddddr (lambda (x) (rg/intr cddddr x)))
(define null? (lambda (x) (rg/intr null? x)))
(define pair? (lambda (x) (rg/intr pair? x)))
(define list (lambda xs xs))
; Returns the arguments as a list whose tail is the last argument, as Racket's `list*`. For example, `(list* 1 2 '(3))` is `(1 2 3)`, and
; `(list* 1)` is `1`. A call with up to four arguments runs a clause that conses them directly. With more, it walks a reversed copy of the
; arguments, so a long list needs no deep recursion.
(define list*
  (case-lambda
    ((a) a)
    ((a b) (rg/intr cons a b))
    ((a b c) (rg/intr cons a (rg/intr cons b c)))
    ((a b c d) (rg/intr cons a (rg/intr cons b (rg/intr cons c d))))
    ((a b c d . rest)
     (let ((backwards (rg/intr reverse (rg/intr cons d rest))))
       (letrec ((each (lambda (ys acc)
                         (if (rg/intr null? ys)
                              acc
                              (each (rg/intr cdr ys) (rg/intr cons (rg/intr car ys) acc))))))
         (rg/intr cons a (rg/intr cons b (rg/intr cons c (each (rg/intr cdr backwards) (rg/intr car backwards))))))))))
(define list? (lambda (x) (rg/intr list? x)))
(define length (lambda (xs) (rg/intr length xs)))
(define reverse (lambda (xs) (rg/intr reverse xs)))
(define append (lambda lists (rg/intr/apply append lists)))
(define list-tail (lambda (xs k) (rg/intr list-tail xs k)))
(define list-ref (lambda (xs k) (rg/intr list-ref xs k)))
(define memq (lambda (x xs) (rg/intr memq x xs)))
(define memv (lambda (x xs) (rg/intr memv x xs)))
(define member (lambda (x xs) (rg/intr member x xs)))
(define assq (lambda (x xs) (rg/intr assq x xs)))
(define assv (lambda (x xs) (rg/intr assv x xs)))
(define assoc (lambda (x xs) (rg/intr assoc x xs)))
; The loop is inside the lambda, so a call of `map` with one list is unfolded into the caller, as `for-each` is. It collects the
; results in reverse and copies them back with `reverse`. So if a continuation captured in `f` returns from `map` again, the list
; it returned before stays as it was. With several lists it calls `%map/many`.
(define map
  (lambda (f xs . more)
    (if (rg/intr null? more)
         (letrec ((each (lambda (ys acc)
                           (if (rg/intr null? ys)
                                (rg/intr reverse acc)
                                (each (rg/intr cdr ys) (rg/intr cons (f (rg/intr car ys)) acc))))))
           (each xs '()))
         (rg/req apply %map/many f xs more))))
; Returns the elements of `xs` for which `keep?` returns a true value, in order. Like `map`, it collects them in reverse and
; copies them back, and a call is unfolded into the caller.
(define filter
  (lambda (keep? xs)
    (letrec ((each (lambda (ys acc)
                      (if (rg/intr null? ys)
                           (rg/intr reverse acc)
                           (let ((y (rg/intr car ys)))
                             (each (rg/intr cdr ys) (if (keep? y) (rg/intr cons y acc) acc)))))))
      (each xs '()))))
; Calls `combine` with each element of `xs` and the result so far, from the first element on, as Racket's `foldl` with one list.
; For example, `(foldl cons '() '(1 2 3))` is `(3 2 1)`. A call is unfolded into the caller, as for `map`.
(define foldl
  (lambda (combine init xs)
    (letrec ((each (lambda (ys acc)
                      (if (rg/intr null? ys)
                           acc
                           (each (rg/intr cdr ys) (combine (rg/intr car ys) acc))))))
      (each xs init))))
; Like `foldl`, from the last element on. For example, `(foldr cons '() '(1 2 3))` is `(1 2 3)`. It walks a reversed copy of `xs`, so
; a long list needs no deep recursion.
(define foldr
  (lambda (combine init xs)
    (letrec ((each (lambda (ys acc)
                      (if (rg/intr null? ys)
                           acc
                           (each (rg/intr cdr ys) (combine (rg/intr car ys) acc))))))
      (each (rg/intr reverse xs) init))))
; Returns the first true value of `test?` on an element of `xs`, or #f if there is none, as SRFI-1's `any` with one list.
(define any
  (lambda (test? xs)
    (letrec ((each (lambda (ys)
                      (if (rg/intr null? ys)
                           #f
                           (let ((found (test? (rg/intr car ys))))
                             (if found found (each (rg/intr cdr ys))))))))
      (each xs))))
; Returns #f if `test?` is false for an element of `xs`. Otherwise it returns the value for the last element, or #t if `xs` is empty,
; as SRFI-1's `every` with one list.
(define every
  (lambda (test? xs)
    (letrec ((each (lambda (ys last)
                      (if (rg/intr null? ys)
                           last
                           (let ((found (test? (rg/intr car ys))))
                             (if found (each (rg/intr cdr ys) found) #f))))))
      (each xs #t))))
; Maps `f` over several lists, until the shortest ends.
(define %map/many
  (letrec ((map1 (lambda (f xs)
                    (if (rg/intr null? xs) '() (rg/intr cons (f (rg/intr car xs)) (map1 f (rg/intr cdr xs))))))
            (any-null? (lambda (ls)
                         (if (rg/intr null? ls) #f (if (rg/intr null? (rg/intr car ls)) #t (any-null? (rg/intr cdr ls))))))
            (cars (lambda (ls) (map1 (lambda (l) (rg/intr car l)) ls)))
            (cdrs (lambda (ls) (map1 (lambda (l) (rg/intr cdr l)) ls)))
            (mapn (lambda (f ls)
                    (if (any-null? ls) '() (rg/intr cons (rg/req apply f (cars ls)) (mapn f (cdrs ls)))))))
    (lambda (f xs . more) (mapn f (rg/intr cons xs more)))))
; The loop is inside the lambda, so a call of `for-each` with one list is unfolded into the caller: the loop and a lambda passed
; as `f` become part of the caller's code.
(define for-each
  (lambda (f xs . more)
    (if (rg/intr null? more)
         (letrec ((each (lambda (ys)
                           (if (rg/intr null? ys)
                                (rg/intr void)
                                (let ((_ (f (rg/intr car ys)))) (each (rg/intr cdr ys)))))))
           (each xs))
         (let ((_ (rg/req apply %map/many f xs more))) (rg/intr void)))))
