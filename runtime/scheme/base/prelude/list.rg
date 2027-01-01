; scheme/list: pairs and lists. Most procedures wrap an intrinsic of the VM. A helper procedure is bound with
; letrec around the procedure that uses it, so it is created once and the library does not export it.

(provide (all-var-defined-out))

; `(rg/pair? x)` is `(rg/intr pair? x)`. It is a macro, so it costs nothing at run time, and the library does not export it.
(define-syntax rg/pair? (syntax-rules () ((_ x) (rg/intr pair? x))))

(define car (lambda (pair) (rg/intr car pair)))
(define cdr (lambda (pair) (rg/intr cdr pair)))
(define cons (lambda (a d) (rg/intr cons a d)))
; The compositions of `car` and `cdr`. Each checks every pair it passes through, so a fault names the procedure and its
; argument, as `(cadr 1)` failing with `cadr: wrong type of argument: 1`.
(define caar (lambda (x) (if (rg/pair? x) (let ((x1 (rg/intr car x))) (if (rg/pair? x1) (rg/intr car x1) (rg/intr wrong-type 'caar x))) (rg/intr wrong-type 'caar x))))
(define cadr (lambda (x) (if (rg/pair? x) (let ((x1 (rg/intr cdr x))) (if (rg/pair? x1) (rg/intr car x1) (rg/intr wrong-type 'cadr x))) (rg/intr wrong-type 'cadr x))))
(define cdar (lambda (x) (if (rg/pair? x) (let ((x1 (rg/intr car x))) (if (rg/pair? x1) (rg/intr cdr x1) (rg/intr wrong-type 'cdar x))) (rg/intr wrong-type 'cdar x))))
(define cddr (lambda (x) (if (rg/pair? x) (let ((x1 (rg/intr cdr x))) (if (rg/pair? x1) (rg/intr cdr x1) (rg/intr wrong-type 'cddr x))) (rg/intr wrong-type 'cddr x))))
(define caaar (lambda (x) (if (rg/pair? x) (let ((x1 (rg/intr car x))) (if (rg/pair? x1) (let ((x2 (rg/intr car x1))) (if (rg/pair? x2) (rg/intr car x2) (rg/intr wrong-type 'caaar x))) (rg/intr wrong-type 'caaar x))) (rg/intr wrong-type 'caaar x))))
(define caadr (lambda (x) (if (rg/pair? x) (let ((x1 (rg/intr cdr x))) (if (rg/pair? x1) (let ((x2 (rg/intr car x1))) (if (rg/pair? x2) (rg/intr car x2) (rg/intr wrong-type 'caadr x))) (rg/intr wrong-type 'caadr x))) (rg/intr wrong-type 'caadr x))))
(define cadar (lambda (x) (if (rg/pair? x) (let ((x1 (rg/intr car x))) (if (rg/pair? x1) (let ((x2 (rg/intr cdr x1))) (if (rg/pair? x2) (rg/intr car x2) (rg/intr wrong-type 'cadar x))) (rg/intr wrong-type 'cadar x))) (rg/intr wrong-type 'cadar x))))
(define caddr (lambda (x) (if (rg/pair? x) (let ((x1 (rg/intr cdr x))) (if (rg/pair? x1) (let ((x2 (rg/intr cdr x1))) (if (rg/pair? x2) (rg/intr car x2) (rg/intr wrong-type 'caddr x))) (rg/intr wrong-type 'caddr x))) (rg/intr wrong-type 'caddr x))))
(define cdaar (lambda (x) (if (rg/pair? x) (let ((x1 (rg/intr car x))) (if (rg/pair? x1) (let ((x2 (rg/intr car x1))) (if (rg/pair? x2) (rg/intr cdr x2) (rg/intr wrong-type 'cdaar x))) (rg/intr wrong-type 'cdaar x))) (rg/intr wrong-type 'cdaar x))))
(define cdadr (lambda (x) (if (rg/pair? x) (let ((x1 (rg/intr cdr x))) (if (rg/pair? x1) (let ((x2 (rg/intr car x1))) (if (rg/pair? x2) (rg/intr cdr x2) (rg/intr wrong-type 'cdadr x))) (rg/intr wrong-type 'cdadr x))) (rg/intr wrong-type 'cdadr x))))
(define cddar (lambda (x) (if (rg/pair? x) (let ((x1 (rg/intr car x))) (if (rg/pair? x1) (let ((x2 (rg/intr cdr x1))) (if (rg/pair? x2) (rg/intr cdr x2) (rg/intr wrong-type 'cddar x))) (rg/intr wrong-type 'cddar x))) (rg/intr wrong-type 'cddar x))))
(define cdddr (lambda (x) (if (rg/pair? x) (let ((x1 (rg/intr cdr x))) (if (rg/pair? x1) (let ((x2 (rg/intr cdr x1))) (if (rg/pair? x2) (rg/intr cdr x2) (rg/intr wrong-type 'cdddr x))) (rg/intr wrong-type 'cdddr x))) (rg/intr wrong-type 'cdddr x))))
(define caaaar (lambda (x) (if (rg/pair? x) (let ((x1 (rg/intr car x))) (if (rg/pair? x1) (let ((x2 (rg/intr car x1))) (if (rg/pair? x2) (let ((x3 (rg/intr car x2))) (if (rg/pair? x3) (rg/intr car x3) (rg/intr wrong-type 'caaaar x))) (rg/intr wrong-type 'caaaar x))) (rg/intr wrong-type 'caaaar x))) (rg/intr wrong-type 'caaaar x))))
(define caaadr (lambda (x) (if (rg/pair? x) (let ((x1 (rg/intr cdr x))) (if (rg/pair? x1) (let ((x2 (rg/intr car x1))) (if (rg/pair? x2) (let ((x3 (rg/intr car x2))) (if (rg/pair? x3) (rg/intr car x3) (rg/intr wrong-type 'caaadr x))) (rg/intr wrong-type 'caaadr x))) (rg/intr wrong-type 'caaadr x))) (rg/intr wrong-type 'caaadr x))))
(define caadar (lambda (x) (if (rg/pair? x) (let ((x1 (rg/intr car x))) (if (rg/pair? x1) (let ((x2 (rg/intr cdr x1))) (if (rg/pair? x2) (let ((x3 (rg/intr car x2))) (if (rg/pair? x3) (rg/intr car x3) (rg/intr wrong-type 'caadar x))) (rg/intr wrong-type 'caadar x))) (rg/intr wrong-type 'caadar x))) (rg/intr wrong-type 'caadar x))))
(define caaddr (lambda (x) (if (rg/pair? x) (let ((x1 (rg/intr cdr x))) (if (rg/pair? x1) (let ((x2 (rg/intr cdr x1))) (if (rg/pair? x2) (let ((x3 (rg/intr car x2))) (if (rg/pair? x3) (rg/intr car x3) (rg/intr wrong-type 'caaddr x))) (rg/intr wrong-type 'caaddr x))) (rg/intr wrong-type 'caaddr x))) (rg/intr wrong-type 'caaddr x))))
(define cadaar (lambda (x) (if (rg/pair? x) (let ((x1 (rg/intr car x))) (if (rg/pair? x1) (let ((x2 (rg/intr car x1))) (if (rg/pair? x2) (let ((x3 (rg/intr cdr x2))) (if (rg/pair? x3) (rg/intr car x3) (rg/intr wrong-type 'cadaar x))) (rg/intr wrong-type 'cadaar x))) (rg/intr wrong-type 'cadaar x))) (rg/intr wrong-type 'cadaar x))))
(define cadadr (lambda (x) (if (rg/pair? x) (let ((x1 (rg/intr cdr x))) (if (rg/pair? x1) (let ((x2 (rg/intr car x1))) (if (rg/pair? x2) (let ((x3 (rg/intr cdr x2))) (if (rg/pair? x3) (rg/intr car x3) (rg/intr wrong-type 'cadadr x))) (rg/intr wrong-type 'cadadr x))) (rg/intr wrong-type 'cadadr x))) (rg/intr wrong-type 'cadadr x))))
(define caddar (lambda (x) (if (rg/pair? x) (let ((x1 (rg/intr car x))) (if (rg/pair? x1) (let ((x2 (rg/intr cdr x1))) (if (rg/pair? x2) (let ((x3 (rg/intr cdr x2))) (if (rg/pair? x3) (rg/intr car x3) (rg/intr wrong-type 'caddar x))) (rg/intr wrong-type 'caddar x))) (rg/intr wrong-type 'caddar x))) (rg/intr wrong-type 'caddar x))))
(define cadddr (lambda (x) (if (rg/pair? x) (let ((x1 (rg/intr cdr x))) (if (rg/pair? x1) (let ((x2 (rg/intr cdr x1))) (if (rg/pair? x2) (let ((x3 (rg/intr cdr x2))) (if (rg/pair? x3) (rg/intr car x3) (rg/intr wrong-type 'cadddr x))) (rg/intr wrong-type 'cadddr x))) (rg/intr wrong-type 'cadddr x))) (rg/intr wrong-type 'cadddr x))))
(define cdaaar (lambda (x) (if (rg/pair? x) (let ((x1 (rg/intr car x))) (if (rg/pair? x1) (let ((x2 (rg/intr car x1))) (if (rg/pair? x2) (let ((x3 (rg/intr car x2))) (if (rg/pair? x3) (rg/intr cdr x3) (rg/intr wrong-type 'cdaaar x))) (rg/intr wrong-type 'cdaaar x))) (rg/intr wrong-type 'cdaaar x))) (rg/intr wrong-type 'cdaaar x))))
(define cdaadr (lambda (x) (if (rg/pair? x) (let ((x1 (rg/intr cdr x))) (if (rg/pair? x1) (let ((x2 (rg/intr car x1))) (if (rg/pair? x2) (let ((x3 (rg/intr car x2))) (if (rg/pair? x3) (rg/intr cdr x3) (rg/intr wrong-type 'cdaadr x))) (rg/intr wrong-type 'cdaadr x))) (rg/intr wrong-type 'cdaadr x))) (rg/intr wrong-type 'cdaadr x))))
(define cdadar (lambda (x) (if (rg/pair? x) (let ((x1 (rg/intr car x))) (if (rg/pair? x1) (let ((x2 (rg/intr cdr x1))) (if (rg/pair? x2) (let ((x3 (rg/intr car x2))) (if (rg/pair? x3) (rg/intr cdr x3) (rg/intr wrong-type 'cdadar x))) (rg/intr wrong-type 'cdadar x))) (rg/intr wrong-type 'cdadar x))) (rg/intr wrong-type 'cdadar x))))
(define cdaddr (lambda (x) (if (rg/pair? x) (let ((x1 (rg/intr cdr x))) (if (rg/pair? x1) (let ((x2 (rg/intr cdr x1))) (if (rg/pair? x2) (let ((x3 (rg/intr car x2))) (if (rg/pair? x3) (rg/intr cdr x3) (rg/intr wrong-type 'cdaddr x))) (rg/intr wrong-type 'cdaddr x))) (rg/intr wrong-type 'cdaddr x))) (rg/intr wrong-type 'cdaddr x))))
(define cddaar (lambda (x) (if (rg/pair? x) (let ((x1 (rg/intr car x))) (if (rg/pair? x1) (let ((x2 (rg/intr car x1))) (if (rg/pair? x2) (let ((x3 (rg/intr cdr x2))) (if (rg/pair? x3) (rg/intr cdr x3) (rg/intr wrong-type 'cddaar x))) (rg/intr wrong-type 'cddaar x))) (rg/intr wrong-type 'cddaar x))) (rg/intr wrong-type 'cddaar x))))
(define cddadr (lambda (x) (if (rg/pair? x) (let ((x1 (rg/intr cdr x))) (if (rg/pair? x1) (let ((x2 (rg/intr car x1))) (if (rg/pair? x2) (let ((x3 (rg/intr cdr x2))) (if (rg/pair? x3) (rg/intr cdr x3) (rg/intr wrong-type 'cddadr x))) (rg/intr wrong-type 'cddadr x))) (rg/intr wrong-type 'cddadr x))) (rg/intr wrong-type 'cddadr x))))
(define cdddar (lambda (x) (if (rg/pair? x) (let ((x1 (rg/intr car x))) (if (rg/pair? x1) (let ((x2 (rg/intr cdr x1))) (if (rg/pair? x2) (let ((x3 (rg/intr cdr x2))) (if (rg/pair? x3) (rg/intr cdr x3) (rg/intr wrong-type 'cdddar x))) (rg/intr wrong-type 'cdddar x))) (rg/intr wrong-type 'cdddar x))) (rg/intr wrong-type 'cdddar x))))
(define cddddr (lambda (x) (if (rg/pair? x) (let ((x1 (rg/intr cdr x))) (if (rg/pair? x1) (let ((x2 (rg/intr cdr x1))) (if (rg/pair? x2) (let ((x3 (rg/intr cdr x2))) (if (rg/pair? x3) (rg/intr cdr x3) (rg/intr wrong-type 'cddddr x))) (rg/intr wrong-type 'cddddr x))) (rg/intr wrong-type 'cddddr x))) (rg/intr wrong-type 'cddddr x))))
(define null? (lambda (x) (rg/intr null? x)))
(define pair? (lambda (x) (rg/pair? x)))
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
     (let ((backwards (reverse (rg/intr cons d rest))))
       (letrec ((each (lambda (ys acc)
                         (if (rg/intr null? ys)
                              acc
                              (each (rg/intr cdr ys) (rg/intr cons (rg/intr car ys) acc))))))
         (rg/intr cons a (rg/intr cons b (rg/intr cons c (each (rg/intr cdr backwards) (rg/intr car backwards))))))))))
(define list? (lambda (x) (rg/intr list? x)))
(define length (lambda (xs) (rg/intr length xs)))
; `reverse` checks that `xs` is a proper list before it copies anything, in constant time, as the intrinsic did.
(define reverse
  (lambda (xs)
    (if (rg/intr list? xs)
         (letrec ((each (lambda (ys acc)
                           (if (rg/intr null? ys)
                                acc
                                (each (rg/intr cdr ys) (rg/intr cons (rg/intr car ys) acc))))))
           (each xs '()))
         (rg/intr wrong-type 'reverse xs))))
; Returns a list of new pairs with the elements of `xs`, as in R7RS: a tail that is not a list stays as it is, and so does an `xs` that
; is no pair. For example, `(list-copy '(1 2 . 3))` is `(1 2 . 3)`. It walks a reversed copy, so a long list needs no deep recursion.
(define list-copy
  (lambda (xs)
    (letrec ((onto (lambda (backwards acc)
                      (if (rg/intr null? backwards)
                           acc
                           (onto (rg/intr cdr backwards) (rg/intr cons (rg/intr car backwards) acc)))))
             (each (lambda (ys backwards)
                      (if (rg/pair? ys)
                           (each (rg/intr cdr ys) (rg/intr cons (rg/intr car ys) backwards))
                           (onto backwards ys)))))
      (each xs '()))))
(define append
  (case-lambda
    ((xs ys) (rg/intr append xs ys))
    (lists (rg/intr/apply append lists))))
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
                                (reverse acc)
                                (each (rg/intr cdr ys) (rg/intr cons (f (rg/intr car ys)) acc))))))
           (each xs '()))
         (rg/intr apply %map/many f xs more))))
; Returns the elements of `xs` for which `keep?` returns a true value, in order. Like `map`, it collects them in reverse and
; copies them back, and a call is unfolded into the caller.
(define filter
  (lambda (keep? xs)
    (letrec ((each (lambda (ys acc)
                      (if (rg/intr null? ys)
                           (reverse acc)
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
      (each (reverse xs) init))))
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
                         (cond ((rg/intr null? ls) #f)
                               ((rg/intr null? (rg/intr car ls)) #t)
                               (else (any-null? (rg/intr cdr ls))))))
            (cars (lambda (ls) (map1 (lambda (l) (rg/intr car l)) ls)))
            (cdrs (lambda (ls) (map1 (lambda (l) (rg/intr cdr l)) ls)))
            (mapn (lambda (f ls)
                    (if (any-null? ls) '() (rg/intr cons (rg/intr apply f (cars ls)) (mapn f (cdrs ls)))))))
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
         (let ((_ (rg/intr apply %map/many f xs more))) (rg/intr void)))))
