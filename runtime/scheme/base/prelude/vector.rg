; scheme/vector: vectors. Most procedures wrap an intrinsic of the VM. A helper procedure is bound with
; letrec around the procedure that uses it, so it is created once and the library does not export it.

(provide (all-var-defined-out))

(define vector? (lambda (x) (rg/intr vector? x)))
(define make-vector
  (case-lambda
    ((k) (rg/intr make-vector k))
    ((k fill) (rg/intr make-vector k fill))))
(define vector (lambda xs (rg/intr/apply vector xs)))
(define vector-length (lambda (v) (rg/intr vector-length v)))
(define vector-ref (lambda (v k) (rg/intr vector-ref v k)))
(define vector-set! (lambda (v k x) (rg/intr vector-set! v k x)))
(define vector->list (lambda (v) (rg/intr vector->list v)))
(define list->vector (lambda (xs) (rg/intr list->vector xs)))

; `vector-for-each` and `vector-map` call `f` with the elements at each index in turn, from the first. With
; several vectors, `f` takes one element of each, up to the length of the shortest. They read each
; vector's length once, so they work the same on a vector the host holds.
;
; The loop of `vector-for-each` is inside the lambda, as in `for-each`, so a call with one vector is unfolded into the caller.
; With several vectors it calls `%vector-map/many`, which calls `f` in the same order.
(define vector-for-each
  (lambda (f v . more)
    (if (rg/intr null? more)
         (let ((end (rg/intr vector-length v)))
           (letrec ((each (lambda (at)
                             (if (rg/intr = at end)
                                  (rg/intr void)
                                  (let ((_ (f (rg/intr vector-ref v at)))) (each (rg/intr + at 1)))))))
             (each 0)))
         (let ((_ (rg/intr apply %vector-map/many f v more))) (rg/intr void)))))
; The loop of `vector-map` is inside the lambda too, so a call with one vector is unfolded into the caller. It fills the new vector
; in place until it returns it. If a continuation captured in `f` then goes on with the loop, `%vector-map/again` makes another
; vector, so the one that was returned stays as it was. With several vectors it calls `%vector-map/many`.
(define vector-map
  (lambda (f v . more)
    (if (rg/intr null? more)
         (let ((end (rg/intr vector-length v)))
           (let ((out (rg/intr make-vector end)) (returned (rg/intr box #f)))
             (letrec ((each (lambda (at)
                               (if (rg/intr = at end)
                                    (let ((_ (rg/intr set-box! returned #t))) out)
                                    (let ((x (f (rg/intr vector-ref v at))))
                                      (if (rg/intr unbox returned)
                                           (%vector-map/again f v at x out)
                                           (let ((_ (rg/intr vector-set! out at x))) (each (rg/intr + at 1)))))))))
               (each 0))))
         (rg/intr apply %vector-map/many f v more))))
; Returns a new vector of `len` elements, the elements of the list `xs` from the last to the first.
(define %backwards->vector
  (letrec ((fill (lambda (out at xs)
                    (if (rg/intr null? xs)
                         out
                         (let ((_ (rg/intr vector-set! out at (rg/intr car xs))))
                           (fill out (rg/intr - at 1) (rg/intr cdr xs)))))))
    (lambda (len xs) (fill (rg/intr make-vector len) (rg/intr - len 1) xs))))
; Calls `f` with the elements of the vectors `vs` at each index from `at` to `end`. `results` holds the results before `at`, the last
; one first. Returns a new vector of all results.
(define %vector-map/collect
  (letrec ((refs (lambda (vs at)
                    (if (rg/intr null? vs)
                         '()
                         (rg/intr cons (rg/intr vector-ref (rg/intr car vs) at) (refs (rg/intr cdr vs) at)))))
            (mapn (lambda (f vs at end results)
                    (if (rg/intr = at end)
                         (%backwards->vector end results)
                         (mapn f vs (rg/intr + at 1) end (rg/intr cons (rg/intr apply f (refs vs at)) results))))))
    (lambda (f vs at end results) (mapn f vs at end results))))
; Goes on with a `vector-map` of `v` that has returned `out` already. `x` is the new result at `at`, and `out` has the ones before.
(define %vector-map/again
  (letrec ((before (lambda (out at end results)
                      (if (rg/intr = at end)
                           results
                           (before out (rg/intr + at 1) end (rg/intr cons (rg/intr vector-ref out at) results))))))
    (lambda (f v at x out)
      (%vector-map/collect f (rg/intr cons v '()) (rg/intr + at 1) (rg/intr vector-length v) (rg/intr cons x (before out 0 at '()))))))
; Maps `f` over several vectors, up to the length of the shortest.
(define %vector-map/many
  (letrec ((shortest (lambda (vs len)
                        (if (rg/intr null? vs)
                             len
                             (shortest (rg/intr cdr vs) (rg/intr min len (rg/intr vector-length (rg/intr car vs))))))))
    (lambda (f v . more)
      (%vector-map/collect f (rg/intr cons v more) 0 (shortest more (rg/intr vector-length v)) '()))))
