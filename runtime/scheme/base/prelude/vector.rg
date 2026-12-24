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
; in place, as Racket's does. So if a continuation captured in `f` returns from `vector-map` again, the vector it returned before
; changes too. With several vectors it calls `%vector-map/many`.
(define vector-map
  (lambda (f v . more)
    (if (rg/intr null? more)
         (let ((end (rg/intr vector-length v)))
           (let ((out (rg/intr make-vector end)))
             (letrec ((each (lambda (at)
                               (if (rg/intr = at end)
                                    out
                                    (let ((_ (rg/intr vector-set! out at (f (rg/intr vector-ref v at)))))
                                      (each (rg/intr + at 1)))))))
               (each 0))))
         (rg/intr apply %vector-map/many f v more))))
; Maps `f` over several vectors, up to the length of the shortest.
(define %vector-map/many
  (letrec ((shortest (lambda (vs len)
                        (if (rg/intr null? vs)
                             len
                             (shortest (rg/intr cdr vs) (rg/intr min len (rg/intr vector-length (rg/intr car vs)))))))
            (refs (lambda (vs at)
                    (if (rg/intr null? vs)
                         '()
                         (rg/intr cons (rg/intr vector-ref (rg/intr car vs) at) (refs (rg/intr cdr vs) at)))))
            (mapn (lambda (f vs out at end)
                    (if (rg/intr = at end)
                         out
                         (let ((_ (rg/intr vector-set! out at (rg/intr apply f (refs vs at)))))
                           (mapn f vs out (rg/intr + at 1) end))))))
    (lambda (f v . more)
      (let ((end (shortest more (rg/intr vector-length v))))
        (mapn f (rg/intr cons v more) (rg/intr make-vector end) 0 end)))))
