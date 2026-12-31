; Pairs. A value of a struct is equal to a new one with the same fields.
(define: point (Pair Int Int) (pair Int Int 3 4))
(run (first point) 3)
(run (+ (first point) (second point)) 7)
(theorem: (rebuild [p (Pair Int Bool)]) (= p (pair Int Bool (first p) (second p))) refl)
(refused (theorem: (swapped [p (Pair Int Int)]) (= p (pair Int Int (second p) (first p))) refl))

; A function is equal to the one that only calls it.
(theorem: (wrap [f (=> ([n Int]) Int)]) (= f (lambda ([n Int]) (f n))) refl)

; A name for a type inside of a function
(total: (add-all [p (Pair Int Int)]) Int
  (let ([number Int]) (+ (the number (first p)) (second p))))
(run (add-all point) 7)
