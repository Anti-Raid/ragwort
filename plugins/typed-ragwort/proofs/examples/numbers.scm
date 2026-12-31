; The kernel multiplies out and sorts sums by itself, so these proofs are just refl.
(theorem: (swap [m Int] [n Int]) (= (+ m n) (+ n m)) refl)
(theorem: (grid [rows Int] [cols Int]) (= (* (+ rows 1) cols) (+ (* rows cols) cols)) refl)
(refused (theorem: (wrong [m Int] [n Int]) (= (- m n) (- n m)) refl))

(theorem: two (= (+ 1 1) 2) refl)
(refused (theorem: three (= (+ 1 1) 3) refl))

; Equality is symmetric and transitive. Neither is a rule: `replace` is enough.
(theorem: (flip [a Type #:erased] [x a] [y a] [q (= x y) #:erased]) (= y x)
  (replace [v (= v x)] q refl))
(theorem: (then [a Type #:erased] [x a] [y a] [z a] [p (= x y) #:erased] [q (= y z) #:erased]) (= x z)
  (replace [v (= x v)] q p))
(refused (theorem: (all-equal [a Type #:erased] [x a] [y a]) (= x y) refl))

; A total function on numbers. The test is the proof that n gets smaller and stays at 0 or above.
(total: (sum-to [n Int #:smaller]) Int
  (if [h (if (< (- n 1) 0) #f (< (- n 1) n))]
    (+ n (sum-to (- n 1) h))
    n))
(run (sum-to 4) 10)
(equal (sum-to 4) 10)
(not-equal (sum-to 4) 11)
