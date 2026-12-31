; `first` takes only lists that are not empty. It has no error case, and no check at run time.
(theorem: (flip [a Type #:erased] [x a] [y a] [q (= x y) #:erased]) (= y x)
  (replace [v (= v x)] q refl))
(total: (length [a Type #:erased] [xs (List a) #:smaller]) Int
  (match [h xs]
    [(Nil) 0]
    [(Cons x rest) (+ 1 (length a rest (by h)))]))
(define-type (NonEmpty [a Type]) (Where [xs (List a)] (< 0 (length a xs))))

; A true statement for #t, and False for #f. So a proof that #t is #f proves False.
(total: (holds [b Bool]) Prop (if b (= 1 1) False))

(total: (first-of [a Type #:erased] [xs (NonEmpty a)]) a
  (match [h (as (List a) xs)]
    [(Cons x rest) x]
    [(Nil) (absurd a
      (replace [b (holds b)]
        (flip Bool (< 0 (length a (Nil a))) #t (replace [v (= (< 0 (length a v)) #t)] h (by xs)))
        (the (holds #t) refl)))]))

(run (first-of Int (as (NonEmpty Int) (list Int 7 8 9) refl)) 7)
(refused (run (first-of Int (as (NonEmpty Int) (list Int) refl)) 7))
(refused (run (first-of Int (list Int 7 8 9)) 7))
(refused (total: (no-proof [a Type #:erased] [xs (List a)]) a (match xs [(Cons x rest) x])))
