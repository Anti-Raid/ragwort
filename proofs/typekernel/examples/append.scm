; A list of m elements and a list of n elements give a list of m + n elements, for each type of the elements.

(theorem: (flip [a Type #:erased] [x a] [y a] [q (= x y) #:erased]) (= y x)
  (replace [v (= v x)] q refl))
(total: (length [a Type #:erased] [xs (List a) #:smaller]) Int
  (match [h xs]
    [(Nil) 0]
    [(Cons x rest) (+ 1 (length a rest (by h)))]))
(define-type (List-of [a Type] [n Int]) (Where [xs (List a)] (=? (length a xs) n)))

(total: (join [a Type #:erased] [xs (List a) #:smaller] [ys (List a)]) (List a)
  (match [h xs]
    [(Nil) ys]
    [(Cons x rest) (Cons a x (join a rest ys (by h)))]))

(theorem: (lengths [a Type #:erased] [xs (List a) #:smaller] [ys (List a)])
  (= (length a (join a xs ys)) (+ (length a xs) (length a ys)))
  (match [h xs]
    [(Nil) (replace [v (= (length a (join a v ys)) (+ (length a v) (length a ys)))]
             (flip (List a) xs (Nil a) h)
             refl)]
    [(Cons x rest)
      (replace [v (= (length a (join a v ys)) (+ (length a v) (length a ys)))]
        (flip (List a) xs (Cons a x rest) h)
        (replace [n (= (+ 1 (length a (join a rest ys))) (+ 1 n))] (lengths a rest ys (by h)) refl))]))
(run (length Int (join Int (list Int 1 2) (list Int 3 4 5))) 5)

(total: (append [a Type #:erased] [m Int #:erased] [n Int #:erased] [xs (List-of a m)] [ys (List-of a n)]) (List-of a (+ m n))
  (let ([p (as (List a) xs)] [q (as (List a) ys)])
    (as (List-of a (+ m n)) (join a p q)
      (by (replace [k (= (length a (join a p q)) (+ m k))] (the (= (length a q) n) (by (by ys)))
        (replace [k (= (length a (join a p q)) (+ k (length a q)))] (the (= (length a p) m) (by (by xs)))
          (lengths a p q)))))))
(refused (total: (wrong [a Type #:erased] [m Int #:erased] [n Int #:erased] [xs (List-of a m)] [ys (List-of a n)]) (List-of a m)
  (as (List-of a m) (as (List a) ys) (by ys))))
