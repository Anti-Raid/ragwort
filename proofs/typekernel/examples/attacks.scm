; Each of these must be refused. If one was accepted, something would be wrong with the rules or the checker.

; Proofs of False
(refused (theorem: boom False refl))
(refused (theorem: (loop [n Int #:smaller]) False (loop n refl)))
(refused (theorem: (loop [n Int]) False (loop n)))
(refused (theorem: boom (= 1 2) (by (the (= 1 1) refl))))
(refused (theorem: (boom [x Int]) (= x 1) (by x)))
(refused (theorem: boom (= #t #f) refl))

; Functions that do not end
(refused (total: (forever [n Int #:smaller]) Int (forever n refl)))
(refused (total: (up-to [n Int #:smaller]) Int (if [h (< n (+ n 1))] (up-to (+ n 1) h) 0)))
(refused (total: (same-list [xs (List Int) #:smaller]) Int (match [h xs] [(Nil) 0] [(Cons x rest) (same-list xs (by h))])))

; Wrong types
(refused (define: x Int "a"))
(refused (define: x String (+ 1 2)))
(refused (define: x Int (as Int (as Any "a"))))
(refused (define: xs (List Int) (list String "a")))
(refused (total: (f [x Any]) Int (as Int x refl)))
(refused (total: (f [x Any]) Int (+ x 1)))
(total: (int-or-0 [x Any]) Int (if [h (int? x)] (as Int x h) 0))
(run (int-or-0 (as Any 5)) 5)
(run (int-or-0 (as Any "a")) 0)

; Things that do not exist at run time
(refused (total: (f [n Int #:erased]) Int n))
(refused (total: (f [n Int #:erased]) Int (+ n 1)))
(refused (define: x Type Prop))
(refused (total: (f [n Int #:erased]) Int (if (< n 0) 1 2)))
(refused (run Int 1))

; A value that can be used once
(total: (once [x Int #:once]) Int x)
(refused (total: (twice [x Int #:once]) (Pair Int Int) (pair Int Int x x)))

; A total function cannot call a program
(refused (total: (f [g (-> (Int) Int)]) Int (g 1)))
(total: (h [g (=> (Int) Int)]) Int (g 1))

; Mistakes in the text
(refused (define: x Int y))
(refused (define: x Int (+ 1)))
(refused (total: (f [xs (List Int)]) Int (match xs [(Nil) 0])))
(refused (total: (f [xs (List Int)]) Int (match xs [(Nil) 0] [(Cons x) 1])))
