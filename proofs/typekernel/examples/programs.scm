; Two programs are equal if they do the same, step by step. Their arguments are compared by type.
(theorem: (same-call [f (-> ([n Int]) Int)])
  (= (lambda ([n Int]) (f (+ n 1))) (lambda ([n Int]) (f (+ 1 n)))) refl)
(refused (theorem: (other-argument [f (-> ([n Int]) Int)])
  (= (lambda ([n Int]) (f (+ n 1))) (lambda ([n Int]) (f (+ n 2)))) refl))
(refused (theorem: (other-function [f (-> ([n Int]) Int)] [g (-> ([n Int]) Int)])
  (= (lambda ([n Int]) (f n)) (lambda ([n Int]) (g n))) refl))
; Calling it twice is something else.
(refused (theorem: (twice [f (-> ([n Int]) Int)])
  (= (lambda ([n Int]) (f n)) (lambda ([n Int]) (f (f n)))) refl))
; A function argument counts as equal to the function that only calls it.
(theorem: (wrapped-argument [f (-> ([g (=> ([n Int]) Int)]) Int)] [g (=> ([n Int]) Int)])
  (= (lambda ([n Int]) (f g)) (lambda ([n Int]) (f (lambda ([m Int]) (g m))))) refl)
; Both branches have to do the same.
(theorem: (same-branches [f (-> ([n Int]) Int)])
  (= (the (-> ([n Int]) Int) (lambda ([n Int]) (if (< n 0) (f (+ n 1)) (f n))))
     (the (-> ([n Int]) Int) (lambda ([n Int]) (if (< n 0) (f (+ 1 n)) (f n))))) refl)
(refused (theorem: (swapped-branches [f (-> ([n Int]) Int)])
  (= (the (-> ([n Int]) Int) (lambda ([n Int]) (if (< n 0) (f (+ n 1)) (f n))))
     (the (-> ([n Int]) Int) (lambda ([n Int]) (if (< n 0) (f n) (f (+ n 1)))))) refl))
