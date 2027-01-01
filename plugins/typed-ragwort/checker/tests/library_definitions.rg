; A definition for each library procedure whose type has a list or a type variable. The kernel trusts those types, so the tests check that the definitions have them, and that they give the same
; results as the library. `A`, `B` and `C` are structs in the first test, about which the definitions know nothing. So the types hold for all others too.
(define: (my-length [xs (List A)]) -> Int (let loop ((xs xs) (n 0)) (if (null? xs) n (loop (cdr xs) (+ n 1)))))
(define: (my-reverse [xs (List A)]) -> (List A) (let loop ((xs xs) ([acc (List A)] '())) (if (null? xs) acc (loop (cdr xs) (cons (car xs) acc)))))
(define: (my-list-copy [xs (List A)]) -> (List A) (if (null? xs) '() (cons (car xs) (my-list-copy (cdr xs)))))
(define: (my-append [xs (List A)] [ys (List A)]) -> (List A) (if (null? xs) ys (cons (car xs) (my-append (cdr xs) ys))))
(define: (my-list-tail [xs (List A)] [k Int]) -> (List A) (if (= k 0) xs (my-list-tail (cdr xs) (- k 1))))
(define: (my-list-ref [xs (List A)] [k Int]) -> A (if (= k 0) (car xs) (my-list-ref (cdr xs) (- k 1))))
(define: (my-map [f (-> (A) B)] [xs (List A)]) -> (List B) (if (null? xs) '() (let ((first (f (car xs)))) (cons first (my-map f (cdr xs))))))
(define: (my-map-two [f (-> (A C) B)] [xs (List A)] [ys (List C)]) -> (List B)
  (if (or (null? xs) (null? ys)) '() (let ((first (f (car xs) (car ys)))) (cons first (my-map-two f (cdr xs) (cdr ys))))))
(define: (my-for-each [f (-> (A) B)] [xs (List A)]) -> Void (if (null? xs) (void) (begin (f (car xs)) (my-for-each f (cdr xs)))))
(define: (my-for-each-two [f (-> (A C) B)] [xs (List A)] [ys (List C)]) -> Void
  (if (or (null? xs) (null? ys)) (void) (begin (f (car xs) (car ys)) (my-for-each-two f (cdr xs) (cdr ys)))))
(define: (my-filter [keep? (-> (A) Any)] [xs (List A)]) -> (List A)
  (if (null? xs) '() (let ((first (car xs))) (if (keep? first) (cons first (my-filter keep? (cdr xs))) (my-filter keep? (cdr xs))))))
(define: (my-foldl [f (-> (A B) B)] [start B] [xs (List A)]) -> B (if (null? xs) start (my-foldl f (f (car xs) start) (cdr xs))))
(define: (my-foldr [f (-> (A B) B)] [start B] [xs (List A)]) -> B (if (null? xs) start (f (car xs) (my-foldr f start (cdr xs)))))
(define: (my-any [test? (-> (A) Any)] [xs (List A)]) -> Any (if (null? xs) #f (let ((found (test? (car xs)))) (if found found (my-any test? (cdr xs))))))
(define: (my-every [test? (-> (A) Any)] [xs (List A)]) -> Any
  (let loop ((xs xs) ([last Any] #t)) (if (null? xs) last (let ((found (test? (car xs)))) (if found (loop (cdr xs) found) #f)))))
(define: (my-memv [x A] [same? (-> (A Any) Bool)] [xs (List Any)]) -> Any (if (null? xs) #f (if (same? x (car xs)) xs (my-memv x same? (cdr xs)))))
(define: (my-assv [x A] [same? (-> (A Any) Bool)] [xs (List Any)]) -> Any
  (if (null? xs) #f (let ((entry (car xs))) (if (and (pair? entry) (same? x (car entry))) entry (my-assv x same? (cdr xs))))))
(define: (my-identity [x A]) -> A x)
(define: (my-compose [f (-> (B) C)] [g (-> (A) B)]) -> (-> (A) C) (lambda ([x A]) (f (g x))))
(define: (my-negate [test? (-> (A) Any)]) -> (-> (A) Bool) (lambda ([x A]) (not (test? x))))
(define: (my-dynamic-wind [before (-> () B)] [body (-> () A)] [after (-> () C)]) -> A (before) (let ((result (body))) (after) result))
(define: (my-call-with-mark [key Any] [value Any] [body (-> () A)]) -> A (body))
