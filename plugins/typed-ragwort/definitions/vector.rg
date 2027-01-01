; Vectors. What is in one is known only to the procedures here, so `Vector` is the name of a type with a behavior, and no more.

(opaque: (Vector [a #:mutable]))
; A vector that nobody can change, such as a constant. So a `(FrozenVector Int)` is a `(FrozenVector Number)` too.
(opaque: (FrozenVector a))
; Any vector, for code that only reads it. Others can still change it, so it never becomes an `Any`: untyped code could write to it there.
(opaque: (ReadVector a) #:view)
(subtype: (vector-as-read [a] [v (Vector a)]) (ReadVector a))
(subtype: (frozen-vector-as-read [a] [v (FrozenVector a)]) (ReadVector a))
; Two frozen ones stay frozen, since a `ReadVector` cannot go to untyped code.
(common-type: (Vector Any))
(common-type: (FrozenVector Any))
(common-type: [a] (ReadVector a))
(common-type: (ReadVector Any))

(library scheme/vector)
(total: (vector?/vector [a] [v (ReadVector a)]) -> Bool #t)
; Writing to a frozen vector is an error when the program runs, so one in an `Any` can count as a `(Vector Any)`.
(test: vector?/any (Vector Any))
(overload: vector? vector?/vector vector?/any)
(primitive: make-vector (forall (a) (-> (Int a) (Vector a))))
(primitive: vector (forall (a) (-> (#:rest a) (Vector a))))
(primitive: list->vector (forall (a) (-> ((List a)) (Vector a))))
(primitive: vector-length (forall (a) (-> ((ReadVector a)) Int)))
(primitive: vector-ref (forall (a) (-> ((ReadVector a) Int) a)))
(primitive: vector-set! (forall (a) (-> ((Vector a) Int a) Void)))
(primitive: vector->list (forall (a) (-> ((ReadVector a)) (List a))))
(primitive: vector-for-each (forall (a b) (-> ((-> (a) b) (ReadVector a)) Void)))
(primitive: vector-map (forall (a b) (-> ((-> (a) b) (ReadVector a)) (Vector b))))
