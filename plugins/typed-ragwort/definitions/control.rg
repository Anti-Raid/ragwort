; Errors, continuations, coroutines, and the small libraries.

(library scheme/error)
(primitive: raise (-> (Any) Never))
(primitive: error (-> (Any #:rest Any) Never))
(test: error-object? Error)
(primitive: error-object-message (-> (Error) Any))
(primitive: error-object-irritants (-> (Error) Any))
(primitive: error-object-kind (-> (Error) Symbol))
(primitive: error-object-traceback (-> (Error) Any))
(primitive: error-object-who (-> (Error) Any))
(primitive: call-with-exception-handler (forall (a b) (-> ((-> (Any) b) (-> () a)) a)))

(library scheme/cont)
; The kernel has a proven rule for this one. An escape continuation can do less.
(kernel: call/cc call/cc)
(kernel: call-with-current-continuation call/cc)
(primitive: call/ec (forall (a) (-> ((-> ((-> (a) Never)) a)) a)))
(primitive: call-with-escape-continuation (forall (a) (-> ((-> ((-> (a) Never)) a)) a)))
(primitive: call-with-mark (forall (a) (-> (Any Any (-> () a)) a)))
(primitive: mark-value (-> (Any Any) Any))
(untyped: continuation? make-inherited-mark-key)

(library scheme/coro)
; Any code can get at a coroutine through `co/running` and resume it, so what the body returns has to be right as an `Any`.
(opaque: (Coro a))
(primitive: make-coroutine (-> ((-> () Any)) (Coro Any)))
(total: (coroutine?/coroutine [a] [c (Coro a)]) -> Bool #t)
(test: coroutine?/any (Coro Any))
(overload: coroutine? coroutine?/coroutine coroutine?/any)
(primitive: co/resume (-> ((Coro Any) #:rest Any) Any))
(primitive: co/yield (-> (#:rest Any) Any))
(primitive: co/running (-> () Any))
(primitive: co/status (forall (a) (-> ((Coro a)) Symbol)))
(primitive: co/resume-error (-> ((Coro Any) Any) Any))
(untyped: co/try-resume co/close co/reset co/finally)
; A typed effect is no `Any`, so this cannot perform one.
(untyped: co/yield-to)

(library scheme/dynamic-wind)
(primitive: dynamic-wind (forall (a b c) (-> ((-> () b) (-> () a) (-> () c)) a)))

(library scheme/parameter)
(untyped: make-parameter)

(library scheme/debug)
(untyped: debug/info debug/traceback)

(library scheme/weak)
(untyped: weak?)
(untyped: make-weak weak/upgrade make-ephemeron-table ephemeron-table? ephemeron-table-ref ephemeron-table-set! ephemeron-table-delete! ephemeron-table-has?
  ephemeron-table-length ephemeron-table->vector ephemeron-table-current-keys ephemeron-table-for-each)

(library scheme/syntax)
(test: syntax? Syntax)
(untyped: identifier? syntax-e syntax->datum datum->syntax bound-identifier=? syntax->list free-identifier=? syntax-property syntax-property-symbol-keys
  syntax-copy-properties generate-temporaries syntax-violation)
