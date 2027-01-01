; Effects and their handlers. `handle` itself is a form of the language.

(kernel-type: Effect effect)
; The `k` of an arm. It can be called like a procedure, but no procedure is one: `effect/copy` and `effect/cancel` call `k` with a symbol.
(kernel-type: Resume resumption)

(message: not-effect "expected an effect, got `{got}`")
(message: resumed-twice "`{name}` may be used up here, since it works only once: make a copy with `effect/copy` first")

(library scheme/effect)
(define: (make-effect/unnamed [a b]) -> (Effect a b) (kernel-make-effect a b))
(define: (make-effect/named [a b] [name Any]) -> (Effect a b) (kernel-make-effect a b))
(overload: make-effect make-effect/unnamed make-effect/named)
(define: (perform [a b] [effect (Effect a b)] [request a]) -> b (kernel-perform effect request))
(kernel: effect/copy copy-resumption)
(kernel: effect/cancel cancel-resumption)
