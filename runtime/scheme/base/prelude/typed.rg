; scheme/typed: the tests that typed code uses to find out what an `Any` is.

(provide (all-var-defined-out))

; Whether `x` is an exact integer. `integer?` is true for `2.0` too.
(define int? (lambda (x) (rg/intr exact-integer? x)))
; Whether `x` is a floating-point number. `inexact?` takes only numbers, and a complex number is no `Float`.
(define float? (lambda (x) (if (rg/intr real? x) (rg/intr inexact? x) #f)))
