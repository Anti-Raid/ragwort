; scheme/fixnum: arithmetic, comparison and bitwise operations on fixnums only, as in Racket's racket/fixnum. Each wraps an intrinsic of
; the VM. An operand that is not a fixnum is a wrong-type error, and a result that is not a fixnum is an out-of-range error. So they
; skip the checks for other kinds of numbers.

(provide (all-var-defined-out))

(define fixnum? (lambda (x) (rg/intr fixnum? x)))
(define fx+ (lambda (a b) (rg/intr fx+ a b)))
(define fx- (lambda (a b) (rg/intr fx- a b)))
(define fx* (lambda (a b) (rg/intr fx* a b)))
(define fxquotient (lambda (a b) (rg/intr fxquotient a b)))
(define fxremainder (lambda (a b) (rg/intr fxremainder a b)))
(define fxmodulo (lambda (a b) (rg/intr fxmodulo a b)))
(define fxabs (lambda (a) (rg/intr fxabs a)))
(define fxmin (lambda (a b) (rg/intr fxmin a b)))
(define fxmax (lambda (a b) (rg/intr fxmax a b)))
(define fx= (lambda (a b) (rg/intr fx= a b)))
(define fx< (lambda (a b) (rg/intr fx< a b)))
(define fx> (lambda (a b) (rg/intr fx> a b)))
(define fx<= (lambda (a b) (rg/intr fx<= a b)))
(define fx>= (lambda (a b) (rg/intr fx>= a b)))
(define fxand (lambda (a b) (rg/intr fxand a b)))
(define fxior (lambda (a b) (rg/intr fxior a b)))
(define fxxor (lambda (a b) (rg/intr fxxor a b)))
(define fxnot (lambda (a) (rg/intr fxnot a)))
(define fxlshift (lambda (a count) (rg/intr fxlshift a count)))
(define fxrshift (lambda (a count) (rg/intr fxrshift a count)))
