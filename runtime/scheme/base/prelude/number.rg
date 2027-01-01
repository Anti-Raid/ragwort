; scheme/number: arithmetic, comparison, bitwise operations, and the conversions between numbers and strings. Most procedures wrap an intrinsic of the VM. A helper procedure is bound with
; letrec around the procedure that uses it, so it is created once and the library does not export it.

(provide (all-var-defined-out))

; A call of `+`, `-`, `*` or `bitwise-and` with three fixnums adds (or subtracts, multiplies, masks) two at a time, which compiled
; code does inline and which gives the same answer; with other numbers, three arguments go to the intrinsic directly. Any other
; count takes the `xs` clause, which cp0 integrates as before, so the results and errors of the intrinsic stay.
;
; These and the comparisons have a clause of two arguments, so a call through a variable, such as `(f a b)` where `f` is `<`, makes no list.
(define +
  (case-lambda
    ((x y) (rg/intr + x y))
    ((x y z)
     (cond ((and (rg/intr fixnum? x) (rg/intr fixnum? y) (rg/intr fixnum? z)) (rg/intr + (rg/intr + x y) z))
           (else (rg/intr + x y z))))
    (xs (rg/intr/apply + xs))))
(define -
  (case-lambda
    ((x y) (rg/intr - x y))
    ((x y z)
     (cond ((and (rg/intr fixnum? x) (rg/intr fixnum? y) (rg/intr fixnum? z)) (rg/intr - (rg/intr - x y) z))
           (else (rg/intr - x y z))))
    (xs (rg/intr/apply - xs))))
(define *
  (case-lambda
    ((x y) (rg/intr * x y))
    ((x y z)
     (cond ((and (rg/intr fixnum? x) (rg/intr fixnum? y) (rg/intr fixnum? z)) (rg/intr * (rg/intr * x y) z))
           (else (rg/intr * x y z))))
    (xs (rg/intr/apply * xs))))
(define /
  (case-lambda
    ((x y) (rg/intr / x y))
    (xs (rg/intr/apply / xs))))
(define =
  (case-lambda
    ((x y) (rg/intr = x y))
    ((x . xs) (rg/intr/apply = x xs))))
(define <
  (case-lambda
    ((x y) (rg/intr < x y))
    ((x . xs) (rg/intr/apply < x xs))))
(define >
  (case-lambda
    ((x y) (rg/intr > x y))
    ((x . xs) (rg/intr/apply > x xs))))
(define <=
  (case-lambda
    ((x y) (rg/intr <= x y))
    ((x . xs) (rg/intr/apply <= x xs))))
(define >=
  (case-lambda
    ((x y) (rg/intr >= x y))
    ((x . xs) (rg/intr/apply >= x xs))))
(define expt (lambda (z w) (rg/intr expt z w)))
(define quotient (lambda (n m) (rg/intr quotient n m)))
(define remainder (lambda (n m) (rg/intr remainder n m)))
(define modulo (lambda (n m) (rg/intr modulo n m)))
(define bitwise-and
  (case-lambda
    ((x y) (rg/intr bitwise-and x y))
    ((x y z)
     (cond ((and (rg/intr fixnum? x) (rg/intr fixnum? y) (rg/intr fixnum? z)) (rg/intr bitwise-and (rg/intr bitwise-and x y) z))
           (else (rg/intr bitwise-and x y z))))
    (xs (rg/intr/apply bitwise-and xs))))
(define bitwise-ior
  (case-lambda
    ((x y) (rg/intr bitwise-ior x y))
    (ns (rg/intr/apply bitwise-ior ns))))
(define bitwise-xor
  (case-lambda
    ((x y) (rg/intr bitwise-xor x y))
    (ns (rg/intr/apply bitwise-xor ns))))
(define bitwise-not (lambda (n) (rg/intr bitwise-not n)))
(define arithmetic-shift (lambda (n count) (rg/intr arithmetic-shift n count)))
(define integer-length (lambda (n) (rg/intr integer-length n)))
(define bit-count (lambda (n) (rg/intr bit-count n)))
(define bit-set? (lambda (index n) (rg/intr bit-set? index n)))
(define bit-field (lambda (n start end) (rg/intr bit-field n start end)))

; Returns `n`, taken as a `width`-bit unsigned integer, shifted right by `count` bits. Zeros are shifted in.
; A shift by `width` bits or more gives 0. That branch still calls `bit-field` twice, only to check the
; arguments: the inner call checks `n` and `count`, and the outer call checks `width`. Each call extracts
; an empty field, so the result is 0.
(define logical-shift-right
  (lambda (n count width)
    (if (rg/intr >= count width)
         (rg/intr bit-field (rg/intr bit-field n count count) width width)
         (rg/intr bit-field n count width))))

; Returns `n`, taken as a `width`-bit unsigned integer, shifted left by `count` bits. Bits shifted past
; `width` are dropped. A shift by `width` bits or more gives 0, with the same argument checks as above.
; A negative `count` is passed to `bit-field`, which raises the range error.
(define logical-shift-left
  (lambda (n count width)
    (cond ((rg/intr >= count width) (rg/intr bit-field (rg/intr bit-field n count count) width width))
          ((rg/intr < count 0) (rg/intr bit-field n count width))
          (else (rg/intr arithmetic-shift (rg/intr bit-field n 0 (rg/intr - width count)) count)))))
(define bit-field-replace (lambda (dest source start end) (rg/intr bit-field-replace dest source start end)))
(define add1 (lambda (z) (rg/intr + z 1)))
(define sub1 (lambda (z) (rg/intr + z -1)))
(define number->string
  (case-lambda
    ((z) (rg/intr number->string z))
    ((z radix) (rg/intr number->string z radix))))

; Numeric procedures.
(define number? (lambda (x) (rg/intr number? x)))
(define complex? (lambda (x) (rg/intr number? x)))
(define real? (lambda (x) (rg/intr real? x)))
(define rational? (lambda (x) (rg/intr rational? x)))
(define integer? (lambda (x) (rg/intr integer? x)))
(define exact-integer? (lambda (x) (rg/intr exact-integer? x)))
(define exact? (lambda (z) (rg/intr exact? z)))
(define inexact? (lambda (z) (rg/intr inexact? z)))
(define nan? (lambda (z) (rg/intr nan? z)))
(define infinite? (lambda (z) (rg/intr infinite? z)))
(define finite? (lambda (z) (rg/intr finite? z)))
; `zero?`, `odd?`, `even?`, and `max` and `min` of three numbers handle fixnums here, so a call on fixnums needs no intrinsic. Other numbers
; take the intrinsic, which keeps its results and errors.
(define zero?
  (lambda (z)
    (cond ((rg/intr fixnum? z) (rg/intr eq? z 0))
          ((rg/intr number? z) (rg/intr = z 0))
          (else (rg/intr wrong-type 'zero? z)))))
(define positive? (lambda (x) (rg/intr positive? x)))
(define negative? (lambda (x) (rg/intr negative? x)))
(define odd?
  (lambda (n)
    (if (rg/intr fixnum? n)
        (rg/intr eq? (rg/intr bitwise-and n 1) 1)
        (rg/intr odd? n))))
(define even?
  (lambda (n)
    (if (rg/intr fixnum? n)
        (rg/intr eq? (rg/intr bitwise-and n 1) 0)
        (rg/intr even? n))))
(define max
  (case-lambda
    ((x)
     (if (rg/intr fixnum? x)
         x
         (rg/intr max x)))
    ((x y) (rg/intr max x y))
    ((x y z)
     (cond ((and (rg/intr fixnum? x) (rg/intr fixnum? y) (rg/intr fixnum? z))
            (let ((xy (if (rg/intr < x y)
                          y
                          x)))
              (if (rg/intr < xy z)
                  z
                  xy)))
           (else (rg/intr max x y z))))
    ((x . xs) (rg/intr/apply max x xs))))
(define min
  (case-lambda
    ((x)
     (if (rg/intr fixnum? x)
         x
         (rg/intr min x)))
    ((x y) (rg/intr min x y))
    ((x y z)
     (cond ((and (rg/intr fixnum? x) (rg/intr fixnum? y) (rg/intr fixnum? z))
            (let ((xy (if (rg/intr < y x)
                          y
                          x)))
              (if (rg/intr < z xy)
                  z
                  xy)))
           (else (rg/intr min x y z))))
    ((x . xs) (rg/intr/apply min x xs))))
(define abs (lambda (x) (rg/intr abs x)))
(define gcd (lambda ns (rg/intr/apply gcd ns)))
(define lcm (lambda ns (rg/intr/apply lcm ns)))
(define numerator (lambda (x) (rg/intr numerator x)))
(define denominator (lambda (x) (rg/intr denominator x)))
(define floor (lambda (x) (rg/intr floor x)))
(define ceiling (lambda (x) (rg/intr ceiling x)))
(define truncate (lambda (x) (rg/intr truncate x)))
(define round (lambda (x) (rg/intr round x)))
(define floor-quotient (lambda (n m) (rg/intr floor-quotient n m)))
(define floor-remainder (lambda (n m) (rg/intr modulo n m)))
(define floor/ (lambda (n m) (rg/intr values (rg/intr floor-quotient n m) (rg/intr modulo n m))))
(define truncate-quotient (lambda (n m) (rg/intr quotient n m)))
(define truncate-remainder (lambda (n m) (rg/intr remainder n m)))
(define truncate/ (lambda (n m) (rg/intr values (rg/intr quotient n m) (rg/intr remainder n m))))
(define integer-sqrt (lambda (n) (rg/intr integer-sqrt n)))

; Returns two values: the integer square root `s` of `n`, and the remainder `n - s*s`.
(define exact-integer-sqrt
  (lambda (n)
    (let ((s (rg/intr integer-sqrt n)))
      (rg/intr values s (rg/intr - n (rg/intr * s s))))))
(define square (lambda (z) (rg/intr * z z)))
(define exact (lambda (z) (rg/intr exact z)))
(define inexact (lambda (z) (rg/intr inexact z)))
(define inexact->exact (lambda (z) (rg/intr exact z)))
(define exact->inexact (lambda (z) (rg/intr inexact z)))
(define number->integer (lambda (x) (rg/intr exact (rg/intr truncate x))))
(define string->number
  (case-lambda
    ((s) (rg/intr string->number s))
    ((s radix) (rg/intr string->number s radix))))
(define exp (lambda (z) (rg/intr exp z)))
(define log
  (case-lambda
    ((z) (rg/intr log z))
    ((z base) (rg/intr log z base))))
(define sin (lambda (z) (rg/intr sin z)))
(define cos (lambda (z) (rg/intr cos z)))
(define tan (lambda (z) (rg/intr tan z)))
(define asin (lambda (z) (rg/intr asin z)))
(define acos (lambda (z) (rg/intr acos z)))
(define atan
  (case-lambda
    ((z) (rg/intr atan z))
    ((z x) (rg/intr atan z x))))
(define sqrt (lambda (z) (rg/intr sqrt z)))
(define make-rectangular (lambda (x y) (rg/intr make-rectangular x y)))
(define make-polar (lambda (m a) (rg/intr make-polar m a)))
(define real-part (lambda (z) (rg/intr real-part z)))
(define imag-part (lambda (z) (rg/intr imag-part z)))
(define magnitude (lambda (z) (rg/intr magnitude z)))
(define angle (lambda (z) (rg/intr angle z)))
