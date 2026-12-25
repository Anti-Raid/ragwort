; scheme/bytevector: bytevectors. Most procedures wrap an intrinsic of the VM. A helper procedure is bound with
; letrec around the procedure that uses it, so it is created once and the library does not export it.

(provide (all-var-defined-out))

(define bytevector? (lambda (x) (rg/intr bytevector? x)))
(define make-bytevector
  (case-lambda
    ((k) (rg/intr make-bytevector k))
    ((k fill) (rg/intr make-bytevector k fill))))
(define bytevector-length (lambda (bv) (rg/intr bytevector-length bv)))
(define bytevector-copy
  (case-lambda
    ((bv) (rg/intr bytevector-copy bv))
    ((bv start) (rg/intr bytevector-copy bv start))
    ((bv start end) (rg/intr bytevector-copy bv start end))))
; `(bytevector-append bv ...)` returns a new bytevector with the bytes of each argument, in order. It can be written, also if the
; arguments are read-only.
(define bytevector-append (lambda bvs (rg/intr/apply bytevector-append bvs)))
(define bytevector-mutable? (lambda (bv) (rg/intr bytevector-mutable? bv)))

; Each procedure below reads or writes an integer at byte index k. The last two arguments of the intrinsic
; give the byte order (#t for big-endian) and the size in bytes (negative for a signed integer).
(define bytevector-u8-ref (lambda (bv k) (rg/intr bytevector-int-ref bv k #f 1)))
(define bytevector-u8-set! (lambda (bv k n) (rg/intr bytevector-int-set! bv k n #f 1)))
(define bytevector-s8-ref (lambda (bv k) (rg/intr bytevector-int-ref bv k #f -1)))
(define bytevector-s8-set! (lambda (bv k n) (rg/intr bytevector-int-set! bv k n #f -1)))
(define bytevector-u16le-ref (lambda (bv k) (rg/intr bytevector-int-ref bv k #f 2)))
(define bytevector-u16le-set! (lambda (bv k n) (rg/intr bytevector-int-set! bv k n #f 2)))
(define bytevector-u16be-ref (lambda (bv k) (rg/intr bytevector-int-ref bv k #t 2)))
(define bytevector-u16be-set! (lambda (bv k n) (rg/intr bytevector-int-set! bv k n #t 2)))
(define bytevector-s16le-ref (lambda (bv k) (rg/intr bytevector-int-ref bv k #f -2)))
(define bytevector-s16le-set! (lambda (bv k n) (rg/intr bytevector-int-set! bv k n #f -2)))
(define bytevector-s16be-ref (lambda (bv k) (rg/intr bytevector-int-ref bv k #t -2)))
(define bytevector-s16be-set! (lambda (bv k n) (rg/intr bytevector-int-set! bv k n #t -2)))
(define bytevector-u32le-ref (lambda (bv k) (rg/intr bytevector-int-ref bv k #f 4)))
(define bytevector-u32le-set! (lambda (bv k n) (rg/intr bytevector-int-set! bv k n #f 4)))
(define bytevector-u32be-ref (lambda (bv k) (rg/intr bytevector-int-ref bv k #t 4)))
(define bytevector-u32be-set! (lambda (bv k n) (rg/intr bytevector-int-set! bv k n #t 4)))
(define bytevector-s32le-ref (lambda (bv k) (rg/intr bytevector-int-ref bv k #f -4)))
(define bytevector-s32le-set! (lambda (bv k n) (rg/intr bytevector-int-set! bv k n #f -4)))
(define bytevector-s32be-ref (lambda (bv k) (rg/intr bytevector-int-ref bv k #t -4)))
(define bytevector-s32be-set! (lambda (bv k n) (rg/intr bytevector-int-set! bv k n #t -4)))
(define bytevector-u64le-ref (lambda (bv k) (rg/intr bytevector-int-ref bv k #f 8)))
(define bytevector-u64le-set! (lambda (bv k n) (rg/intr bytevector-int-set! bv k n #f 8)))
(define bytevector-u64be-ref (lambda (bv k) (rg/intr bytevector-int-ref bv k #t 8)))
(define bytevector-u64be-set! (lambda (bv k n) (rg/intr bytevector-int-set! bv k n #t 8)))
(define bytevector-s64le-ref (lambda (bv k) (rg/intr bytevector-int-ref bv k #f -8)))
(define bytevector-s64le-set! (lambda (bv k n) (rg/intr bytevector-int-set! bv k n #f -8)))
(define bytevector-s64be-ref (lambda (bv k) (rg/intr bytevector-int-ref bv k #t -8)))
(define bytevector-s64be-set! (lambda (bv k n) (rg/intr bytevector-int-set! bv k n #t -8)))
(define string->utf8
  (case-lambda
    ((s) (rg/intr string->utf8 s))
    ((s start) (rg/intr string->utf8 s start))
    ((s start end) (rg/intr string->utf8 s start end))))
(define utf8->string
  (case-lambda
    ((bv) (rg/intr utf8->string bv))
    ((bv start) (rg/intr utf8->string bv start))
    ((bv start end) (rg/intr utf8->string bv start end))))
