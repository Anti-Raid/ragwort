; scheme/weak: weak references and ephemeron tables. Neither keeps what it refers to alive.
;
; A weak reference holds one value. `weak/upgrade` returns the value, or `#nil` once a collection has freed it.
;
; An ephemeron table compares its keys by identity. An entry stays while its key is alive, and its value does not keep the key
; alive. The entries are in no particular order. `ephemeron-table-current-keys` and `ephemeron-table-for-each` read the entries
; alive when they are called, so nothing they visit disappears meanwhile.

(provide (all-var-defined-out))

(define make-weak (lambda (x) (rg/intr make-weak x)))
(define weak? (lambda (x) (rg/intr weak? x)))
(define weak/upgrade (lambda (w) (rg/intr weak/upgrade w)))
(define make-ephemeron-table (lambda () (rg/intr make-ephemeron-table)))
(define ephemeron-table? (lambda (x) (rg/intr ephemeron-table? x)))
(define ephemeron-table-ref (lambda (t key [default #f]) (rg/intr ephemeron-table-ref t key default)))
(define ephemeron-table-set! (lambda (t key value) (rg/intr ephemeron-table-set! t key value)))
(define ephemeron-table-delete! (lambda (t key) (rg/intr ephemeron-table-delete! t key)))
(define ephemeron-table-has? (lambda (t key) (rg/intr ephemeron-table-has? t key)))
(define ephemeron-table-length (lambda (t) (rg/intr ephemeron-table-length t)))
(define ephemeron-table->vector (lambda (t) (rg/intr ephemeron-table->vector t)))
(define ephemeron-table-current-keys
  (letrec ((keys (lambda (entries at acc)
                    (if (rg/intr = at 0)
                         acc
                         (keys entries (rg/intr - at 2) (rg/intr cons (rg/intr vector-ref entries (rg/intr - at 2)) acc))))))
    (lambda (t)
      (let ((entries (rg/intr ephemeron-table->vector t)))
        (keys entries (rg/intr vector-length entries) '())))))
; The loop is inside the lambda, as in `for-each`, so a call of `ephemeron-table-for-each` is unfolded into the caller.
(define ephemeron-table-for-each
  (lambda (f t)
    (let ((entries (rg/intr ephemeron-table->vector t)))
      (let ((end (rg/intr vector-length entries)))
        (letrec ((each (lambda (at)
                          (if (rg/intr = at end)
                               (rg/intr void)
                               (let ((_ (f (rg/intr vector-ref entries at) (rg/intr vector-ref entries (rg/intr + at 1)))))
                                 (each (rg/intr + at 2)))))))
          (each 0))))))
