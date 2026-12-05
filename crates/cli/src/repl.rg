(provide display write newline)
(define display (lambda (v) (rg/host display v)))
(define write (lambda (v) (rg/host write v)))
(define newline (lambda () (rg/host newline)))
