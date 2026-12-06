(provide display write newline)
(define display (lambda (v) (rg/intr display v)))
(define write (lambda (v) (rg/intr write v)))
(define newline (lambda () (rg/intr newline)))
