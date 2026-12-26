; scheme/parameter: parameters, as in R7RS. `(make-parameter value [convert])` returns a procedure that gives its value when it is
; called without arguments. `(parameterize ((parameter value) ...) body ...)` gives parameters other values while the body runs.
; `convert` is applied to the first value and to each value of a `parameterize`.
;
; Each parameter has an inherited mark key of its own, and `parameterize` sets a mark for it. So the values follow the
; continuation, also if one is captured and used again, and a coroutine keeps the values in effect where it was made.

(provide make-parameter parameterize)

; `parameterize` calls a parameter with `%request` and a value. The parameter returns its key and the converted value.
(define %request (rg/intr string->uninterned-symbol "parameterize"))
(struct %setting (key value))

(define make-parameter
  (letrec ((make (lambda (value convert)
                    (let ((key (rg/intr make-inherited-mark-key 'parameter)))
                      (case-lambda
                        (() (rg/intr mark-value key value))
                        ((request x)
                         (if (rg/intr eq? request %request)
                              (%setting key (convert x))
                              (rg/intr wrong-type 'parameter request))))))))
    (case-lambda
      ((value) (make value (lambda (x) x)))
      ((value convert) (make (convert value) convert)))))

(define %setting-of
  (lambda (parameter x)
    (let ((setting (parameter %request x)))
      (if (%setting? setting)
           setting
           (rg/intr wrong-type 'parameterize parameter)))))

; Converts all values before any of them is in effect.
(define-syntax parameterize
  (syntax-rules ()
    ((_ ((parameter value) ...) body0 body ...)
     (%convert ((parameter value) ...) () body0 body ...))))

(define-syntax %convert
  (syntax-rules ()
    ((_ () ((setting parameter value) ...) body ...)
     (let ((setting (%setting-of parameter value)) ...)
       (%set (setting ...) body ...)))
    ((_ ((parameter value) rest ...) (done ...) body ...)
     (%convert (rest ...) (done ... (setting parameter value)) body ...))))

(define-syntax %set
  (syntax-rules ()
    ((_ () body ...) (let () body ...))
    ((_ (setting rest ...) body ...)
     (with-continuation-mark (%setting-key setting) (%setting-value setting) (%set (rest ...) body ...)))))
