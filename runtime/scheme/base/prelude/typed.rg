; scheme/typed: the syntax of typed code, and the tests that typed code uses to find out what an `Any` is.
;
;   (struct: Point ([x Int] [y Int #:mutable]))
;   (define: (scale [p Point] [by Int]) -> Int
;     (let (([z Int] (* p.x by))) (the Int z)))
;   (define-values: ([q Int] [r Int]) (floor/ 7 2))
;   (enum: Shape (Circle [r Float]) (Rect [w Float] [h Float]) Empty)
;
; Each form expands to the same code without types, with the types in properties (`#^(type T)`). Nothing here checks a type: the type checker is a
; program of its own, and the runtime must not rely on a type. `T?` is short for `(? T)`, which is what the properties have.
;
; In a `lambda`, `[name x]` is also how a parameter with a default is written. It is a parameter with a type if `x` is written as a type:
; its first name starts with a capital letter, or is one of `->`, `case->`, `forall` and `?`.

(provide (all-var-defined-out) define: define-values: struct: enum: the typed-lambda)
(provide (rename-out (%lambda lambda) (%case-lambda case-lambda) (%let let) (%let* let*) (%letrec letrec) (%letrec* letrec*)))

; Whether `x` is an exact integer. `integer?` is true for `2.0` too.
(define int? (lambda (x) (rg/intr exact-integer? x)))
; Whether `x` is a floating-point number. `inexact?` takes only numbers, and a complex number is no `Float`.
(define float? (lambda (x) (if (rg/intr real? x) (rg/intr inexact? x) #f)))

; Whether the syntax `form` is written as a type.
(define-for-syntax (type? form)
  (if (rg/intr identifier? form)
      (let ((name (rg/intr syntax->datum form)))
        (let ((text (rg/intr symbol->string name)))
          (if (if (rg/intr = (rg/intr string-length text) 0) #f (rg/intr char-upper-case? (rg/intr string-ref text 0)))
              #t
              (if (rg/intr memq name '(-> case-> forall ?)) #t #f))))
      (syntax-case form ()
        ((head . _) (rg/intr identifier? #'head) (type? #'head))
        (_ #f))))

; Whether the list `form` has properties of its own. These macros take lists apart, which would lose them. So they leave such a list as it is, and the form that they make says that the property
; is misplaced.
(define-for-syntax (has-properties? form)
  (if (rg/intr syntax? form) (if (rg/intr identifier? form) #f (rg/intr pair? (rg/intr syntax-property form #f))) #f))

; Whether `name` is a name and `form` is written as a type.
(define-for-syntax (typed? name form) (if (rg/intr identifier? name) (type? form) #f))

; Returns the type `form` with `(? T)` for each `T?` in it.
(define-for-syntax (plain form)
  (if (rg/intr identifier? form)
      (let ((text (rg/intr symbol->string (rg/intr syntax->datum form))))
        (if (rg/intr string-suffix? text "?")
            (let ((end (rg/intr - (rg/intr string-length text) 1)))
              (if (rg/intr < 0 end)
                  #`(? #,(plain (rg/intr datum->syntax form (rg/intr string->symbol (rg/intr substring text 0 end)))))
                  form))
            form))
      (syntax-case form ()
        ((first . rest) (rg/intr cons (plain #'first) (plain #'rest)))
        (_ form))))

; Returns `(name type)` or `(name type default)` with the type as a property on the name, and any other form as it is.
(define-for-syntax (target form)
  (syntax-case form ()
    (_ (has-properties? form) form)
    ((name ty) (typed? #'name #'ty) #`#^(type #,(plain #'ty)) name)
    ((name ty default) (typed? #'name #'ty) #`(#^(type #,(plain #'ty)) name default))
    (_ form)))

; Returns the pair of the formals of a `lambda` with the types as properties, and the list of the types. The list is #f if a parameter has no type or has a
; default, or if there is a rest parameter.
(define-for-syntax (typed-parameters formals)
  (syntax-case formals ()
    (_ (has-properties? formals) (rg/intr cons formals #f))
    ((first . rest)
     (let ((others (typed-parameters #'rest)))
       (syntax-case #'first ()
         ((name ty) (if (has-properties? #'first) #f (typed? #'name #'ty))
          (let ((type (plain #'ty)))
            (rg/intr cons (rg/intr cons #`#^(type #,type) name (rg/intr car others)) (if (rg/intr cdr others) (rg/intr cons type (rg/intr cdr others)) #f))))
         (_ (rg/intr cons (rg/intr cons (target #'first) (rg/intr car others)) #f)))))
    (() (rg/intr cons formals '()))
    (_ (rg/intr cons formals #f))))

(define-for-syntax (parameters formals) (rg/intr car (typed-parameters formals)))

; Returns the body of a `lambda`, which can start with `-> type`, with the type as a property.
(define-for-syntax (result body)
  (syntax-case body (->)
    ((-> ty first . rest) #`(#^(type #,(plain #'ty)) (let () first . rest)))
    (_ body)))

; Returns the bindings of a `let` form with the types as properties.
(define-for-syntax (bindings binds)
  (syntax-case binds ()
    (_ (has-properties? binds) binds)
    ((bind . rest) (has-properties? #'bind) (rg/intr cons #'bind (bindings #'rest)))
    (((name value) . rest) (rg/intr cons #`(#,(target #'name) value) (bindings #'rest)))
    (_ binds)))

; Returns the definition of `target` as the procedure with `formals` and `body`. `target` is a name, or `(target . formals)` for a procedure
; that returns a procedure.
(define-for-syntax (definition target formals body)
  (let* ((typed (typed-parameters formals)) (types (rg/intr cdr typed)) (value #`(lambda #,(rg/intr car typed) . #,(result body))))
    (syntax-case target ()
      ((inner . outer) (definition #'inner #'outer #`(#,value)))
      (_ (syntax-case body (->)
           ((-> ty first . rest)
            (if types
                #`(define #^(typed) #^(type (-> #,types #,(plain #'ty))) #,target #,value)
                #`(define #^(typed) #,target #,value)))
           (_ #`(define #^(typed) #,target #,value)))))))

(define-syntax define:
  (lambda (form)
    (syntax-case form ()
      ((_ head . _) (has-properties? #'head) #'(define head #f))
      ((_ name value) (rg/intr identifier? #'name) #'(define #^(typed) name value))
      ((_ name ty value) (rg/intr identifier? #'name) #`(define #^(typed) #^(type #,(plain #'ty)) name value))
      ((_ (name ty) value) (typed? #'name #'ty) #`(define #^(typed) #^(type #,(plain #'ty)) name value))
      ((_ (name . formals) first . rest) (definition #'name #'formals #'(first . rest))))))

; Returns a name of a `define-values` as that of a definition with types, and `(name type)` with the type as a property.
(define-for-syntax (defined-name form)
  (syntax-case form ()
    (_ (rg/intr identifier? form) #`#^(typed) #,form)
    (_ (has-properties? form) form)
    ((name ty) (typed? #'name #'ty) #`#^(typed) #^(type #,(plain #'ty)) name)
    (_ form)))

; Returns the formals of a `define-values`, with each name as that function returns it.
(define-for-syntax (defined formals)
  (syntax-case formals ()
    (_ (rg/intr identifier? formals) #`#^(typed) #,formals)
    (_ (has-properties? formals) formals)
    ((first . rest) (rg/intr cons (defined-name #'first) (defined #'rest)))
    (_ formals)))

; `(define-values: ([name type] ...) producer)`. As in a `lambda`, `. #^(type T) name` gets the list of the other values, each of the type `T`.
(define-syntax define-values:
  (lambda (form)
    (syntax-case form ()
      ((_ formals producer) #`(define-values #,(defined #'formals) producer)))))

(define-syntax typed-lambda
  (lambda (form)
    (syntax-case form ()
      ((_ formals first . rest) #`#^(typed) (lambda #,(parameters #'formals) . #,(result #'(first . rest)))))))

(define-syntax the
  (lambda (form)
    (syntax-case form ()
      ((_ ty value) #`#^(type #,(plain #'ty)) value))))

; Returns the field of a `struct` without its type. `struct` refuses what is not a field. A field without a type is a name there, so it is refused here.
(define-for-syntax (field form)
  (syntax-case form ()
    (_ (has-properties? form) form)
    ((name ty) (rg/intr identifier? #'name) #'name)
    ((name ty option) (rg/intr keyword? (rg/intr syntax-e #'option)) #'(name option))
    (_ (if (rg/intr identifier? form) #f #t) form)))

; Returns the field `(name type)` or `(name type #:mutable)` as the property on the type's name has it.
(define-for-syntax (field-property form)
  (syntax-case form ()
    ((name ty . option) #`(name #,(plain #'ty) . option))
    (_ form)))

(define-for-syntax (each function forms)
  (syntax-case forms ()
    (() '())
    ((first . rest) (rg/intr cons (function #'first) (each function #'rest)))))

(define-syntax struct:
  (lambda (form)
    (syntax-case form ()
      ((_ name specs) (has-properties? #'specs) #'(struct name specs))
      ((_ name specs) #`(struct #^(fields #,(each field-property #'specs)) name #,(each field #'specs))))))

; Returns the parts of an `enum` for those of an `enum:`. The name of each variant gets the types of its fields as the property `fields`, as a `struct` has it. What
; comes after the first keyword is an option.
(define-for-syntax (variants forms)
  (syntax-case forms ()
    ((first . rest) (rg/intr keyword? (rg/intr syntax-e #'first)) forms)
    ((first . rest) (has-properties? #'first) (rg/intr cons #'first (variants #'rest)))
    (((name . specs) . rest)
     (rg/intr cons #`(#^(fields #,(each field-property #'specs)) name . #,(each field #'specs)) (variants #'rest)))
    ((name . rest) (rg/intr identifier? #'name) (rg/intr cons #`#^(fields ()) name (variants #'rest)))
    (_ forms)))

(define-syntax enum:
  (lambda (form)
    (syntax-case form ()
      ((_ name . parts) #`(enum name . #,(variants #'parts))))))

(define-syntax %lambda
  (lambda (form)
    (syntax-case form ()
      ((_ formals first . rest) #`(lambda #,(parameters #'formals) . #,(result #'(first . rest)))))))

(define-for-syntax (clause form)
  (syntax-case form ()
    ((formals first . rest) #`(#,(parameters #'formals) . #,(result #'(first . rest))))))

(define-syntax %case-lambda
  (lambda (form)
    (syntax-case form ()
      ((_ . clauses) #`(case-lambda . #,(each clause #'clauses))))))

(define-syntax %let
  (lambda (form)
    (syntax-case form ()
      ((_ name binds . body) (rg/intr identifier? #'name) #`(let name #,(bindings #'binds) . body))
      ((_ binds . body) #`(let #,(bindings #'binds) . body)))))

(define-syntax %let*
  (lambda (form) (syntax-case form () ((_ binds . body) #`(let* #,(bindings #'binds) . body)))))

(define-syntax %letrec
  (lambda (form) (syntax-case form () ((_ binds . body) #`(letrec #,(bindings #'binds) . body)))))

(define-syntax %letrec*
  (lambda (form) (syntax-case form () ((_ binds . body) #`(letrec* #,(bindings #'binds) . body)))))
