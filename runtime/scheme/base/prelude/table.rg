; scheme/table: tables. Most procedures wrap an intrinsic of the VM. A helper procedure is bound with
; letrec around the procedure that uses it, so it is created once and the library does not export it.

(provide (all-var-defined-out) let/tbl)

; Tables: maps that keep their entries in the order they were added. A string, a number, a symbol,
; a character or a boolean is a key by its value. Anything else is a key by identity. For a key
; the table does not have, `table-ref` gives its third argument, or #nil without one. Without one, it is an error if the table is strict.
(define table? (lambda (x) (rg/intr table? x)))
(define make-table
  (case-lambda
    (() (rg/intr make-table))
    ((room) (rg/intr make-table room))))
(define table (lambda entries (rg/intr/apply table entries)))
(define table-ref
  (case-lambda
    ((t key) (rg/intr table-ref t key))
    ((t key default) (rg/intr table-ref t key default))))
(define table-set! (lambda (t key value) (rg/intr table-set! t key value)))
(define table-delete! (lambda (t key) (rg/intr table-delete! t key)))
(define table-has? (lambda (t key) (rg/intr table-has? t key)))
(define table-length (lambda (t) (rg/intr table-length t)))
(define table-clear! (lambda (t) (rg/intr table-clear! t)))
; `(table-freeze! t)` makes the whole table read-only, and `(table-freeze! t key ...)` only these keys.
(define table-freeze!
  (case-lambda
    ((t) (rg/intr table-freeze! t))
    ((t key) (rg/intr table-freeze-keys! t key))
    ((t first second) (rg/intr table-freeze-keys! t first second))
    ((t . keys) (rg/intr/apply table-freeze-keys! t keys))))
(define table-frozen?
  (case-lambda
    ((t) (rg/intr table-frozen? t))
    ((t key) (rg/intr table-key-frozen? t key))))
; No key can be added to a sealed table or deleted from it. Reading a key that a strict table lacks is an error, also with a dot.
(define table-seal! (lambda (t) (rg/intr table-seal! t)))
(define table-sealed? (lambda (t) (rg/intr table-sealed? t)))
(define table-strict! (lambda (t) (rg/intr table-strict! t)))
(define table-strict? (lambda (t) (rg/intr table-strict? t)))
; Table types. `define-table-type` is the usual way to make one. `(make-table-type name fields mutable [meta])` makes one at run time: `fields` and
; `mutable` are lists of symbols, and `mutable` holds the fields that can change. `(make-typed-table type value ...)` takes a value for each field.
(define make-table-type
  (case-lambda
    ((name fields mutable) (rg/intr make-table-type name fields mutable))
    ((name fields mutable meta) (rg/intr make-table-type name fields mutable meta))))
(define table-type? (lambda (v) (rg/intr table-type? v)))
(define make-typed-table (lambda (type . values) (rg/intr/apply make-typed-table type values)))
(define table-of-type? (lambda (v type) (rg/intr table-of-type? v type)))
; Returns the position of the variant of `v` in the enum `type`, counted from 0 in the order of the `enum` form, or `#f` if `v` is not of that enum.
(define variant-index (lambda (v type) (rg/intr variant-index v type)))
(define table->vector (lambda (t) (rg/intr table->vector t)))
(define table-copy (lambda (t) (rg/intr table-copy t)))
(define table-meta (lambda (t) (rg/intr table-meta t)))
(define table-set-meta! (lambda (t meta) (rg/intr table-set-meta! t meta)))
; Returns the value of `key` in the meta table of `t`, or `default` if `t` has no meta table or that lacks the key. It does not look into the meta table of
; the meta table. A constant key is looked up as fast as in `table-ref`.
(define table-meta-ref
  (case-lambda
    ((t key)
     (let ((meta (rg/intr table-meta t)))
       (if meta (rg/intr table-ref meta key) #nil)))
    ((t key default)
     (let ((meta (rg/intr table-meta t)))
       (if meta (rg/intr table-ref meta key default) default)))))
(define table-update!
  (lambda (t key f [default #f])
    (rg/intr table-set! t key (f (rg/intr table-ref t key default)))))

; The procedures below read the table once, with `table->vector`, and work from that vector. So
; they visit the entries the table had when they were called, whatever is done to it meanwhile.
(define table-keys
  (letrec ((keys (lambda (entries at acc)
                    (if (rg/intr = at 0)
                         acc
                         (keys entries (rg/intr - at 2) (rg/intr cons (rg/intr vector-ref entries (rg/intr - at 2)) acc))))))
    (lambda (t)
      (let ((entries (rg/intr table->vector t)))
        (keys entries (rg/intr vector-length entries) '())))))
(define table-values
  (letrec ((values (lambda (entries at acc)
                      (if (rg/intr = at 0)
                           acc
                           (values entries (rg/intr - at 2) (rg/intr cons (rg/intr vector-ref entries (rg/intr - at 1)) acc))))))
    (lambda (t)
      (let ((entries (rg/intr table->vector t)))
        (values entries (rg/intr vector-length entries) '())))))
(define table->list
  (letrec ((pairs (lambda (entries at acc)
                     (if (rg/intr = at 0)
                          acc
                          (pairs entries (rg/intr - at 2)
                                (rg/intr cons (rg/intr cons (rg/intr vector-ref entries (rg/intr - at 2)) (rg/intr vector-ref entries (rg/intr - at 1))) acc))))))
    (lambda (t)
      (let ((entries (rg/intr table->vector t)))
        (pairs entries (rg/intr vector-length entries) '())))))
(define list->table
  (letrec ((fill (lambda (t entries)
                    (if (rg/intr null? entries)
                         t
                         (let ((_ (rg/intr table-set! t (rg/intr car (rg/intr car entries)) (rg/intr cdr (rg/intr car entries)))))
                           (fill t (rg/intr cdr entries)))))))
    (lambda (entries) (fill (rg/intr make-table) entries))))
; The loop is inside the lambda, as in `for-each`, so a call of `table-for-each` is unfolded into the caller.
(define table-for-each
  (lambda (f t)
    (let ((entries (rg/intr table->vector t)))
      (let ((end (rg/intr vector-length entries)))
        (letrec ((each (lambda (at)
                          (if (rg/intr = at end)
                               (rg/intr void)
                               (let ((_ (f (rg/intr vector-ref entries at) (rg/intr vector-ref entries (rg/intr + at 1)))))
                                 (each (rg/intr + at 2)))))))
          (each 0))))))

; `(let/tbl [binding ...] table body ...)` evaluates `table` once, then runs the body with each binding bound to a value read
; from it, all at once as `let` binds them. A binding is `name`, which reads the key `'name`, `(name key)`, which reads `key`, or
; `(name key default)`. A key that the table lacks gives `default`, or #nil without one, as `table-ref` does.

; Returns each of `bindings` as `(name key)` or `(name key default)`.
(define-for-syntax (table-bindings bindings)
  (syntax-case bindings ()
    (() '())
    (((name key default) . rest) (rg/intr cons #'(name key default) (table-bindings #'rest)))
    (((name key) . rest) (rg/intr cons #'(name key) (table-bindings #'rest)))
    ((name . rest) (rg/intr identifier? #'name) (rg/intr cons #'(name 'name) (table-bindings #'rest)))))

(define-syntax let/tbl
  (lambda (stx)
    (syntax-case stx ()
      ((_ (binding ...) table body0 body ...)
       (syntax-case (table-bindings #'(binding ...)) ()
         (((name key default ...) ...)
          #'(let ((t table))
              (let ((name (table-ref t key default ...)) ...) body0 body ...))))))))
