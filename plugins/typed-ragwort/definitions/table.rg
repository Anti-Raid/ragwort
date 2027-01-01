; Tables with keys and values of one type each. A `struct:` is a table too, but its fields have types of their own, which the language itself knows. It is no subtype of these:
; a value that is known as a `Record` can have more fields than the type shows, so looking up any key could give a value of another type.

(opaque: (Table [k #:mutable] [v #:mutable]))
; A table that nobody can change.
(opaque: (FrozenTable k v))
; Any table, for code that only reads it. Others can still change it, so it never becomes an `Any`: untyped code could write to it there.
(opaque: (ReadTable k v) #:view)
(subtype: (table-as-read [k v] [t (Table k v)]) (ReadTable k v))
(subtype: (frozen-table-as-read [k v] [t (FrozenTable k v)]) (ReadTable k v))
; Two frozen ones stay frozen, since a `ReadTable` cannot go to untyped code.
(common-type: (Table Any Any))
(common-type: (FrozenTable Any Any))
(common-type: [k v] (ReadTable k v))
(common-type: (ReadTable Any Any))

(library scheme/table)
(total: (table?/table [k v] [t (ReadTable k v)]) -> Bool #t)
; A table in an `Any` can have fields that cannot change, or only some keys. Anything else is then an error when the program runs.
(test: table?/any (Table Any Any))
(overload: table? table?/table table?/any)
(primitive: make-table (forall (k v) (-> () (Table k v))))
(primitive: table (forall (k v) (-> (#:rest k v) (Table k v))))

; Without a default, a key that is not there gives `#nil`.
(primitive: table-ref/table (forall (k v) (-> ((ReadTable k v) k) (Nullable v))))
(primitive: table-ref/default (forall (k v) (-> ((ReadTable k v) k v) v)))
; Untyped code can do the same with such a value.
(primitive: table-ref/any (-> (Any Any) Any))
(primitive: table-ref/any-default (-> (Any Any Any) Any))
(overload: table-ref table-ref/table table-ref/default #:any table-ref/any table-ref/any-default #:else "`table-ref` cannot read `{1}` like this")
(primitive: table-set!/table (forall (k v) (-> ((Table k v) k v) Void)))
(primitive: table-set!/any (-> (Any Any Any) Void))
(overload: table-set! table-set!/table #:any table-set!/any)
(primitive: table-delete!/table (forall (k v) (-> ((Table k v) k) Bool)))
(primitive: table-delete!/any (-> (Any Any) Bool))
(overload: table-delete! table-delete!/table #:any table-delete!/any)
(primitive: table-has?/table (forall (k v) (-> ((ReadTable k v) k) Bool)))
(primitive: table-has?/any (-> (Any Any) Bool))
(overload: table-has? table-has?/table #:any table-has?/any)
(primitive: table-length (forall (k v) (-> ((ReadTable k v)) Int)))
(primitive: table-clear! (forall (k v) (-> ((Table k v)) Void)))
; This changes the table itself. Code that still has it as a `Table` gets an error when it writes.
(primitive: table-freeze! (forall (k v) (-> ((Table k v)) (FrozenTable k v))))
(primitive: table-seal! (forall (k v) (-> ((Table k v)) (Table k v))))
(primitive: table-strict! (forall (k v) (-> ((Table k v)) (Table k v))))
(primitive: table-copy (forall (k v) (-> ((ReadTable k v)) (Table k v))))
(primitive: table-update! (forall (k v) (-> ((Table k v) k (-> (v) v) v) Void)))
(primitive: table-keys (forall (k v) (-> ((ReadTable k v)) (List k))))
(primitive: table-values (forall (k v) (-> ((ReadTable k v)) (List v))))
(primitive: table->list (forall (k v) (-> ((ReadTable k v)) (List (Pair k v)))))
(primitive: list->table (forall (k v) (-> ((List (Pair k v))) (Table k v))))
(primitive: table-for-each (forall (k v a) (-> ((-> (k v) a) (ReadTable k v)) Void)))

; It does not check the types of the fields.
(refuse: make-typed-table "`make-typed-table` is only for untyped code: call the constructor of the type")
(primitive: table-frozen? (forall (a) (-> (a #:opt Any) Bool)))
(primitive: table-sealed? (forall (a) (-> (a) Bool)))
(primitive: table-strict? (forall (a) (-> (a) Bool)))
(test: table-type? TableType)
(untyped: make-table-type table-of-type? variant-index table->vector table-meta table-set-meta! table-meta-ref)
