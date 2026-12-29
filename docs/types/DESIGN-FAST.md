# Ragwort Types: the Go-speed design (draft)

An alternative to [DESIGN.md](DESIGN.md). It keeps that document's base: opt-in modules, checking on `Core`, erased types, and annotated top-level functions. It changes how types are represented, how unknown types are found, and how plain tables are typed. The typed forms are those of [SYNTAX.md](SYNTAX.md), plus the ones introduced here.

**Goal:** check about as simply as Go does, and express at least 90% of the types that template-worker (tw) uses today. Nothing here is built or timed.

---

## 1. What tw uses

Counted on 2026-12-29 over the 274 `.luau` files of `~/template-worker/luau` (commit `240e819`), with a regex-based script. The counts cover type **declarations**, not function bodies.

| Result | Declarations | Share |
|---|---|---|
| Expressible directly | 841 | 88.0% |
| Expressible after a rewrite: `typeof(Prototype) & {...}` or `typeof(setmetatable(...))` becomes a struct with procedures | 62 | 6.5% |
| Expressible after a rewrite: `typeof(x.build(...))` becomes a named record | 45 | 4.7% |
| Not expressible | 8 | 0.8% |
| **Total** | **956** | |

"Directly" includes the declarations that use `any` (70 of the 956 do), which become `Any`.

What decided the design:

- **Record unions are tagged.** 21 of the 24 declared unions of records have a string tag (`type`, `op` or `kind`). Tagged unions are enough, so general unions of tables are left out.
- **Unions of string literals are common.** At least 60 declarations have one. They are strings, not symbols.
- **Advanced features are rare.** There are no uses of `keyof` or `index`, no overloaded function types, and one type function (`MakePartial`).
- **43 files turn checking off** with the comment "Does not type under new type solver yet". Most of them are builders.

---

## 2. Types

```text
T ::= Kinds                          -- a set of kinds: String, Bool, Int, (U String Int), Any, Never
    | Kinds with details             -- (List T), (Vector T), (Table K V), (-> (T ...) T), a record, a struct, ...
    | T?                             -- T or #nil
    | "a" | 'a | 3                   -- literals, only inside (OneOf ...) and as tags
    | α                              -- type parameter of an annotated declaration
```

A type is a bit set of kinds, plus **at most one detail for each kind**.

- `(U String Int)`, `T?` and "`Any` but not `String`" are operations on bits.
- `(U (List Int) String)` is allowed, since the two are different kinds.
- `(U (List Int) (List String))` is an error, since one kind would need two details. The same holds for two records: declare a tagged union.
- `Int`, `Float`, `Ratio` and `Complex` each have a bit in the checker, although the runtime has one `number` kind. `Number` is all four. `+` is a table from input bits to output bits.
- The detail of `External` is a set of host types, so `(U DateTime TimeDelta)` is allowed.

tw's largest value type fits, because in Ragwort each arm is a different kind:

```scheme
(define-type KhronosValue
  (U String Number Bool Nil DateTime TimeDelta TimeZone MemoryVfs
     (List KhronosValue)
     (Table String KhronosValue)))
```

A `define-type` may refer to itself only inside a container.

---

## 3. Plain tables

### Records

```scheme
(define-record User
  ([id UserId]
   [name String]
   [nick String?]))              ; may be absent or #nil

(define-record Member #:include User
  ([roles (List RoleId)]))
```

- A record describes an ordinary table with symbol keys. Declaring one emits no runtime code. A `struct` stays the choice for values that scripts create and that need a runtime identity.
- Records are nominal. `Member <: User` holds because of `#:include`, so subtyping walks the declared parents and never compares fields. `#:include` replaces tw's `Base & {...}`. Several records may be included if their fields do not clash.
- A table literal is checked against the expected record: `(the User {id i name "x"})`. A missing or unknown field is an error at that field.
- `(Partial User)` is the record with every field nullable. It is computed once per record. It replaces the one type function in tw.
- `[name String #:read]` rejects writes in typed code. It is not enforced at run time.

### Tagged unions

```scheme
(define-union RestoreSource #:tag type
  ("attachment" [url String] [filename String])
  ("kv"         [key String]))

(define (describe [s RestoreSource]) -> String
  (case s.type
    (("attachment") s.filename)
    (("kv") s.key)))             ; a missing case is an error
```

Tags are strings, symbols or integers. A test of the tag narrows the variable. Each case is its own type, named `RestoreSource:attachment`.

### String enums and IDs

```scheme
(define-type Punishment (OneOf "kick" "ban"))
(define-id UserId String)
(define-id GuildId String)
```

- `Punishment <: String`. A literal is checked for membership, so a typo is an error.
- `UserId <: String`, but a `String` or a `GuildId` is not a `UserId`. `(UserId s)` makes one and is erased.

---

## 4. Finding unknown types: holes

There are no constraint lists. An unknown type is a **hole**, and **the first use fills it**. A filled hole never changes. Holes never leave the enclosing top-level `define`.

```scheme
(define (names [users (List User)]) -> (List String)
  (let loop ((us users) (acc '()))        ; acc : (List ?a)
    (if (null? us)
        (reverse acc)                     ; ?a = String, from the return type
        (let ((u (car us)))
          (loop (cdr us) (cons (or u.nick u.name) acc))))))
```

A later use that does not fit is an error that names both places, as with `x := 1` followed by `x = "a"` in Go:

```text
list.rg:7:20: expected String, got Int
list.rg:5:10: the list holds String because of this use
```

Rules:

1. **The expected type goes first.** `(the (Vector Number) (vector 1 2))` fills the parameter with `Number` before it looks at the arguments.
2. **Arguments of one call are joined.** Without an expected type, `(vector 1 2.0)` is a `(Vector (U Int Float))`.
3. **Widening:** a hole is filled with `String` rather than the literal `"a"`, and with the enum or tagged union rather than one of its cases.
4. **`#nil` as an initial value** makes a nullable hole: `(let ((found #nil)) ...)` is `?a?`.
5. **An unannotated local function** is checked at its first call from outside its own body, which gives its parameter types. This covers named `let` and the loops that `match` generates. A function that is passed on before it is called takes the expected type, or needs annotations.
6. **Generic functions** are solved the same way: expected type, then ordinary arguments, then lambdas.

**Cost of this choice:** order matters. If the first use is an `Int` and a later one is a `Float`, the user must annotate the variable, where a real subtype solver would find `Number`. In return, every expression is visited once and no fixpoint is computed.

---

## 5. Narrowing

- `then` keeps the bits that the test allows, and `else` keeps the others. `string?`, `nil?`, `not`, `and`, `or` and plain truth tests all follow that one rule.
- `then` of a plain `(if x ...)` always removes `#nil` and `#none`. `else` leaves only the false values that the type contains.
- A test of a type parameter `α` narrows nothing, except that `α?` becomes `α` in `then`.
- `exact-integer?` narrows to `Int`. `integer?` does not, because `(integer? 2.0)` is `#t`.
- Enum predicates and the `variant-index` switch that `match` generates remove cases from the set of possible variants, for any number of variants.

**Fields narrow too**, since tw code tests `u.nick` directly:

```scheme
(if u.nick (string-length u.nick) 0)
```

The fact is about the path `u.nick`, where `u` is a local that is never assigned. Any call, table write or yield drops it. For a read-only field of a `struct`, the runtime prevents writes, so the fact survives. Otherwise bind the field with `let`.

---

## 6. Untyped and host data

| Form | Meaning | Cost |
|---|---|---|
| `(the T e)` | `e` must already be a `T` | none |
| `(assert-type T e)` | validates the whole value | O(size), charges fuel |
| `(assume-type T e)` | trusts the author, from `Any` only | none |

- Host functions carry signatures generated from their Rust types, by a derive or an attribute. Their results are trusted, so a Discord payload is not walked on every event.
- **The compiler never relies on these types.** Untyped code or a wrong `assume-type` can make a type wrong. The result is an ordinary runtime fault, exactly as in untyped code. This drops section 9 of DESIGN.md from the first version.

---

## 7. Coroutines

A function that yields says so:

```scheme
(define (ticker [n Int]) -> Void #:yields Int Bool     ; yields Int, is resumed with Bool
  (when (co/yield n) (ticker (+ n 1))))
```

- `co/yield` is checked against the enclosing function.
- Calling a function with `#:yields` is an error where the enclosing function does not have the same clause.
- `co/resume` returns `(U Y Ret)`, since it returns raw values today. A yield and a final return of the same kind but different details need an annotation of `Any`.

---

## 8. Why it stays fast

1. **Each expression is visited once.** A local function's body is checked once, at its first call.
2. **Types are interned.** Equality compares two IDs. Subtyping compares bits, then at most one detail for each kind. Results for pairs of details are cached.
3. **Records and unions are nominal.** No fields are compared, and recursive types need no special handling.
4. **Functions are independent.** After an edit inside a body, only that `define` is checked again. After a changed signature, its users are too.
5. **Modules export finished signatures.** An importing module never looks at another module's bodies, as with Go's export data.
6. **Overloads are chosen by the number of arguments**, never by type.

For untrusted source, the checker charges compile fuel per node and per new type, uses a work stack instead of recursion, and limits the size of one type. Interning keeps nested aliases such as `(define-type (D a) (Pair a a))` from growing exponentially in memory, and the cache does the same for time. Error messages shorten large types.

**Target:** at most 10% of the compile time of the same module. This number is a proposal.

---

## 9. What is left out

| Luau feature | Uses in tw | Instead |
|---|---|---|
| Unions of untagged records | 3 declared, and 3 builders with inline ones | an integer tag (Discord components have `type`), or `Any` |
| Type functions | 1 | `Partial` is built in |
| `typeof(expression)` | 45 for JSON results | name the record |
| Prototype objects with `self` | 62 types | a `struct` and ordinary procedures |
| Typed variadic returns | 1 | `Any` |
| Overloaded function types, `keyof`, `index` | 0 | none |

Also left out: inferred signatures for top-level functions, general intersections and negation, and higher-rank generics.

---

## 10. Changes to the compiler

- **`Core`** needs positions on `If`, `Let`, `Letrec`, `Set`, `Ref` and `Quote`. Only calls, intrinsics, lambdas and jumps have one today.
- **The expander** keeps the exhaustiveness check of `match`, and gains one for `case` on a tag or a `OneOf`.
- **New declarations:** `define-record`, `define-union`, `define-id` and `define-type`. They exist only for the checker.
- **Built-in signatures** live in one `.rgt` file, as SYNTAX.md describes.

## 11. Order of work

1. Signatures for the intrinsics and the prelude, and the kind sets. Run the checker over existing modules and report only certain errors, as warnings.
2. Positions in `Core`, annotations, holes and narrowing.
3. Records, tagged unions, `OneOf` and IDs. **Test:** port `objlimiter/types.luau`, `settings.luau` and the lockdown modes.
4. Generics, host signatures and `#:yields`.
5. Time it on the prelude and on large generated functions. Consider type-based optimization only after that.

## 12. Open questions

1. Is "the first use decides" acceptable, or should holes widen from `Int` to `Number` on their own?
2. Is `assume-type` wanted? DESIGN.md rules out unchecked casts. tw has about 325 `::` casts.
3. Records need symbol keys for `u.name`. Should the JSON decoder of the host always produce symbol keys for them?
