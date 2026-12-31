# Ragwort S-Expr Type Language & Typed Forms

Companion to the [Ragwort Type System Design](DESIGN.md).

This document defines a **single, unified s-expression type language** shared across:
1. **Built-in & prelude signatures** (checked and loaded via declarative `.rgt` / `(declare ...)` files instead of hand-coding hundreds of Rust `Ty` structs).
2. **Host API signatures** (embedder host libraries declared in the exact same s-expr grammar).
3. **User code** (via explicit typed forms like `typed-lambda`, `define:`, `let:`, `the`, `assert-type`, `struct:`, and `enum:`).

---

## 1. The S-Expr Type Grammar (`TypeExpr`)

Every type — whether in a prelude declaration, a host interface, or a user's `typed-lambda` — is parsed by **one small s-expr parser**:

```scheme
;; Primitives
Number | Int | Float | Bool | String | Char | Symbol | Keyword
Bytes | Void | Nil | None | Null | Error | TableType
StringCursor | StringBuilder | StringBuffer | External | Syntax
Any | Never

;; Nullability (T or #nil)
(Maybe T)              ;; canonical s-expr form
T?                     ;; optional reader/parser shorthand for (Maybe T)

;; Built-in parameterized containers
(List T)
(Pair A B)
(Vector T)             ;; mutable (invariant)
(FrozenVector T)       ;; immutable (covariant)
(Box T)                ;; mutable (invariant)
(Table K V)            ;; mutable (invariant)
(FrozenTable K V)      ;; immutable (covariant in V)
(Weak T)
(EphemeronTable K V)   ;; invariant
(Coro Y R Ret)

;; Nominal user types (and generic instantiations)
Point
Shape
Shape:Circle
(Result Int String)

;; Multiple return values (n != 1)
(Values T1 T2 ...)

;; Procedures
(-> (P1 P2 ...) Ret)
(-> (P1 ... #:opt O1 ... #:rest R) Ret)

;; Arity-dispatched procedures (for `case-lambda` & optional-arg stdlib ops)
;; Dispatched strictly by argument COUNT — never ad-hoc type overloading!
(case->
  ((P1 ...) -> R1)
  ((P1 ... P2 ...) -> R2))

;; Rank-1 polymorphic procedures (only at top level of a binding or `declare`)
(forall (a b ...) Type)
```

### Why s-exprs only (no special infix punctuation required)
- Zero lexer/reader changes needed (even `T?` is already a valid Scheme identifier token!).
- Macros can generate, inspect, and transform type expressions with ordinary `syntax-rules` / `quasiquote`.
- Built-in prelude signatures, module `.cmi` type interfaces, host definitions, and user annotations all share **one parser and one pretty-printer**.

---

## 2. Core Typed Forms (What Macros Expand Into)

The expander and `Core` AST only need **five** tiny typed forms — everything else is macro sugar on top:

### 1. `typed-lambda` (the primitive typed procedure form)
```scheme
;; Plain monomorphic procedure
(typed-lambda ([x Int] [y Int]) -> Int
  (+ x y))

;; Return type may be omitted (synthesized from body)
(typed-lambda ([x Int])
  (+ x 1))

;; Generic procedure
(typed-lambda (forall (a b)) ([f (-> (a) b)] [xs (List a)]) -> (List b)
  ...)

;; Multi-clause arity-dispatched typed-case-lambda
(typed-case-lambda
  (([x Int]) -> Int (+ x 1))
  (([x Int] [step Int]) -> Int (+ x step)))
```
- **Why a dedicated `typed-lambda` form:**
  - Keeps untyped `lambda` 100% untouched (zero ambiguity, seamless gradual migration, macros know immediately whether a lambda is typed).
  - After type checking succeeds, `Core::TypedLambda` erases directly to ordinary `L0` `Lambda` with **zero runtime difference**.

### 2. `the` (static type check / expected type push)
```scheme
(the (List Int) '())
(the Any 42)
```
- Checks `expr ⇐ Type` at compile time and erases completely to `expr`.

### 3. `assert-type` (checked runtime narrowing from `Any` or `T?`)
```scheme
(assert-type String some-any-val)
(assert-type Point raw-table)
```
- Static type is `Type`.
- Lowers to a runtime predicate check `(let ((v expr)) (if (pred v) v (raise-wrong-type ...)))` — never an unchecked cast!

### 4. `inst` (explicit generic type instantiation)
```scheme
(inst map Int String)
((inst make-table Symbol Int))
```
- Instantiates a `(forall (a ...) T)` expression explicitly when type arguments cannot be inferred from call operands (e.g., empty containers or passing a generic function as a value). Erases completely after checking.

### 5. `declare` & `declare-predicate` (external / built-in / host signatures)
```scheme
;; Give a static type to an intrinsic, prelude binding, untyped import, or host fn
(declare string-length (-> (String) Int))
(declare map (forall (a b) (-> ((-> (a) b) (List a)) (List b))))
(declare table-ref
  (forall (k v)
    (case->
      ((Table k v) k -> (Maybe v))
      ((Table k v) k v -> v))))

;; Register a predicate for occurrence narrowing (Section 6 of DESIGN.md)
(declare-predicate string? String)
(declare-predicate integer? Int)
(declare-predicate flonum? Float)
(declare-predicate nil? Nil)
```
- Produces **no runtime code** — populates `TypeEnv` directly!

---

## 3. Ergonomic User Sugar (Macros Expanding to Core Typed Forms)

User code rarely needs to write `typed-lambda` directly — tiny built-in macros expand cleanly into the 5 core forms above:

```scheme
;; Typed function definition -> (define add (typed-lambda ([x Int] [y Int]) -> Int ...))
(define: (add [x Int] [y Int]) -> Int
  (+ x y))

;; Generic function definition -> (define id (typed-lambda (forall (a)) ([x a]) -> a x))
(define: (id (forall (a)) [x a]) -> a
  x)

;; Typed value binding -> (define pi (the Float 3.14159))
(define: pi Float 3.14159)

;; Typed local let -> (let ((m (the (Table Symbol Int) (make-table))) ...) ...)
(let: ([m (Table Symbol Int) (make-table)]
       [found (Maybe String) #nil])
  ...)

;; Type alias (compile-time only, expands during type resolution)
(define-type UserId Int)
(define-type (Lookup v) (Table Symbol v))

;; Typed nominal table types & all three enum flavors
(struct: Point
  ([x Number]
   [y Number #:mutable]))

;; 1. Nominal table-type enum (discriminant = TableType / Shape)
(enum: (Result t e)
  (Ok [value t])
  (Err [error e]))

(enum: Shape
  (Circle [radius Number])
  (Rect [w Number] [h Number])
  Empty)

;; 2. Fieldless symbol enum (runtime values = plain symbols, CoStatus <: Symbol)
(enum: CoStatus #:symbols
  pending running suspended dead error waiting)

;; 3. Table-based symbol-discriminated enum (plain tables keyed by 'type)
(enum: Event #:tag 'type
  (message [id Int] [text String])
  (ping    [seq Int])
  (close   [code Int] [reason String]))
```

*(Inside a `#:typed` module, standard `define`, `let`, `struct`, `enum` can also accept the exact same annotations directly, while `define:` / `typed-lambda` work anywhere!)*

---

## 4. Using the Same DSL for Built-Ins, Prelude & Host Libraries

Because `(declare ...)` uses the exact same s-expr grammar, **every external boundary** shares one format:

### A. Built-in Intrinsics & Prelude (`prelude/types.rgt`)
Instead of maintaining thousands of lines of Rust builder code in `env.rs`, ship one declarative s-expr file embedded with `include_str!`:

```scheme
;; Arithmetic (plus the special 3-case +, -, * rule for Int/Float/Number)
(declare /         (-> (Number Number) Number))
(declare quotient  (-> (Int Int) Int))
(declare remainder (-> (Int Int) Int))
(declare <         (-> (Number Number) Bool))
(declare abs       (-> (Number) Number))
(declare sqrt      (-> (Number) Number))

;; Lists & pairs
(declare cons   (forall (a b) (-> (a b) (Pair a b))))
(declare car    (forall (a b) (-> ((Pair a b)) a)))
(declare cdr    (forall (a b) (-> ((Pair a b)) b)))
(declare length (forall (a)   (-> ((List a)) Int)))
(declare map    (forall (a b) (-> ((-> (a) b) (List a)) (List b))))
(declare filter (forall (a)   (-> ((-> (a) Bool) (List a)) (List a))))

;; Vectors & boxes
(declare make-vector (forall (a) (-> (Int a) (Vector a))))
(declare vector-ref  (forall (a) (-> ((Vector a) Int) a)))
(declare vector-set! (forall (a) (-> ((Vector a) Int a) Void)))
(declare box         (forall (a) (-> (a) (Box a))))
(declare unbox       (forall (a) (-> ((Box a)) a)))
(declare set-box!    (forall (a) (-> ((Box a) a) Void)))

;; Tables
(declare make-table  (forall (k v) (-> () (Table k v))))
(declare table-set!  (forall (k v) (-> ((Table k v) k v) Void)))
(declare table-has?  (forall (k v) (-> ((Table k v) k) Bool)))
(declare table-ref
  (forall (k v)
    (case->
      ((Table k v) k -> (Maybe v))
      ((Table k v) k v -> v))))
(declare table-freeze! (forall (k v) (-> ((Table k v)) (FrozenTable k v))))

;; Coroutines
(declare make-coroutine (forall (y r ret) (-> ((-> () ret)) (Coro y r ret))))
(declare co/yield       (forall (y r)     (-> (y) r)))
```

### B. Host Functions (`HostDef`)
A Rust embedder can attach a single optional s-expr string to any `HostDef`:

```rust
HostDef {
    name: "http-get",
    arity: ExpectedArity::Exactly(1),
    signature: Some("(-> (String) (Result String String))"),
    ..
}
```
The type checker parses that string through the **exact same `TypeExpr` parser** when seeding `TypeEnv` — so host APIs automatically participate in static type checking and LSP hover/completion!

---

## 5. `Core` Representation & Erasure

Only minimal additions to `runtime/compiler/src/front/mod.rs` (`Core`):

```rust
pub enum Core<'gc> {
    // ...existing variants...
    TypedLambda(TypedLambda<'gc>),          // params + optional TypeExprs + return TypeExpr + forall vars
    TypedCaseLambda(TypedCaseLambda<'gc>),  // arity-dispatched typed clauses
    Ann(TypeExpr, Box<Core<'gc>>, Option<SyntaxSpan>),
    AssertType(TypeExpr, Box<Core<'gc>>, Option<SyntaxSpan>),
    Inst(Box<Core<'gc>>, Vec<TypeExpr>, Option<SyntaxSpan>),
}
```

Once the type checker finishes on `Core`:
- `TypedLambda` → lowered identically to `Lambda` (zero overhead!)
- `TypedCaseLambda` → lowered identically to `CaseLambda`
- `Ann` / `Inst` → unwrapped directly to the inner `Core` expression
- `AssertType` → lowered to a single runtime predicate check + `wrong-type` raise
- `declare` / `declare-predicate` / `define-type` → consumed during checking, emit nothing to `L0`!
