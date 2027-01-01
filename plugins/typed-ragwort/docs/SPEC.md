# Ragwort Compiler-Enforced Type System Specification

Companion to **[Examples & Walkthrough](EXAMPLES.md)**.

This document specifies Ragwort's **opt-in-per-`define:` compiler-enforced static type system**: a fast, linear-time bidirectional checker with rank-1 generics, first-class OCaml 5-style typed-payload algebraic effects (`(Effect Req Res)`), and `AnySafe(T)` soundness guards at every typed ↔ untyped boundary.

Plain `(define ...)` remains 100% backwards-compatible untyped Scheme with zero module headers, while `(define: ...)`, from the library `scheme/typed`, opts in to strict checking and **100% compiler-verified types** — keeping existing optimizations for untyped code while making typed code far more directly optimizable (zero-check calls, direct shaped-table field loads, and optional unboxed L5/Wasm lowering) without changing Ragwort's tagged `Value` representation.

---

## 1. Core Design Principles

1. **Opt-in per `define:` (untyped code needs no module header, 100% R7RS backwards compatible):**
   - The typed forms are macros of the library `scheme/typed`, so a module with typed code starts with `(require scheme/typed)`.
   - Plain `(define ...)` stays traditional untyped Scheme (`Any` / `(-> (Any ...) Any)`), so every existing `.scm` file, quick script (`(define (first xs) (car xs))`), and runtime-error test works untouched with zero ceremony.
   - `(define: ...)` and `(typed-lambda ...)` opt in to strict static checking — mix typed and untyped functions freely in the same file. (Optional `(rg/typed)` at the top of a file treats all plain `define`s in that file as `define:`.)
   - Every plain untyped `(define ...)` body obeys two tiny `AnySafe` boundary rules:
     1. Every free variable read inside it must satisfy `AnySafe(T)`.
     2. It may never `set!` a binding whose static type is `T ≠ Any`.
   - At module boundaries, typed exports referenced by untyped modules must likewise satisfy `AnySafe(T)`.
2. **Ergonomic `Any` defaults inside `define:`:**
   - Unannotated parameters in a lambda default to `Any` (unless inferred from check mode).
   - Unannotated `set!`-mutated local `let` bindings default to `Any` (so `(let ((acc '())) (set! acc (cons 1 acc)))` works naturally inside `define:` too).
   - Unannotated `(vector ...)` / `(box ...)` / `(table ...)` synthesize `(Vector Any)` / `(Box Any)` / `(Table Any Any)` in synth mode, and check against `(Vector T)` / `(Box T)` / `(Table K V)` in check mode.
3. **`Any` is a one-way top type (never unsoundly downcasts):**
   - `T <: Any` when `AnySafe(T)` holds; `Any <: T` **never** holds for `T ≠ Any`.
   - Passing an `Any` value to a typed parameter `T` (or strict builtin like `car`) inside `define:` is a **compile-time error** until narrowed by a compiler-verified predicate (`(if (int? x) ...)`) or runtime assertion (`(assert-type T x)`).
4. **Zero hidden runtime wrappers / trampolines:**
   - No Typed Racket higher-order contracts, no dynamic-entry check trampolines on Ragwort calls, and no field-type checks on `table-ref` or typed `(S ...)` construction.
   - Enforced statically by **`AnySafe(T)`**, unforgeable typed-struct construction, and an `Any`-only host FFI boundary.
5. **Linear-time, local, zero-row-polymorphism checking:**
   - No global constraint solver, no structural subtyping except for the immutable fields of a `Record` (see [DEFINITION-FILES.md](DEFINITION-FILES.md)), no arbitrary unions `A | B` (use nominal `enum:` and `T?`), and **no effect rows / effect polymorphism** — algebraic effects use first-class typed handles `(Effect Req Res)` so generic HOFs (`map`, `filter`, `collect`) compose freely with zero function coloring.

---

## 2. Type Grammar

```text
T ::= Prim
    | S                                           -- nominal sealed shaped table (`struct:`)
    | E | E:V                                     -- nominal enum (shaped-table or `#:symbols`) and variant
    | (List T)                                    -- proper list: '() or (cons T (List T))  [covariant]
    | (Pair A B)                                  -- non-empty pair                          [covariant]
    | (FrozenVector T)                            -- immutable vector                        [covariant]
    | (FrozenTable K V)                           -- immutable hash table                    [covariant in V]
    | (ReadVector T) | (ReadBox T) | (ReadTable K V)  -- read-only view, never AnySafe       [covariant]
    | (Vector T)                                  -- mutable vector                          [invariant]
    | (Box T)                                     -- mutable box                             [invariant]
    | (Table K V)                                 -- mutable hash table                      [invariant]
    | (Effect Req Res)                            -- first-class typed algebraic effect handle [invariant]
    | (Coro Ret)                                  -- raw coroutine (yields/resumes Any, returns Ret)
    | (-> (P1 ... Pn) R)                          -- procedure (optionally with #:opt / #:rest)
    | (case-> ((P1 ...) -> R1) ...)               -- arity-dispatched procedure (`case-lambda`)
    | (Values T1 ... Tn)                          -- multiple return values, only as the result of a procedure (n != 1; 1 value is just T)
    | (Nullable T)                                -- T or Nil  ((Nullable (Nullable T)) = (Nullable T)). The rules below write T? for it
    | Any                                         -- dynamic top type
    | Never                                       -- bottom type (raise, unhandled effect, loop)
    | a                                           -- rank-1 generic type variable

Prim ::= Int | Float | Bool | Number
       | String | Char | Symbol | Keyword | Bytes
       | Void | Nil | None | Null | Error | TableType
       | StringCursor | StringBuilder | StringBuffer | External | Syntax
```

Top-level `define:` bindings and `declare` signatures may wrap a function type in rank-1 polymorphism: `(forall (a b ...) (-> ...))`. All `Ty` nodes are **interned** in a DAG arena (`TypeId`) with a checker fuel/size budget so pathological chains like repeated `(cons x x)` cannot blow up memory or time.

### Numeric Types
- **`Int`**: exact integer of any size (user, 2026-12-31: "i want to drop fixnums altogether as a user-visible concept in ragwort").
  - `+`, `-` and `*` on `Int`s give an `Int`, as in untyped code. They never overflow.
  - The runtime stores small integers in the value itself and larger ones on the heap. No type and no test tells them apart.
- **`Float`**: IEEE-754 double (`f64`).
- **`Number`**: built-in numeric supertype (`Int <: Number`, `Float <: Number`), which also holds ratios and complex numbers.
- **`Any` arithmetic**: retains full R7RS dynamic numeric-tower semantics (integers of any size, ratios, complexes).

### Sealed Shaped Tables (`struct:`) & `enum:`
In Ragwort, a `struct:` is a **sealed, strict shaped `Table`** (`Tables::make_type`):
- Its `Shape` never transitions (`SHAPE_LOCKED` / sealed); keys cannot be added or deleted; field slot positions are fixed constants; immutable fields are runtime-rejected on `table-set!` (`mutable == 0`).
- **Unforgeable typed construction:** For any `struct:` with non-`Any` field annotations:
  - Its raw `TableType` is **not** exposed as an `AnySafe` value (untyped code receives only the typed constructor `S : (-> (T1 ... Tn) S)` — which is non-`AnySafe` — and predicate `S? : (-> (Any) Bool)`).
  - Any dynamic `make-typed-table` or Rust `push_shaped_table` targeting a typed `TableType` validates field types **at construction time only** (or is rejected).
  - Typed Ragwort construction `(S e1 ... en)` and field reads `(table-ref e 'k)` incur **zero** runtime field-type checks.
- **`enum:` supports only two sound forms** (`#:tag` plain mutable tables are excluded from the compiler-trusted subset):
  1. **Sealed shaped-table enum (default):** each variant `E:V` is a sealed shaped table under parent `E` (same unforgeable construction rule as `struct:`).
  2. **Symbol enum (`#:symbols`):** values are immutable interned symbols (`E <: Symbol`).

### Host Boundary
- **Ragwort → Rust:** All host functions have static type `(-> (Any ...) Any)`. Typed Ragwort code narrows host return values using `(if (pred? r) ...)` or `(assert-type T r)`. Even a buggy Rust host cannot violate typed invariants inside Ragwort.
- **Rust → Ragwort:** Rust may only invoke `AnySafe` exports (accepting `Any` arguments). Zero FFI-return wrappers and zero trust in host annotations.

---

## 3. The `AnySafe(T)` Soundness Guard (Option A + Fix 1)

A value of type `T` may upcast to `Any` (`T <: Any`) — or be read from a plain untyped `(define ...)` — **if and only if** `AnySafe(T)` holds.

`AnySafe` is evaluated **coinductively** using a `visiting: HashSet<TypeId>` set (returning `true` on back-edges) so recursive structs and enums (e.g. `(struct: Node ([val Int] [next (Nullable Node)]))`) terminate in `O(|types|)`.

```text
AnySafe(Prim)                      = true
AnySafe(Never)                     = true
AnySafe(Any)                       = true
AnySafe(T?)                        = AnySafe(T)
AnySafe(a)                         = false                         -- generic type vars cannot upcast to Any
AnySafe((Values T1 ... Tn))        = AnySafe(T1) ∧ ... ∧ AnySafe(Tn) -- only as the result of a procedure: several values themselves never upcast to Any

-- Immutable containers: safe iff elements cannot smuggle typed-param functions or mutable typed slots
AnySafe((List T))                  = AnySafe(T)
AnySafe((Pair A B))                = AnySafe(A) ∧ AnySafe(B)
AnySafe((FrozenVector T))          = AnySafe(T)
AnySafe((FrozenTable K V))         = AnySafe(K) ∧ AnySafe(V)

-- Mutable containers & effect handles (Fix 1 — invariant, zero runtime write-type checks needed):
AnySafe((Vector T))                = (T = Any)
AnySafe((Box T))                   = (T = Any)
AnySafe((Table K V))               = (K = Any) ∧ (V = Any)
AnySafe((Effect Req Res))          = (Req = Any) ∧ (Res = Any)

-- Sealed shaped tables (`struct:`) & enums (Fix 1):
-- Immutable fields are runtime read-only (`mutable == 0`); mutable fields must be `Any` to enter `Any`
AnySafe(S)                         = (∀ immutable field F of S: AnySafe(F))
                                   ∧ (∀ mutable   field F of S: F = Any)

AnySafe(E)                         = ∀ variant V of E: AnySafe(E:V)
AnySafe(E:V)                       = (∀ immutable field F of E:V: AnySafe(F))
                                   ∧ (∀ mutable   field F of E:V: F = Any)

-- Procedures & coroutines (Option A):
-- Only procedures accepting `Any` parameters (including #:opt / #:rest elements) can enter `Any`
AnySafe((-> (P1 ... Pn) R))        = (P1 = Any ∧ ... ∧ Pn = Any) ∧ AnySafe(R)
AnySafe((case-> C1 ... Ck))        = ∀i: AnySafe(Ci)
AnySafe((Coro Ret))                = AnySafe(Ret)                  -- raw Coro yields/resumes Any
```

### What `AnySafe` Guarantees
1. **No typed-param closure can ever be invoked through `Any` or plain `(define ...)`:** dynamic calls `(f x)` where `f : Any` can only ever reach `(-> (Any ...) Any)` closures.
2. **No typed mutable slot or effect handle can ever be corrupted through `Any` or plain `(define ...)`:** untyped `table-set!`, `vector-set!`, `set-box!`, `perform`, or `handle` can only reach `Any`-typed mutable slots/handles.
3. **`call/cc` is automatically sound across the boundary:** a continuation `k : (-> (T) Never)` has parameter `T`, so `AnySafe(k)` is `false` whenever `T ≠ Any` and `k` can never escape into untyped code.
4. **Explicit user-written adapters:** to expose `fast : (-> (Int) Int)` to untyped `(define ...)` or a dynamic `Any` callback table, write `(define: (fast-entry [x Any]) -> Int (fast (assert-type Int x)))`.

---

## 4. Subtyping (`T1 <: T2`) and Join (`T1 ⊔ T2`)

### Complete Subtyping Rules
```text
(S-Refl)      ────────────────────────
                      T <: T

(S-Never)     ────────────────────────
                    Never <: T

(S-Any)             AnySafe(T)
              ────────────────────────
                     T <: Any

(S-Null)      ───────────    ───────────
               T <: T?        Nil <: T?

(S-Nominal)   ───────────    ──────────────   ───────────────   ────────────────
               E:V <: E       Int <: Number    Float <: Number
              (plus E <: Symbol for `#:symbols` enums)

(S-Func)      Q1 <: P1 ... Qn <: Pn    R1 <: R2
              ──────────────────────────────────
              (-> (P1 ... Pn) R1) <: (-> (Q1 ... Qn) R2)

(S-Cov)       T1 <: T2   (immutable containers only)
              ──────────────────────────────────────
              (List T1) <: (List T2)
              (FrozenVector T1) <: (FrozenVector T2)
              A1 <: A2 ∧ B1 <: B2  ⇒  (Pair A1 B1) <: (Pair A2 B2)
              K1 = K2  ∧ V1 <: V2  ⇒  (FrozenTable K1 V1) <: (FrozenTable K2 V2)

(S-List)      ─────────────────    A <: T ∧ B <: (List T)
               Null <: (List T)    ───────────────────────
                                    (Pair A B) <: (List T)
```
Mutable containers `(Vector T)`, `(Box T)`, `(Table K V)` and effect handles `(Effect Req Res)` are **invariant** (`T1 = T2`).

### Join (`T1 ⊔ T2`)
Used at `if`, `cond`, `match`, and `handle` merges when synthesizing:
- `Never ⊔ T = T ⊔ Never = T`
- `T ⊔ T = T`
- `T ⊔ Nil = Nil ⊔ T = T?`, `T1 ⊔ T2? = (T1 ⊔ T2)?`
- `E:V1 ⊔ E:V2 = E`, `E:V ⊔ E = E`
- `Int ⊔ Float = Number`, `T_num ⊔ Number = Number`
- Otherwise: if `AnySafe(T1) ∧ AnySafe(T2)` → `Any`; else **compile-time type error** (cannot join incompatible non-`AnySafe` types).

---

## 5. Bidirectional Typing Rules

Judgments:
- **Synthesize:** `Γ ⊢ e ⇒ T` (infer `e`'s type bottom-up)
- **Check:** `Γ ⊢ e ⇐ T` (verify `e` against expected type `T`)

Checking runs on the **front-end typed AST before `match` desugaring**, with `SyntaxSpan` attached to every expression (including `if`, `let`, `set!`, `match`, `handle`, `perform`) so errors always carry exact source locations.

### 5.1 Core Forms & Untyped Boundary
```text
(T-Sub)         Γ ⊢ e ⇒ T1    T1 <: T2
                ───────────────────────
                      Γ ⊢ e ⇐ T2

(T-Var)         x : T ∈ Γ
                ──────────
                Γ ⊢ x ⇒ T

(T-Lit)         exact integer ⇒ Int   |   float ⇒ Float
                #t/#f ⇒ Bool   |   "s" ⇒ String   |   #\a ⇒ Char   |   'sym ⇒ Symbol
                #:kw ⇒ Keyword |   #nil ⇒ Nil     |   '() ⇒ Null   |   #<void> ⇒ Void

(T-Lit-List)    ────────────────────────     (empty list checks against any (List T))
                Γ ⊢ '() ⇐ (List T)

(T-Lit-SymEnum) 's ∈ variants(E)             (symbol enum `#:symbols` in check mode)
                ────────────────────────
                    Γ ⊢ 's ⇐ E

(T-Let-Immut)   x not set!-mutated    Γ ⊢ e1 ⇒ T1    Γ, x : T1 ⊢ e2 ⇒ T2
                ─────────────────────────────────────────────────────────
                                Γ ⊢ (let ((x e1)) e2) ⇒ T2

(T-Let-MutDef)  x is set!-mutated (unannotated)    Γ ⊢ e1 ⇐ Any    Γ, x : Any ⊢ e2 ⇒ T2
                ───────────────────────────────────────────────────────────────────────
                                    Γ ⊢ (let ((x e1)) e2) ⇒ T2

(T-Let-Annot)   Γ ⊢ e1 ⇐ T1    Γ, x : T1 ⊢ e2 ⇒ T2
                ───────────────────────────────────
                  Γ ⊢ (let (([x T1] e1)) e2) ⇒ T2

(T-Set!)        x : T ∈ Γ    Γ ⊢ e ⇐ T
                ───────────────────────
                  Γ ⊢ (set! x e) ⇒ Void

(T-Begin)       Γ ⊢ e1 ⇒ _ ... Γ ⊢ en-1 ⇒ _    Γ ⊢ en ⇒ Tn
                ───────────────────────────────────────────
                        Γ ⊢ (begin e1 ... en) ⇒ Tn

(T-Def-Untyped) ∀ free var x read in body:     x : T ∈ Γ ⇒ AnySafe(T)
                ∀ free var x set!-ed in body:  x : T ∈ Γ ⇒ T = Any
                ─────────────────────────────────────────────────────────────────
                (define (f x1 ... xn) body)  binds  f : (-> (Any ... Any) Any)
                (define x expr)              binds  x : Any
```
- **Plain `(define ...)` (and untyped top-level expressions):** untyped by default — checks only the two `(T-Def-Untyped)` boundary conditions (no static checking inside the body).
- **Top-level expressions that use a definition which is not `AnySafe`**, such as `(display (fast 3))`, are checked as typed code.
- **`(declare f T)`** gives a type to a `define` of the same module, which is then checked against `T` like a `define:`. A `declare` without a definition is an error.
- **Typed `(define: (f [x1 P1] ...) -> R body)` / `(define: [x T] expr)`:** strictly checked using all rules in Section 5. Only a `lambda` can have a `forall` type.
- **`(define-values: ([x1 T1] ...) expr)`:** the same for several values. A name without a type gets that of its value. Reading one before it has its value is an error at run time, as for `define:`.
- **Optional `(rg/typed)` file directive:** treats every plain `define` in that file as `define:`.
- **Mutable container constructors (inside `define:`):** `(vector e1 ...)`, `(box e)`, and `(table k1 v1 ...)` synthesize `(Vector Any)` / `(Box Any)` / `(Table Any Any)` in synth mode (requiring elements `⇐ Any`), and check against `(Vector T)` / `(Box T)` / `(Table K V)` in check mode (e.g. `(let (([v (Vector Int)] (vector 1 2))) ...)`).
- **`define` in a procedure:** a variable of such a `define` (or of a `letrec`) is like one of a `let`, so a test narrows it, unless
  - a `set!` or a `define-values` gives it its value, or
  - it is part of a forward reference: an earlier value, other than a `lambda`, can need a later variable. In `(define (early) x) (define y (early)) (define x (f))`, that is `x`.
- *(Runtime invariant for narrowed variables: such a variable keeps its value, also if a continuation runs its definition again. `Module::letrec` in the checker and `entangled` in the compiler find these variables by the same rule.)*
- *(Runtime invariant for `letrec`: reading an uninitialized `letrec` binding must raise a runtime error (`Never <: T`), never return a raw sentinel value.)*

### 5.2 Procedures, Two-Phase Generic Calls & Polymorphic Builtins
```text
(T-Lam-Check)   Γ, x1 : P1, ..., xn : Pn ⊢ body ⇐ R       (unannotated lambda in check mode)
                ────────────────────────────────────
                Γ ⊢ (lambda (x1 ... xn) body) ⇐ (-> (P1 ... Pn) R)

(T-Lam-Default) Γ, x1 : Any, ..., xn : Any ⊢ body ⇐ Any   (unannotated lambda in synth mode)
                ────────────────────────────────────────
                Γ ⊢ (lambda (x1 ... xn) body) ⇒ (-> (Any ... Any) Any)

(T-TypedLam)    Γ, x1 : P1, ..., xn : Pn ⊢ body ⇐ R       (or ⇒ R when return omitted)
                ────────────────────────────────────────
                Γ ⊢ (typed-lambda ([x1 P1] ... [xn Pn]) -> R body) ⇒ (-> (P1 ... Pn) R)

(T-App-Typed)   Γ ⊢ f ⇒ (-> (P1 ... Pn) R)    Γ ⊢ e1 ⇐ P1 ... Γ ⊢ en ⇐ Pn
                ──────────────────────────────────────────────────────────
                                    Γ ⊢ (f e1 ... en) ⇒ R

(T-App-Any)     Γ ⊢ f ⇒ Any    Γ ⊢ e1 ⇐ Any ... Γ ⊢ en ⇐ Any
                ────────────────────────────────────────────
                             Γ ⊢ (f e1 ... en) ⇒ Any
```

**Linear-time two-phase checking for polymorphic calls `(T-App-Poly)`:**
Given `Γ ⊢ f ⇒ (forall (a1 ... ak) (-> (P1 ... Pn) R))`:
1. **Phase 1 (non-lambda arguments, synthesized once):** For every argument `ei` that is **not** an unannotated `(lambda ...)`, synthesize `Γ ⊢ ei ⇒ Ti` **once**, unify `Pi` with `Ti` to solve `σ = [a1 ↦ S1, ..., ak ↦ Sk]`, and verify `Ti <: σ(Pi)` directly (never re-traversing `ei` — guarantees **`O(AST)` linear time** with no `2^depth` blowup).
2. **Phase 2 (deferred unannotated lambdas):** For each deferred unannotated `(lambda ...)` argument `ej`, check `Γ ⊢ ej ⇐ σ(Pj)` using the solved `σ` (so `(map (lambda (x) (* x 2)) ints)` infers `x : Int`).
3. If any type variable `ai` remains unsolved, take it from the expected type of the call, else require explicit `(inst f T1 ... Tk)`. Result type is `σ(R)`.

The variables `a1 ... ak` are new for each call, so a recursive call of a generic function does not mix them up with its own. Other arguments whose type depends on the expected type (`'()`, quoted symbols, `(make-effect)`, generic procedures and `+` as values) are also deferred to phase 2.

**Polymorphic read-only builtins:**
Read-only inspection builtins use rank-1 polymorphism so typed mutable containers and effect handles can be printed, compared, or measured without relaxing `AnySafe`:
- `display`, `write`, `newline`: `(forall (a) (-> (a) Void))`
- `equal?`, `eq?`, `eqv?`: `(forall (a b) (-> (a b) Bool))`
- `vector-length`: `(forall (a) (-> ((Vector a)) Int))`
- `table-length`: `(forall (k v) (-> ((Table k v)) Int))`
- `raise` stays `(-> (Any) Never)` because `rg/guard` binds `err : Any`.

`car` and `cdr` also take a `(List T)`: they return `T` and `(List T)`, and raise an error for an empty list at run time.

### 5.3 Sealed Shaped Tables (`struct:`)
```text
(T-TableMake-S) S has fields ([k1 T1] ... [kn Tn])    ∀i: Γ ⊢ ei ⇐ Ti
                ──────────────────────────────────────────────────────
                          Γ ⊢ (S e1 ... en) ⇒ S

(T-TableRef-S)  Γ ⊢ e ⇒ S    literal key 'k : Tf ∈ S
                ─────────────────────────────────────
                    Γ ⊢ (table-ref e 'k) ⇒ Tf

(T-TableRef-Dyn) Γ ⊢ e ⇒ S    Γ ⊢ k ⇐ Any    AnySafe(S)
                 ──────────────────────────────────────
                       Γ ⊢ (table-ref e k) ⇒ Any

(T-TableSet-S)  Γ ⊢ e ⇒ S    mutable literal key 'k : Tf ∈ S    Γ ⊢ v ⇐ Tf
                ───────────────────────────────────────────────────────────
                        Γ ⊢ (table-set! e 'k v) ⇒ Void

(T-TableDel-S)  Γ ⊢ e ⇒ S
                ───────────────────────────────────────────────────────────
                    (table-delete! e k)  ==>  compile-time error (S is sealed)
```
For hash tables, `(table-ref t k)` on `(Table K V)` or `(FrozenTable K V)` returns `V?`, since an absent key gives `#nil`. With a default `d : D`, `(table-ref t k d)` returns `V ⊔ D`.

*(Writing to an immutable field of `S` or accessing a nonexistent literal key `'typo` on `S` is a compile-time error.)*

### 5.4 First-Class Typed-Payload Algebraic Effects (`(Effect Req Res)`)

OCaml 5-style algebraic effects give multiple user-defined typed effects with **zero effect rows, zero effect polymorphism, and zero function coloring** — while remaining **100% compiler-trusted** even alongside rank-1 generics:

- Each `(make-effect)` allocates a **fresh unique runtime prompt ID**. Because `(Effect Int Void)` and `(Effect String Void)` hold distinct runtime prompt IDs, generic code can create and handle typed effects with **zero risk of type-erasure collision**.
- Unhandled effects raise `unhandled-effect` at runtime (`Never <: T`), preserving 100% type soundness without tracking effect sets in function arrows.

```text
(T-MakeEff-Chk) ──────────────────────────────────────
                Γ ⊢ (make-effect) ⇐ (Effect Req Res)          also (make-effect name), where the name is only for messages

(T-Perform)     Γ ⊢ eff ⇒ (Effect Req Res)    Γ ⊢ arg ⇐ Req
                ────────────────────────────────────────────
                       Γ ⊢ (perform eff arg) ⇒ Res

(T-Handle-Syn)  Γ ⊢ body ⇒ R0
                ∀i: Γ ⊢ eff_i ⇒ (Effect Req_i Res_i)
                    Γ, v_i : Req_i, k_i : (-> (Res_i) R0) ⊢ arm_i ⇐ R0
                ───────────────────────────────────────────────────────────
                Γ ⊢ (handle body [(eff_1 v_1 k_1) arm_1] ...) ⇒ R0

(T-Handle-Chk)  Γ ⊢ body ⇐ R
                ∀i: Γ ⊢ eff_i ⇒ (Effect Req_i Res_i)
                    Γ, v_i : Req_i, k_i : (-> (Res_i) R) ⊢ arm_i ⇐ R
                ───────────────────────────────────────────────────────────
                Γ ⊢ (handle body [(eff_1 v_1 k_1) arm_1] ...) ⇐ R
```

*(`k_i` has the type `(Resume Res_i R)`, which can be used as `(-> (Res_i) R)`. `effect/copy` and `effect/cancel` take only a `Resume`. A second call of `k_i` that can follow another one is an error, since it works once.)*

*(Note: a resumed body runs under the same handlers, so `k_i` returns whatever the whole `handle` returns, including the value of another arm. If an arm returns another type than the body, write the type: `(the R (handle ...))`.)*

**Runtime performance of `(Effect Req Res)`:**
- **Installing `handle` (no `perform`):** lightweight prompt/side-table entry (~0–5 ns, zero overhead on normal calls).
- **Abortive arm (`k` unused):** unwinds directly like `rg/guard` (0 continuation allocations).
- **Tail-resumptive arm (arm ends in `(k val)`, e.g. `Ask`/`State`/`Log`):** invokes handler directly with **no continuation capture** (~10–30 ns, 0 allocations).
- **General suspend/resume (async I/O, generators):** suspends frames to the prompt via `WasmContinuation` (~50–200 ns).
- **Zero runtime payload checks:** `perform` and `resume` match only the prompt ID — payload and resumed values are already compiler-verified.

### 5.5 Arithmetic, Comparisons & Explicit Assertions
```text
(T-Arith)       op ∈ {+, -, *}
                (Int, Int)       → Int      -- never overflows
                (Float, Float)   → Float    -- IEEE-754 f64
                (Number, Number) → Number   -- also Int with Float, since (* 0 1.5) is an exact 0
                (Any, T_num)     → Any      -- R7RS dynamic numeric tower

(T-Div)         (/ Float Float) → Float  |  (/ Number Number) → Number  |  (/ Any Any) → Any
                (/ Int Int) → Number        -- the quotient can be a ratio, as can (exact 2.5)

(T-Cmp)         op ∈ {<, <=, >, >=, =}
                (Int, Int) | (Float, Float) | (Number, Number) | (Any, Any) → Bool

(T-The)         Γ ⊢ e ⇐ T
                ─────────────────
                Γ ⊢ (the T e) ⇒ T                    -- compile-time only, erased

(T-Assert)      Γ ⊢ e ⇒ T1    RuntimeCheckable(T)    T1 <: T ∨ AnySafe(T1)
                ──────────────────────────────────────────────────────────
                 Γ ⊢ (assert-type T e) ⇒ T           -- lowers to runtime predicate check + raise wrong-type
```
`RuntimeCheckable(T)` holds for: all `Prim`s, `S`, `E`, `E:V`, `T?`, `(Vector Any)`, `(Box Any)`, `(Table Any Any)`, and `(List T)` / `(Pair A B)` when inner types are runtime-checkable. It does **not** hold for typed function types `(-> (Int) Int)` or typed `(Effect Int Void)`.

### 5.6 Control Flow, Occurrence Narrowing & Exhaustiveness

`narrow(Γ, test) → (Γ_then, Γ_else)` narrows **only immutable (never `set!`-mutated) local bindings `x`** (no module variables). A bare `(if x ...)` narrows only its first branch: a `T?` that counts as true is a `T`. In the second one it is `#nil`, unless a `T` can count as false too, which is so for `Bool`, `None`, `Any` and type variables:

| Test form | `Γ_then` | `Γ_else` |
|---|---|---|
| `(pred? x)` *(registered built-in/struct/enum predicate for `T`)* | `x ↦ meet(Γ(x), T)` | `x ↦ diff(Γ(x), T)` |
| `x` *(of type `T?`)* | `x ↦ T` | `x ↦ Nil` *(only if no `T` counts as false)* |
| `(nil? x)` | `x ↦ Nil` | `x ↦ diff(Γ(x), Nil)` *(turns `T?` into `T`)* |
| `(integer? x)` | `x ↦ meet(Γ(x), Number)` *(true for `2.0` too; use `int?`)* | `x ↦ diff(Γ(x), Int)` |
| `b`, bound by `(let ((b test)) ...)` | `Γ_then(test)` | `Γ_else(test)` |
| `(not e)` | `Γ_else(e)` | `Γ_then(e)` |
| `(and e1 e2)` | `Γ_then` of `e2` under `Γ_then(e1)` | `Γ` *(conservative)* |
| `(or e1 e2)` | `Γ` *(conservative)* | `Γ_else` of `e2` under `Γ_else(e1)` |

A predicate narrows only if its name refers to the real one, not to a definition or parameter of the same name.

Where `diff(T?, Nil) = T`, `diff(T?, T) = Nil`, and for an `enum` `E`, `diff` subtracts matched variants (narrowing to the sole remaining variant when 1 is left); otherwise `diff(A, _) = A`. Type variables `a` are never narrowed by `diff`.

```text
(T-If-Synth)    Γ ⊢ test ⇒ _    (Γ_t, Γ_e) = narrow(Γ, test)
                Γ_t ⊢ e1 ⇒ T1    Γ_e ⊢ e2 ⇒ T2
                ────────────────────────────────────────────
                   Γ ⊢ (if test e1 e2) ⇒ T1 ⊔ T2

(T-If-Check)    Γ ⊢ test ⇒ _    (Γ_t, Γ_e) = narrow(Γ, test)
                Γ_t ⊢ e1 ⇐ T     Γ_e ⊢ e2 ⇐ T
                ────────────────────────────────────────────
                     Γ ⊢ (if test e1 e2) ⇐ T

(T-Match-Enum)  Γ ⊢ scrut ⇒ E    arms cover every variant E:Vi of E (or wildcard `_`)
                ∀i: Γ, variant_fields_i ⊢ body_i ⇒ Ti
                ────────────────────────────────────────────────────────────────────
                         Γ ⊢ (match scrut arms...) ⇒ T1 ⊔ ... ⊔ Tk
```

### 5.7 Continuations, Guards, Coroutines & Multi-Values
- `(raise e)`: `Γ ⊢ e ⇐ Any` ⇒ `Never`.
- `(rg/guard (err handler) body)`: checks `body ⇒ T1`, `Γ, err : Any ⊢ handler ⇒ T2`, returns `T1 ⊔ T2`.
- `(values e1 ... en)`: synthesizes `(Values T1 ... Tn)` (single `(values e)` is just `T1`).
- `(let-values ([(x1 ... xn) e]) body)`: requires `e ⇒ (Values T1 ... Tn)` (or `Any`, binding each `xi : Any` with runtime value-count check).
- `(call-with-values producer consumer)`: calls `consumer` with arguments of the types `T1 ... Tn`. A consumer with a rest parameter works too. If the result of the producer is `Any` and the code does not show how many values the consumer takes, the result of the call is an `Any`.
- `call/cc` / `call/ec`: `(forall (a) (-> ((-> ((-> (a) Never)) a)) a))`.
- Named `let`: a loop variable has its written type, else that of its first value. The loop has the expected type, else that of its results; a loop whose result is used inside itself before one is known needs `(the T (let loop ...))`.
- Raw `co/yield` / `(Coro Ret)`: `make-coroutine` returns `(Coro Any)`, since any code can resume the coroutine through `co/running`. `co/yield` has type `(-> (Any) Any)` (Level 0 — use `(Effect Req Res)` for typed yielding/resuming).

---

## 6. Compiler / Codegen Contract & Phased Rollout

Existing optimizations continue to work on untyped `(define ...)` code as usual, while typed `(define: ...)` definitions receive direct, verified type metadata — unlocking deeper optimizations (zero-check calls, direct shaped-table field loads, and optional unboxed lowering) without piling extra speculative type-fact heuristics onto untyped code.

### Phased Rollout
1. **Phase 1 — Checker only (opt-in via `define:`, compiler ignores types):**
   - Implement `plugins/typed-ragwort/checker/` on the pre-desugaring typed front-end AST with full `SyntaxSpan`s.
   - All existing Ragwort tests and untyped `.scm` files pass immediately with zero churn.
   - Validate ergonomics, error reporting, two-phase generic inference, `AnySafe` boundary checks, and `(Effect Req Res)` typing before any codegen relies on it.
2. **Phase 2 — Compiler-trusted optimizations (after closing the 3 runtime boundary gates):**
   - Gate A: unforgeable typed `TableType`s (construction-only validation on `make-typed-table` / `push_shaped_table`).
   - Gate B: host calls typed as `(-> (Any ...) Any)` and `AnySafe`-only Rust→Ragwort exports.
   - Gate C: prompt runtime for `(Effect Req Res)` + verified `letrec` uninitialized trap.
   - Once Gates A–C are in place, L2/L5 and Wasm codegen can unconditionally trust static types on `define:`:

| Static Type | Works on Current Tagged `Value` Runtime | Optional Unboxed L5 / Wasm Backend |
|---|---|---|
| `Int` | Seeds `L2` `types` pass → leaves only the test for a small integer that untyped code has too | Raw `i64` in Wasm locals only where range analysis proves that the numbers stay small |
| `Float` | Eliminates float kind checks & numeric-tower dispatch | Raw `f64` in Wasm locals/loops; zero float allocations inside typed loops |
| `Bool` | Direct `#f` check without general type guards | Raw `i32` (`0`/`1`); direct `if`/`br_if` |
| `S` (sealed shaped table) | Direct `TableRecord` load + constant slot offset `8 * pos`; **no hint cell, no shape check, no epoch check** | Same (2 plain loads) |
| `E` (nominal enum) | Direct variant-index `br_table` jump table; zero hash probes | Same |
| `(Effect Req Res)` | Prompt-ID dispatch with zero payload/resume type checks; tail-resumptive fast path | Same |
| `(-> (P1 ... Pn) R)` | Known-callee direct call with zero arity/callee checks and zero entry trampolines | Same, plus unboxed parameter/return ABI |
| `Any` / plain `define` | Existing tagged `Value` runtime and optimizations (identical to today) | Existing tagged `Value` runtime and optimizations |

---

## 7. Implementation Architecture (`plugins/typed-ragwort/checker/`)

The checker turns resolved terms into terms of the kernel, which checks them. `ragwort-optimizer` makes the resolved terms from expanded modules. A small reader and front end make them from source, for the tests only.

```text
plugins/typed-ragwort/
├── definitions/        -- what is known about the libraries, see DEFINITION-FILES.md
└── checker/src/
    ├── term.rs         -- the resolved terms
    ├── names.rs        -- types as source writes them
    ├── elab/           -- finds types, overloads, conversions and proofs, and writes the terms of the kernel
    │   └── same_program.rs, plain.rs   -- compare those terms with the source
    ├── sexpr.rs        -- reader, for the definition files and the tests
    └── front.rs        -- name resolution and core forms, for the tests
```

- **Limits:** the steps of the kernel and the nesting depth are limited, so no program can make the checker hang or overflow the stack. A `cond` with about 200 clauses, or 1,000 definitions in one body, is too large. The report says so, and it is no mistake.
- **Error reporting:** every mismatch carries an exact span and prints types in user s-expr syntax. All problems of a module are reported, up to 100.
