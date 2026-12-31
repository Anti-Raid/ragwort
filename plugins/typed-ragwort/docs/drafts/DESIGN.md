# Ragwort Type System Design (Draft)

This document specifies a **Go-style bidirectional, nominal type system** for Ragwort — augmented with **exhaustively checked enums**, **first-class `T?` nullability**, and **simple occurrence narrowing** — designed for fast single-pass checking, crisp error messages, and zero runtime overhead.

See also **[S-Expr Type Language & Typed Forms](SYNTAX.md)** for the concrete s-expression annotation DSL (`typed-lambda`, `declare`, `the`, `assert-type`, `inst`, and `.rgt` built-in/host declarations).

---

## 1. Design Philosophy & Non-Goals

Ragwort already has nominal table types (`define-table-type` / `struct`), nominal sum types (`enum`), `match`, fast startup via Lite bytecode, and hygienic macros. The type system builds directly on those strengths rather than fighting them.

### Goals
1. **Linear-time, single-pass checking (~1.4k–1.6k LOC):** Fast enough to run interactively in an LSP and at load time without hurting startup.
2. **Predictable, local error messages:** Errors always point at the offending expression with its original `SyntaxSpan`, never leaking across functions.
3. **Zero runtime overhead by default:** Types are **completely erased** after checking — no Typed Racket–style runtime contract wrappers, no ABI changes to GC/Lite/Wasm.
4. **Soundness inside typed modules:** No implicit `Any` leaks, no silent widening of mismatched branches, and invariant mutable containers, so future compiler passes (`passes/types.rs` and Wasm unboxing) can safely trust checked types.

### Explicit Non-Goals (Why It Stays Simple)
- **No global constraint-based subtyping solver** (no Luau-style `T1 <: ?a <: T2` constraint graphs or blocking cycles).
- **No general unions (`A | B`), intersections (`A & B`), or negations (`~T`).** Use `enum` for tagged unions and `T?` for `#nil`-ability.
- **No structural subtyping or flow-sensitive table mutation** (records are nominal `struct`/`enum` types; dynamic maps are homogeneous `(Table K V)`).
- **No cross-function parameter inference** (top-level / `define:` functions always annotate their parameters and return type, just like Rust and Go; only anonymous callback lambdas passed in `check` mode infer parameter types from their expected signature!).
- **No higher-rank polymorphism** (rank-1 generics only, like Go/Rust/Gleam).

---

## 2. Pipeline Placement

![Ragwort type checker pipeline placement](diagrams/typecheck-pipeline.svg)

1. **Runs on expanded `Core` (after macro expansion, before `L0` lowering):**
   - Macros (`match`, `cond`, `let*`, `define-table-type`, `enum`, user macros) expand first, so the type checker only checks a small, fixed `Core` AST.
   - Because `Core` preserves `SyntaxSpan`s and `define-table-type`/`enum` already declare their field metadata during module declaration (`front/table_types.rs`), errors map cleanly back to user source locations.
2. **Per-module opt-in:**
   - Typed modules opt in (e.g., `(module name #:typed ...)` or `#typed` directive). Untyped modules bypass the pass completely.
   - Exported type signatures are stored in the module's interface metadata right alongside `table-type-out` and `cp0` templates.

---

## 3. The Type Grammar

```text
T ::=  Prim                          -- atomic runtime kinds
    |  Nominal                       -- user-defined struct / enum / variant
    |  (List T)                      -- proper list: '() or (cons T (List T))
    |  (Pair A B)                    -- non-empty pair (head: A, tail: B)
    |  (Vector T)                    -- mutable vector (invariant in T)
    |  (FrozenVector T)              -- immutable vector (covariant in T)
    |  (Box T)                       -- mutable box (invariant in T)
    |  (Table K V)                   -- mutable hash table (invariant in K, V)
    |  (FrozenTable K V)             -- frozen hash table (covariant in V)
    |  (Weak T)                      -- weak cell (returns T?)
    |  (EphemeronTable K V)          -- ephemeron table (invariant in K, V)
    |  (Coro Y R Ret)                -- coroutine yielding Y, resumed with R, returning Ret
    |  (-> (P1 ... Pn) Ret)          -- procedure (optionally with #:opt / #:rest)
    |  (Values T1 ... Tn)            -- multiple return values (n != 1; 1 value is just T)
    |  T?                            -- nullable: T or #nil  (normalized: (T?)? == T?, Nil? == Nil)
    |  Any                           -- top type (any Scheme value, like Go's `any`)
    |  Never                         -- bottom type (diverging: raise, rg/break, infinite loop)
    |  α                             -- rank-1 generic type variable (in scope of generic decl)

Prim ::= Number | Int | Float | Bool | String | Char | Symbol | Keyword
       | Bytes | Void | Nil | None | Null | Error | TableType
       | StringCursor | StringBuilder | StringBuffer | External | Syntax
```

### Built-in Numeric Sum Type (`Int` & `Float` `<: Number`)
Ragwort's runtime has the full R7RS numeric tower (`Fixnum`, `Big`, `Ratio`, `Flonum`, `Complex`), all sharing `Kind::Number`. Rather than introducing interfaces/traits, `Number` acts as a **built-in sum type** with `Int` (exact integers: fixnum + bignum) and `Float` (flonum) as its built-in variants — reusing the exact same `Variant <: Enum` rule:
- `Int <: Number` and `Float <: Number` (and `join(Int, Float) = Number`).
- Indexing & integer ops (`vector-ref`, `string-ref`, `quotient`, `remainder`) require `Int`, catching accidental float indices at compile time.
- General math ops (`<`, `abs`, `sqrt`, `/`) accept `Number` (so `Int` and `Float` pass directly with zero casts; `(/ a b)` returns `Number` since `(/ 1 2)` is a `Ratio`).
- Core arithmetic `+`, `-`, `*` use a tiny 3-case built-in typing rule: `(Int, Int) -> Int`, `(Float, Float) -> Float`, `(Number, Number) -> Number`.

### Nominal Types (`struct` & the Three Forms of `enum`)
Every `define-table-type` / `struct` and `enum` creates a **unique nominal type identity** (`TypeId`):
- **Table type (struct):**
  ```scheme
  (struct: Point ([x Number] [y Number #:mutable]))
  ```
  - Nominal type `Point` with typed fields `x : Number` (immutable) and `y : Number` (mutable).
  - Constructor `Point : (-> (Number Number) Point)`.
  - Predicate `Point? : (-> (Any) Bool)` (registered as a narrowing predicate for `Point`).
- **Three unified forms of `enum` (all sharing `S-Enum` & exhaustive `match`):**
  1. **Nominal table-type `enum:` (default):**
     ```scheme
     (enum: Shape
       (Circle [radius Number])
       (Rect [w Number] [h Number])
       Empty)
     ```
     - Discriminant is the table's nominal `TableType` / `Shape` pointer.
     - Distinct nominal variant types `Shape:Circle`, `Shape:Rect`, `Shape:Empty` (`<: Shape`). Fieldless `Shape:Empty` is a singleton value of type `Shape:Empty`.
     - Supports generics (e.g., `(enum: (Result t e) (Ok [val t]) (Err [err e]))`), invariant unless all fields are immutable.
  2. **Fieldless symbol enum (`#:symbols`):**
     ```scheme
     (enum: CoStatus #:symbols pending running suspended dead error waiting)
     ```
     - Runtime values are plain interned symbols (`'pending`, `'running`, ...) — zero allocation, 100% compatible with existing APIs like `co/status` and `error-object-kind`.
     - `CoStatus <: Symbol` (passes anywhere a `Symbol` is expected).
     - In `check` mode, `'pending ⇐ CoStatus` verifies membership (`'typo` is a compile error!). In `synth` mode, `'pending` remains plain `Symbol` (no singleton types polluting inference).
  3. **Table-based symbol-discriminated enum (`#:tag 'key`):**
     ```scheme
     (enum: Event #:tag 'type
       (message [id Int] [text String])
       (ping    [seq Int])
       (close   [code Int] [reason String]))
     ```
     - Runtime values are plain Ragwort tables carrying the discriminant symbol at `'type` (e.g. `(table 'type 'message 'id 42 'text "hi")`), ideal for JSON payloads, host events, and plain-table protocols.
     - Creates nominal parent `Event`, nominal variants `Event:message` / `Event:ping` / `Event:close` (`<: Event`), and an implicit symbol enum `Event:Tag` (`'(message ping close) <: Symbol`) for `ev.type`.
     - Constructible via generated constructors `(Event:message 42 "hi")` **or** checked table literals `(the Event (table 'type 'message 'id 42 'text "hi"))`.
     - `(assert-type Event raw)` validates the table, its `'type` symbol, and each required variant field at runtime!

---

## 4. The Complete Subtyping Relation (`T1 <: T2`)

There are only **four** core subtyping rules (plus reflexivity and safe variance on immutable containers):

### Core Rules

```text
  ─────────── (S-Refl)          ─────────── (S-Any)           ─────────── (S-Never)
    T <: T                       T <: Any                      Never <: T


  ─────────── (S-Opt-Val)       ─────────── (S-Opt-Nil)       V is a variant of E
    T <: T?                     Nil <: T?                     ─────────────────── (S-Enum)
                                                                   V <: E
```

*(Note: `Int <: Number`, `Float <: Number`, and `SymbolEnum <: Symbol` are built-in instances of `S-Enum`, and `#:tag` variants also satisfy `Event:message <: Event`. Normalization collapses `(T?)? == T?`, `Nil? == Nil`, `Any? == Any`, and `Never? == Nil`.)*

### Container & Function Variance Rules

| Type Constructor | Subtyping Rule | Why |
|---|---|---|
| `T?` | `A <: B` ⇒ `A? <: B?` | Covariant |
| `(List T)`, `(FrozenVector T)`, `(Weak T)` | `A <: B` ⇒ `C<A> <: C<B>` | Immutable (read-only), so covariant is sound |
| `(Pair A B)` | `A1 <: A2` and `B1 <: B2` ⇒ `(Pair A1 B1) <: (Pair A2 B2)` | Pairs are immutable in Ragwort! |
| `(Pair T (List T))` | `(Pair T (List T)) <: (List T)` | A cons cell with a `(List T)` tail *is* a `(List T)` |
| `Null` | `Null <: (List T)` | `'()` is an empty list of any `T` |
| `(FrozenTable K V)` | `K1 == K2` and `V1 <: V2` ⇒ `(FrozenTable K1 V1) <: (FrozenTable K2 V2)` | Keys are looked up by equality; values are read-only |
| `(Vector T)`, `(Box T)`, `(Table K V)`, `(EphemeronTable K V)` | **Invariant** (`A == B` required) | Mutable containers allow both read and write; covariance is unsound |
| `(Coro Y R Ret)` | Covariant in `Y` and `Ret`, contravariant in `R` | Yields `Y` out, receives `R` in, returns `Ret` |
| `(-> (P1 .. Pn) R)` | Contravariant in `Pi`, covariant in `R` | Standard function subtyping |
| `(Values A1 .. An)` | Pointwise `Ai <: Bi` (same arity `n`) | Strict Scheme multi-value count |

### Join (`join(T1, T2)`) for Branches (`if` / `match`)
When synthesizing a branch expression with **no** expected type from outside, `join(T1, T2)` computes the least upper bound in **O(1)**:

1. If `T1 == T2` → `T1`
2. If `T1 == Never` → `T2` (and symmetrically for `T2 == Never`)
3. If `T1 <: T2` → `T2` (and symmetrically for `T2 <: T1`)
4. If `T1 == Nil` → `T2?` (and symmetrically for `T2 == Nil`)
5. If `T1 = A?` and `T2 = B?` → `(join(A, B))?` (and similarly `A?` with `B` → `(join(A, B))?`)
6. If `T1` and `T2` are two variants of the same enum `E` (including `Int` and `Float` for `Number`) → `E`
7. If one is `(Pair A (List A))` and the other is `Null` → `(List A)`
8. If `T1 = (Values A1 .. An)` and `T2 = (Values B1 .. Bn)` (same arity `n`) → `(Values join(A1, B1) .. join(An, Bn))`
9. Otherwise → **type error!** (Mismatched branches never silently widen to `Any`; if `Any` is genuinely wanted, annotate the enclosing binding/return or use `(the Any ...)`.)

Notice: **no union creation, no silent `Any` leaks, no constraint graph, always terminates in O(depth of type)!**

---

## 5. Bidirectional Typing Rules

The checker maintains a lexical environment `Γ` mapping each `Var` to `(Type, mutable: bool)` plus a narrowing overlay `Δ` mapping unassigned `Var`s to their currently narrowed `Type`.

Every expression form implements two mutually recursive judgments:
- **Synthesis (`Γ ⊢ e ⇒ T`):** Compute `e`'s type bottom-up (used when no expected type is known, e.g., `let` RHS or callee position).
- **Checking (`Γ ⊢ e ⇐ T`):** Verify `e` against an expected type `T` pushed top-down (used for function bodies, annotated `let`s, arguments to known functions, and `if`/`match` arms when an expected type exists).

### Fallback (Subsumption) Rule
When an expression has no specialized `check` rule, synthesize and test subtyping:
```text
  Γ ⊢ e ⇒ T1      T1 <: T2
  ──────────────────────── (Chk-Sub)
          Γ ⊢ e ⇐ T2
```

### Core Expression Rules

#### 1. Literals & Constants
- Numbers, strings, chars, booleans, symbols, keywords, bytevectors, `#nil`, `#none`, `#<void>` synthesize their `Prim` type.
- `'()` synthesizes `Null` (and checks against `(List T)` for any `T` via `Null <: (List T)`).

#### 2. Variables & Assignment (`set!`)
- **Read (`Ref x`):** Looks up `x` in `Δ` (narrowed type if present), else `Γ(x)`.
- **Write (`set! x rhs`):**
  - Requires `x` to be a mutable binding (or non-readonly variable).
  - Checks `Γ ⊢ rhs ⇐ Γ(x)` (using the **original declared type** in `Γ`, never a narrowed type!).
  - Synthesizes `Void`.

#### 3. Bindings (`let`, `letrec`, `define`)
- **Unannotated `let`:** `(let ((x e)) body)` synthesizes `Γ ⊢ e ⇒ T`, binds `x : T` in `Γ`, and checks/synthesizes `body`.
- **Annotated `let`:** `(let (((x : T) e)) body)` checks `Γ ⊢ e ⇐ T`. Required for empty containers and nullable mutable variables (just like Go's `make(map[K]V)` and `var x *T = nil`):
  ```scheme
  (let (((m : (Table Symbol Int)) (make-table))
        ((found : String?) #nil))
    ...)
  ```
- **Top-level / recursive `define`:**
  ```scheme
  (define (distance (a : Point) (b : Point)) : Number
    ...)
  ```
  - Parameter and return annotations are registered in `Γ` *before* checking bodies so mutual recursion works in a single pass.
  - Inside the body, `body` is checked against the declared return type (`Γ, params ⊢ body ⇐ Ret`).

#### 4. Lambdas (Explicit by Default, Inferred for Callbacks)
- **Checking mode (`check` against `(-> (P1 .. Pn) Ret)`):**
  - Unannotated anonymous lambda parameters **inherit `P1 .. Pn` automatically** (just like Rust/Gleam closures):
    ```scheme
    (map (lambda (x) (+ x 1)) xs)   ;; x inferred as Int from xs : (List Int)!
    ```
  - Any explicit parameter annotation `Ai` must satisfy `Pi <: Ai`.
  - Body is checked against `Ret` (or solves `Ret` when `Ret` is a generic return var like `b` in `map`).
- **Synthesis mode (`synth`, e.g., standalone lambda or `define:`):**
  - Parameters must be explicitly annotated (`(typed-lambda ([x Int]) (+ x 1))`), else report `"cannot infer parameter type; add annotation"`.
  - Return type may be omitted and synthesized from the body (or checked against explicit `-> Ret`).

#### 5. Calls & Local Generic Argument Inference
For `(f a1 ... an)`:
1. Synthesize `Γ ⊢ f ⇒ F`.
2. **Non-generic `F = (-> (P1 .. Pn) Ret)`:**
   - Verify argument count (accounting for `#:opt` / `#:rest` / `case->`).
   - Check each argument `Γ ⊢ ai ⇐ Pi` (pushing parameter types into any anonymous lambda arguments!).
   - Result type is `Ret`.
3. **Generic `F = (forall (α1 .. αk) (-> (P1 .. Pn) Ret))`** — **Lightweight 2-Pass Local Matching (No Constraint Solver!):**
   - If explicit type arguments are given via `(inst f T1 .. Tk)`, substitute immediately and check all `ai ⇐ subst(Pi)`.
   - Otherwise:
     - **Pass 1 (Non-lambda args):** Synthesize every argument `ai` that is *not* an unannotated lambda and match `Ti` structurally against `Pi` by plain equality to solve `αj`.
     - **Pass 2 (Lambda args):** Substitute solved `αj` into each remaining `Pi` and `check` each unannotated lambda argument against `subst(Pi)` (pushing known parameter types into the lambda and matching its synthesized body type against any remaining return variable like `β` in `map`!).
   - Any `αj` still unsolved checks against the call's expected return type (if in `check` mode), or reports `"cannot infer type parameter α; use (inst ...)"`.
   - Verify every `ai ⇐ subst(Pi)` and return `subst(Ret)`.

#### 6. Nominal Table Types & Field Access
- **Construction:** `(Point x y)` checks against constructor signature `(-> (Number Number) Point)`.
- **Field Read (`p.x` or `(table-ref p 'x)`):**
  - If `p : S` where `S` is a nominal `struct` or `enum` variant with field `x : F`, synthesizes `F` (no `?` needed — the field is guaranteed present!).
  - If `p : (Table K V)` or `(FrozenTable K V)` with key `k ⇐ K`:
    - `(table-ref p k)` synthesizes **`V?`** (because the key might be absent and return `#nil`!).
    - `(table-ref p k default)` checks `default ⇐ V` (or joins `V` and `default`) and synthesizes `V`!
- **Field Write (`(table-set! p 'y val)` / `(set! p.y val)`):**
  - For nominal `struct`/`enum` variant `S`: **compile-time error** if field `y` was not declared `#:mutable`! Otherwise checks `val ⇐ F`.
  - For `(Table K V)`: checks `k ⇐ K`, `val ⇐ V`. Compile-time error on `(FrozenTable K V)`!

#### 7. Control Flow (`if`, `match`, `rg/loop`, `rg/guard`, `values`, `Coro`)
- **`(if test then else)`:**
  - Synthesize `test ⇒ T_test` (any Scheme value is valid as a condition; optionally warn if `T_test` is always truthy or always falsy!).
  - Compute narrowed environments `Δ_then` and `Δ_else` (see Section 6).
  - In `check` mode against `Expected`: check both `then ⇐ Expected` under `Δ_then` and `else ⇐ Expected` under `Δ_else`.
  - In `synth` mode: synthesize `then ⇒ T1` and `else ⇒ T2`, return `join(T1, T2)`.
- **`(match subj clause ...)`:**
  - Synthesize `subj ⇒ T`.
  - For `T = Enum` (nominal `enum:`): each variant pattern `(Shape:Circle r)` binds `r : Number` directly; **exhaustiveness check** verifies every variant of `Shape` is covered (unless `_` is present).
  - For `T = SymbolEnum` (`#:symbols`): each quoted symbol pattern `'pending` is checked for membership (catching typos!) and verified exhaustive across all declared symbols.
  - For `T = TaggedEnum` (`#:tag 'type`): variant patterns `(Event:message id text)` check `(eq? ev.type 'message)`, bind `id : Int` and `text : String`, and are verified exhaustive across all variants.
  - For `T = (List A)`: `'()` and `(cons h t)` bind `h : A`, `t : (List A)` and together are exhaustive.
  - For `T = U?`: `#nil` and non-nil pattern bind `U` cleanly.
  - For `T = Any`: runtime type patterns (`(Point x y)`, `(? string? s)`, etc.) narrow safely.
- **`(rg/loop name ((v1 init1) ...) body)`:**
  - Loop variables infer from `init` (or take explicit annotations).
  - `(rg/continue name e1 ...)` checks `ei ⇐ Ti` and synthesizes `Never`.
  - `(rg/break name e)` checks `e ⇐ LoopResult` (or joins across all `break`s + normal exit) and synthesizes `Never`.
- **`(rg/guard e body handler)` / `(raise val)`:**
  - `(raise val)` checks `val ⇐ Any` and synthesizes `Never`.
  - `(rg/guard e body handler)` binds `e : Any` (or `Error` if catching only error objects) in `handler`; result is `join(body, handler)` (or both checked against `Expected`).
- **Coroutines:**
  - Inside a coroutine of type `(Coro Y R Ret)`:
    - `(co/yield val)` checks `val ⇐ Y` and synthesizes `R`.
    - Normal return of coroutine thunk checks against `Ret`.
  - `(co/resume co arg)` checks `co ⇐ (Coro Y R Ret)`, `arg ⇐ R`, and returns a typed status enum (e.g., `(CoStep Y Ret)` with variants `Yielded` and `Done`, matching Ragwort's coroutine API).

#### 8. Multiple Values (`Values`, `values`, `let-values`, `receive`)
Multi-values are modeled the **same way Go models multiple return values** — as a **return-only type** requiring zero variadic type packs:

- **Normalization:** `(Values T)` collapses to `T`. Zero values is `(Values)`. Multi-values (`n >= 2`) is `(Values T1 ... Tn)`.
- **Allowed positions:** function return types, tail positions (`if`, `match`, `let`, `rg/guard`, `begin`), the producer of `let-values` / `receive` / `call-with-values`, and discarded statement positions in `begin` (`Seq`).
- **Forbidden positions (compile-time error):**
  - Inside any container (`(List (Values ...))`, `(Values ...)?`) or as a function parameter type.
  - Any single-value expression slot (call operands, `if` test, plain `let` RHS, `set!` RHS) — statically catching Scheme `ValueCount` errors!
  - Generic type variables `α` only match **single-value** types (never `(Values ...)`), keeping generic inference simple.
- **Typing rules:**
  - **`(values e1 ... en)`:** each `ei` must be single-valued; synthesizes `(Values T1 ... Tn)` (or `T1` when `n == 1`, `(Values)` when `n == 0`). In `check` mode against `(Values E1 ... En)`, verifies arity `n` and checks each `ei ⇐ Ei`.
  - **`(let-values ([(a b) expr]) body)`:** synthesizes `expr ⇒ (Values Ta Tb)` (verifying count == 2) and binds `a : Ta`, `b : Tb` in `body` with no extra annotations needed (like Go's `q, r := divmod(10, 3)`).
  - **`(receive consumer producer)` / `(call-with-values producer consumer)`:** checks `producer ⇒ (-> () (Values T1 ... Tn))` and verifies `consumer : (-> (T1 ... Tn) Ret)`.
  - **`Never` & branches:** `Never <: (Values T1 ... Tn)` automatically, so `(if (= b 0) (raise "div by 0") (values q r))` checks cleanly against `(Values Int Int)`.
  - **Zero-allocation Go-style error returns:** Because `cp0` compiles `let-values` / `receive` + `values` directly into registers, functions returning `(Values T (Maybe Error))` get both static type checking and zero heap allocation.

---

## 6. Simple Occurrence Narrowing (Zero Negation Types)

Narrowing applies **only to unassigned local variables** (`!assigned.contains(x)` — the exact same safety rule `cp0` uses!). Because we have no negation types `~T`, narrowing is a tiny, total lookup table:

| Test Expression | Var `x`'s Current Type | Narrowed in `then` (`Δ_then`) | Narrowed in `else` (`Δ_else`) |
|---|---|---|---|
| `x` | `T?` | `T` *(if `Bool` is not in `T`, else unchanged)* | `Nil` *(if `Bool` not in `T`)* |
| `(nil? x)` | `T?` | `Nil` | `T` |
| `(pair? x)` | `(List T)` | `(Pair T (List T))` | `Null` |
| `(null? x)` | `(List T)` | `Null` | `(Pair T (List T))` |
| `(string? x)` *(any `Kind` pred)* | `Any` | `String` *(corresponding type)* | `Any` |
| `(Point? x)` / `(is x Point)` | `Any` | `Point` | `Any` |
| `(Shape:Circle? x)` / `(is x Shape:Circle)` | `Shape` *(nominal enum)* | `Shape:Circle` | `Shape` *(or the sole remaining variant if `Shape` has 2 variants!)* |
| `(eq? x.type 'message)` | `Event` *(tagged enum `#:tag 'type`)* | `Event:message` | `Event` *(or the sole remaining variant if `Event` has 2 variants!)* |
| `(eq? s 'suspended)` | `CoStatus` *(symbol enum)* | `CoStatus` *(verifies `'suspended ∈ CoStatus`!)* | `CoStatus` |
| `(integer? x)` / `(flonum? x)` | `Number` | `Int` / `Float` | `Number` |
| `(not test)` | any | swap `Δ_then` and `Δ_else` | swap `Δ_then` and `Δ_else` |
| `(and a b)` | any | `Δ_then(a)` merged with `Δ_then(b)` | unchanged |
| `(or a b)` | any | unchanged | `Δ_else(a)` merged with `Δ_else(b)` |

Notice how clean `else` stays: instead of inventing scary types like `Any & ~String` or `Shape & ~Circle`, `else` simply keeps `Any` or `Shape` (except for `T?`, `(List T)`, and 2-variant enums where the complement is already a single named type!).

---

## 7. Typed ↔ Untyped & Host Interop

1. **Calling typed code from typed code:** Verified statically via module type signatures. Zero runtime cost.
2. **Using untyped modules from typed code:**
   - Untyped bindings import as `Any` by default, OR via a `(require/typed mod (fn : (-> (Int) String)))` declaration.
   - Converting `Any` to a concrete type uses narrowing (`(if (string? x) ...)` / `match`) or an explicit checked cast `(assert-type String x)` (which emits a single runtime predicate check and raises `wrong-type` if violated — **never** an unchecked cast!).
3. **Host functions (`HostDef`):**
   - Host libraries can optionally attach typed signatures directly to `HostDef` metadata so scripts calling host APIs get full autocomplete and static checking automatically.
4. **No higher-order contract wrappers:**
   - We explicitly do **not** wrap closures in runtime chaperones at typed↔untyped boundaries.
   - If you later want Wasm codegen to *trust* types even when untyped code calls an exported typed function, you only need a thin **argument check shim on the untyped entry point** (one cheap tag check per param at the module boundary, zero cost for typed-to-typed calls!).

---

## 8. Implementation Architecture (Where Everything Lives)

A clean crate/module layout inside `runtime/compiler/src/front/types/` (or a sibling crate `ragwort-types` sharing `Core` & `Kind`):

| File | Responsibility | Est. LOC |
|---|---|---|
| `ty.rs` | `Ty` enum, `TypeId`, interning/normalization (`T?`, `Never`), pretty-printer for errors | ~300 |
| `sub.rs` | The 4 subtyping rules (incl. `Int`/`Float <: Number`) + container variance + `join(T1, T2)` | ~200 |
| `narrow.rs` | Occurrence narrowing table (`extract_facts` for `if`/`and`/`or`/`not`/`pred`) | ~200 |
| `infer.rs` | Lightweight 2-pass local generic call matching (non-lambdas first, then callbacks) | ~240 |
| `check.rs` | Bidirectional `synth` & `check` over `Core`, `match` exhaustiveness, `let`/`define`/`struct`/`enum` | ~600 |
| `env.rs` | `TypeEnv`, built-in prelude/intrinsic signatures, module interface import/export | ~350 |
| **Total** | **Complete single-pass Go/Gleam-style type checker** | **~1,900 LOC** |

---

## 9. Future Synergy with the Optimizer (Optional Phase 2)

Because the type system is sound inside typed modules, you can later feed checked types into the existing compiler pipeline with minimal glue:
1. **`passes/types.rs` seeding:** Attach proven `Kinds` from `Core` onto `L2` parameters and locals — `passes/types.rs` and `cp0` immediately eliminate redundant `pair?`, `table-of-type?`, `number?`, and arity checks!
2. **Direct nominal field offsets:** For `p : Point`, `p.x` is guaranteed to have `Point`'s exact shape, skipping shape/metatable IC checks completely.
3. **Unboxed Wasm locals (`Int` / `Float`):** In `L5` → Wasm codegen, functions whose locals are proven `Int` or `Float` can keep them in raw Wasm `i64`/`f64` locals across tight loops without NaN-boxing/tagging.

---

## 10. Remaining Small Decisions Before Building

1. **Annotation surface syntax:**
   - Colon style: `(define (add (x : Int) (y : Int)) : Int (+ x y))`
   - Or bracket style: `(define (add [x : Int] [y : Int]) -> Int (+ x y))`
   - And explicit generic instantiation syntax: `(map [Int String] ...)` vs `(inst map Int String)`
2. **Falsy values in `(if x ...)` when `x : Bool?`:**
   - Ragwort has **three** falsy values (`#f`, `#nil`, `#none`). For `x : String?`, `#f` isn't in `String?`, so `(if x ...)` cleanly narrows `x` to `String`! For `x : Bool?`, `#f` *is* in `Bool`, so `(if x ...)` only proves `x` is `#t` (`Bool`), while `(nil? x)` distinguishes `#nil` from `#f`.
3. **Module opt-in marker:**
   - Module header option `(module foo #:typed ...)` vs `#typed` file directive vs compiler option.
