# Compiler-Enforced Type System — Examples & Walkthrough

Companion to [SPEC.md](SPEC.md). Shows how opt-in-per-`define:` typed functions, untouched untyped `define` code, narrowed `Any` & host calls, sealed shaped tables (`struct:`), enums, rank-1 generics, and first-class typed-payload effects (`(Effect Req Res)`) work together in the same file.

---

## 1. Plain `define` (Untyped) + Opt-In `define:` in the Same File

Plain `(define ...)` stays 100% untouched dynamic Scheme (no module headers needed). Require `scheme/typed` and add `:` (`define:`) to opt any definition into strict static checking:

```scheme
;; Plain `define` — traditional untyped Scheme, works 100% unchanged!
(define (first xs) (car xs))             ;; OK! untyped body can call `car` directly on Any
(define (build-list n)
  (let ((acc '()))
    (let loop ((i 0))
      (when (< i n)
        (set! acc (cons i acc))
        (loop (+ i 1))))
    (display (vector 1 2))
    acc))

;; Runtime-error tests work untouched in plain `define`:
(define (test-type-error)
  (rg/guard (e 'caught) (+ 1 "not-a-number")))
```

Inside a typed `define:`, polymorphic read-only builtins (`display`, `equal?`, `vector-length`) work directly on typed mutable containers without relaxing `AnySafe`:

```scheme
(define: (debug-vec [v (Vector Int)]) -> Void
  (display v)                            ;; OK! display : (forall (a) (-> (a) Void))
  (display (vector-length v)))           ;; OK! vector-length : (forall (a) (-> ((Vector a)) Int))
```

---

## 2. Typed Functions, Narrowing from `Any` & Host Calls

```scheme
;; Verified Int + Float types — zero kind checks and zero dynamic numeric dispatch inside the loop
;; An Int can have any size, so typed Int `+` never overflows
(define: (sum-scaled [n Int] [scale Float]) -> Float
  (let loop (([i Int] 0) ([acc Float] 0.0))
    (if (< i n)
        (loop (+ i 1) (+ acc (* scale (inexact i))))
        acc)))
```

All host functions have type `(-> (Any ...) Any)`, and values from plain `(define ...)` enter typed code at `Any`. Passing `Any` to a typed parameter **requires** a compiler-verified predicate check or `assert-type`:

```scheme
;; Callable from plain `define` / Rust — AnySafe((-> (Any Any) Float)) = true!
(define: (sum-from-dynamic [raw-n Any] [raw-scale Any]) -> Float
  ;; (sum-scaled raw-n raw-scale)        <-- COMPILE ERROR: expected Int, got Any

  ;; Option 1: explicit predicate narrowing (verified statically by `narrow`)
  (if (and (int? raw-n) (float? raw-scale))
      (sum-scaled raw-n raw-scale)       ;; OK! raw-n : Int, raw-scale : Float
      0.0))

;; Untyped `define` can call `sum-from-dynamic`, but CANNOT call `sum-scaled` directly:
(define (legacy-caller a b)
  ;; (sum-scaled a b)                    <-- COMPILE ERROR: `sum-scaled` is not AnySafe
  (sum-from-dynamic a b))                ;; OK!

;; Calling a Rust host function (typed as (-> (Any ...) Any)):
(define: (scale-from-host) -> Float
  (let ((raw (host/get-scale)))          ;; raw : Any
    (sum-scaled 100 (assert-type Float raw))))
```

---

## 3. Sealed Shaped Tables (`struct:`) & `AnySafe` (Fix 1)

A `struct:` is a sealed, strict shaped `Table` whose `TableType` cannot be forged with wrong field types from `Any`:

```scheme
;; Immutable shaped table — AnySafe(Vec2) = true!
(struct: Vec2 ([x Float] [y Float]))

(define: (dot [a Vec2] [b Vec2]) -> Float
  ;; Direct constant-offset TableRecord loads — no hint cell, no shape check!
  (+ (* (table-ref a 'x) (table-ref b 'x))
     (* (table-ref a 'y) (table-ref b 'y))))

;; Passing an immutable Vec2 to plain `define` / Any is allowed:
;; untyped `table-ref` reads 'x/'y cleanly, untyped `table-set!` is blocked by `mutable == 0`,
;; and untyped code cannot call `make-typed-table` on Vec2 with non-Float fields.
(define (inspect v) (table-ref v 'x))
(inspect (Vec2 3.0 4.0))                 ;; OK! Vec2 <: Any
```

Now compare a **mutable** shaped table:

```scheme
;; Mutable typed field — AnySafe(Counter) = false (Fix 1)!
(struct: Counter ([count Int #:mutable]))

(define: (inc! [c Counter]) -> Int
  (let ((next (+ (table-ref c 'count) 1)))
    (table-set! c 'count next)           ;; OK! 'count is mutable and next : Int
    next))

;; (inspect (Counter 0))                 <-- COMPILE ERROR: Counter is not AnySafe
;;                                           (mutable field `count : Int` could be corrupted by untyped `table-set!`)
;; (table-delete! c 'count)              <-- COMPILE ERROR: Counter is a sealed table type
```

---

## 4. Exhaustive Enums & Explicit `(nil? x)` Narrowing

Only **sealed shaped-table enums** and **`#:symbols` enums** are allowed in typed code (`#:tag` plain mutable tables are excluded):

```scheme
(enum: Shape
  (Circle [r Float])
  (Rect   [w Float] [h Float])
  Empty)

(define: (area [s Shape]) -> Float
  (match s
    [(Shape:Circle r) (* 3.141592653589793 (* r r))]
    [(Shape:Rect w h) (* w h)]
    [Shape:Empty      0.0]))             ;; omitting Empty is a compile-time error!

;; A (Nullable T) requires explicit `(nil? x)` (bare `(if x ...)` does NOT narrow (Nullable T)):
(define: (or-zero [x (Nullable Int)]) -> Int
  (if (nil? x)
      0
      x))                                ;; x narrowed from (Nullable Int) -> Int here!
```

---

## 5. Rank-1 Generics, Two-Phase Lambda Inference & Option A

Two-phase generic checking synthesizes non-lambda arguments **once** (`O(AST)` linear time) and checks deferred lambdas against the solved substitution:

```scheme
;; `map` has type: (forall (a b) (-> ((-> (a) b) (List a)) (List b)))
;; Phase 1 synthesizes '(1 2 3) : (List Int) => a = Int
;; Phase 2 checks (lambda (x) (* x 2)) against (-> (Int) b) => x : Int, b = Int!
(define: [doubled (List Int)]
  (map (lambda (x) (* x 2)) '(1 2 3)))

;; Typed mutable vector uses check mode (annotation), whereas unannotated `(vector 1 2)` is `(Vector Any)`:
(define: [nums (Vector Int)] (vector 1 2 3))

;; AnySafe(a) = false prevents generics from laundering typed functions into Any:
;; (define: (launder [a] [x a]) -> Any x) <-- COMPILE ERROR: type variable `a` is not AnySafe

;; Option A forbids silently erasing a typed function into Any:
(define: (double [x Int]) -> Int (* x 2))
;; (define: [dyn-cb Any] double)          <-- COMPILE ERROR: (-> (Int) Int) is not AnySafe

;; Explicit 1-line adapter at the dynamic boundary:
(define: [dyn-cb Any]
  (lambda (x) (double (assert-type Int x)))) ;; OK! (-> (Any) Int) is AnySafe
```

---

## 6. First-Class Typed-Payload Algebraic Effects (`(Effect Req Res)`)

Effects are first-class typed prompt handles — **zero effect rows, zero effect polymorphism, zero function coloring**, and safe with rank-1 generics:

### Top-level monomorphic effect (tail-resumptive — ~10–30 ns, zero continuation capture)

```scheme
(define: [Ask (Effect Void Int)] (make-effect))

(define: (add-config [x Int]) -> Int
  (+ x (perform Ask (void))))            ;; (perform Ask (void)) : Int — zero runtime type checks!

(define: (run-with-config [cfg Int]) -> Int
  (handle (add-config 10)
    [(Ask _ k) (k cfg)]))                ;; tail-resumptive: no continuation allocation!
```

### Generic effect handle + generic `map` (zero type-erasure collision!)

```scheme
;; Each `(make-effect)` creates a fresh unique runtime prompt ID:
;; `(Effect Int Void)` and `(Effect String Void)` can NEVER collide at runtime.
(define: (collect [a] [body (-> ((Effect a Void)) Void)]) -> (List a)
  (let (([yield (Effect a Void)] (make-effect))
        ([acc   (Box (List a))]  (box '())))
    (handle (body yield)
      [(yield v k)
       (set-box! acc (cons v (unbox acc)))
       (k (void))])
    (reverse (unbox acc))))

;; Ordinary generic `map` works inside `handle` with ZERO effect annotations!
(define: [evens (List Int)]
  (collect (lambda (y)
    (map (lambda (x) (perform y (* x 2))) '(1 2 3))
    (void))))
;; => '(2 4 6) : (List Int)
```

`(Effect Int Void)` is invariant and **not** `AnySafe`, so untyped `(define ...)` code can never `(perform y "wrong")` or install a handler that resumes `y` with a wrong type.

---

## 7. How Verified Types Feed L2 / L5 & Wasm (Phase 2)

Existing optimizations continue to apply to plain untyped `(define ...)` code, while typed `(define: ...)` code is far more directly optimizable — immediately eliminating runtime checks on Ragwort's current tagged `Value` runtime:
- Kind checks and dynamic numeric dispatch on `n`, `scale`, `i`, `acc`, `a`, `b`.
- Inline-cache hint cells, shape checks, and epoch checks on `(table-ref a 'x)`.
- Arity checks and entry trampolines on typed calls (`sum-scaled`, `dot`).
- Payload and resume type checks on `(perform Ask ...)` and `(k cfg)`.

And with an optional multi-representation L5 / Wasm backend, `sum-scaled` lowers directly to unboxed SSA without speculative guards:

```text
L5:
  function (v1:i64, v2:f64) -> f64:
    b0:
      v3:i64 = 0
      v4:f64 = 0.0
      jump b1(v3, v4)
    b1(i:i64, acc:f64):
      t:bool = i64.lt i v1
      branch t b2 b3
    b2:
      fi:f64   = f64.convert_i64 i
      p:f64    = f64.mul v2 fi
      acc2:f64 = f64.add acc p
      i2:i64   = i64.add.trap i 1     ; only if range analysis proves that `i` stays small
      jump b1(i2, acc2)
    b3:
      return acc
```
