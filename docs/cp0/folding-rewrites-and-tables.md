# Constant Folding, Rewrites, Tables & Multi-Values (ELI5)

Part of the [`cp0` Optimizer Guide](README.md).

This guide explains **how `cp0` optimizes intrinsic calls — safe constant folding, evaluation-order-preserving algebraic rewrites, table shapes & frozen-table folding, and eliminating `receive` / `values` / `apply` overhead** (`cp0/prims.rs`, `cp0/intrinsics.rs`, `cp0/tables.rs`, and `cp0/values.rs`).

---

## 1. Preparing an Intrinsic Call (`prims.rs::opt_intrinsic`)

Before running any rule on `(prim arg0 arg1 ...)`, `cp0` does two small, high-leverage things:

1. **Float wrappers out of the first argument:**
   Since `arg0` evaluates first and every `let` variable is globally unique (so later arguments can't capture it), `peel()` floats leading `Let` and `Seq` wrappers outside the call:
   ```scheme
   (car (let ((x (f))) (cons x 1)))
   -->  (let ((x (f))) (car (cons x 1)))
   -->  (let ((x (f))) x)
   ```
2. **Protect single-value semantics (`single()`):**
   Every intrinsic call produces **exactly 1 value**, and its arguments are already checked to produce 1 value. Suppose a rewrite turns `(car (cons (g) 1))` into `(g)` in tail position:
   - Before the rewrite, if `(g)` returned 2 values, passing it to `cons` would have raised a `ValueCount` error.
   - After the rewrite, `(g)` is now in tail position, which accepts *any* number of values — silently changing behavior!
   - `single()` checks if the rewritten expression is guaranteed to produce 1 value (constant, var, lambda, `set!`, non-calling intrinsic, or `if`/`let`/`seq` ending in those). If not, it wraps it in `(values expr)` to keep the 1-value check!

---

## 2. The Intrinsic Rewrite Engine (`intrinsics.rs`)

Intrinsics can declare declarative algebraic rules in `ragwort_common_intrinsics::simplify` (e.g., `(car (cons a b)) => a`, `(+ x 0) => x`, `(eq? x '()) => (null? x)`).

`cp0` runs them in `simplified()` under two caps — `MAX_RULE_DEPTH = 8` (nested rule triggers) and `RULE_BUDGET = 4096` (total rewrites per form) — by classifying each argument into a `Source`:

| `Source` | Meaning |
|---|---|
| `Constant(v)` | Literal constant |
| `Call(callee, parts)` | Inline discardable, non-dynamic intrinsic call (e.g. `(cons a b)` directly in arg position) |
| `Bound(callee, nodes)` | Variable recorded in `known_pairs` or `known_made` |
| `Plain` | Anything else |

### Preserving Exact Evaluation Order & Object Identity (`place` + `Event::order`)
Rewriting `(foo (make a b) c)` into something that rearranges or drops `a`, `b`, or `c` is subtle in Scheme:
- What if `a` mutates a variable that `b` reads?
- What if `b` is dropped by the rule, e.g. `(car (cons a (launch-missiles!)))`?
- What if `c` faults before `a` would have faulted?
- What if a rule unpacks `(cons a b)` *and* also uses the whole pair twice (which would allocate **two** pairs with different `eq?` identity)?

`intrinsics.rs` handles every single one cleanly:
1. **Identity check (`Source::remakes`):** Rejects any rewrite that both unpacks an inline `Source::Call` *and* reuses the whole argument more than once.
2. **Slot linearization (`Event::order` + `place`):** Flattens all arguments (and sub-arguments of unpacked calls) into ordered `Slot`s and walks the rewrite body in exact evaluation order:
   - **Constants & unassigned variables (`copyable`)**: copied directly wherever used.
   - **Unused slots (`uses == 0`)**: dropped if pure, or bound to a fresh dummy `let` temporary upfront if effectful (so `(launch-missiles!)` still runs!).
   - **Single-use slots (`uses == 1`)**: inlined straight at their use site **only if** no potentially faulting call precedes them, they appear in original left-to-right index order, *and* no later slot needs an upfront `let` binding (otherwise evaluating the later binding first would reorder them!).
   - **Everything else**: hoisted into upfront `let` bindings in original argument order, and referenced by variable inside the rewrite body.

---

## 3. Safe Constant Folding (`Fold`, `fixed`, `prims.rs`)

When all arguments to a foldable intrinsic (`Traits::FOLD`) are constants, `cp0` can execute the intrinsic **right at compile time**:

- **Fuel & Work Budget (`Fold::begin` / `Fold::end` in `cp0.rs`):**
  - Each compile-time fold gets at most `FOLD_FUEL = 65536` steps — clamped to whatever remains of the compiler's own work allowance (`mc.work_left() / PER_FUEL`).
  - When it finishes, the actual fuel and work spent are charged back against the compile's allowance.
  - If the call raises an error or runs out of fuel (e.g., `(/ 1 0)` or `(expt 2 10000000)`), `cp0` **never fails compilation** — it simply leaves the call to run (and error/consume fuel) at runtime!
- **Immutability Guard (`fixed()`):**
  Unless the intrinsic is `Traits::is_stable()`, `fixed()` walks every constant argument (up to `MAX_FIXED_PARTS = 256` parts) and refuses to fold if it contains any **mutable vector, mutable bytevector, external bytevector, or unknown mutable object** — so compile-time results can never go stale or observe runtime mutation.
- **String Interpolation Folding (`prims.rs::interpolated`):**
  Adjacent constant pieces inside `string-interpolate` are glued together into a single string constant at compile time!
  - Constant strings **always** join.
  - Atomic literals (chars, booleans, symbols, keywords, numbers) join **only** when the printer argument is explicit (not `#f`, which means "use the runtime arena's printer").
- **Built-in Rules in `prims.rs::rules`:**
  - `(not x)` folds to `#f`/`#t` on known truthy/falsy vars or always-truthy expressions (preserving side effects with `seq`).
  - Type predicates fold via `of_kind()` (dominating branch facts), known object makers (`(pair? (cons a b)) => (seq a b #t)`), and lambdas (`(procedure? (lambda ...)) => #t`).
  - `(eq? x x)` / `(eqv? x x)` / `(equal? x x)` folds to `#t` for any unassigned variable `x`.

---

## 4. Tables: Shapes & Frozen-Table Folding (`tables.rs`)

Tables are Ragwort's primary record/map data structure, and `cp0` gives them two big optimizations:

### 1. Compile-Time Table Shapes (`shape_of`, `locked_literal`, `ruled_literal`)
When you write a table literal with constant keys — or an empty `(make-table)` — `cp0` interns a `Shape` once at compile time (`self.shapes` cache) and rewrites the constructor so runtime allocation skips hashing all the keys (and emits an inline empty-table allocator for `(make-table)`):
```scheme
(table 'x 10 'y 20)
-->  (make-shaped-table <Shape(x, y)> 10 20)

(make-table)
-->  (make-shaped-table <Empty Shape>)
```
Even better, if you immediately lock keys, seal, or make that literal strict, `cp0` **bakes those flags right into the `Shape`** at compile time — eliminating the extra runtime mutation call completely!
```scheme
(table-seal! (make-shaped-table <Shape(x, y)> 10 20))
-->  (make-shaped-table <Sealed Shape(x, y)> 10 20)
```
(Same for `table-strict!` and `(table-freeze-keys! tbl 'k ...)`.)

### 2. Frozen-Table Constant Folding (`frozen_rules` & `stored`)
`cp0` recognizes a **statically known frozen table** from three sources (`frozen()`):
1. A quoted frozen `Table` constant (e.g., from an import).
2. A local variable in `known_tables` (bound to `(table-freeze! (make-shaped-table ...))`).
3. An immutable module slot whose earlier top-level definition stored a constant frozen table (`plain_intrinsic` → `stored()` → `Unit::defines_frozen_table`).

On any of these, with constant keys, `cp0` folds:
- `(table-frozen? t)` → `#t`
- `(table-length t)` → constant fixnum
- `(table-has? t 'k)` → `#t` or `#f`
- `(table-ref t 'k default)`:
  - Key present → `(seq default <known-value>)` (still evaluates `default` if it has side effects!).
  - Key missing → `default`!
- `(table-ref t 'k)` (no default):
  - Key present → `<known-value>`.
  - Key missing → `#nil` if non-strict; **left for runtime** if `strict` (so the missing-key error still fires!).

---

## 5. Multi-Value & Rest-List Elimination (`values.rs`)

Scheme's `call-with-values` / `receive` normally allocates a producer thunk and a consumer closure. `cp0` works hard to make multi-value returns **free**:

### Simplifying `(receive consumer producer)` (`values.rs::receive`)
When `consumer` is side-effect-free (`reads_alike`) and `producer` is a zero-arg lambda (or single-use `lone_funcs` var), `cp0` steals `producer`'s body (`taken()`), floats leading `Let`/`Seq` wrappers outside, and rewrites the tail:

| Producer body ends in... | Rewrites to... |
|---|---|
| `(values a b)` | Beta-reduced `(let ((p1 a) (p2 b)) consumer-body)` (or `(consumer a b)`) |
| Single-value expr `e` | Beta-reduced `(let ((p1 e)) consumer-body)` (or `(consumer e)`) |
| `(apply values a ... lst)` | `(apply consumer a ... lst)` |
| `(f x y)` and `consumer` is a fixed-arity lambda (≤ `MAX_TAKEN = 8` params) | `(let ((t (take-values 2 f x y)) (a (taken t 0)) (b (taken t 1))) consumer-body)` — **no consumer closure allocated, values go straight into caller registers!** |
| `(f x y)` with any other consumer | `(receive consumer f x y)` (no producer thunk allocated!) |

### Simplifying Front-End `take-values` (`receive_of` & `received`)
When the front end emits `(let ((t (take-values n (lambda () body)))) (let ((a (taken t 0)) ...) rest))`:
- If `body` ends in `(values e1 ... en)` → binds `a = e1`, ... directly via `open_let`!
- If `body` ends in a call `(f x ...)` → rewrites to `(take-values n f x ...)` directly (no thunk!).
- **Multi-branch producer (`passes` + `passed_to`):** If `body` ends in an `if` tree (very common after inlining a helper that returns `(values ...)` on each branch!), `cp0` turns `rest` into a tail-called **join lambda** `j(a, b, ...)` and rewrites every branch of the `if` to pass its values directly to `(j v1 v2 ...)` (or `take-values` then call `j`) — keeping everything in the same frame with zero thunk allocation!

### Spreading Known Rest Lists (`spread` & `Task::ApplyIntrinsic`)
When an inlined variadic procedure builds its rest parameter via `cons`, `trial.rs::bind_operands` binds each pair to a fresh variable so `known_pairs` tracks the entire chain (up to `MAX_REST_INLINE = 16` elements).
Later, when `cp0` hits `(apply #%prim a ... rest-list)` (`Task::ApplyIntrinsic`), `spread()` walks `known_pairs` and `cons` nodes back into a flat `Vec` of arguments and converts `ApplyIntrinsic` into a direct `opt_intrinsic(prim, args)` call — unlocking all of `cp0`'s folding and rewrite rules on variadic calls like `(apply + 1 xs)`!
