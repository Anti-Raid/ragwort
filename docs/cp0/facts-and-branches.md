# Facts, Propagation & Branches (ELI5)

Part of the [`cp0` Optimizer Guide](README.md).

This guide explains **what facts `cp0` learns as it walks `let` bindings and `if` tests, how it proves or eliminates downstream checks, and how it restructures complex boolean conditions without duplicating code** (`cp0/lets.rs` and `cp0/branches.rs`).

---

## 1. The Golden Rule of Facts: Unassigned Variables Only

In Scheme, variables are lexically scoped and **usually never mutated**. Whenever a variable `x` is **not** in `self.assigned` (no `set!` anywhere in the form targets `x`), its value never changes for its entire lifetime!

That one guarantee unlocks almost every fact `cp0` tracks:
- If `x` *is* in `assigned`, `cp0` plays it 100% safe and refuses to propagate or attach branch facts to `x`.
- If `x` is *not* in `assigned`, anything `cp0` learns at `x`'s binding or along a dominating `if` branch stays true everywhere underneath.

---

## 2. Learning Facts at `let` Bindings (`lets.rs`)

When `cp0` optimizes `(let ((x init) ...) body)`, each binding goes through `bind()` → `bound()` in order so earlier bindings inform later ones and `body`:

### Copy & Constant Propagation (`PROPAGATE`)
- **`(let ((x 42)) ...)`:** Records `subst[x] = Subst::Quote(42)` and **drops the `let` binding completely**! Every `Node::Ref(x)` turns straight into `42`.
- **`(let ((x y)) ...)`** (when `y` is also unassigned): Records `subst[x] = Subst::Var(y)` and drops the binding! Every read of `x` reads `y` directly.
- **Dead `set!` (`Task::Set`):** If `(set! x expr)` targets a variable not in `self.used` (nothing ever reads it), `cp0` drops the write and keeps only `(seq expr #<void>)` so side effects in `expr` still run.

### Remembering Constructed Values (`FACTS`: `learn_made` & `remember_made`)
Even when a binding *does* stay in the `let`, `cp0` remembers what shape of object it built so later operations can peek inside:

| Fact Map | Triggered by | What it unlocks later |
|---|---|---|
| `known_pairs` | `(let ((p (cons a b))) ...)` where `a`, `b` are copyable | `(car p) => a`, `(cdr p) => b`, `(pair? p) => #t`, and `(apply f p)` spreading! |
| `known_made` | Any constructing intrinsic (`Traits::CONSTRUCTS`) with copyable args | Exposes sub-arguments to intrinsic simplification rules (`intrinsics.rs`) |
| `known_kinds` | `(let ((t (type-of expr))) ...)` | Rewrites `(eq? t 'pair)` or `(member t '(pair null))` into direct kind checks! If `expr` isn't already an unassigned var, `learn_made` binds `expr` to a fresh temp first so the later check can test it safely. |
| `known_tables` | `(let ((tbl (table-freeze! (make-shaped-table shape v ...)))) ...)` (or module-slot load of a known frozen table) | Folds `table-ref`, `table-has?`, `table-length`, `table-frozen?` right to constants! Non-copyable field values are hoisted into fresh `let` temps so reads can copy them. |
| `local_funs` / `lone_funcs` | `(let ((f (lambda ...))) ...)` | `local_funs` enables trial inlining; `lone_funcs` (when `uses.total == 1`) lets `receive` / `pass` steal and move `f`'s body directly and delete the `let` binding (`taken()`). |

### Clean Effect Sequencing (`seq` & `seq_all`)
Whenever `cp0` needs to keep an expression only for its side effects before returning `second`, it calls `seq(first, second)`:
- Pure expressions are dropped completely (`is_pure`).
- Nested `Seq`s, discardable intrinsics (like `(+ a b)` whose result is ignored, keeping only effectful args), and `if`/`switch` with pure arms are unpacked down to just the actually-effectful sub-expressions.
- If **0** effects remain → returns `second`.
- If **1** effect remains → returns `Seq(effect, second)`.
- If **2+** effects remain → packs them into a single flat `Let` with fresh dummy variables instead of a deeply nested chain of `Seq` nodes!

---

## 3. Flow-Sensitive Branch Learning (`branches.rs::simplify_if`)

When `cp0` optimizes `(if test then else)`, it optimizes `test` first and then runs a simplification loop on `test`:

### Step 1: Simplify or Fold the Test
1. **Constant folding:** `(if #f a b) => b`, `(if 42 a b) => a` (in Ragwort, `#f`, `#nil`, and `#none` are falsy; everything else is truthy).
2. **Already-known variable:** If `test` is `var` and `var` is in `truthy_vars` → jump straight to `then`; if in `falsy_vars` → jump straight to `else`.
3. **Always-truthy test:** `(if (cons a b) then else) => (seq (cons a b) then)` — keeps any side effects in `test`, drops the dead `else`.
4. **Flip `not`:** `(if (not x) then else) => (if x else then)` and re-loop!
5. **Hoist `seq`:** `(if (seq e c) then else) => (seq e (if c then else))` and re-loop!
6. **Identical branches (`branches()`):** After both arms are built, if `then` and `else` are the exact same constant or variable, `(if test x x) => (seq test x)`.
7. **Other control-flow folds (`cp0.rs`):**
   - Constant `switch` index folds straight to its matching arm (or default).
   - Pure `guard` body (`Task::Guard`): if `body` can never fault (`is_pure`), the `guard` wrapper vanishes completely!

### Step 2: Learn Facts for Each Branch (and Undo Them After!)
Because `cp0` is iterative, it scopes branch facts using paired continuation tasks:

![cp0 branch fact scoping](diagrams/branch-facts.svg)

Three extra smarts here:
- **Truthiness (`VarElse` / `VarDone`):** On `(if v then else)`, `then` learns `truthy_vars.insert(v)` and `else` learns `falsy_vars.insert(v)` (noting `v` is one of `#f`/`#nil`/`#none`, without assuming which one).
- **Sole-value predicates:** If `pred` only matches a single unique runtime value (`null?` → `'()`, `nil?` → `#nil`, `none?` → `#none`, `void?` → `#<void>`), the `then` branch also sets `subst[v] = Subst::Quote(sole_value)`! So inside `(if (null? xs) (foo xs) ...)`, `xs` literally becomes `'()`.
- **Predicate deduction (`of_kind`):** Inside any branch, asking whether `(Q x)` holds checks three logical rules against `pred_facts`:
  1. **Implication:** `P` holds and `P => Q` → `Q` is **`#t`** (e.g., `fixnum?` ⇒ `number?`).
  2. **Contrapositive:** `P` is false and `Q => P` → `Q` is **`#f`** (e.g., not `number?` ⇒ not `fixnum?`).
  3. **Disjointness:** `P` holds and `P ⊥ Q` → `Q` is **`#f`** (e.g., `pair?` ⇒ not `string?`).

---

## 4. Collapsing Type Dispatch (`kind_named` & `kinds_joined`)

Dynamic code and `case`/`match` macros love checking types in two patterns that `cp0` turns into a **single tag/bitmask instruction**:

1. **`type-of` comparisons (`kind_named`):**
   ```scheme
   (let ((t (type-of x)))
     (if (eq? t 'pair) ...))             -->  (if (pair? x) ...)

   (let ((t (type-of x)))
     (if (member t '(pair null)) ...))   -->  (if (kind-in? x <pair|null>) ...)
   ```
   (This only runs in boolean `if` test position, since `member` normally returns a sublist rather than `#t`!)

2. **`or`-chains of type predicates (`kinds_joined`):**
   An `or` macro expands to `(let ((t a)) (if t t b))`. When every arm checks a kind predicate (or `kind-in?`) on the same unassigned variable `x`, `kinds_joined` ORs all the `Kinds` bitsets together into a single check:
   ```scheme
   (or (null? x) (pair? x))   -->   (kind-in? x <null|pair>)
   ```

---

## 5. Normalizing `(and a b)` Without Code Bloat (`split_other`)

In Scheme, `(and a b)` expands to `(let ((t a)) (if t b t))` or `(if a b #f)`.
If you leave that inside `(if (and a b) then else)`, the outer `if` only sees a single opaque test — so `b` doesn't get to jump straight to `then`/`else`, and `then` doesn't learn facts from *both* `a` and `b`!

So `simplify_if` rewrites:
```scheme
(if (and a b) then else)   -->   (if a (if b then else) else)
```

**Wait — what if `else` is 40 lines of code?!** Copying `else` into both branches would double code size (and exponentially blow up chained `(and a b c d)`!).

`cp0`'s solution (`split_other` + `joined` + `Task::BranchJoined`) is super clever:
- If `else` is a **constant or variable**: just copy it (tiny, 1 node).
- If `else` is **already a join call**: just call the same join again!
- Otherwise (**any bigger expression**): wrap `else` in a zero-argument **join lambda** marked `join: true`, and call it from both arms:
  ```scheme
  (let ((j (lambda () <big else>)))
    (if a
        (if b then (j))
        (j)))
  ```
- **Why this costs zero runtime overhead:**
  1. `j` is built *before* the `if` so its body doesn't accidentally inherit facts from `a` or `b`.
  2. Every call `(j)` is in tail position of the `if`, so the downstream **`contify` pass** turns `j` into a plain local jump block — **no closure is ever allocated, and `else` is emitted only once!**
  3. When a template containing that join is later expanded and one arm gets pruned so `j` only has 1 call left, `is_join` stops treating it as a join and `single_use` inlines it right back!
  4. The join's `let`, `lambda`, and calls are **uncounted** (`self.uncount(2)`) from any active inlining trial, because they compile down to a basic block jump, not extra instructions.
