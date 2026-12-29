# Inlining, Templates & Speculative Trials (ELI5)

Part of the [`cp0` Optimizer Guide](README.md).

This guide explains **how `cp0` decides whether to inline a function call, how it tests an inlining expansion without committing to it, and how it cleanly rewinds everything if the expansion grows too big** (`cp0/calls.rs`, `cp0/trial.rs`, `cp0/copy.rs`, and `cp0/lets.rs`).

---

## 1. The Big Idea: Why Inlining Is Tricky

Inlining a function body at a call site can unlock massive speedups — `(map (lambda (x) (+ x 1)) xs)` or `(square 5)` might fold down to almost nothing!
**The catch:** you don't know *before* optimizing whether an inlined body will shrink to 2 nodes or explode into 200 nodes.

Waddell & Dybvig's classic `cp0` answer (which Ragwort implements) is:
- **Cheap, guaranteed wins** happen directly with **no trial**.
- **Uncertain wins** run inside a **Trial** — `cp0` actually starts optimizing the inlined body, watching its size and work step-by-step. If it stays small, we keep it! If it exceeds the cap, we **hit Ctrl-Z** and emit a normal call instead.

---

## 2. The Four Ways a Call Gets Inlined

When `cp0` visits a call `(f arg0 arg1 ...)`, it checks these cases from cheapest to most general:

### Case A — Direct Lambda & Single-Use Local Lambda (Zero Trial, `BETA`)
1. **Direct lambda (`calls.rs::app`):**
   ```scheme
   ((lambda (x) (+ x 1)) 5)   -->   (let ((x 5)) (+ x 1))   -->   6
   ```
   Handled while both body and arguments are still in `src`, so the body is only optimized **once**, with `x = 5` already known. (Any leading `Let` or `Seq` around the callee floats outside first: `((let (...) f) x) => (let (...) (f x))`.)

2. **Single-use local lambda (`lets.rs::bind` + `calls.rs::callee`):**
   Suppose you have `(let ((f (lambda (x) ...))) (f 5))` where `f` is unassigned, has `uses.total == 1` and `valid_calls == 1`, isn't a dispatcher (`!stats.kept`), and matches arity.
   - When `cp0` visits the `let` binding, it does **not** optimize `f`'s body yet! It parks `(fun, operand)` in `single_use` and moves on.
   - When `cp0` later hits the one call `(f 5)`, it pops `f` from `single_use` and beta-reduces it straight from `src`.
   - **ELI5:** Why wait? Because if we optimized `f` at its `let`, we wouldn't know `x = 5` yet, and we'd end up optimizing `f` twice. Parking it in `single_use` means we optimize `f` **once**, right at its call site!

### Case B — Thin Wrappers & Table-Type Calls (Zero Trial, `WRAPPERS` / `Source::Type`)
- **Thin wrappers (`trial.rs::inline_wrapper`):** Standard-library procedures like `car`, `+`, or `vector-ref` are often 1-line templates whose body is a single `Intrinsic` or `ApplyIntrinsic` (e.g., `(lambda (p) (#%car p))`).
  - Rather than opening a full trial, `inline_wrapper` directly substitutes the arguments into that one intrinsic and hands it to `opt_intrinsic`!
  - **Safety guardrails:** it refuses if any argument is a lazy lambda, a raw `Lambda` (binding it to a local variable matters for downstream inlining), a non-flat rest argument, or if arguments would run out of order, twice, or be dropped when they aren't copyable.
- **Table-type procedures (`trial.rs::integrate_type_call`):** Generated accessors/predicates for a module's table types expand to a single operation, so they expand directly with no trial. (If loading the callee slot might fail because it's checked, the load stays as a dummy `let` binding first so undefined-variable errors still trigger.)

### Case C — Multi-Use Local Procedures (Trial + Copy Back to `src`, `INLINE`)
Suppose `f` is a local `let`-bound lambda called **multiple times**.
1. At its `let`, `f` is optimized normally into `out` and registered in `local_funs`.
2. At each call `(f a b)` (`calls.rs::opt_app` → `trial.rs::integrate_local`), `cp0` starts a **Trial**, calls `copy_clause` (`copy.rs`) to copy `f`'s already-optimized clause **from `out` back into `src`** with brand-new variable IDs and lambda IDs, and optimizes it *again* with `a` and `b`!

### Case D — Imported & Same-Module Procedure Templates (Trial, `INLINE` / `OWN`)
- **Imported procedures (`Source::Import`):** Stored as compact serialized `Inline` templates on imported module values. `expand()` instantiates the clause into `src` with fresh variables and records the inlined call frame for tracebacks (`Placer`).
- **Same-module procedures (`Source::Own`):** Enabled by `Cp0Passes::OWN`, capped across the whole module by `own_inline_limit` (`own_nodes` counts every attempted expansion's template size, even aborted ones, so compile time stays bounded!).
  - **Guarded inlining (`trial.rs::inline_guarded`):** What if another form in the same module might `set!` the top-level procedure variable later? `cp0` wraps the inlined body in a fast pointer check:
    ```scheme
    (f a)
    ;; becomes:
    (let ((g f) (x a))
      (if (eq? g '<expected-procedure>)
          <inlined body using x>
          (g x)))
    ```
    If nobody mutated `f`, the `eq?` succeeds and runs the specialized fast path; if someone reassigned `f`, it falls back cleanly to `(g x)`.

---

## 3. Inside a Speculative Trial (`trial.rs`)

Think of a trial like trying on clothes with a strict budget and a receipt:

![cp0 speculative trial lifecycle](diagrams/trial-flow.svg)

### The Four Smart Tricks That Make Trials Fast & Fair

1. **Per-form trial budget (`16 + nodes / 2`):**
   A form can only *start* at most `16 + src.nodes().len() / 2` trials total. That guarantees worst-case compile time stays **linear** in input size, even on adversarial code.
2. **No self-recursion (`Who`):**
   Each open trial stamps `who` (`Who::Value` for imports, `Who::Slot` for own module procs, `Who::Lambda` for locals). If a trial encounters a call to the same `who` already on `self.trials`, it emits a normal call instead of unrolling recursion forever.
3. **Lazy lambda operands (`Arg::Lazy`, `OperandStart` / `OperandEnd`):**
   Consider `(for-each (lambda (x) <50 lines of user code>) xs)`.
   - If the lambda argument were optimized *inside* the `for-each` trial and counted toward `MAX_SCORE = 48`, the trial would immediately abort — even though those 50 lines were the **caller's own code**, not bloat from `for-each`!
   - So for unguarded template calls, `integrable()` marks fixed-position `Node::Lambda` arguments (up to the first 64 parameters) as **lazy** (left unoptimized in `src` as `Init::Operand`). Guarded calls and local-procedure trials don't use lazy operands.
   - Whenever a lazy operand finally gets optimized (either at its `let` or when inlined via `single_use`), `cp0` brackets it with `Task::OperandStart` and `Task::OperandEnd`. While `trial.open_operands > 0`, **neither tasks nor output nodes count against the enclosing trial** (`trial.uncounted += built`)!
4. **Pre-pruning (`prune`) & Linear Operand Moving (`is_linear`):**
   - **Pre-pruning:** Right after copying a clause into `src` — *before* `count_inlined_uses` — `prune()` folds `if` tests decided by constant arguments, missing optionals (`#<unsupplied>`), or whether a rest list is empty (`null?` / `pair?`). Why before counting? If branch A calls a callback `f` and branch B calls `f`, pruning branch B means `f` now has `valid_calls == 1` — so `f` becomes a zero-cost `single_use` inline!
   - **Linear moving (`is_linear`):** If heavy (non-copyable) operands are each read **exactly once, in exact left-to-right order**, in single-value positions before any side effect, branch, lambda, or `guard`, `bind_operands` marks them `Init::Moved(id)` (`Subst::Node`). When the body hits that parameter, it drops the expression straight in place — zero temp variable, zero `let` overhead!

---

## 4. Transactional Rollback (`Logged` & `LoggedSet`)

Because trials can nest (inlining `f` tries inlining `g` inside it), `cp0` wraps all 14 of its mutable analysis maps and sets (`uses`, `used`, `assigned`, `subst`, `truthy_vars`, `falsy_vars`, `pred_facts`, `single_use`, `local_funs`, `lone_funcs`, `known_pairs`, `known_made`, `known_kinds`, `known_tables`) in `Logged<K, V>` / `LoggedSet<K>`.

- **Zero overhead outside trials:** When `self.trials` is empty, `logging = false` — inserts and removes touch only the underlying `HashMap`/`HashSet` and write nothing to the undo log.
- **On the first open trial:** `set_logging(true)` turns on undo recording. Every mutation pushes `(key, old_value)` onto a flat `Vec`.
- **On `abort()`:** `rewind_logs(&trial.logs)` pops entries back to each log's saved mark, restoring every single map/set, plus `kept_log` (in case a `lone_funcs` binding from an outer `let` frame was stolen), `src_sites`/`out_sites` (inlined traceback spans), `names.sites`, `supply.next_var`, and `rule_depth`/`rule_budget`.
- **What about `out` nodes already allocated by an aborted inner trial?** `out` is append-only (arena-style), so dead nodes from an aborted inner trial are simply ignored — and `outer.uncounted += built - trial.out` ensures the outer trial isn't penalized for its aborted child's dead nodes (while `outer.effort += trial.effort` *does* charge the work spent trying).

---

## 5. `match` Dispatcher Resolution (`mark_targets` & `dispatched`)

Pattern matching (`match`) generates helper thunks that look like a decision tree of zero-arg calls:

```scheme
(let ((try-1 (lambda () (if (point? x) (arm-1) (try-2)))))
  (try-1))
```

If `cp0` naively inlined `try-1` and `arm-1` because they're each called once, nested `match` clauses could duplicate code badly. Instead:
1. During `Counts::count`, `L2::mark_targets` spots any nullary thunk whose body is a pure tree of `if`s ending in nullary `(target)` calls, marks the dispatcher and its targets `kept = true`, and puts the leaf calls in `kept_calls`.
2. Leaf calls (`Task::Kept`) and normal zero-arg calls call `Cp0::dispatched` → `Cp0::picked`, which walks the dispatcher's `if` tree using `cp0`'s currently known branch facts (`decided()`).
3. If the current branch already knows `(not (point? x))`, `(try-1)` resolves straight to `(try-2)` — and keeps following chains of dispatchers until it hits a branch that actually needs a runtime test!
