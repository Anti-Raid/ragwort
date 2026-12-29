# `cp0` Optimizer (ELI5)

This folder explains how Ragwort's **`cp0`** pass works (`runtime/compiler/src/passes/cp0.rs` and `cp0/*.rs`), written at an intuitive, step-by-step level.

`cp0` is a **Chez Scheme–style single-pass source optimizer** (inspired by Waddell & Dybvig's *"Fast and Effective Procedure Inlining"*). It walks an `L2` AST once from top to bottom and simultaneously does constant propagation, copy propagation, constant folding, algebraic rewrites, branch simplification, table shaping, multi-value elimination, and speculative procedure inlining — because each of those unlocks the others!

---

## Guides in This Folder

1. **You are here (`README.md`)** — Where `cp0` sits in the pipeline, the iterative task-stack engine, pre-pass use counting, and `Cp0Passes` feature flags.
2. **[Inlining, Templates & Speculative Trials](inlining-and-trials.md)** — Zero-cost inlining vs. speculative trials, `MAX_SCORE` / `MAX_EFFORT` limits, lazy lambda operands, guarded module inlining, transactional rollback (`Logged`), and `match` dispatcher resolution (`calls.rs`, `trial.rs`, `copy.rs`).
3. **[Facts, Propagation & Branches](facts-and-branches.md)** — Learning facts from `let` bindings and `if` tests, type-predicate deduction, `(type-of x)` / `or`-chain bitmask collapsing, and `(and a b)` join-point splitting (`lets.rs`, `branches.rs`).
4. **[Constant Folding, Rewrites, Tables & Multi-Values](folding-rewrites-and-tables.md)** — Fuel-bounded folding, evaluation-order-safe intrinsic rewrites, table shapes & frozen-table folding, and `receive` / `values` / `apply` elimination (`prims.rs`, `intrinsics.rs`, `tables.rs`, `values.rs`).

---

## 1. Where `cp0` Sits in the Compiler Pipeline

Before `cp0` runs, the front end has already lowered Scheme into `L0`, copied it to `L1`, fixed `letrec` bindings into `L2`, and optionally split local `case-lambda`s (`Passes::SPLIT`).

![cp0 pipeline placement](diagrams/pipeline.svg)

Notice two clever consequences of this placement:
- **Templates are snapshotted *after* `cp0` + cleanup (`passes/mod.rs`):** When module A exports a helper function, module B inlines an already-simplified template instead of raw source code.
- **Dead-binding cleanup is lazy:** `cp0` drops bindings it folds away (constants, aliases, unused lambdas), while general dead-binding elimination is deferred to the dedicated `prune` pass right after `cp0`.

---

## 2. How the Machine Runs: Two Tables and a Worklist (`cp0.rs`)

If you wrote `cp0` recursively (`fn opt(node) -> Node`), deeply nested code or a long chain of inlined calls could overflow the Rust/Wasm call stack. Instead, Ragwort runs `cp0` as an **iterative state machine** with two AST tables and four stacks:

![cp0 iterative worklist machine](diagrams/machine.svg)

### How `todo` + `vals` mirror recursion
Think of `todo` as a to-do list processed **top-down (LIFO)**, and `vals` as a tray holding finished output nodes:

1. `Cp0::optimize` starts with `todo = [Task::Expr(root)]`.
2. Each step pops one `Task` from `todo` and runs `pass.run(task, &mut then)`.
3. Whatever sub-tasks `run` pushes into `then` get pushed onto `todo` **in reverse order** (`todo.extend(then.drain(..).rev())`), so the *first* task pushed into `then` runs *first*!

For example, optimizing `(seq first second)`:
- `Task::Expr(Seq(first, second))` schedules `then = [Task::Expr(first), Task::Expr(second), Task::Seq]`.
- `todo` runs `Task::Expr(first)` → pushes `first'` onto `vals`.
- `todo` runs `Task::Expr(second)` → pushes `second'` onto `vals`.
- `todo` runs `Task::Seq` → pops `second'` and `first'` from `vals`, drops `first'` if pure, and pushes the combined node onto `vals`.

### Why inlining copies *back* into `src`
When `cp0` inlines a local procedure (whose body is already in `out`) or a template, it copies the body **into `src`** with fresh variable IDs (`copy.rs` / `template.rs`), then schedules `Task::Expr` on it!
- That means inlined code goes through **the exact same single pass** with the caller's constants, branch facts, and variable substitutions already active.
- And because `todo` is an explicit `Vec`, aborting a speculative inlining trial is as simple as `todo.truncate(mark)`!

---

## 3. The Pre-Pass Scan: `Counts::count`

Before running the main loop, `cp0` does one fast linear walk over `src` (`Counts::count` in `cp0.rs`) to build four summaries:

| Table | What it tracks | Why `cp0` needs it |
|---|---|---|
| `uses` (`UseStats`) | `total` occurrences, `valid_calls` (direct calls), `call_arity` (if all calls pass the same arg count), and `kept` flag | Decides if a `lambda` is unused (`total == 0`), single-call (`total == 1 && valid_calls == 1`), or a join point |
| `used` | Set of variables read at least once | If a `set!` targets a variable not in `used`, the assignment is dead and drops to `(seq value #<void>)` |
| `assigned` | Set of variables mutated by `set!` | **Critical safety rule:** almost all facts (`subst`, `truthy_vars`, `pred_facts`, `known_pairs`, `known_tables`, `copyable`) apply **only** to variables *not* in `assigned`! |
| `kept_calls` | Calls at the leaves of `match`-generated dispatchers (`L2::mark_targets`) | Keeps dispatcher chains intact as tiny thunks so `Cp0::dispatched` can resolve them statically without prematurely bloating code |

Two subtle details in `Counts::count`:
- `Node::Set(var, _)` adds **+2** to `total` (not +1) and inserts `var` into `assigned`, guaranteeing a mutated variable never looks like a single-use binding.
- Calls inside `Node::Outside(guards, call)` are **excluded** from `valid_calls` (and never inlined) so post-guard code can never accidentally move back inside an exception `guard`.
- Whenever a trial expands a template or copies a local function into `src`, `count_inlined_uses` runs `Counts::count` on the freshly added subtree and merges those counts into the live maps (logged so an abort cleanly undoes them!).

---

## 4. The `Cp0Passes` Switches (`passes/mod.rs`)

Every optimization family in `cp0` is controlled by a bitflag in `Cp0Passes` — and **any subset must produce semantically identical code** (which makes bisecting compiler bugs trivial):

| Flag | What it enables |
|---|---|
| `BETA` | Inlining direct `((lambda ...) args)` calls and single-use local lambdas (no trial needed) |
| `PROPAGATE` | Replacing unassigned variables bound to constants or other unassigned variables |
| `BRANCHES` | Folding constant `if` / `switch`, learning dominating branch facts, `and`/`or`/`type-of` test rewrites |
| `FOLD` | Compile-time evaluation of pure constant intrinsic calls and `string-interpolate` |
| `REWRITE` | Algebraic intrinsic rules (`(car (cons a b)) => a`), `receive` elimination, table-shape lowering |
| `FACTS` | Tracking `known_pairs`, `known_made`, `known_kinds`, `known_tables`, and applying branch/type facts inside intrinsic rules |
| `WRAPPERS` | Fast-path inlining of 1-operation imported wrapper procedures (like `car`) without a trial |
| `INLINE` | Speculative trial-based inlining for imported templates, own-module templates, and multi-use local procedures |
| `OWN` | Allows `INLINE` to expand templates of the current module's own procedures (subject to `own_inline_limit`) |
| `EXPORT` | Retains templates of exported procedures so downstream modules can inline them |

There is also a special testing flag, `CompilerOptions::abort_trials`, which forces every single trial to run and then **abort** (and disables `WRAPPERS`). The output must match compiling with `INLINE | WRAPPERS` turned off — proving that rollback never leaks a stale fact!
