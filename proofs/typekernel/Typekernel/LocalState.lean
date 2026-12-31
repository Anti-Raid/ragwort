import Typekernel.NumberExamples

/-!
# Local variables with `set!` in total code

A `set!` cannot be total by itself: a proof that `x` is 1 would be wrong after `(set! x 2)`. But a function that only assigns its own local variables
always gives the same result for the same arguments. So the elaborator translates it: each `set!` makes a new variable, and a loop becomes a function that
takes the variables as arguments. The kernel sees ordinary total code.

This file has a small language with two variables `x` and `y`, assignments, `if` and loops that count down. `Stmts.imperative` keeps the `set!`s, and
`Stmts.pure` is the translation. **Both always end in the same way** (`same_outcome`), also with the same overflow errors, and the translation is accepted as
total code (`pure_accepted`).

A variable that a stored or returned `lambda` also uses, a module variable, a box and a mutable field cannot be translated like this: others see them change.
-/

namespace Typekernel.Core.LocalState

open Term

/-! ## The language -/

inductive Op where
  | add | sub | mul

def Op.num : Op → NumOp
  | .add => .add | .sub => .sub | .mul => .mul

def Op.apply : Op → Int → Int → Int
  | .add, m, n => m + n | .sub, m, n => m - n | .mul, m, n => m * n

/-- An expression of the type `Int` -/
inductive Expr where
  | lit (n : Int)
  | x | y
  | op (o : Op) (a b : Expr)

inductive Cond where
  | less (a b : Expr)
  | equal (a b : Expr)

inductive Stmts where
  | done
  | setX (value : Expr) (rest : Stmts)
  | setY (value : Expr) (rest : Stmts)
  | ite (test : Cond) (yes no : Stmts) (rest : Stmts)
  /-- Runs `body` as often as `count` says, or never if it is below 1. -/
  | loop (count : Expr) (body : Stmts) (rest : Stmts)

/-! ## What a program means

A result is the two variables, or nothing after an overflow. -/

def Expr.value (m n : Int) : Expr → Option Int
  | .lit k => some k
  | .x => some m
  | .y => some n
  | .op o a b => (a.value m n).bind fun v => (b.value m n).bind fun w => if fitsInt (o.apply v w) then some (o.apply v w) else none

def Cond.value (m n : Int) : Cond → Option Bool
  | .less a b => (a.value m n).bind fun v => (b.value m n).bind fun w => some (decide (v < w))
  | .equal a b => (a.value m n).bind fun v => (b.value m n).bind fun w => some (decide (v = w))

def times (f : Int → Int → Option (Int × Int)) : Nat → Int → Int → Option (Int × Int)
  | 0, m, n => some (m, n)
  | k + 1, m, n => (f m n).bind fun r => times f k r.1 r.2

def Stmts.result : Stmts → Int → Int → Option (Int × Int)
  | .done, m, n => some (m, n)
  | .setX e s, m, n => (e.value m n).bind fun v => s.result v n
  | .setY e s, m, n => (e.value m n).bind fun v => s.result m v
  | .ite c a b s, m, n => (c.value m n).bind fun t => (if t then a.result m n else b.result m n).bind fun r => s.result r.1 r.2
  -- Both versions compute `count - 1` before the first round.
  | .loop e b s, m, n => (e.value m n).bind fun k =>
    if fitsInt (k + -1) then (times b.result k.toNat m n).bind fun r => s.result r.1 r.2 else none

/-! ## The two versions

`i` and `j` are where `x` and `y` are. -/

abbrev intOp (ε : Mode) (o : NumOp) (a b : Term) : Term := node (.app ε) (prim (.arith o .fixed)) (arg .many a (arg .many b done))

def Expr.term (ε : Mode) (i j : Nat) : Expr → Term
  | .lit n => int n
  | .x => var i
  | .y => var j
  | .op o a b => intOp ε o.num (a.term ε i j) (b.term ε i j)

def Cond.term (ε : Mode) (i j : Nat) : Cond → Term
  | .less a b => intOp ε .less (a.term ε i j) (b.term ε i j)
  | .equal a b => intOp ε .equal (a.term ε i j) (b.term ε i j)

/-- Whether a loop with `k` rounds left goes on: `0 ≤ k - 1 < k`. The test is also the proof that the rounds get fewer. -/
abbrev goesOn (k : Term) : Term := inRange (previous k) k
abbrev isTrue (t : Term) : Term := eq (base .bool) t yes
abbrev isFalse (t : Term) : Term := eq (base .bool) t no

/-- With `set!` -/
def Stmts.imperative : Stmts → (i j : Nat) → Term
  | .done, _, _ => lit .void
  | .setX e s, i, j => letRun .many false (base .void) (node .assign (var i) (e.term .prog i j)) (s.imperative (i + 1) (j + 1))
  | .setY e s, i, j => letRun .many false (base .void) (node .assign (var j) (e.term .prog i j)) (s.imperative (i + 1) (j + 1))
  | .ite c a b s, i, j => letRun .many false (base .void)
      (Term.ite (c.term .prog i j) (isTrue yes) (a.imperative (i + 1) (j + 1)) (isTrue yes) (b.imperative (i + 1) (j + 1))) (s.imperative (i + 1) (j + 1))
  -- `(letrec ((again (lambda (k) (if (goes-on k) (begin body (again (- k 1))))))) (again count))`
  | .loop e b s, i, j => letRun .many false (base .void)
      (Term.letRec (pi .many (base .int) (ret .prog (base .void)))
        (lam .many (base .int) (body .prog (Term.ite (goesOn (var 0)) (isTrue (goesOn (var 0)))
          (letRun .many false (base .void) (b.imperative (i + 3) (j + 3)) (callProg (var 3) (one (previous (var 2)))))
          (isFalse (goesOn (var 0))) (lit .void))))
        (callProg (var 0) (one (e.term .prog (i + 1) (j + 1)))))
      (s.imperative (i + 1) (j + 1))

abbrev loopType : Term := pi .many (base .int) (pi .many (base .int) (pi .many (base .int) (ret .total (base .int))))
abbrev loopSelf : Term := selfType .ints (base .int) (var 2) loopType

/-- As total code. `k` is what comes after the statements. It gets the number of new variables since it was made, and where `x` and `y` are now. -/
def Stmts.pure : Stmts → (up i j : Nat) → (k : Nat → Nat → Nat → Term) → Term
  | .done, up, i, j, k => k up i j
  | .setX e s, up, i, j, k => letIn .many (base .int) (e.term .total i j) (s.pure (up + 1) 0 (j + 1) k)
  | .setY e s, up, i, j, k => letIn .many (base .int) (e.term .total i j) (s.pure (up + 1) (i + 1) 0 k)
  | .ite c a b s, up, i, j, k => Term.ite (c.term .total i j) (isTrue (c.term .total i j)) (a.pure (up + 1) (i + 1) (j + 1) fun up i j => s.pure up i j k)
      (isFalse (c.term .total i j)) (b.pure (up + 1) (i + 1) (j + 1) fun up i j => s.pure up i j k)
  -- `(define (loop k x y) (if (goes-on k) (let (new x and y from the body) (loop (- k 1) x y)) rest))`
  | .loop e b s, up, i, j, k => app (fix 3 (lam .many (base .int) (lam .many (base .int) (lam .many (base .int) (lam .many loopSelf (body .total
      (Term.ite (goesOn (var 3)) (isTrue (goesOn (var 3)))
        (b.pure 0 3 2 fun up i j => app (var (up + 1)) (arg .many (previous (var (up + 4))) (arg .many (var i) (arg .many (var j) (arg .erased (var up) Term.done)))))
        (isFalse (goesOn (var 3))) (s.pure (up + 5) 3 2 k))))))))
      (arg .many (e.term .total i j) (arg .many (var i) (arg .many (var j) Term.done)))

/-- `(lambda ([x Int] [y Int]) (let ((x x)) (let ((y y)) statements result)))`, where the inner `x` and `y` are assigned -/
def imperative (s : Stmts) (result : Expr) : Term :=
  lam .many (base .int) (lam .many (base .int) (body .prog (letRun .many true (base .int) (var 1) (letRun .many true (base .int) (var 1)
    (letRun .many false (base .void) (s.imperative 1 0) (result.term .prog 2 1))))))

def pure (s : Stmts) (result : Expr) : Term :=
  lam .many (base .int) (lam .many (base .int) (body .total (s.pure 0 1 0 fun _ i j => result.term .total i j)))

/-- How a call ends. -/
def outcome (s : Stmts) (result : Expr) (m n : Int) : Outcome :=
  match (s.result m n).bind fun r => result.value r.1 r.2 with
  | some v => .done (.lit (.int v))
  | none => .raised (.lit (.string "overflow"))

abbrev callPure (s : Stmts) (result : Expr) (m n : Int) : Term := call2 (pure s result) (int m) (int n)
abbrev callImperative (s : Stmts) (result : Expr) (m n : Int) : Term := callProg (imperative s result) (arg .many (int m) (arg .many (int n) done))

/-! ## Examples -/

/-- `y` rounds of `x := x + x`, and then `x - 1` if `x` is above 100 -/
def doubling : Stmts := .loop .y (.setX (.op .add .x .x) .done) (.ite (.less (.lit 100) .x) (.setX (.op .sub .x (.lit 1)) .done) .done .done)

#guard (callPure doubling .x 3 4).shown = .value (.int 48)
#guard (callImperative doubling .x 3 4).shown = .value (.int 48)
#guard (callPure doubling .x 3 10).shown = .value (.int 3071)
#guard (callImperative doubling .x 3 10).shown = .value (.int 3071)
#guard ((callPure doubling .x 1 70).run 9000).show = .error "overflow"
#guard ((callImperative doubling .x 1 70).run 9000).show = .error "overflow"

/-- A loop in a loop, in which both variables change: `y` is the sum of all `x` below the first `x`. -/
def nested : Stmts := .loop .x (.setX (.op .sub .x (.lit 1)) (.loop .x (.setY (.op .add .y (.lit 1)) .done) .done)) .done

#guard ((callPure nested .y 6 0).run 9000).show = .value (.int 15)
#guard ((callImperative nested .y 6 0).run 9000).show = .value (.int 15)
#guard (callPure nested .y (-3) 7).shown = .value (.int 7)

-- Types can compute with the translation, like with any total function.
#guard equalAt {} 200 [] (callPure doubling .x 3 4) (int 48) (base .int)
#guard !equalAt {} 200 [] (callPure doubling .x 3 4) (int 47) (base .int)

/-! ## Runs that end -/

abbrev number (n : Int) : Value := .lit (.int n)
abbrev overflow : Outcome := .raised (.lit (.string "overflow"))

def Leads (s : State) (o : Outcome) : Prop := ∃ n, State.run n s = o

theorem Leads.step {s s' : State} {o : Outcome} (h : s.step = .next s') (l : Leads s' o) : Leads s o := by
  obtain ⟨n, l⟩ := l
  exact ⟨n + 1, by simp only [State.run, h]; exact l⟩

theorem Leads.stop {s : State} {o : Outcome} (h : s.step = o) (last : ∀ s', o ≠ .next s') : Leads s o := by
  refine ⟨1, ?_⟩
  cases o <;> first | exact absurd rfl (last _) | simp only [State.run, h]

/-- The variable `i` has the value `n`, directly or in the heap. -/
def Holds (env heap : List Value) (i : Nat) (n : Int) : Prop :=
  env[i]? = some (number n) ∨ ∃ a, env[i]? = some (.cell a) ∧ heap[a]? = some (number n)

theorem Holds.under {env heap : List Value} {i : Nat} {n : Int} (h : Holds env heap i n) (v : Value) : Holds (v :: env) heap (i + 1) n := h

theorem Holds.read {env heap : List Value} {i : Nat} {n : Int} (h : Holds env heap i n) (frames : List Frame) {o : Outcome}
    (l : Leads ⟨.value (number n), frames, heap⟩ o) : Leads ⟨.eval env (var i), frames, heap⟩ o := by
  refine .step ?_ l
  rcases h with h | ⟨a, h, h'⟩
  · simp only [State.step, State.eval, h]; rfl
  · simp only [State.step, State.eval, h, h']; rfl

section
variable {env heap : List Value} {frames : List Frame} {o : Outcome}

theorem overflows (free : State.findGuard frames = none) (c : Control) : State.fail ⟨c, frames, heap⟩ "overflow" = overflow := by
  simp only [State.fail, State.raise, free]

/-- An operation with two arguments that lead to numbers. -/
theorem two_run {ε : Mode} {op : NumOp} {a b : Term} {v w : Option Int}
    (ha : ∀ {frames o}, State.findGuard frames = none → (∀ n, v = some n → Leads ⟨.value (number n), frames, heap⟩ o) → (v = none → o = overflow) →
      Leads ⟨.eval env a.erase, frames, heap⟩ o)
    (hb : ∀ {frames o}, State.findGuard frames = none → (∀ n, w = some n → Leads ⟨.value (number n), frames, heap⟩ o) → (w = none → o = overflow) →
      Leads ⟨.eval env b.erase, frames, heap⟩ o)
    (free : State.findGuard frames = none)
    (next : ∀ m n, v = some m → w = some n → Leads ⟨.value (number n), .argument false env (.prim (.arith op .fixed)) [number m] Term.done :: frames, heap⟩ o)
    (bad : v = none ∨ w = none → o = overflow) : Leads ⟨.eval env (intOp ε op a b).erase, frames, heap⟩ o := by
  refine .step (s' := ⟨.eval env (prim (.arith op .fixed)), .callee false env (arg .many a.erase (arg .many b.erase Term.done)) :: frames, heap⟩) rfl ?_
  refine .step (s' := ⟨.value (.prim (.arith op .fixed)), .callee false env (arg .many a.erase (arg .many b.erase Term.done)) :: frames, heap⟩) rfl ?_
  refine .step (s' := ⟨.eval env a.erase, .argument false env (.prim (.arith op .fixed)) [] (arg .many b.erase Term.done) :: frames, heap⟩) rfl ?_
  refine ha free (fun m hm => ?_) fun h => bad (.inl h)
  refine .step (s' := ⟨.eval env b.erase, .argument false env (.prim (.arith op .fixed)) [number m] Term.done :: frames, heap⟩) rfl ?_
  exact hb free (fun n hn => next m n hm hn) fun h => bad (.inr h)

theorem Expr.runs {ε : Mode} {i j : Nat} {m n : Int} (hx : Holds env heap i m) (hy : Holds env heap j n) (e : Expr) : ∀ {frames o},
    State.findGuard frames = none → (∀ v, e.value m n = some v → Leads ⟨.value (number v), frames, heap⟩ o) → (e.value m n = none → o = overflow) →
    Leads ⟨.eval env (e.term ε i j).erase, frames, heap⟩ o := by
  induction e with
  | lit k => exact fun _ next _ => .step rfl (next k rfl)
  | x => exact fun _ next _ => hx.read _ (next m rfl)
  | y => exact fun _ next _ => hy.read _ (next n rfl)
  | op o a b iha ihb =>
    intro frames out free next bad
    refine two_run iha ihb free (fun v w hv hw => ?_) fun h => bad (by rcases h with h | h <;> simp [Expr.value, h])
    have value : (Expr.op o a b).value m n = if fitsInt (o.apply v w) then some (o.apply v w) else none := by simp [Expr.value, hv, hw]
    have step : State.step ⟨.value (number w), .argument false env (.prim (.arith o.num .fixed)) [number v] Term.done :: frames, heap⟩ =
        if fitsInt (o.apply v w) then .next ⟨.value (number (o.apply v w)), frames, heap⟩ else State.fail ⟨.value (number w), frames, heap⟩ "overflow" := by
      cases o <;> rfl
    by_cases fits : fitsInt (o.apply v w) = true
    · rw [ite_eq_left fits] at value step
      exact .step step (next _ value)
    · rw [ite_eq_right fits] at value step
      cases bad value
      exact .stop (step.trans (overflows free _)) fun _ h => by cases h

theorem Cond.runs {ε : Mode} {i j : Nat} {m n : Int} (hx : Holds env heap i m) (hy : Holds env heap j n) (c : Cond)
    (free : State.findGuard frames = none) (next : ∀ t, c.value m n = some t → Leads ⟨.value (.lit (.bool t)), frames, heap⟩ o)
    (bad : c.value m n = none → o = overflow) : Leads ⟨.eval env (c.term ε i j).erase, frames, heap⟩ o := by
  cases c with
  | less a b =>
    exact two_run (Expr.runs hx hy a) (Expr.runs hx hy b) free (fun v w hv hw => .step rfl (next _ (by simp [Cond.value, hv, hw])))
      fun h => bad (by rcases h with h | h <;> simp [Cond.value, h])
  | equal a b =>
    exact two_run (Expr.runs hx hy a) (Expr.runs hx hy b) free (fun v w hv hw => .step rfl (next _ (by simp [Cond.value, hv, hw])))
      fun h => bad (by rcases h with h | h <;> simp [Cond.value, h])

/-- `(- k 1)` -/
theorem previous_runs {q : Nat} {k : Int} (hk : Holds env heap q k) (fits : fitsInt (k + -1) = true) (free : State.findGuard frames = none)
    (next : Leads ⟨.value (number (k + -1)), frames, heap⟩ o) : Leads ⟨.eval env (previous (var q)).erase, frames, heap⟩ o :=
  Expr.runs (ε := .total) (i := q) (j := q) hk hk (.op .add .x (.lit (-1))) free (fun v hv => by simp [Expr.value, Op.apply, fits] at hv; subst hv; exact next)
    fun h => by simp [Expr.value, Op.apply, fits] at h

/-- The test of a loop -/
theorem goesOn_runs {q : Nat} {k : Int} (hk : Holds env heap q k) (free : State.findGuard frames = none)
    (next : fitsInt (k + -1) = true → Leads ⟨.value (.lit (.bool (decide (0 < k)))), frames, heap⟩ o) (bad : fitsInt (k + -1) = false → o = overflow) :
    Leads ⟨.eval env (goesOn (var q)).erase, frames, heap⟩ o := by
  let less := (Cond.less (.op .add .x (.lit (-1))) .x).term .total (q + 1) (q + 1)
  let branches : Term := node .branches (.bind .branch hole no) (.bind .branch hole less.erase)
  refine .step (s' := ⟨.eval env ((Cond.less (.op .add .x (.lit (-1))) (.lit 0)).term .total q q).erase, .test env branches :: frames, heap⟩) rfl ?_
  by_cases fits : fitsInt (k + -1) = true
  · refine Cond.runs hk hk _ free (fun t ht => ?_) fun h => by simp [Cond.value, Expr.value, Op.apply, fits] at h
    simp [Cond.value, Expr.value, Op.apply, fits] at ht
    by_cases negative : k + -1 < 0
    · have : t = true := by rw [← ht]; simpa using negative
      subst this
      refine .step (s' := ⟨.eval (.hole :: env) no, frames, heap⟩) rfl (.step (s' := ⟨.value (.lit (.bool false)), frames, heap⟩) rfl ?_)
      rw [← show decide (0 < k) = false from decide_eq_false (by omega)]
      exact next fits
    · have : t = false := by rw [← ht]; simpa using negative
      subst this
      refine .step (s' := ⟨.eval (.hole :: env) less.erase, frames, heap⟩) rfl ?_
      refine Cond.runs (hk.under .hole) (hk.under .hole) _ free (fun t ht => ?_) fun h => by simp [Cond.value, Expr.value, Op.apply, fits] at h
      simp [Cond.value, Expr.value, Op.apply, fits] at ht
      have : t = decide (0 < k) := by rw [← ht]; exact decide_eq_decide.mpr (by omega)
      rw [this]
      exact next fits
  · cases bad (by simpa using fits)
    exact Cond.runs hk hk _ free (fun t ht => by simp [Cond.value, Expr.value, Op.apply, fits] at ht) fun _ => rfl

end

/-! ## The total version -/

/-- What `k` has to do after the statements `s`: go on with the two results, below new variables. -/
def After (r : Option (Int × Int)) (env heap : List Value) (frames : List Frame) (o : Outcome) (up : Nat) (k : Nat → Nat → Nat → Term) : Prop :=
  ∀ new i j m n, r = some (m, n) → (new ++ env)[i]? = some (number m) → (new ++ env)[j]? = some (number n) →
    Leads ⟨.eval (new ++ env) (k (up + new.length) i j).erase, frames, heap⟩ o

/-- Below one more variable -/
theorem After.under {r : Option (Int × Int)} {env heap : List Value} {frames : List Frame} {o : Outcome} {up : Nat} {k : Nat → Nat → Nat → Term}
    (h : After r env heap frames o up k) (more : List Value) : After r (more ++ env) heap frames o (up + more.length) k := by
  intro new i j m n hr hi hj
  have := h (new ++ more) i j m n hr (by simpa using hi) (by simpa using hj)
  rw [List.append_assoc, List.length_append, show up + (new.length + more.length) = up + more.length + new.length by omega] at this
  exact this

theorem Stmts.pure_runs (s : Stmts) : ∀ {up i j : Nat} {k : Nat → Nat → Nat → Term} {env heap : List Value} {frames : List Frame} {m n : Int} {o : Outcome},
    State.findGuard frames = none → env[i]? = some (number m) → env[j]? = some (number n) → After (s.result m n) env heap frames o up k →
    (s.result m n = none → o = overflow) → Leads ⟨.eval env (s.pure up i j k).erase, frames, heap⟩ o := by
  induction s with
  | done => exact fun _ hi hj next _ => next [] _ _ _ _ rfl hi hj
  | setX e s ih =>
    intro up i j k env heap frames m n o free hi hj next bad
    refine .step (s' := ⟨.eval env (e.term .total i j).erase, .letIn false env (s.pure (up + 1) 0 (j + 1) k).erase :: frames, heap⟩) rfl ?_
    refine Expr.runs (.inl hi) (.inl hj) e free (fun v hv => ?_) fun h => bad (by simp [Stmts.result, h])
    have result : (Stmts.setX e s).result m n = s.result v n := by simp [Stmts.result, hv]
    rw [result] at next bad
    exact .step (s' := ⟨.eval (number v :: env) _, frames, heap⟩) rfl (ih free rfl hj (next.under [number v]) bad)
  | setY e s ih =>
    intro up i j k env heap frames m n o free hi hj next bad
    refine .step (s' := ⟨.eval env (e.term .total i j).erase, .letIn false env (s.pure (up + 1) (i + 1) 0 k).erase :: frames, heap⟩) rfl ?_
    refine Expr.runs (.inl hi) (.inl hj) e free (fun v hv => ?_) fun h => bad (by simp [Stmts.result, h])
    have result : (Stmts.setY e s).result m n = s.result m v := by simp [Stmts.result, hv]
    rw [result] at next bad
    exact .step (s' := ⟨.eval (number v :: env) _, frames, heap⟩) rfl (ih free hi rfl (next.under [number v]) bad)
  | ite c a b s iha ihb ih =>
    intro up i j k env heap frames m n o free hi hj next bad
    let rest := fun up i j => s.pure up i j k
    refine .step (s' := ⟨.eval env (c.term .total i j).erase, .test env (node .branches (.bind .branch hole (a.pure (up + 1) (i + 1) (j + 1) rest).erase)
      (.bind .branch hole (b.pure (up + 1) (i + 1) (j + 1) rest).erase)) :: frames, heap⟩) rfl ?_
    refine Cond.runs (.inl hi) (.inl hj) c free (fun t ht => ?_) fun h => bad (by simp [Stmts.result, h])
    -- After the branch, `s` runs with its results.
    have go (d : Stmts) (hd : (Stmts.ite c a b s).result m n = (d.result m n).bind fun r => s.result r.1 r.2) :
        After (d.result m n) (.hole :: env) heap frames o (up + 1) rest := by
      intro new i' j' m' n' hr hi' hj'
      rw [hd, hr] at next bad
      have := next.under (new ++ [.hole])
      rw [List.append_assoc, List.length_append, show up + (new.length + [Value.hole].length) = up + 1 + new.length by simp; omega] at this
      exact ih free hi' hj' this bad
    cases t with
    | true =>
      have hd : (Stmts.ite c a b s).result m n = (a.result m n).bind fun r => s.result r.1 r.2 := by simp [Stmts.result, ht]
      exact .step (s' := ⟨.eval (.hole :: env) (a.pure (up + 1) (i + 1) (j + 1) rest).erase, frames, heap⟩) rfl
        (iha free hi hj (go a hd) fun h => bad (by rw [hd, h]; rfl))
    | false =>
      have hd : (Stmts.ite c a b s).result m n = (b.result m n).bind fun r => s.result r.1 r.2 := by simp [Stmts.result, ht]
      exact .step (s' := ⟨.eval (.hole :: env) (b.pure (up + 1) (i + 1) (j + 1) rest).erase, frames, heap⟩) rfl
        (ihb free hi hj (go b hd) fun h => bad (by rw [hd, h]; rfl))
  | loop e b s ihb ih =>
    intro up i j k env heap frames m n o free hi hj next bad
    let again := fun up i j => app (var (up + 1)) (arg .many (previous (var (up + 4))) (arg .many (var i) (arg .many (var j) (arg .erased (var up) Term.done))))
    let inner : Term := Term.ite (goesOn (var 3)) (isTrue (goesOn (var 3))) (b.pure 0 3 2 again) (isFalse (goesOn (var 3))) (s.pure (up + 5) 3 2 k)
    let code : Term := lam .many hole (lam .many hole (lam .many hole (lam .many hole (body .total inner.erase))))
    let self : Value := .closure env code
    -- One round, with `c` rounds left.
    have rounds : ∀ (N : Nat) (c x y : Int), c.toNat = N → fitsInt (c + -1) = true →
        (∀ r, times b.result N x y = some r → After (s.result r.1 r.2) env heap frames o up k ∧ (s.result r.1 r.2 = none → o = overflow)) →
        (times b.result N x y = none → o = overflow) →
        Leads ⟨.eval (.again 3 self :: number y :: number x :: number c :: env) inner.erase, frames, heap⟩ o := by
      intro N
      induction N with
      | zero =>
        intro c x y hc fits good wrong
        refine .step (s' := ⟨.eval _ (goesOn (var 3)).erase, .test _ (node .branches (.bind .branch hole _) (.bind .branch hole _)) :: frames, heap⟩) rfl ?_
        refine goesOn_runs (k := c) (.inl rfl) free (fun _ => ?_) fun h => by rw [fits] at h; cases h
        rw [show decide (0 < c) = false from decide_eq_false (by omega)]
        refine .step (s' := ⟨.eval (.hole :: .again 3 self :: number y :: number x :: number c :: env) (s.pure (up + 5) 3 2 k).erase, frames, heap⟩) rfl ?_
        obtain ⟨h1, h2⟩ := good (x, y) rfl
        exact ih free rfl rfl (h1.under [.hole, .again 3 self, number y, number x, number c]) h2
      | succ N ihN =>
        intro c x y hc fits good wrong
        refine .step (s' := ⟨.eval _ (goesOn (var 3)).erase, .test _ (node .branches (.bind .branch hole _) (.bind .branch hole _)) :: frames, heap⟩) rfl ?_
        refine goesOn_runs (k := c) (.inl rfl) free (fun _ => ?_) fun h => by rw [fits] at h; cases h
        rw [show decide (0 < c) = true from decide_eq_true (by omega)]
        refine .step (s' := ⟨.eval (.hole :: .again 3 self :: number y :: number x :: number c :: env) (b.pure 0 3 2 again).erase, frames, heap⟩) rfl ?_
        refine ihb free rfl rfl ?_ fun h => wrong (by simp [times, h])
        intro new i' j' x' y' hr hi' hj'
        let env' := new ++ .hole :: .again 3 self :: number y :: number x :: number c :: env
        have at_ (q : Nat) : env'[new.length + q]? = (.hole :: .again 3 self :: number y :: number x :: number c :: env)[q]? := by
          simp only [env']; rw [List.getElem?_append_right (by omega)]; simp
        have hself : env'[0 + new.length + 1]? = some (.again 3 self) := by rw [Nat.zero_add]; exact at_ 1
        have hc' : env'[0 + new.length + 4]? = some (number c) := by rw [Nat.zero_add]; exact at_ 4
        let args : Term := arg .many (previous (var (0 + new.length + 4))).erase (arg .many (var i') (arg .many (var j') (arg .erased hole Term.done)))
        refine .step (s' := ⟨.eval env' (var (0 + new.length + 1)), .callee false env' args :: frames, heap⟩) rfl ?_
        refine .step (s' := ⟨.value (.again 3 self), .callee false env' args :: frames, heap⟩) (by simp only [State.step, State.eval, hself]; rfl) ?_
        refine .step (s' := ⟨.eval env' (previous (var (0 + new.length + 4))).erase, .argument false env' (.again 3 self) [] _ :: frames, heap⟩) rfl ?_
        refine previous_runs (.inl hc') fits free ?_
        refine .step (s' := ⟨.eval env' (var i'), .argument false env' (.again 3 self) [number (c + -1)] _ :: frames, heap⟩) rfl ?_
        refine Holds.read (.inl hi') _ (.step (s' := ⟨.eval env' (var j'), .argument false env' (.again 3 self) [number (c + -1), number x'] _ :: frames, heap⟩) rfl ?_)
        refine Holds.read (.inl hj') _ ?_
        refine .step (s' := ⟨.value self, .tied [number (c + -1), number x', number y', .again 3 self] :: frames, heap⟩) rfl ?_
        refine .step (s' := ⟨.eval (.again 3 self :: number y' :: number x' :: number (c + -1) :: env) inner.erase, frames, heap⟩) rfl ?_
        have step : times b.result (N + 1) x y = times b.result N x' y' := by simp [times, hr]
        rw [step] at good wrong
        refine ihN (c + -1) x' y' (by omega) ?_ good wrong
        simp only [fitsInt, Bool.and_eq_true, decide_eq_true_eq] at fits ⊢
        omega
    let args : Term := arg .many (e.term .total i j).erase (arg .many (var i) (arg .many (var j) Term.done))
    refine .step (s' := ⟨.eval env (node (.fix 3) code Term.done), .callee false env args :: frames, heap⟩) rfl ?_
    refine .step (s' := ⟨.eval env code, .fix 3 :: .callee false env args :: frames, heap⟩) rfl ?_
    refine .step (s' := ⟨.value self, .fix 3 :: .callee false env args :: frames, heap⟩) rfl ?_
    refine .step (s' := ⟨.value (.fix 3 self), .callee false env args :: frames, heap⟩) rfl ?_
    refine .step (s' := ⟨.eval env (e.term .total i j).erase, .argument false env (.fix 3 self) [] _ :: frames, heap⟩) rfl ?_
    refine Expr.runs (.inl hi) (.inl hj) e free (fun c hc => ?_) fun h => bad (by simp [Stmts.result, h])
    refine .step (s' := ⟨.eval env (var i), .argument false env (.fix 3 self) [number c] _ :: frames, heap⟩) rfl ?_
    refine Holds.read (.inl hi) _ (.step (s' := ⟨.eval env (var j), .argument false env (.fix 3 self) [number c, number m] _ :: frames, heap⟩) rfl ?_)
    refine Holds.read (.inl hj) _ ?_
    refine .step (s' := ⟨.value self, .tied [number c, number m, number n, .again 3 self] :: frames, heap⟩) rfl ?_
    refine .step (s' := ⟨.eval (.again 3 self :: number n :: number m :: number c :: env) inner.erase, frames, heap⟩) rfl ?_
    by_cases fits : fitsInt (c + -1) = true
    · have result : (Stmts.loop e b s).result m n = (times b.result c.toNat m n).bind fun r => s.result r.1 r.2 := by simp [Stmts.result, hc, fits]
      rw [result] at next bad
      refine rounds _ c m n rfl fits (fun r hr => ?_) fun h => bad (by rw [h]; rfl)
      rw [hr] at next bad
      exact ⟨next, bad⟩
    · cases bad (by simp [Stmts.result, hc, fits])
      refine .step (s' := ⟨.eval _ (goesOn (var 3)).erase, .test _ (node .branches (.bind .branch hole _) (.bind .branch hole _)) :: frames, heap⟩) rfl ?_
      exact goesOn_runs (k := c) (.inl rfl) free (fun h => absurd h fits) fun _ => rfl

/-! ## The version with `set!` -/

/-- What stays the same while the variables at `a` and `b` are assigned: all other addresses. -/
structure Keeps (heap heap' : List Value) (a b : Nat) : Prop where
  longer : heap.length ≤ heap'.length
  others : ∀ c, c ≠ a → c ≠ b → c < heap.length → heap'[c]? = heap[c]?

theorem Keeps.refl (heap : List Value) (a b : Nat) : Keeps heap heap a b := ⟨Nat.le_refl _, fun _ _ _ _ => rfl⟩

theorem Keeps.trans {h1 h2 h3 : List Value} {a b : Nat} (h : Keeps h1 h2 a b) (h' : Keeps h2 h3 a b) : Keeps h1 h3 a b :=
  ⟨Nat.le_trans h.longer h'.longer, fun c ha hb hc => (h'.others c ha hb (Nat.lt_of_lt_of_le hc h.longer)).trans (h.others c ha hb hc)⟩

theorem inside {heap : List Value} {a : Nat} {v : Value} (h : heap[a]? = some v) : a < heap.length := (List.getElem?_eq_some_iff.mp h).1

/-- `(set! x v)` for a variable at the address `a` -/
theorem put_step {heap : List Value} {frames : List Frame} {a : Nat} (h : a < heap.length) (v : Value) (c : Control) :
    State.step ⟨.value v, .assign a :: frames, heap⟩ = .next ⟨.value (.lit .void), frames, heap.set a v⟩ := by
  show State.put ⟨c, frames, heap⟩ a v _ = _
  exact ite_eq_left h

theorem Stmts.imperative_runs (s : Stmts) : ∀ {i j a b : Nat} {env heap : List Value} {frames : List Frame} {m n : Int} {o : Outcome},
    State.findGuard frames = none → env[i]? = some (.cell a) → env[j]? = some (.cell b) → a ≠ b → heap[a]? = some (number m) → heap[b]? = some (number n) →
    (∀ heap' m' n', s.result m n = some (m', n') → Keeps heap heap' a b → heap'[a]? = some (number m') → heap'[b]? = some (number n') →
      Leads ⟨.value (.lit .void), frames, heap'⟩ o) →
    (s.result m n = none → o = overflow) → Leads ⟨.eval env (s.imperative i j).erase, frames, heap⟩ o := by
  induction s with
  | done => exact fun _ _ _ _ ha hb next _ => .step rfl (next _ _ _ rfl (.refl _ _ _) ha hb)
  | setX e s ih =>
    intro i j a b env heap frames m n o free hi hj ne ha hb next bad
    refine .step (s' := ⟨.eval env (node .assign (var i) (e.term .prog i j).erase), .letIn false env (s.imperative (i + 1) (j + 1)).erase :: frames, heap⟩) rfl ?_
    refine .step (s' := ⟨.eval env (e.term .prog i j).erase, .assign a :: .letIn false env (s.imperative (i + 1) (j + 1)).erase :: frames, heap⟩)
      (by simp only [State.step, State.eval, hi]) ?_
    refine Expr.runs (.inr ⟨a, hi, ha⟩) (.inr ⟨b, hj, hb⟩) e free (fun v hv => ?_) fun h => bad (by simp [Stmts.result, h])
    have result : (Stmts.setX e s).result m n = s.result v n := by simp [Stmts.result, hv]
    rw [result] at next bad
    refine .step (put_step (inside ha) _ (.value .hole)) ?_
    refine .step (s' := ⟨.eval (.lit .void :: env) (s.imperative (i + 1) (j + 1)).erase, frames, heap.set a (number v)⟩) rfl ?_
    have changed : Keeps heap (heap.set a (number v)) a b := ⟨by simp, fun c hc _ _ => List.getElem?_set_ne (Ne.symm hc)⟩
    exact ih free hi hj ne (by simp [inside ha]) (by rw [List.getElem?_set_ne ne]; exact hb)
      (fun heap' m' n' hr keeps => next heap' m' n' hr (changed.trans keeps)) bad
  | setY e s ih =>
    intro i j a b env heap frames m n o free hi hj ne ha hb next bad
    refine .step (s' := ⟨.eval env (node .assign (var j) (e.term .prog i j).erase), .letIn false env (s.imperative (i + 1) (j + 1)).erase :: frames, heap⟩) rfl ?_
    refine .step (s' := ⟨.eval env (e.term .prog i j).erase, .assign b :: .letIn false env (s.imperative (i + 1) (j + 1)).erase :: frames, heap⟩)
      (by simp only [State.step, State.eval, hj]) ?_
    refine Expr.runs (.inr ⟨a, hi, ha⟩) (.inr ⟨b, hj, hb⟩) e free (fun v hv => ?_) fun h => bad (by simp [Stmts.result, h])
    have result : (Stmts.setY e s).result m n = s.result m v := by simp [Stmts.result, hv]
    rw [result] at next bad
    refine .step (put_step (inside hb) _ (.value .hole)) ?_
    refine .step (s' := ⟨.eval (.lit .void :: env) (s.imperative (i + 1) (j + 1)).erase, frames, heap.set b (number v)⟩) rfl ?_
    have changed : Keeps heap (heap.set b (number v)) a b := ⟨by simp, fun c _ hc _ => List.getElem?_set_ne (Ne.symm hc)⟩
    exact ih free hi hj ne (by rw [List.getElem?_set_ne (Ne.symm ne)]; exact ha) (by simp [inside hb])
      (fun heap' m' n' hr keeps => next heap' m' n' hr (changed.trans keeps)) bad
  | ite c d e s ihd ihe ih =>
    intro i j a b env heap frames m n o free hi hj ne ha hb next bad
    let after : Frame := .letIn false env (s.imperative (i + 1) (j + 1)).erase
    let branches : Term := node .branches (.bind .branch hole (d.imperative (i + 1) (j + 1)).erase) (.bind .branch hole (e.imperative (i + 1) (j + 1)).erase)
    refine .step (s' := ⟨.eval env (node .ite (c.term .prog i j).erase branches), after :: frames, heap⟩) rfl ?_
    refine .step (s' := ⟨.eval env (c.term .prog i j).erase, .test env branches :: after :: frames, heap⟩) rfl ?_
    refine Cond.runs (.inr ⟨a, hi, ha⟩) (.inr ⟨b, hj, hb⟩) c free (fun t ht => ?_) fun h => bad (by simp [Stmts.result, h])
    -- After the branch `f`, `s` runs with its results.
    have rest (f : Stmts) (hf : (Stmts.ite c d e s).result m n = (f.result m n).bind fun r => s.result r.1 r.2) : ∀ heap' m' n', f.result m n = some (m', n') →
        Keeps heap heap' a b → heap'[a]? = some (number m') → heap'[b]? = some (number n') → Leads ⟨.value (.lit .void), after :: frames, heap'⟩ o := by
      intro heap' m' n' hr keeps ha' hb'
      rw [hf, hr] at next bad
      exact .step (s' := ⟨.eval (.lit .void :: env) (s.imperative (i + 1) (j + 1)).erase, frames, heap'⟩) rfl
        (ih free hi hj ne ha' hb' (fun heap'' m'' n'' hr' keeps' => next heap'' m'' n'' hr' (keeps.trans keeps')) bad)
    cases t with
    | true =>
      have hd : (Stmts.ite c d e s).result m n = (d.result m n).bind fun r => s.result r.1 r.2 := by simp [Stmts.result, ht]
      exact .step (s' := ⟨.eval (.hole :: env) (d.imperative (i + 1) (j + 1)).erase, after :: frames, heap⟩) rfl
        (ihd free hi hj ne ha hb (rest d hd) fun h => bad (by rw [hd, h]; rfl))
    | false =>
      have hd : (Stmts.ite c d e s).result m n = (e.result m n).bind fun r => s.result r.1 r.2 := by simp [Stmts.result, ht]
      exact .step (s' := ⟨.eval (.hole :: env) (e.imperative (i + 1) (j + 1)).erase, after :: frames, heap⟩) rfl
        (ihe free hi hj ne ha hb (rest e hd) fun h => bad (by rw [hd, h]; rfl))
  | loop e d s ihd ih =>
    intro i j a b env heap frames m n o free hi hj ne ha hb next bad
    let after : Frame := .letIn false env (s.imperative (i + 1) (j + 1)).erase
    let call : Term := (callProg (var 3) (one (previous (var 2)))).erase
    let round : Term := (letRun .many false (base .void) (d.imperative (i + 3) (j + 3)) (callProg (var 3) (one (previous (var 2))))).erase
    let branches : Term := node .branches (.bind .branch hole round) (.bind .branch hole (lit .void))
    let code : Term := lam .many hole (body .prog (node .ite (goesOn (var 0)).erase branches))
    let start : Term := (callProg (var 0) (one (e.term .prog (i + 1) (j + 1)))).erase
    -- The loop is a function in a new address.
    let place := heap.length
    let inner := Value.cell place :: env
    let self : Value := .closure inner code
    have hplace : place ≠ a ∧ place ≠ b := ⟨Nat.ne_of_gt (inside ha), Nat.ne_of_gt (inside hb)⟩
    let ready := (heap ++ [Value.hole]).set place self
    have hself : ready[place]? = some self := by simp [ready, place]
    have old (c : Nat) (hc : c < heap.length) : ready[c]? = heap[c]? := by
      simp only [ready]
      rw [List.getElem?_set_ne (by simp only [place]; omega), List.getElem?_append_left hc]
    have made : Keeps heap ready a b := ⟨by simp [ready], fun c _ _ hc => old c hc⟩
    -- One round, with `c` rounds left.
    have rounds : ∀ (N : Nat) (c x y : Int) (now : List Value), c.toNat = N → fitsInt (c + -1) = true → Keeps ready now a b →
        now[a]? = some (number x) → now[b]? = some (number y) →
        (∀ heap' m' n', times d.result N x y = some (m', n') → Keeps ready heap' a b → heap'[a]? = some (number m') → heap'[b]? = some (number n') →
          Leads ⟨.value (.lit .void), after :: frames, heap'⟩ o) →
        (times d.result N x y = none → o = overflow) →
        Leads ⟨.eval (number c :: inner) (node .ite (goesOn (var 0)).erase branches), after :: frames, now⟩ o := by
      intro N
      induction N with
      | zero =>
        intro c x y now hc fits keeps hx hy good _
        refine .step (s' := ⟨.eval (number c :: inner) (goesOn (var 0)).erase, .test (number c :: inner) branches :: after :: frames, now⟩) rfl ?_
        refine goesOn_runs (k := c) (.inl rfl) free (fun _ => ?_) fun h => by rw [fits] at h; cases h
        rw [show decide (0 < c) = false from decide_eq_false (by omega)]
        exact .step (s' := ⟨.eval (.hole :: number c :: inner) (lit .void), after :: frames, now⟩) rfl (.step rfl (good now x y rfl keeps hx hy))
      | succ N ihN =>
        intro c x y now hc fits keeps hx hy good wrong
        refine .step (s' := ⟨.eval (number c :: inner) (goesOn (var 0)).erase, .test (number c :: inner) branches :: after :: frames, now⟩) rfl ?_
        refine goesOn_runs (k := c) (.inl rfl) free (fun _ => ?_) fun h => by rw [fits] at h; cases h
        rw [show decide (0 < c) = true from decide_eq_true (by omega)]
        let here := Value.hole :: number c :: inner
        refine .step (s' := ⟨.eval here round, after :: frames, now⟩) rfl ?_
        refine .step (s' := ⟨.eval here (d.imperative (i + 3) (j + 3)).erase, .letIn false here call :: after :: frames, now⟩) rfl ?_
        refine ihd free hi hj ne hx hy ?_ fun h => wrong (by simp [times, h])
        intro now' x' y' hr keeps' hx' hy'
        have still : now'[place]? = some self := by
          have h1 := keeps'.others place hplace.1 hplace.2 (Nat.lt_of_lt_of_le (inside hself) keeps.longer)
          exact h1.trans ((keeps.others place hplace.1 hplace.2 (inside hself)).trans hself)
        let later := Value.lit .void :: here
        let args : Term := arg .many (previous (var 2)).erase Term.done
        refine .step (s' := ⟨.eval later call, after :: frames, now'⟩) rfl ?_
        refine .step (s' := ⟨.eval later (var 3), .callee false later args :: after :: frames, now'⟩) rfl ?_
        refine .step (s' := ⟨.value self, .callee false later args :: after :: frames, now'⟩) (by
          show State.eval _ later (var 3) = _
          simp only [State.eval, show later[3]? = some (.cell place) from rfl, still]
          rfl) ?_
        refine .step (s' := ⟨.eval later (previous (var 2)).erase, .argument false later self [] Term.done :: after :: frames, now'⟩) rfl ?_
        refine previous_runs (k := c) (.inl rfl) fits free ?_
        refine .step (s' := ⟨.eval (number (c + -1) :: inner) (node .ite (goesOn (var 0)).erase branches), after :: frames, now'⟩) rfl ?_
        have step : times d.result (N + 1) x y = times d.result N x' y' := by simp [times, hr]
        rw [step] at good wrong
        refine ihN (c + -1) x' y' now' (by omega) ?_ (keeps.trans keeps') hx' hy' good wrong
        simp only [fitsInt, Bool.and_eq_true, decide_eq_true_eq] at fits ⊢
        omega
    have ha' : ready[a]? = some (number m) := (old a (inside ha)).trans ha
    have hb' : ready[b]? = some (number n) := (old b (inside hb)).trans hb
    let args : Term := arg .many (e.term .prog (i + 1) (j + 1)).erase Term.done
    refine .step (s' := ⟨.eval env (.bind .recVar hole (node .recIn code start)), after :: frames, heap⟩) rfl ?_
    refine .step (s' := ⟨.eval inner code, .recIn place inner start :: after :: frames, heap ++ [.hole]⟩) rfl ?_
    refine .step (s' := ⟨.value self, .recIn place inner start :: after :: frames, heap ++ [.hole]⟩) rfl ?_
    refine .step (s' := ⟨.eval inner start, after :: frames, ready⟩) (by
      show State.put ⟨_, after :: frames, heap ++ [.hole]⟩ place self (.eval inner start) = _
      exact ite_eq_left (by simp [place])) ?_
    refine .step (s' := ⟨.eval inner (var 0), .callee false inner args :: after :: frames, ready⟩) rfl ?_
    refine .step (s' := ⟨.value self, .callee false inner args :: after :: frames, ready⟩) (by
      show State.eval _ inner (var 0) = _
      simp only [State.eval, show inner[0]? = some (.cell place) from rfl, hself]
      rfl) ?_
    refine .step (s' := ⟨.eval inner (e.term .prog (i + 1) (j + 1)).erase, .argument false inner self [] Term.done :: after :: frames, ready⟩) rfl ?_
    refine Expr.runs (env := inner) (i := i + 1) (j := j + 1) (.inr ⟨a, hi, ha'⟩) (.inr ⟨b, hj, hb'⟩) e free (fun c hc => ?_) fun h => bad (by simp [Stmts.result, h])
    refine .step (s' := ⟨.eval (number c :: inner) (node .ite (goesOn (var 0)).erase branches), after :: frames, ready⟩) rfl ?_
    by_cases fits : fitsInt (c + -1) = true
    · have result : (Stmts.loop e d s).result m n = (times d.result c.toNat m n).bind fun r => s.result r.1 r.2 := by simp [Stmts.result, hc, fits]
      rw [result] at next bad
      refine rounds _ c m n ready rfl fits (.refl _ _ _) ha' hb' (fun heap' m' n' hr keeps hm hn => ?_) fun h => bad (by rw [h]; rfl)
      rw [hr] at next bad
      exact .step (s' := ⟨.eval (.lit .void :: env) (s.imperative (i + 1) (j + 1)).erase, frames, heap'⟩) rfl
        (ih free hi hj ne hm hn (fun heap'' m'' n'' hr' keeps' => next heap'' m'' n'' hr' ((made.trans keeps).trans keeps')) bad)
    · cases bad (by simp [Stmts.result, hc, fits])
      refine .step (s' := ⟨.eval (number c :: inner) (goesOn (var 0)).erase, .test (number c :: inner) branches :: after :: frames, ready⟩) rfl ?_
      exact goesOn_runs (k := c) (.inl rfl) free (fun h => absurd h fits) fun _ => rfl

/-! ## Both end in the same way -/

theorem outcome_last (s : Stmts) (r : Expr) (m n : Int) : ∀ t, outcome s r m n ≠ .next t := by
  intro t h
  unfold outcome at h
  split at h <;> cases h

/-- How the result expression ends a run -/
theorem result_runs {ε : Mode} {s : Stmts} {r : Expr} {m n m' n' : Int} {env heap : List Value} {i j : Nat} (h : s.result m n = some (m', n'))
    (hx : Holds env heap i m') (hy : Holds env heap j n') : Leads ⟨.eval env (r.term ε i j).erase, [], heap⟩ (outcome s r m n) := by
  refine Expr.runs hx hy r rfl (fun v hv => ?_) fun hv => ?_
  · exact .stop (by simp [outcome, h, hv, State.step]) (outcome_last _ _ _ _)
  · simp [outcome, h, hv]

theorem pure_ends (s : Stmts) (r : Expr) (m n : Int) : Leads { control := .eval [] (callPure s r m n).erase } (outcome s r m n) := by
  let rest : Term := (s.pure 0 1 0 fun _ i j => r.term .total i j).erase
  let code : Term := lam .many hole (lam .many hole (body .total rest))
  refine .step (s' := ⟨.eval [] code, [.callee false [] (arg .many (int m) (arg .many (int n) Term.done))], []⟩) rfl ?_
  refine .step (s' := ⟨.value (.closure [] code), [.callee false [] (arg .many (int m) (arg .many (int n) Term.done))], []⟩) rfl ?_
  refine .step (s' := ⟨.eval [] (int m), [.argument false [] (.closure [] code) [] (arg .many (int n) Term.done)], []⟩) rfl ?_
  refine .step (s' := ⟨.value (number m), [.argument false [] (.closure [] code) [] (arg .many (int n) Term.done)], []⟩) rfl ?_
  refine .step (s' := ⟨.eval [] (int n), [.argument false [] (.closure [] code) [number m] Term.done], []⟩) rfl ?_
  refine .step (s' := ⟨.value (number n), [.argument false [] (.closure [] code) [number m] Term.done], []⟩) rfl ?_
  refine .step (s' := ⟨.eval [number n, number m] rest, [], []⟩) rfl ?_
  exact s.pure_runs rfl rfl rfl (fun new i j m' n' hr hi hj => result_runs hr (.inl hi) (.inl hj)) fun h => by simp [outcome, h]

theorem imperative_ends (s : Stmts) (r : Expr) (m n : Int) : Leads { control := .eval [] (callImperative s r m n).erase } (outcome s r m n) := by
  let last : Term := (r.term .prog 2 1).erase
  let work : Term := (letRun .many false (base .void) (s.imperative 1 0) (r.term .prog 2 1)).erase
  let second : Term := (letRun .many true (base .int) (var 1) (letRun .many false (base .void) (s.imperative 1 0) (r.term .prog 2 1))).erase
  let first : Term := (letRun .many true (base .int) (var 1) (letRun .many true (base .int) (var 1)
    (letRun .many false (base .void) (s.imperative 1 0) (r.term .prog 2 1)))).erase
  let code : Term := lam .many hole (lam .many hole (body .prog first))
  refine .step (s' := ⟨.eval [] code, [.callee false [] (arg .many (int m) (arg .many (int n) Term.done))], []⟩) rfl ?_
  refine .step (s' := ⟨.value (.closure [] code), [.callee false [] (arg .many (int m) (arg .many (int n) Term.done))], []⟩) rfl ?_
  refine .step (s' := ⟨.eval [] (int m), [.argument false [] (.closure [] code) [] (arg .many (int n) Term.done)], []⟩) rfl ?_
  refine .step (s' := ⟨.value (number m), [.argument false [] (.closure [] code) [] (arg .many (int n) Term.done)], []⟩) rfl ?_
  refine .step (s' := ⟨.eval [] (int n), [.argument false [] (.closure [] code) [number m] Term.done], []⟩) rfl ?_
  refine .step (s' := ⟨.value (number n), [.argument false [] (.closure [] code) [number m] Term.done], []⟩) rfl ?_
  let env : List Value := [number n, number m]
  refine .step (s' := ⟨.eval env first, [], []⟩) rfl ?_
  refine .step (s' := ⟨.eval env (var 1), [.letIn true env second], []⟩) rfl ?_
  refine .step (s' := ⟨.value (number m), [.letIn true env second], []⟩) rfl ?_
  refine .step (s' := ⟨.eval (.cell 0 :: env) second, [], [number m]⟩) rfl ?_
  refine .step (s' := ⟨.eval (.cell 0 :: env) (var 1), [.letIn true (.cell 0 :: env) work], [number m]⟩) rfl ?_
  refine .step (s' := ⟨.value (number n), [.letIn true (.cell 0 :: env) work], [number m]⟩) rfl ?_
  refine .step (s' := ⟨.eval (.cell 1 :: .cell 0 :: env) work, [], [number m, number n]⟩) rfl ?_
  refine .step (s' := ⟨.eval (.cell 1 :: .cell 0 :: env) (s.imperative 1 0).erase, [.letIn false (.cell 1 :: .cell 0 :: env) last], [number m, number n]⟩) rfl ?_
  refine s.imperative_runs (a := 0) (b := 1) rfl rfl rfl (by decide) rfl rfl (fun heap m' n' hr _ hm hn => ?_) fun h => by simp [outcome, h]
  refine .step (s' := ⟨.eval (.lit .void :: .cell 1 :: .cell 0 :: env) last, [], heap⟩) rfl ?_
  exact result_runs hr (.inr ⟨0, rfl, hm⟩) (.inr ⟨1, rfl, hn⟩)

theorem run_stays {o : Outcome} (last : ∀ t, o ≠ .next t) : ∀ {n k : Nat} {s : State}, State.run n s = o → n ≤ k → State.run k s = o := by
  intro n
  induction n with
  | zero => exact fun h _ => absurd h.symm (last _)
  | succ n ih =>
    intro k s h hk
    cases k with
    | zero => omega
    | succ k =>
      unfold State.run at h ⊢
      split at h
      · exact ih h (by omega)
      · exact h

/-- **Both versions end, and in the same way**: with the same number, or both with an overflow. -/
theorem same_outcome (s : Stmts) (r : Expr) (m n : Int) : ∃ steps, ∀ k, steps ≤ k →
    (callImperative s r m n).run k = outcome s r m n ∧ (callPure s r m n).run k = outcome s r m n := by
  obtain ⟨a, ha⟩ := imperative_ends s r m n
  obtain ⟨b, hb⟩ := pure_ends s r m n
  exact ⟨max a b, fun k hk => ⟨run_stays (outcome_last _ _ _ _) ha (by omega),
    run_stays (outcome_last _ _ _ _) hb (by omega)⟩⟩

/-! ## The rules accept both -/

section
variable {M : Module} {Γ : Ctx}

theorem _root_.Typekernel.Core.Runnable.none : Runnable Γ Uses.none := fun _ _ _ _ => rfl
theorem _root_.Typekernel.Core.Runnable.plus {U V : Uses} (hU : Runnable Γ U) (hV : Runnable Γ V) : Runnable Γ (U.plus V) :=
  fun i e hi he => Count.plus_erased.mpr ⟨hU i e hi he, hV i e hi he⟩
theorem _root_.Typekernel.Core.Runnable.larger {U V : Uses} (hU : Runnable Γ U) (hV : Runnable Γ V) : Runnable Γ (U.larger V) := fun i e hi he => by
  simp only [Uses.larger, hU i e hi he, hV i e hi he]; rfl
theorem _root_.Typekernel.Core.Runnable.times {U : Uses} (hU : Runnable Γ U) (π : Count) : Runnable Γ (U.times π) := fun i e hi he =>
  Count.times_erased.mpr (.inr (hU i e hi he))
/-- A proof is not used at run time. -/
theorem _root_.Typekernel.Core.Runnable.unused {P : Term} {U : Uses} (h : Runnable (⟨.erased, P, .none, false, false⟩ :: Γ) U) : U 0 = .erased := h 0 _ rfl rfl

/-- `t` has the type `B` at run time and uses nothing that is erased. -/
def Fine (M : Module) (Γ : Ctx) (t B : Term) (ε : Mode) : Prop := ∃ U, Ok M (.term .runtime Γ t B ε U) ∧ Runnable Γ U

abbrev intEntry : Entry := ⟨.many, base .int, none, false, false⟩

/-- `i` is a variable of the type `Int`. `late` says whether it is assigned. -/
def IntVar (late : Bool) (Γ : Ctx) (i : Nat) : Prop := ∃ v, Γ[i]? = some ⟨.many, base .int, v, late, false⟩

theorem runnable_one {i : Nat} {e : Entry} (h : Γ[i]? = some e) (many : e.count = .many) : Runnable Γ (Place.runtime.use i) := by
  intro j e' hj he
  by_cases same : j = i
  · subst same; rw [h] at hj; cases hj; rw [many] at he; cases he
  · simp [Place.use, Uses.one, same]

theorem IntVar.total {i : Nat} (h : IntVar false Γ i) : Fine M Γ (var i) (base .int) .total := by
  obtain ⟨v, h⟩ := h
  exact ⟨_, .var (p := .runtime) h rfl, runnable_one h rfl⟩

theorem IntVar.prog {i : Nat} (h : IntVar true Γ i) : Fine M Γ (var i) (base .int) .prog := by
  obtain ⟨v, h⟩ := h
  exact ⟨_, .late (p := .runtime) h rfl, runnable_one h rfl⟩

theorem runs_base {ε : Mode} (b : Base) : Ok M (.runs Γ (base b) ε) := by
  cases ε with
  | total => exact .runsTotal .base
  | prog => exact .runsProg (l := 0) .base

theorem Fine.lit {ε : Mode} (l : Lit) (b : Base) (h : l.ty = base b) : Fine M Γ (lit l) (base b) ε := by
  have := Ok.lit (M := M) (p := .runtime) (Γ := Γ) (l := l)
  rw [h] at this
  cases ε with
  | total => exact ⟨_, this, .none⟩
  | prog => exact ⟨_, .asProg this (runs_base b), .none⟩

theorem intOp_fine {ε : Mode} {op : NumOp} {a b : Term} (total : op.total .fixed = true) (ha : Fine M Γ a (base .int) ε) (hb : Fine M Γ b (base .int) ε) :
    Fine M Γ (intOp ε op a b) (base (op.gives .fixed)) ε := by
  obtain ⟨U, ha, uU⟩ := ha
  obtain ⟨V, hb, uV⟩ := hb
  have ty : (Prim.arith op .fixed).ty = pi .many (base .int) (pi .many (base .int) (ret .total (base (op.gives .fixed)))) := by
    simp only [Prim.ty, total, ite_true]; rfl
  have hf := Ok.prim (M := M) (p := .runtime) (Γ := Γ) (f := .arith op .fixed)
  rw [ty] at hf
  cases ε with
  | total =>
    exact ⟨_, .app hf (.argsTotal (π := .many) (by decide) ha (.argsTotal (π := .many) (by decide) hb .argsDone)) (runs_base _),
      .plus .none ((uU.times _).plus ((uV.times _).plus .none))⟩
  | prog =>
    exact ⟨_, .app hf (.argsProg (π := .many) (T := pi .many (base .int) (ret .total (base (op.gives .fixed)))) (by decide) ha
      (.argsProg (π := .many) (T := ret .total (base (op.gives .fixed))) (by decide) hb .argsDone)) (runs_base _),
      .plus .none ((uU.times _).plus ((uV.times _).plus .none))⟩

theorem Expr.fine {ε : Mode} {i j : Nat} (hx : Fine M Γ (var i) (base .int) ε) (hy : Fine M Γ (var j) (base .int) ε) (e : Expr) :
    Fine M Γ (e.term ε i j) (base .int) ε := by
  induction e with
  | lit n => exact .lit _ _ rfl
  | x => exact hx
  | y => exact hy
  | op o a b iha ihb => cases o <;> exact intOp_fine rfl iha ihb

theorem Cond.fine {ε : Mode} {i j : Nat} (hx : Fine M Γ (var i) (base .int) ε) (hy : Fine M Γ (var j) (base .int) ε) (c : Cond) :
    Fine M Γ (c.term ε i j) (base .bool) ε := by
  cases c with
  | less a b => exact intOp_fine (op := .less) rfl (a.fine hx hy) (b.fine hx hy)
  | equal a b => exact intOp_fine (op := .equal) rfl (a.fine hx hy) (b.fine hx hy)

theorem ite_fine {ε : Mode} {c t u : Term} {b : Base} (hc : Fine M Γ c (base .bool) .total)
    (ht : Fine M (⟨.erased, isTrue c, none, false, false⟩ :: Γ) t (base b) ε) (hu : Fine M (⟨.erased, isFalse c, none, false, false⟩ :: Γ) u (base b) ε) :
    Fine M Γ (Term.ite c (isTrue c) t (isFalse c) u) (base b) ε := by
  obtain ⟨_, hc, u1⟩ := hc
  obtain ⟨_, ht, u2⟩ := ht
  obtain ⟨_, hu, u3⟩ := hu
  exact ⟨_, .iteTotal hc rfl rfl ht u2.unused hu u3.unused (runs_base b), u1.plus (u2.outside.larger u3.outside)⟩

theorem goesOn_fine {q : Nat} (h : IntVar false Γ q) : Fine M Γ (goesOn (var q)) (base .bool) .total := by
  have under (e : Entry) : IntVar false (e :: Γ) (q + 1) := h
  exact ite_fine ((Cond.less (.op .add .x (.lit (-1))) (.lit 0)).fine h.total h.total) (.lit _ _ rfl)
    ((Cond.less (.op .add .x (.lit (-1))) .x).fine (under _).total (under _).total)

theorem previous_fine {q : Nat} (h : IntVar false Γ q) : Fine M Γ (previous (var q)) (base .int) .total :=
  (Expr.op .add .x (.lit (-1))).fine h.total h.total

theorem let_fine {t u : Term} (ht : Fine M Γ t (base .int) .total) (hu : Fine M (⟨.many, base .int, some t, false, false⟩ :: Γ) u (base .int) .total) :
    Fine M Γ (letIn .many (base .int) t u) (base .int) .total := by
  obtain ⟨_, ht, u1⟩ := ht
  obtain ⟨_, hu, u2⟩ := hu
  exact ⟨_, .letTotal (l := 0) (B := base .int) (by decide) .base ht hu rfl, (u1.times _).plus u2.outside⟩

/-! ### The total version -/

/-- The type of the loop as its body sees it. `q` is where the number of rounds is. -/
abbrev loopAt (q : Nat) : Term := pi .many (base .int) (pi .many (base .int) (pi .many (base .int)
  (pi .erased (isTrue (inRange (var 2) (var (q + 3)))) (ret .total (base .int)))))

theorem loopSelf_shift (a : Nat) : loopSelf.shift (a + 1) = loopAt (a + 3) := by
  show pi .many (base .int) (pi .many (base .int) (pi .many (base .int) (pi .erased (isTrue (inRange (var 2) (var (2 + (a + 1) + 1 + 1 + 1))))
    (ret .total (base .int))))) = _
  rw [show 2 + (a + 1) = a + 3 by omega]

theorem again_fine {f q i j : Nat} {proof : Nat} (hf : Fine M Γ (var f) (loopAt q) .total) (hq : IntVar false Γ q) (hi : IntVar false Γ i) (hj : IntVar false Γ j)
    (hp : Ok M (.term .erased Γ (var proof) (isTrue (goesOn (var q))) .total Uses.none)) :
    Fine M Γ (app (var f) (arg .many (previous (var q)) (arg .many (var i) (arg .many (var j) (arg .erased (var proof) Term.done))))) (base .int) .total := by
  obtain ⟨_, hf, u1⟩ := hf
  obtain ⟨_, h1, u2⟩ := previous_fine (M := M) hq
  obtain ⟨_, h2, u3⟩ := hi.total (M := M)
  obtain ⟨_, h3, u4⟩ := hj.total (M := M)
  have args := Ok.argsTotal (M := M) (p := .runtime) (π := .many) (T := pi .many (base .int) (pi .many (base .int)
      (pi .erased (isTrue (inRange (var 2) (var (q + 3)))) (ret .total (base .int))))) (by decide) h1
    (.argsTotal (π := .many) (T := pi .many (base .int) (pi .erased (isTrue (inRange ((previous (var q)).shift 2) (var (q + 2)))) (ret .total (base .int)))) (by decide) h2
      (.argsTotal (π := .many) (T := pi .erased (isTrue (inRange ((previous (var q)).shift 1) (var (q + 1)))) (ret .total (base .int))) (by decide) h3
        (.argsErased (T := ret .total (base .int)) hp .argsDone)))
  exact ⟨_, .app hf args (runs_base _), u1.plus ((u2.times _).plus ((u3.times _).plus ((u4.times _).plus .none)))⟩

theorem loopSelf_ok : Ok M (.term .erased (intEntry :: intEntry :: intEntry :: Γ) loopSelf type0 .total Uses.none) := by
  let six := intEntry :: intEntry :: intEntry :: intEntry :: intEntry :: intEntry :: Γ
  have number {Δ : Ctx} (i : Nat) (h : Δ[i]? = some intEntry) : Ok M (typed Δ (var i) (base .int)) := .var (p := .erased) h rfl
  have less {Δ : Ctx} {a b : Term} (ha : Ok M (typed Δ a (base .int))) (hb : Ok M (typed Δ b (base .int))) : Ok M (typed Δ (call2 (prim .less) a b) (base .bool)) :=
    call .prim (.next ha (.next hb .argsDone)) (s := .type 0) .base
  have statement : Ok M (typed six (inRange (var 2) (var 5)) (base .bool)) :=
    .iteTotal (U := Uses.none) (V := Uses.none) (W := Uses.none) (less (number 2 rfl) .lit) rfl rfl .lit rfl (less (number 3 rfl) (number 6 rfl)) rfl (runs_base _)
  exact .tele (.telePi (l := 0) .base (.telePi (l := 0) .base (.telePi (l := 0) .base (.telePiProof (.eqType .base statement .lit) (.teleRet (l := 0) .base)))))

/-- What comes after the statements is accepted, below any new variables. -/
def Goes (M : Module) (Γ : Ctx) (up : Nat) (k : Nat → Nat → Nat → Term) : Prop :=
  ∀ new i j, IntVar false (new ++ Γ) i → IntVar false (new ++ Γ) j → Fine M (new ++ Γ) (k (up + new.length) i j) (base .int) .total

theorem Goes.under {up : Nat} {k : Nat → Nat → Nat → Term} (h : Goes M Γ up k) (more : Ctx) : Goes M (more ++ Γ) (up + more.length) k := by
  intro new i j hi hj
  have := h (new ++ more) i j (by simpa using hi) (by simpa using hj)
  rw [List.append_assoc, List.length_append, show up + (new.length + more.length) = up + more.length + new.length by omega] at this
  exact this

theorem Stmts.pure_fine (s : Stmts) : ∀ {Γ : Ctx} {up i j : Nat} {k : Nat → Nat → Nat → Term}, IntVar false Γ i → IntVar false Γ j → Goes M Γ up k →
    Fine M Γ (s.pure up i j k) (base .int) .total := by
  induction s with
  | done => exact fun hi hj next => next [] _ _ hi hj
  | setX e s ih => exact fun hi hj next => let_fine (e.fine hi.total hj.total) (ih ⟨_, rfl⟩ hj (next.under [_]))
  | setY e s ih => exact fun hi hj next => let_fine (e.fine hi.total hj.total) (ih hi ⟨_, rfl⟩ (next.under [_]))
  | ite c a b s iha ihb ih =>
    intro Γ up i j k hi hj next
    have rest (e : Entry) : Goes M (e :: Γ) (up + 1) fun up i j => s.pure up i j k := by
      intro new i' j' hi' hj'
      have := next.under (new ++ [e])
      rw [List.append_assoc, List.length_append, show up + (new.length + [e].length) = up + 1 + new.length by simp; omega] at this
      exact ih hi' hj' this
    exact ite_fine (c.fine hi.total hj.total) (iha hi hj (rest _)) (ihb hi hj (rest _))
  | loop e b s ihb ih =>
    intro Γ up i j k hi hj next
    let self : Entry := ⟨.many, loopSelf, none, false, false⟩
    let inner : Ctx := self :: intEntry :: intEntry :: intEntry :: Γ
    let passed : Entry := ⟨.erased, isTrue (goesOn (var 3)), none, false, false⟩
    let ended : Entry := ⟨.erased, isFalse (goesOn (var 3)), none, false, false⟩
    have count {Δ : Ctx} : IntVar false (self :: intEntry :: intEntry :: intEntry :: Δ) 3 := ⟨_, rfl⟩
    -- The call after a round
    have call : Goes M (passed :: inner) 0 fun up i j =>
        app (var (up + 1)) (arg .many (previous (var (up + 4))) (arg .many (var i) (arg .many (var j) (arg .erased (var up) Term.done)))) := by
      intro new i' j' hi' hj'
      have at_ (q : Nat) : (new ++ passed :: inner)[new.length + q]? = (passed :: inner)[q]? := by rw [List.getElem?_append_right (by omega)]; simp
      simp only [Nat.zero_add]
      have hself := Ok.var (M := M) (p := .runtime) (at_ 1) rfl
      rw [show self.ty.shift (new.length + 1 + 1) = loopAt (new.length + 4) from loopSelf_shift _] at hself
      have hp := Ok.var (M := M) (p := .erased) (at_ 0) rfl
      have type : passed.ty.shift (new.length + 0 + 1) = isTrue (goesOn (var (new.length + 4))) := by
        show isTrue (inRange (previous (var (3 + (new.length + 1)))) (var (3 + (new.length + 1)))) = _
        rw [show 3 + (new.length + 1) = new.length + 4 by omega]
      rw [type] at hp
      exact again_fine ⟨_, hself, runnable_one (at_ 1) rfl⟩ ⟨_, at_ 4⟩ hi' hj' hp
    obtain ⟨U, body, clean⟩ := ite_fine (goesOn_fine (M := M) (count (Δ := Γ))) (ihb (Γ := passed :: inner) (i := 3) (j := 2) ⟨_, rfl⟩ ⟨_, rfl⟩ call)
      (ih (Γ := ended :: inner) (i := 3) (j := 2) ⟨_, rfl⟩ ⟨_, rfl⟩ (next.under [ended, self, intEntry, intEntry, intEntry]))
    have made := Ok.lam (M := M) (p := .runtime) (Γ := Γ) (T := addLast .many loopSelf loopType)
      (.telePi (l := 0) .base (.telePi (l := 0) .base (.telePi (l := 0) .base (.telePi loopSelf_ok (.teleRet (l := 0) .base)))))
      (.lamsLam (.lamsLam (.lamsLam (.lamsLam (.lamsBody body rfl) rfl) rfl) rfl) rfl)
    have loop := Ok.fix (M := M) (T := loopType) (o := .ints) (measure := var 2) (A := base .int)
      (.telePi (l := 0) .base (.telePi (l := 0) .base (.telePi (l := 0) .base (.teleRet (l := 0) .base)))) (.pi (.pi (.pi .ret))) rfl
      (.var (p := .erased) (i := 2) (e := intEntry) rfl rfl) made
    obtain ⟨_, he, u1⟩ := e.fine (M := M) (ε := .total) hi.total hj.total
    obtain ⟨_, hx, u2⟩ := hi.total (M := M)
    obtain ⟨_, hy, u3⟩ := hj.total (M := M)
    exact ⟨_, .app loop (.argsTotal (π := .many) (by decide) he (.argsTotal (π := .many) (by decide) hx (.argsTotal (π := .many) (by decide) hy .argsDone))) (runs_base _),
      (clean.outside.outside.outside.outside.times _).plus ((u1.times _).plus ((u2.times _).plus ((u3.times _).plus .none)))⟩

/-- **The translation is accepted as a total function.** -/
theorem pure_accepted (s : Stmts) (r : Expr) : ∃ U, Ok M (.term .runtime [] (pure s r) (pi .many (base .int) (pi .many (base .int) (ret .total (base .int)))) .total U) := by
  obtain ⟨_, h, _⟩ := s.pure_fine (M := M) (Γ := [intEntry, intEntry]) (up := 0) (i := 1) (j := 0) (k := fun _ i j => r.term .total i j) ⟨_, rfl⟩ ⟨_, rfl⟩
    fun _ _ _ hi hj => r.fine hi.total hj.total
  exact ⟨_, .lam (s := .type 0) (.telePi (l := 0) .base (.telePi (l := 0) .base (.teleRet .base))) (.lamsLam (.lamsLam (.lamsBody h rfl) rfl) rfl)⟩

/-! ### The version with `set!` -/

theorem then_fine {t u : Term} {b : Base} (ht : Fine M Γ t (base .void) .prog) (hu : Fine M (⟨.many, base .void, none, false, false⟩ :: Γ) u (base b) .prog) :
    Fine M Γ (letRun .many false (base .void) t u) (base b) .prog := by
  obtain ⟨_, ht, u1⟩ := ht
  obtain ⟨_, hu, u2⟩ := hu
  exact ⟨_, .letProg (l := 0) (B := base b) (by decide) .base ht hu rfl (runs_base _), (u1.times _).plus u2.outside⟩

theorem set_fine {i : Nat} {t : Term} (hi : IntVar true Γ i) (ht : Fine M Γ t (base .int) .prog) : Fine M Γ (node .assign (var i) t) (base .void) .prog := by
  obtain ⟨_, ht, u⟩ := ht
  obtain ⟨_, h⟩ := hi
  exact ⟨_, .assign (p := .runtime) h rfl ht, (runnable_one h rfl).plus u⟩

/-- A call of the loop, which is the assigned variable `f` -/
theorem round_fine {f : Nat} {t : Term} {ε : Mode} (hf : Γ[f]? = some ⟨.many, pi .many (base .int) (ret .prog (base .void)), none, true, false⟩)
    (ht : Fine M Γ t (base .int) ε) : Fine M Γ (callProg (var f) (one t)) (base .void) .prog := by
  obtain ⟨_, ht, u⟩ := ht
  have h := Ok.late (M := M) (p := .runtime) hf rfl
  cases ε with
  | total => exact ⟨_, .app (T := pi .many (base .int) (ret .prog (base .void))) h (.argsTotal (π := .many) (by decide) ht .argsDone) (runs_base _), (runnable_one hf rfl).plus ((u.times _).plus .none)⟩
  | prog => exact ⟨_, .app (T := pi .many (base .int) (ret .prog (base .void))) h (.argsProg (π := .many) (T := ret .prog (base .void)) (by decide) ht .argsDone) (runs_base _),
      (runnable_one hf rfl).plus ((u.times _).plus .none)⟩

theorem Stmts.imperative_fine (s : Stmts) : ∀ {Γ : Ctx} {i j : Nat}, IntVar true Γ i → IntVar true Γ j → Fine M Γ (s.imperative i j) (base .void) .prog := by
  induction s with
  | done => exact fun _ _ => .lit _ _ rfl
  | setX e s ih => exact fun hi hj => then_fine (set_fine hi (e.fine hi.prog hj.prog)) (ih hi hj)
  | setY e s ih => exact fun hi hj => then_fine (set_fine hj (e.fine hi.prog hj.prog)) (ih hi hj)
  | ite c a b s iha ihb ih =>
    intro Γ i j hi hj
    refine then_fine ?_ (ih hi hj)
    obtain ⟨_, hc, u1⟩ := c.fine (M := M) (ε := .prog) hi.prog hj.prog
    obtain ⟨_, ha, u2⟩ := iha (Γ := ⟨.erased, isTrue yes, none, false, false⟩ :: Γ) (i := i + 1) (j := j + 1) hi hj
    obtain ⟨_, hb, u3⟩ := ihb (Γ := ⟨.erased, isTrue yes, none, false, false⟩ :: Γ) (i := i + 1) (j := j + 1) hi hj
    exact ⟨_, .iteProg hc rfl ha u2.unused hb u3.unused (runs_base _), u1.plus (u2.outside.larger u3.outside)⟩
  | loop e b s ihb ih =>
    intro Γ i j hi hj
    refine then_fine ?_ (ih hi hj)
    let self : Entry := ⟨.many, pi .many (base .int) (ret .prog (base .void)), none, true, false⟩
    obtain ⟨_, body, u1⟩ := ite_fine (M := M) (Γ := intEntry :: self :: Γ) (ε := .prog) (b := .void) (goesOn_fine (q := 0) ⟨_, rfl⟩)
      (then_fine (ihb (i := i + 2 + 1) (j := j + 2 + 1) hi hj) (round_fine (f := 3) rfl (previous_fine (q := 2) ⟨_, rfl⟩))) (.lit .void _ rfl)
    have type {Δ : Ctx} : Ok M (.tele Δ (pi .many (base .int) (ret .prog (base .void))) (.type 0)) := .telePi (l := 0) .base (.teleRet .base)
    obtain ⟨_, start, u2⟩ := round_fine (M := M) (Γ := self :: Γ) (f := 0) rfl (e.fine (ε := .prog) (i := i + 1) (j := j + 1) (IntVar.prog hi) (IntVar.prog hj))
    exact ⟨_, .letRec (l := 0) (B := base .void) (.tele type) (.lam type (.lamsLam (.lamsBody body rfl) rfl)) start (runs_base _),
      ((u1.outside.outside).times _).plus u2.outside⟩

/-- The version with `set!` is an accepted program, but not a total one. -/
theorem imperative_accepted (s : Stmts) (r : Expr) :
    ∃ U, Ok M (.term .runtime [] (imperative s r) (pi .many (base .int) (pi .many (base .int) (ret .prog (base .int)))) .total U) := by
  let x : Entry := ⟨.many, base .int, none, true, false⟩
  obtain ⟨_, h, _⟩ := then_fine (M := M) (Γ := [x, x, intEntry, intEntry]) (b := .int) (s.imperative_fine (i := 1) (j := 0) ⟨_, rfl⟩ ⟨_, rfl⟩)
    (r.fine (ε := .prog) (i := 2) (j := 1) (IntVar.prog ⟨_, rfl⟩) (IntVar.prog ⟨_, rfl⟩))
  have one {Δ : Ctx} (h : Δ[1]? = some intEntry) : Ok M (.term .runtime Δ (var 1) (base .int) .total (Place.runtime.use 1)) := .var h rfl
  have second := Ok.letAssigned (M := M) (p := .runtime) (Γ := [x, intEntry, intEntry]) (l := 0) (B := base .int) .base (one rfl) h (runs_base _)
  have first := Ok.letAssigned (M := M) (p := .runtime) (Γ := [intEntry, intEntry]) (l := 0) (B := base .int) .base (one rfl) second (runs_base _)
  exact ⟨_, .lam (s := .type 0) (.telePi (l := 0) .base (.telePi (l := 0) .base (.teleRet .base))) (.lamsLam (.lamsLam (.lamsBody first rfl) rfl) rfl)⟩
end

end Typekernel.Core.LocalState
