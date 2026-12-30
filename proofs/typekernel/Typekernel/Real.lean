import Typekernel.Reduce
import Typekernel.Run

/-!
# Which values stand for which terms

Types can mention terms, but a running program has values. This file says when a value of the machine stands for a term, first for `Any`.
`Model.lean` does the same for the other types.

A value of type `Any` can be a function that takes an `Any`, so the definition would mention itself. It therefore counts steps: `n` says
for how many steps of the machine the value has to behave well.
-/

namespace Typekernel

open Term

/-! ## Runs that do not go wrong -/

def Safe (n : Nat) (s : State) : Prop := State.run n s ≠ .wrong

def OutSafe (n : Nat) : Outcome → Prop
  | .next s => Safe n s
  | .wrong => False
  | _ => True

theorem safe_zero (s : State) : Safe 0 s := by intro h; cases h

theorem safe_succ {n : Nat} {s : State} : Safe (n + 1) s ↔ OutSafe n s.step := by
  unfold Safe
  simp only [State.run]
  cases s.step <;> simp [OutSafe, Safe]

theorem Safe.mono {n : Nat} : ∀ {m : Nat} {s : State}, Safe n s → m ≤ n → Safe m s := by
  induction n with
  | zero => intro m s _ hm; cases Nat.le_zero.mp hm; exact safe_zero s
  | succ n ih =>
    intro m s h hm
    cases m with
    | zero => exact safe_zero s
    | succ m =>
      rw [safe_succ] at h ⊢
      cases hs : s.step with
      | next s' => rw [hs] at h; exact ih h (Nat.le_of_succ_le_succ hm)
      | wrong => rw [hs] at h; exact h
      | done | raised => trivial

/-- To run for `n` steps, take one step and run for fewer. -/
theorem Safe.of_step {n : Nat} {s : State} (h : ∀ m, m < n → OutSafe m s.step) : Safe n s := by
  cases n with
  | zero => exact safe_zero s
  | succ n => exact safe_succ.mpr (h n (Nat.lt_succ_self n))

/-! ## Values -/

namespace Value

def shape : Value → Option Shape
  | .lit l => some (.lit l)
  | .hole | .cell _ => none
  | _ => some .function

end Value

/-- The number of parameters of a function. -/
def Term.codeArity : Term → Option Nat
  | .bind (.lam _) _ t => t.codeArity.map (· + 1)
  | .node (.body _) _ _ => some 0
  | _ => none

def Prim.arity : Prim → Nat
  | .stringLength | .isInt | .isString | .isNone | .raise => 1
  | .add | .less | .isNil | .truthy | .box | .unbox | .callcc | .makeEffect => 2
  | .setBox => 3

namespace Value

/-- The number of arguments that a function takes, erased ones included. -/
def arity : Value → Option Nat
  | .prim p => some p.arity
  | .closure _ code => code.codeArity
  | .ctor _ _ cells => some cells.length
  | .isData _ | .resume _ _ | .escape _ => some 1
  | _ => none

end Value

theorem enter_arity {code : Term} : ∀ {env vs : List Value} {r}, State.enter env code vs = some r → code.codeArity = some vs.length := by
  induction code with
  | var | atom => intro env vs r h; simp [State.enter] at h
  | node g =>
    intro env vs r h
    cases g <;> cases vs <;> simp_all [State.enter, Term.codeArity]
  | bind g _ _ _ ih =>
    intro env vs r h
    cases g <;> cases vs <;> simp [State.enter] at h
    simp [Term.codeArity, ih h]

/-- An untyped call with the wrong number of arguments is an ordinary error. -/
theorem wrong_count (s : State) {v : Value} {vs : List Value} (h : v.arity ≠ some vs.length) :
    ∃ message, State.call s true v vs = s.fail message := by
  cases v with
  | closure env code =>
    cases he : State.enter env code vs with
    | none => exact ⟨_, by simp only [State.call, he]; rfl⟩
    | some r => exact absurd (enter_arity he) h
  | prim p =>
    cases p <;> rcases vs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;>
      first
      | exact absurd rfl h
      | exact ⟨"wrong arguments", by simp [State.call, State.callPrim, State.mismatch]⟩
  | ctor d c cells =>
    have : vs.length ≠ cells.length := fun e => h (by simp [Value.arity, e])
    exact ⟨_, by simp only [State.call, this, ite_false]; rfl⟩
  | isData | resume | escape =>
    rcases vs with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> first | exact absurd rfl h | exact ⟨_, rfl⟩
  | _ => exact ⟨_, rfl⟩

/-- The value and the term look the same to every test. -/
def Agrees (a : Term) (v : Value) : Prop := ∃ w s, Steps a w ∧ w.shape = some s ∧ v.shape = some s

theorem Agrees.not_hole {a : Term} {v : Value} (h : Agrees a v) : v ≠ .hole := by
  rintro rfl
  obtain ⟨_, _, _, _, h⟩ := h
  cases h

theorem Agrees.not_cell {a : Term} {v : Value} (h : Agrees a v) (address : Nat) : v ≠ .cell address := by
  rintro rfl
  obtain ⟨_, _, _, _, h⟩ := h
  cases h

theorem lit_of_value_shape {v : Value} {l : Lit} (h : v.shape = some (.lit l)) : v = .lit l := by
  cases v <;> simp_all [Value.shape]

/-! ## `Any` -/

/-- For `n` steps, the value stands for the term `a` of type `Any`: tests see the same, and untyped calls do not go wrong. -/
def AnyReal (n : Nat) (a : Term) (v : Value) : Prop :=
  Agrees a v ∧ ∀ j, (_ : j < n) → ∀ vs : List Value, (∀ x ∈ vs, ∃ b, AnyReal j b x) → ∀ frames : List Frame,
    (∀ i, (_ : i ≤ j) → (∀ c heap e b, AnyReal i b e → OutSafe i (State.raise ⟨c, frames, heap⟩ e)) ∧
      ∀ heap x, (∃ b, AnyReal i b x) → Safe i ⟨.value x, frames, heap⟩) →
    ∀ c heap, OutSafe j (State.call ⟨c, frames, heap⟩ true v vs)
termination_by n
decreasing_by all_goals omega

/-- An error does not go wrong, whatever the error is. -/
def Raises (n : Nat) (frames : List Frame) : Prop :=
  ∀ c heap e b, AnyReal n b e → OutSafe n (State.raise ⟨c, frames, heap⟩ e)

/-- For `n` steps, the pending work can continue with an error and with each value of `Q`. -/
def Accepts (n : Nat) (frames : List Frame) (Q : Nat → Value → Prop) : Prop :=
  ∀ i, i ≤ n → Raises i frames ∧ ∀ heap v, Q i v → Safe i ⟨.value v, frames, heap⟩

def IsAny (n : Nat) (v : Value) : Prop := ∃ b, AnyReal n b v

theorem anyReal_iff {n : Nat} {a : Term} {v : Value} :
    AnyReal n a v ↔ Agrees a v ∧ ∀ j, j < n → ∀ vs : List Value, (∀ x ∈ vs, IsAny j x) → ∀ frames, Accepts j frames IsAny →
      ∀ c heap, OutSafe j (State.call ⟨c, frames, heap⟩ true v vs) := by
  rw [AnyReal]
  rfl

theorem AnyReal.agrees {n : Nat} {a : Term} {v : Value} (h : AnyReal n a v) : Agrees a v := (anyReal_iff.mp h).1

theorem AnyReal.mono {n m : Nat} {a : Term} {v : Value} (h : AnyReal n a v) (hm : m ≤ n) : AnyReal m a v := by
  rw [anyReal_iff] at h ⊢
  exact ⟨h.1, fun j hj => h.2 j (Nat.lt_of_lt_of_le hj hm)⟩

theorem Accepts.mono {n m : Nat} {frames : List Frame} {Q : Nat → Value → Prop} (h : Accepts n frames Q) (hm : m ≤ n) :
    Accepts m frames Q := fun i hi => h i (Nat.le_trans hi hm)

theorem Accepts.weaken {n : Nat} {frames : List Frame} {Q Q' : Nat → Value → Prop} (h : Accepts n frames Q)
    (hQ : ∀ i v, Q' i v → Q i v) : Accepts n frames Q' := fun i hi => ⟨(h i hi).1, fun heap v hv => (h i hi).2 heap v (hQ i v hv)⟩

theorem Accepts.raises {n : Nat} {frames : List Frame} {Q : Nat → Value → Prop} (h : Accepts n frames Q) : Raises n frames :=
  (h n (Nat.le_refl n)).1

theorem Accepts.value {n : Nat} {frames : List Frame} {Q : Nat → Value → Prop} (h : Accepts n frames Q) {v : Value} (hv : Q n v)
    (heap : List Value) : Safe n ⟨.value v, frames, heap⟩ := (h n (Nat.le_refl n)).2 heap v hv

theorem accepts_nil (n : Nat) (Q : Nat → Value → Prop) : Accepts n [] Q := by
  intro i _
  refine ⟨fun c heap e b _ => trivial, fun heap v _ => .of_step fun m _ => trivial⟩

/-- A frame other than `guard` does not see errors. -/
theorem Raises.push {n : Nat} {frame : Frame} {frames : List Frame} (h : Raises n frames)
    (hf : State.findGuard (frame :: frames) = State.findGuard frames) : Raises n (frame :: frames) := by
  intro c heap e b he
  have := h c heap e b he
  simp only [State.raise, hf] at this ⊢
  exact this

/-- To accept values with one more frame, show what the frame does with each. -/
theorem Accepts.push {n : Nat} {frame : Frame} {frames : List Frame} {Q Q' : Nat → Value → Prop} (h : Accepts n frames Q)
    (hf : State.findGuard (frame :: frames) = State.findGuard frames)
    (step : ∀ i, i < n → ∀ v heap c, Q' (i + 1) v → OutSafe i (State.resume ⟨c, frames, heap⟩ v frame)) :
    Accepts n (frame :: frames) Q' := by
  intro i hi
  refine ⟨(h i hi).1.push hf, fun heap v hv => ?_⟩
  cases i with
  | zero => exact safe_zero _
  | succ i => exact safe_succ.mpr (step i hi v heap _ hv)

theorem anyReal_lit (n : Nat) : ∀ l : Lit, AnyReal n (lit l) (.lit l) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro l
    refine anyReal_iff.mpr ⟨⟨_, _, .refl _, rfl, rfl⟩, fun j hj vs _ frames h c heap => ?_⟩
    obtain ⟨message, hm⟩ := wrong_count ⟨c, frames, heap⟩ (v := .lit l) (vs := vs) (by simp [Value.arity])
    rw [hm]
    exact h.raises c heap _ _ (ih j hj (.string message))

theorem Raises.fail {n : Nat} {frames : List Frame} (h : Raises n frames) (c : Control) (heap : List Value) (message : String) :
    OutSafe n (State.fail ⟨c, frames, heap⟩ message) := h c heap _ _ (anyReal_lit n (.string message))

end Typekernel
