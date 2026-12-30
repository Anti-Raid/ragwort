import Typekernel.Reduce
import Typekernel.Run

/-!
# Values of the machine

What tests see of a value, how many arguments it takes, and what an untyped call with the wrong number of arguments does.
-/

namespace Typekernel

open Term

namespace Value

def shape : Value → Option Shape
  | .lit l => some (.lit l)
  | .hole | .cell _ => none
  | .data d _ _ => some (.data d)
  | _ => some .function

end Value

/-- The number of parameters of a function. -/
def Term.codeArity : Term → Option Nat
  | .bind (.lam _) _ t => t.codeArity.map (· + 1)
  | .node (.body _) _ _ => some 0
  | _ => none

def Prim.arity : Prim → Nat
  | .stringLength | .isInt | .isString | .isNone | .freeze | .raise | .asBox | .asEffect => 1
  | .add | .less | .isNil | .truthy | .box | .unbox | .callcc | .makeEffect | .read => 2
  | .setBox | .sameBox | .copy | .cancel | .write => 3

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

/-- The term evaluates to a value. -/
def Canon (v : Term) : Prop := ∃ w s, Steps v w ∧ w.shape = some s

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

end Typekernel
