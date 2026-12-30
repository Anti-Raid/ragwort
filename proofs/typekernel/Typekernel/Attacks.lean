import Typekernel.Erase
import Typekernel.Reduce

/-!
# Attacks that the rules refuse

Each theorem is a row of the table "Known ways to break it" in the plan. The proofs are complete.
-/

namespace Typekernel

open Term

variable {M : Module}

/-- A function cannot use its parameter more often than the parameter's count allows. -/
theorem no_overuse {Γ : Ctx} {π : Count} {A t T : Term} {ε : Mode} {U : Uses} (h : π.allows (uses 0 t.erase) = false) :
    ¬ Ok M (.lams .runtime Γ (lam π A (body ε t)) T U) := by
  intro ok
  cases ok with
  | lamsLam inner allowed =>
    cases inner with
    | lamsBody typed _ | lamsProof typed =>
      rw [counted_of_ok typed rfl 0, h] at allowed
      contradiction

/-- An erased parameter cannot be returned. -/
example {Γ A T ε U} : ¬ Ok M (.lams .runtime Γ (lam .erased A (body ε (var 0))) T U) := no_overuse rfl

/-- `(+ (k 1) (k 2))` uses `k` twice. -/
example {Γ A T ε U} :
    ¬ Ok M (.lams .runtime Γ (lam .once A (body ε
      (app (prim .add) (arg .many (app (var 0) (arg .many (lit (.int 1)) done))
        (arg .many (app (var 0) (arg .many (lit (.int 2)) done)) done))))) T U) := no_overuse rfl

/-- A call cannot leave out an argument. Otherwise a proof could be left out too. -/
theorem no_missing_argument {p : Place} {Γ : Ctx} {π : Count} {A T B : Term} {ε : Mode} {U : Uses} :
    ¬ Ok M (.args p Γ done (pi π A T) B ε U) := by
  intro ok
  cases ok

/-- Reading a variable that a `set!` assigns is not total, so no type or proof can mention it. The variable of a `letrec` is the same
case, so a total function cannot call itself through one. -/
theorem no_total_read {p : Place} {Γ : Ctx} {i : Nat} {A : Term} {U : Uses} {e : Entry} (he : Γ[i]? = some e) (hl : e.late = true) :
    ¬ Ok M (.term p Γ (var i) A .total U) := by
  intro ok
  generalize hj : Judg.term p Γ (var i) A .total U = j at ok
  induction ok generalizing A U with
  | var h1 h2 => cases hj; rw [he] at h1; cases h1; rw [hl] at h2; contradiction
  | conv _ _ _ ih => cases hj; exact ih rfl
  | tele h => cases hj; cases h
  | lam _ h => cases hj; cases h
  | _ => cases hj

/-- Performing an effect is not total, so no type or proof can do it. -/
theorem no_total_perform {p : Place} {Γ : Ctx} {f a A : Term} {U : Uses} : ¬ Ok M (.term p Γ (perform f a) A .total U) := by
  intro ok
  generalize hj : Judg.term p Γ (perform f a) A .total U = j at ok
  induction ok generalizing A U with
  | conv _ _ _ ih => cases hj; exact ih rfl
  | tele h => cases hj; cases h
  | lam _ h => cases hj; cases h
  | _ => cases hj

/-- A type cannot be passed to running code as a value. -/
theorem no_type_at_run_time {Γ : Ctx} {b : Base} {A : Term} {ε : Mode} {U : Uses} :
    ¬ Ok M (.term .runtime Γ (base b) A ε U) := by
  intro ok
  generalize hj : Judg.term .runtime Γ (base b) A ε U = j at ok
  induction ok generalizing A U ε with
  | conv _ _ _ ih => cases hj; exact ih rfl
  | asProg _ _ ih _ => cases hj; exact ih rfl
  | lam _ h => cases hj; cases h
  | _ => cases hj

/-- A program cannot name an address, so it gets a box only from code that made or received one. -/
theorem no_address {p : Place} {Γ : Ctx} {n : Nat} {A : Term} {ε : Mode} {U : Uses} : ¬ Ok M (.term p Γ (address n) A ε U) := by
  intro ok
  generalize hj : Judg.term p Γ (address n) A ε U = j at ok
  induction ok generalizing A U ε with
  | conv _ _ _ ih => cases hj; exact ih rfl
  | asProg _ _ ih _ => cases hj; exact ih rfl
  | tele h => cases hj; cases h
  | lam _ h => cases hj; cases h
  | _ => cases hj

/-- No type of types is its own type. With one, `False` could be proven. -/
theorem no_type_in_type {Γ : Ctx} {l : Nat} : ¬ Equal Γ (sort (.type l)) (sort (.type (l + 1))) := by
  intro h
  have := sort_inj h
  simp at this

/-! ## Data -/

/-- `D = (=> (D) Never)`: with such a type, total code could call itself forever. -/
theorem no_negative_field {M : Module} {d : Nat} {ps : Term} :
    ¬ Positive M (.data d) (.type (pi .many (dataType d ps) (ret .total (base .never)))) := by
  intro h
  generalize hA : pi .many (dataType d ps) (ret .total (base .never)) = A at h
  generalize hP : Part.type A = P at h
  cases h with
  | absent h => cases hP; subst hA; exact absurd h.1.1 (Nat.lt_irrefl d)
  | pi h _ => cases hP; cases hA; exact absurd h.1 (Nat.lt_irrefl d)
  | program h => cases hP; subst hA; cases h with | pi h => cases h
  | _ => cases hP <;> cases hA

/-- A program may take a `D`, since total code cannot call it. -/
example {d : Nat} {ps : Term} : Positive M (.data d) (.type (pi .many (dataType d ps) (ret .prog (base .never)))) := .program (.pi .ret)

/-- A `match` needs an arm for each constructor. -/
theorem no_missing_case {p Γ d ps v c C cs B ε U} : ¬ Ok M (.cases p Γ d ps v c (C :: cs) done B ε U) := by
  intro ok
  cases ok

/-- A `match` on data with a mutable field is not total, so no type can depend on what the field holds now. -/
theorem no_total_match {p : Place} {Γ : Ctx} {n : Nat} {v arms A : Term} {U : Uses}
    (h : ∀ d D, M.data d = some D → D.frozen = false) : ¬ Ok M (.term p Γ (mat n v arms) A .total U) := by
  intro ok
  generalize hj : Judg.term p Γ (mat n v arms) A .total U = j at ok
  induction ok generalizing A U with
  | matchTotal h1 h2 => cases hj; rw [h _ _ h1] at h2; contradiction
  | conv _ _ _ ih => cases hj; exact ih rfl
  | tele h => cases hj; cases h
  | lam _ h => cases hj; cases h
  | _ => cases hj

end Typekernel
