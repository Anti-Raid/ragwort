import Typekernel.Counts
import Typekernel.RelationDeclared
import Typekernel.Reduce

/-!
# Attacks that the rules refuse

Each theorem is a row of the table "Known ways to break it" in the plan. The proofs are complete.
-/

namespace Typekernel.Core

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
  | convSame _ _ ih => cases hj; exact ih rfl
  | tele h => cases hj; cases h
  | lam _ h => cases hj; cases h
  | _ => cases hj

/-- Performing an effect is not total, so no type or proof can do it. -/
theorem no_total_perform {p : Place} {Γ : Ctx} {f a A : Term} {U : Uses} : ¬ Ok M (.term p Γ (perform f a) A .total U) := by
  intro ok
  generalize hj : Judg.term p Γ (perform f a) A .total U = j at ok
  induction ok generalizing A U with
  | conv _ _ _ ih => cases hj; exact ih rfl
  | convSame _ _ ih => cases hj; exact ih rfl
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
  | convSame _ _ ih => cases hj; exact ih rfl
  | asProg _ _ ih _ => cases hj; exact ih rfl
  | lam _ h => cases hj; cases h
  | _ => cases hj

/-- A program cannot name an address, so it gets a box only from code that made or received one. -/
theorem no_address {p : Place} {Γ : Ctx} {n : Nat} {A : Term} {ε : Mode} {U : Uses} : ¬ Ok M (.term p Γ (address n) A ε U) := by
  intro ok
  generalize hj : Judg.term p Γ (address n) A ε U = j at ok
  induction ok generalizing A U ε with
  | conv _ _ _ ih => cases hj; exact ih rfl
  | convSame _ _ ih => cases hj; exact ih rfl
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

/-- The type of a function names only types that are known. -/
theorem parameter_type {p : Place} {Γ : Ctx} {π : Count} {A T S : Term} {ε : Mode} {U : Uses} (h : Ok M (.term p Γ (pi π A T) S ε U)) :
    ∃ s, Ok M (.term .erased Γ A (sort s) .total Uses.none) := by
  generalize hj : Judg.term p Γ (pi π A T) S ε U = j at h
  induction h generalizing S U ε with
  | conv _ _ _ ih => cases hj; exact ih rfl
  | convSame _ _ ih => cases hj; exact ih rfl
  | asProg _ _ ih _ => cases hj; exact ih rfl
  | tele h => cases hj; cases h <;> exact ⟨_, ‹_›⟩
  | lam _ h => cases hj; cases h
  | _ => cases hj

theorem nullable_type {p : Place} {Γ : Ctx} {A S : Term} {ε : Mode} {U : Uses} (h : Ok M (.term p Γ (nullable A) S ε U)) :
    ∃ s, Ok M (.term .erased Γ A (sort s) .total Uses.none) := by
  generalize hj : Judg.term p Γ (nullable A) S ε U = j at h
  induction h generalizing S U ε with
  | conv _ _ _ ih => cases hj; exact ih rfl
  | convSame _ _ ih => cases hj; exact ih rfl
  | asProg _ _ ih _ => cases hj; exact ih rfl
  | nullable h => cases hj; exact ⟨_, h⟩
  | tele h => cases hj; cases h
  | lam _ h => cases hj; cases h
  | _ => cases hj

theorem equation_type {p : Place} {Γ : Ctx} {A a b S : Term} {ε : Mode} {U : Uses} (h : Ok M (.term p Γ (eq A a b) S ε U)) :
    ∃ s, Ok M (.term .erased Γ A (sort s) .total Uses.none) := by
  generalize hj : Judg.term p Γ (eq A a b) S ε U = j at h
  induction h generalizing S U ε with
  | conv _ _ _ ih => cases hj; exact ih rfl
  | convSame _ _ ih => cases hj; exact ih rfl
  | asProg _ _ ih _ => cases hj; exact ih rfl
  | eqType h => cases hj; exact ⟨_, h⟩
  | tele h => cases hj; cases h
  | lam _ h => cases hj; cases h
  | _ => cases hj

theorem no_unknown_name {p : Place} {Γ : Ctx} {d : Nat} {S : Term} {ε : Mode} {U : Uses} (hd : M.data d = none) :
    ¬ Ok M (.term p Γ (atom (.data d)) S ε U) := by
  intro h
  generalize hj : Judg.term p Γ (atom (.data d)) S ε U = j at h
  induction h generalizing S U ε with
  | conv _ _ _ ih => cases hj; exact ih rfl
  | convSame _ _ ih => cases hj; exact ih rfl
  | asProg _ _ ih _ => cases hj; exact ih rfl
  | data h => cases hj; rw [hd] at h; cases h
  | tele h => cases hj; cases h
  | lam _ h => cases hj; cases h
  | _ => cases hj

/-- A program cannot use a type that is not declared, or not yet. -/
theorem no_unknown_type {p : Place} {Γ : Ctx} {d : Nat} {m : Mode} {ps S : Term} {ε : Mode} {U : Uses} (hd : M.data d = none) :
    ¬ Ok M (.term p Γ (node (.app m) (atom (.data d)) ps) S ε U) := by
  intro h
  generalize hj : Judg.term p Γ (node (.app m) (atom (.data d)) ps) S ε U = j at h
  induction h generalizing S U ε with
  | conv _ _ _ ih => cases hj; exact ih rfl
  | convSame _ _ ih => cases hj; exact ih rfl
  | asProg _ _ ih _ => cases hj; exact ih rfl
  | app hf => cases hj; exact no_unknown_name hd hf
  | tele h => cases hj; cases h
  | lam _ h => cases hj; cases h
  | _ => cases hj

section
variable {G : Nat → Option Data} {D : Data} {l d : Nat} {uses : List Bool} {Γ Δ : Ctx} {π : Count} {ps B : Term}

/-- No field is a total function that takes a type of its own group, such as `D = (=> (D) Never)`: total code could then call itself
forever. Here `M` is the module before the group, so it does not know `d`. -/
theorem no_negative_field (hd : M.data d = none) : ¬ Recursive M G D l uses Γ Δ (.type (pi π (dataType d ps) (ret .total B))) := by
  intro h
  cases h with
  | plain h => obtain ⟨_, h⟩ := parameter_type h; exact no_unknown_type hd h
  | program _ h => cases h with | takes _ h | takesPlain _ _ h => cases h
  | function _ h => cases h with | needs h => exact no_unknown_type hd h

/-- A program may take a `D`, since total code cannot call it. -/
example {E : Data} (hE : G d = some E) (ty : E.ty = ret .total type0) (safe : D.safe = false) :
    Recursive M G D l uses Γ Δ (.type (pi .many (dataType d done) (ret .prog (base .never)))) :=
  .program safe (.takes (.group hE (fun h => by rw [safe] at h; cases h) (by rw [ty]; exact .done (Nat.zero_le _)))
    (.gives (.plain .base (Nat.zero_le _) fun h => by rw [safe] at h; cases h)))
end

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
  | convSame _ _ ih => cases hj; exact ih rfl
  | tele h => cases hj; cases h
  | lam _ h => cases hj; cases h
  | _ => cases hj

end Typekernel.Core
