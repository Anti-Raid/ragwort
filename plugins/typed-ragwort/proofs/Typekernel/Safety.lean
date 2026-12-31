import Typekernel.TypedEquality
import Typekernel.Terms
import Typekernel.Machine
import Typekernel.Reduce

/-!
# What enters `Any`

A total function has to stay out: `Any` could otherwise hide one that calls itself.
-/

namespace Typekernel.Core

open Term

section
variable {M : Module}

mutual

/-- The forms that an `AnySafe` type can have after evaluation. -/
inductive SafeForm (M : Module) : Term → Prop where
  | base (b) : SafeForm M (base b)
  | such (A test) : SafeForm M (such A test)
  | nullable (A r) : SafeForm M (node .nullable A r)
  | boxOf (A r) : SafeForm M (node .boxOf A r)
  | effect (Q R) : SafeForm M (effect Q R)
  | ret (B r) : SafeForm M (node (.ret .prog) B r)
  /-- Untyped code can pass anything. -/
  | pi (T) : SafeForm M (pi .many (Term.base .any) T)
  | data {d ps} {D : Data} : M.data d = some D → SafeForms M D.exact ps → SafeForm M (dataType d ps)
  | var (i) : SafeForm M (var i)

/-- The same for all arguments of a data type. Those that `exact` names are `Any`. -/
inductive SafeForms (M : Module) : List Bool → Term → Prop where
  | done {exact} : SafeForms M exact done
  | arg {exact a a' rest} : Steps a a' → SafeForm M a' → (exact.headD false = true → Steps a (base .any)) → SafeForms M exact.tail rest →
      SafeForms M exact (arg .erased a rest)

end

theorem steps_var {i : Nat} {t : Term} (s : Steps (var i) t) : t = var i := by
  generalize h : var i = a at s
  induction s with
  | refl => rfl
  | head step _ ih => subst h; cases step; exact ih rfl

mutual

theorem SafeForm.steps : ∀ {A B : Term}, SafeForm M A → Steps A B → SafeForm M B
  | _, _, .base _, s => by rw [s.atom_inv]; exact .base _
  | _, _, .such _ _, s => by obtain ⟨_, _, rfl, _, _⟩ := s.bind_inv; exact .such _ _
  | _, _, .nullable _ _, s => by obtain ⟨_, _, rfl, _, _⟩ := Steps.node_inv rfl s; exact .nullable _ _
  | _, _, .boxOf _ _, s => by obtain ⟨_, _, rfl, _, _⟩ := Steps.node_inv rfl s; exact .boxOf _ _
  | _, _, .effect _ _, s => by obtain ⟨_, _, rfl, _, _⟩ := Steps.node_inv rfl s; exact .effect _ _
  | _, _, .ret _ _, s => by obtain ⟨_, _, rfl, _, _⟩ := Steps.node_inv rfl s; exact .ret _ _
  | _, _, .pi _, s => by obtain ⟨_, _, rfl, hA, _⟩ := s.bind_inv; cases hA.atom_inv; exact .pi _
  | _, _, .data hD h, s => by obtain ⟨_, rfl, inner⟩ := data_steps s; exact .data hD (h.steps inner)
  | _, _, .var _, s => by rw [steps_var s]; exact .var _

theorem SafeForms.steps : ∀ {exact : List Bool} {as bs : Term}, SafeForms M exact as → Steps as bs → SafeForms M exact bs
  | _, _, _, .done, s => by rw [s.atom_inv]; exact .done
  | _, _, _, .arg steps h isAny rest, s => by
    obtain ⟨_, _, rfl, ha, hr⟩ := Steps.node_inv rfl s
    obtain ⟨_, h1, h2⟩ := ha.meet steps
    refine .arg h1 (h.steps h2) (fun flag => ?_) (rest.steps hr)
    obtain ⟨_, h3, h4⟩ := ha.meet (isAny flag)
    rw [h4.atom_inv] at h3
    exact h3

end

end

/-- Variables that stand for safe types stay variables. -/
def KeepsSafe (Γ : Ctx) (σ : Nat → Term) : Prop :=
  ∀ i (e : Entry), Γ[i]? = some e → e.safe = true → e.val = none → ∃ j, σ i = var j

theorem keepsSafe_fill (Γ : Ctx) : KeepsSafe Γ (fill Γ) := by
  induction Γ with
  | nil => intro i e h; cases h
  | cons e Γ ih =>
    intro i e' hi hs hv
    cases i with
    | zero => cases hi; exact ⟨0, by simp [fill, hv]⟩
    | succ i =>
      obtain ⟨j, hj⟩ := ih i e' hi hs hv
      exact ⟨j + 1, by simp [fill, hj, shift, rename]⟩

theorem safe_forms {M : Module} {j : Judg} (h : Ok M j) :
    match j with
    | .anySafe Γ A => ∃ A', Steps (A.subst (fill Γ)) A' ∧ SafeForm M A'
    | .safeArgs Γ exact as => SafeForms M exact (as.subst (fill Γ))
    | _ => True := by
  induction h with
  | safeEqual e _ ih =>
    obtain ⟨B', hB, form⟩ := ih
    obtain ⟨C, h1, h2⟩ := e.join (fills_fill _)
    obtain ⟨D, h3, h4⟩ := h2.meet hB
    exact ⟨D, h1.trans h3, form.steps h4⟩
  | safeVar hi hs hv =>
    obtain ⟨j, hj⟩ := keepsSafe_fill _ _ _ hi hs hv
    exact ⟨var j, by simp only [subst, hj]; exact .refl _, .var j⟩
  | safeBase => exact ⟨_, .refl _, .base _⟩
  | safeSuch => exact ⟨_, .refl _, .such _ _⟩
  | safeNullable => exact ⟨_, .refl _, .nullable _ _⟩
  | safeBox => exact ⟨_, .refl _, .boxOf _ _⟩
  | safeEffect => exact ⟨_, .refl _, .effect _ _⟩
  | safeRet => exact ⟨_, .refl _, .ret _ _⟩
  | safePi => exact ⟨_, .refl _, .pi _⟩
  | safeData hD _ _ ih => exact ⟨_, .refl _, .data hD ih⟩
  | safeArgsDone => exact .done
  | safeArgsArg _ e _ iha ih =>
    obtain ⟨_, steps, form⟩ := iha
    refine .arg steps form (fun flag => ?_) ih
    obtain ⟨_, h1, h2⟩ := (e flag).join (fills_fill _)
    rw [h2.atom_inv] at h1
    exact h1
  | _ => trivial

theorem safe_form {M : Module} {Γ : Ctx} {A : Term} (h : Ok M (.anySafe Γ A)) : ∃ A', Steps (A.subst (fill Γ)) A' ∧ SafeForm M A' :=
  safe_forms h

/-- **A function that counts as total cannot enter `Any`**, unless its type first forgets that. Otherwise `Any` could hide a total
function that calls itself. This covers functions without parameters, and `safePi` leads back to them. -/
theorem total_not_safe {M : Module} {Γ : Ctx} {B : Term} : ¬ Ok M (.anySafe Γ (ret .total B)) := by
  intro h
  obtain ⟨A', steps, form⟩ := safe_form h
  obtain ⟨_, _, rfl, _, _⟩ := Steps.node_inv rfl steps
  cases form

/-- A function whose parameter is not an `Any` cannot enter `Any`: untyped code would pass anything. -/
theorem parameter_not_safe {M : Module} {Γ : Ctx} {π : Count} {b : Base} {T : Term} (hb : b ≠ .any) : ¬ Ok M (.anySafe Γ (pi π (base b) T)) := by
  intro h
  obtain ⟨A', steps, form⟩ := safe_form h
  obtain ⟨_, _, rfl, hA, _⟩ := steps.bind_inv
  cases hA.atom_inv
  cases form
  exact hb rfl

end Typekernel.Core
