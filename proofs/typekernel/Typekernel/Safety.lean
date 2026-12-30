import Typekernel.Run
import Typekernel.Reduce

/-!
# The promises

The statements that the plan calls S1 to S3. A proof that contains `sorry` is missing, and `Status.lean` lists which ones those are.
Nothing may rely on a promise whose proof is missing.
-/

namespace Typekernel

open Term

/-- **S1, S3.** A program that the rules accept, in a module with data types and without definitions, never
uses a value against its type, and never reads anything erased. `never_wrong_plain` proves it for modules without data types and programs
without assigned variables, `letrec`, boxes and effects. -/
theorem never_wrong {M : Module} (hM : M.Good) (hd : ∀ c, M.defn c = none) {t A : Term} {ε : Mode} {U : Uses} (h : Ok M (.term .runtime [] t A ε U))
    (n : Nat) : t.run n ≠ .wrong := by
  sorry

/-- **S2.** No total term proves the statement without a proof. `no_proof_of_false_plain` proves it for modules without data types and
definitions. -/
theorem no_proof_of_false (M : Module) (h : M.Good) (t : Term) : ¬ Ok M (.term .erased [] t (atom .false) .total Uses.none) := by
  sorry

/-! ## What enters `Any` -/

/-- The forms that an `AnySafe` type can have after evaluation. -/
inductive SafeForm : Term → Prop where
  | base (b) : SafeForm (base b)
  | nullable (A r) : SafeForm (node .nullable A r)
  | boxOf (A r) : SafeForm (node .boxOf A r)
  | effect (Q R) : SafeForm (effect Q R)
  | ret (B r) : SafeForm (node (.ret .prog) B r)
  | pi (π A T) : SafeForm (pi π A T)
  | data (d ps) : SafeForm (dataType d ps)
  | var (i) : SafeForm (var i)

theorem SafeForm.step {A B : Term} (h : SafeForm A) (s : Par A B) : SafeForm B := by
  cases h with
  | base => cases s; exact .base _
  | nullable => obtain ⟨_, _, rfl, _, _⟩ := Par.node_inv rfl s; exact .nullable _ _
  | boxOf => obtain ⟨_, _, rfl, _, _⟩ := Par.node_inv rfl s; exact .boxOf _ _
  | effect => obtain ⟨_, _, rfl, _, _⟩ := Par.node_inv rfl s; exact .effect _ _
  | ret => obtain ⟨_, _, rfl, _, _⟩ := Par.node_inv rfl s; exact .ret _ _
  | pi => obtain ⟨_, _, rfl, _, _⟩ := Par.bind_inv s; exact .pi _ _ _
  | data => cases s with | node hf _ => cases hf; exact .data _ _
  | var => cases s; exact .var _

theorem SafeForm.steps {A B : Term} (h : SafeForm A) (s : Steps A B) : SafeForm B := by
  induction s with
  | refl => exact h
  | head step _ ih => exact ih (h.step step)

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

theorem safe_form {M : Module} (hd : ∀ c, M.defn c = none) {Γ : Ctx} {A : Term} (h : Ok M (.anySafe Γ A)) :
    ∃ A', Steps (A.subst (fill Γ)) A' ∧ SafeForm A' := by
  generalize hj : Judg.anySafe Γ A = j at h
  induction h generalizing Γ A with
  | safeEqual e _ ih =>
    cases hj
    obtain ⟨B', hB, form⟩ := ih rfl
    obtain ⟨C, h1, h2⟩ := e.join hd (fills_fill _)
    obtain ⟨D, h3, h4⟩ := h2.meet hB
    exact ⟨D, h1.trans h3, form.steps h4⟩
  | safeVar hi hs hv =>
    cases hj
    obtain ⟨j, hj⟩ := keepsSafe_fill _ _ _ hi hs hv
    exact ⟨var j, by simp only [subst, hj]; exact .refl _, .var j⟩
  | safeBase => cases hj; exact ⟨_, .refl _, .base _⟩
  | safeNullable => cases hj; exact ⟨_, .refl _, .nullable _ _⟩
  | safeBox => cases hj; exact ⟨_, .refl _, .boxOf _ _⟩
  | safeEffect => cases hj; exact ⟨_, .refl _, .effect _ _⟩
  | safeRet => cases hj; exact ⟨_, .refl _, .ret _ _⟩
  | safePi => cases hj; exact ⟨_, .refl _, .pi _ _ _⟩
  | safeData => cases hj; exact ⟨_, .refl _, .data _ _⟩
  | _ => cases hj

/-- **A function that counts as total cannot enter `Any`**, unless its type first forgets that. Otherwise `Any` could hide a total
function that calls itself. This covers functions without parameters, and `safePi` leads back to them. -/
theorem total_not_safe {M : Module} (hd : ∀ c, M.defn c = none) {Γ : Ctx} {B : Term} : ¬ Ok M (.anySafe Γ (ret .total B)) := by
  intro h
  obtain ⟨A', steps, form⟩ := safe_form hd h
  obtain ⟨_, _, rfl, _, _⟩ := Steps.node_inv rfl steps
  cases form

end Typekernel
