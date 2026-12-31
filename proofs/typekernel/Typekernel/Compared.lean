import Typekernel.Compare

/-!
# How the kernel compares: the first stage can be trusted

Each step of `eval` is a step of the rules, so two terms that `quick` finds equal are equal by evaluation.
-/

namespace Typekernel.Core

open Term

theorem isArgs_iff {as : Term} : isArgs as = true → IsArgs as := by
  induction as with
  | node g a rest _ ih =>
    intro h
    cases g <;> simp only [isArgs, Bool.false_eq_true] at h
    exact .arg (ih h)
  | atom a => intro h; cases a <;> simp only [isArgs, Bool.false_eq_true] at h; exact .done
  | _ => intro h; simp only [isArgs, Bool.false_eq_true] at h

theorem enter_equal {Γ : Ctx} {as : Term} : ∀ {f r : Term}, enter .total f as = some r → Equal Γ (app f as) r := by
  induction as with
  | node g a rest _ ih =>
    intro f r h
    unfold enter at h
    split at h
    · split at h
      · rename_i e; subst e; rename_i e; cases e; exact .trans .param (ih h)
      · cases h
    · rename_i e; cases e
    · cases h
  | atom =>
    intro f r h
    unfold enter at h
    split at h
    · rename_i e; cases e
    · rename_i e
      cases e
      split at h
      · rename_i e; subst e; cases h; exact .body
      · cases h
    · cases h
  | _ =>
    intro f r h
    unfold enter at h
    split at h
    · rename_i e; cases e
    · rename_i e; cases e
    · cases h

theorem compute_ok {f : Prim} {as r : Term} (h : compute f as = some r) : Computes f as r := by
  unfold compute at h
  split at h
  · split at h
    · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h; exact .arith hr
    · cases h
  · split at h
    · rename_i e; obtain ⟨rfl, rfl⟩ := e; cases h; exact .same _ _ _
    · cases h
  · cases h; exact .stringLength _
  · obtain ⟨s, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b, h2, rfl⟩ := Option.map_eq_some_iff.mp h
    exact .test h1 h2
  · obtain ⟨s, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b, h2, rfl⟩ := Option.map_eq_some_iff.mp h
    exact .typedTest h1 h2
  · cases h

section
variable {Γ : Ctx} {e : Term → Term} (he : ∀ t, Equal Γ t (e t))
include he

theorem mapArgs_equal (as : Term) : Equal Γ as (mapArgs e as) := by
  induction as with
  | node g a rest _ ih => cases g <;> first | exact .node (he a) ih | exact .refl
  | _ => exact .refl

theorem evalCall_equal (f as : Term) : Equal Γ (app f as) (evalCall e f as) := by
  unfold evalCall
  split
  · rename_i p
    cases h : compute p (mapArgs e as) with
    | none => exact .refl
    | some r => exact .trans (.node .refl (mapArgs_equal he as)) (.prim (compute_ok h))
  · have m := mapArgs_equal he as
    split
    · rename_i v h
      rw [h] at m
      cases hs : v.shape with
      | none => exact .refl
      | some s => exact .trans (.node .refl m) (.isData hs)
    · exact .refl
  · split
    · rename_i h
      simp only
      split
      · exact .refl
      · exact .trans (.fix (isArgs_iff h)) (he _)
    · exact .refl
  · split
    · rename_i h; exact .trans (.again (isArgs_iff h)) (he _)
    · exact .refl
  · exact .refl

theorem evalCase_equal (n : Nat) (v arms : Term) : Equal Γ (mat n v arms) (evalCase e n v arms) := by
  unfold evalCase
  split
  · split
    · rename_i h
      split
      · rename_i ha; exact .trans (.caseOf (isArgs_iff ha) h) (he _)
      · exact .refl
    · exact .refl
  · exact .refl

theorem evalField_equal (i : Nat) (v : Term) : Equal Γ (field i v) (evalField e i v) := by
  unfold evalField
  split
  · split
    · rename_i h1 h2; exact .trans (.field h1 h2) (he _)
    · exact .refl
  · exact .refl
end

theorem nthArg_inside {a : Term} : ∀ {as : Term} {i : Nat}, as.nthArg i = some a → i < as.argCount := by
  intro as
  induction as with
  | node g x rest _ ih =>
    intro i h
    unfold nthArg at h
    split at h
    · rename_i e; cases e; exact Nat.succ_pos _
    · rename_i e; cases e; exact Nat.succ_lt_succ (ih h)
    · cases h
  | _ => intro i h; unfold nthArg at h; split at h <;> first | (rename_i e; cases e; done) | cases h

theorem bare_equal {Γ : Ctx} (t : Term) : Equal Γ t (bare t) := by
  unfold bare
  split
  · exact .the
  · exact .refl

section
variable {Γ : Ctx} {e : Term → Term} (he : ∀ t, Equal Γ t (e t))
include he

theorem stepCall_equal (f as : Term) : Equal Γ (app f as) (stepCall e f as) := by
  have start := bare_equal (Γ := Γ) f
  unfold stepCall
  split
  · rename_i h
    rw [h] at start
    split
    · rename_i c
      simp only [Bool.and_eq_true] at c
      simp only
      split
      · exact .refl
      · exact .trans (.node start .refl) (.trans (.fix (isArgs_iff c.1)) (he _))
    · exact .refl
  · rename_i h
    rw [h] at start
    split
    · rename_i c
      simp only [Bool.and_eq_true] at c
      exact .trans (.node start .refl) (.trans (.again (isArgs_iff c.1)) (he _))
    · exact .refl
  · exact .refl

theorem stepCase_equal {k : Nat} {v v' arms : Term} (hv : Equal Γ v v') : Equal Γ (mat k v arms) (stepCase e k v' arms (mat k v arms)) := by
  unfold stepCase
  split
  · split
    · rename_i h
      split
      · rename_i c
        simp only [Bool.and_eq_true] at c
        exact .trans (.node hv .refl) (.trans (.caseOf (isArgs_iff c.1) h) (he _))
      · exact .refl
    · exact .refl
  · exact .refl

theorem stepField_equal {i : Nat} {v v' : Term} (hv : Equal Γ v v') : Equal Γ (field i v) (stepField e i v' (field i v)) := by
  unfold stepField
  split
  · rename_i cells as
    split
    · rename_i a h
      split
      · rename_i c
        simp only [Bool.and_eq_true, decide_eq_true_eq] at c
        have inside : i < cells.length := by rw [← c.1.2]; exact nthArg_inside h
        have cell : cells[i]? = some false := by
          rw [List.getElem?_eq_getElem inside]
          have := List.all_eq_true.mp c.2 _ (List.getElem_mem inside)
          simpa using this
        exact .trans (.node hv .refl) (.trans (.field h cell) (he _))
      · exact .refl
    · exact .refl
  · exact .refl
end

/-- Evaluation gives an equal term. -/
theorem eval_equal (deep : Bool) (n : Nat) : ∀ (Γ : Ctx) (t : Term), Equal Γ t (eval deep n Γ t) := by
  induction n generalizing deep with
  | zero => exact fun _ _ => .refl
  | succ n ih' =>
    have ih := ih' deep
    intro Γ t
    unfold eval
    split
    · split
      · rename_i h; exact .trans (.known h rfl) (ih _ _)
      · exact .refl
    · rename_i f as
      simp only
      refine .trans (.node (ih Γ f) .refl) ?_
      split
      · rename_i h; exact .trans (enter_equal h) (ih _ _)
      · split
        · exact evalCall_equal (ih Γ) _ _
        · exact stepCall_equal (ih Γ) _ _
    · split
      · rename_i h
        subst h
        exact .trans .letIn (ih _ _)
      · exact .refl
    · rename_i v _ _ _ _
      have step := ih' true Γ v
      simp only
      split
      · rename_i hs
        refine .trans (.node step .refl) ?_
        split
        · rename_i ht; exact .trans (.iteTrue hs ht) (ih _ _)
        · rename_i ht; exact .trans (.iteFalse hs (by simpa using ht)) (ih _ _)
      · split
        · exact .node step .refl
        · exact .refl
    · split
      · exact .trans (.node (ih _ _) .refl) (evalCase_equal (ih Γ) _ _ _)
      · exact stepCase_equal (ih Γ) (ih _ _)
    · split
      · exact .trans (.node (ih _ _) .refl) (evalField_equal (ih Γ) _ _)
      · exact stepField_equal (ih Γ) (ih _ _)
    · rename_i B v
      have step : Equal Γ (the B v) (bare (eval deep n Γ v)) := .trans (.trans .the (ih Γ v)) (bare_equal _)
      simp only
      split
      · exact .trans step (.symm .the)
      · exact step
    · split
      · exact .trans .up (ih _ _)
      · exact .refl
    · split
      · exact .trans .down (ih _ _)
      · exact .refl
    · exact .refl

theorem sameParts_equal {q : Ctx → Term → Term → Bool} (hq : ∀ {Γ a b}, q Γ a b = true → Equal Γ a b) {Γ : Ctx} {a b : Term} (h : sameParts q Γ a b = true) :
    Equal Γ a b := by
  unfold sameParts at h
  split at h
  · exact .proof
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, h1⟩, h2⟩ := h
    exact .node (hq h1) (hq h2)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, h1⟩, h2⟩ := h
    exact .bind rfl (hq h1) (hq h2)
  · cases h

/-- **What the first stage finds equal is equal by evaluation.** -/
theorem quick_equal (n : Nat) : ∀ {Γ : Ctx} {a b : Term}, quick n Γ a b = true → Equal Γ a b := by
  induction n with
  | zero => intro Γ a b h; rw [of_decide_eq_true h]; exact .refl
  | succ n ih =>
    intro Γ a b h
    unfold quick at h
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with (h | h) | ⟨_, h⟩
    · rw [of_decide_eq_true h]; exact .refl
    · exact sameParts_equal ih h
    · refine .trans (eval_equal true n Γ a) (.trans ?_ (.symm (eval_equal true n Γ b)))
      rcases h with h | h
      · rw [of_decide_eq_true h]; exact .refl
      · exact sameParts_equal ih h

end Typekernel.Core
