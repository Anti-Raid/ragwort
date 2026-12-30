import Typekernel.RelationDeclared

/-!
# Equality that knows types: the types of terms

`sound` says that total terms respect the meanings. A program has a type too, although types never evaluate it. `types_same` shows that the type of each
accepted term is the same type for equal values of its variables, structure included.
-/

namespace Typekernel.Core

set_option linter.unusedSectionVars false

variable [Decls]

open Term

/-- Equal values for the variables, whose types are the same too. -/
structure Suits (Γ : Ctx) (σ τ : Nat → Term) : Prop where
  fits : Fits Γ σ τ
  same : ∀ (i : Nat) (e : Entry), Γ[i]? = some e → Same ((e.ty.shift (i + 1)).subst σ) ((e.ty.shift (i + 1)).subst τ)

section
variable {Γ : Ctx} {σ τ : Nat → Term}

theorem Suits.nil : Suits [] σ τ := ⟨.nil _ _, fun _ _ h => by cases h⟩
theorem Suits.symm (h : Suits Γ σ τ) : Suits Γ τ σ := ⟨h.fits.symm, fun i e hi => (h.same i e hi).symm⟩
theorem Suits.left (h : Suits Γ σ τ) : Suits Γ σ σ := ⟨h.fits.left, fun i e hi => (h.same i e hi).left⟩

theorem Suits.add (h : Suits Γ σ τ) {e : Entry} {a b : Term} {P : Meaning} (hσ : Means (e.ty.subst σ) P) (hτ : Means (e.ty.subst τ) P)
    (same : Same (e.ty.subst σ) (e.ty.subst τ)) (hab : e.late = false → P a b) (ha : ∀ v, e.val = some v → Join a (v.subst σ))
    (hb : ∀ v, e.val = some v → Join b (v.subst τ)) : Suits (e :: Γ) (cons a σ) (cons b τ) := by
  refine ⟨h.fits.add hσ hτ hab ha hb, fun i e' hi => ?_⟩
  rw [shift_cons, shift_cons]
  cases i with
  | zero => cases hi; rw [shift_zero]; exact same
  | succ i => exact h.same i e' hi

theorem Suits.cons (h : Suits Γ σ τ) {π : Count} {A a b : Term} {P : Meaning} (hσ : Means (A.subst σ) P) (hτ : Means (A.subst τ) P)
    (same : Same (A.subst σ) (A.subst τ)) (hab : P a b) : Suits (⟨π, A, none, false, false⟩ :: Γ) (cons a σ) (cons b τ) :=
  h.add hσ hτ same (fun _ => hab) (fun _ h => by cases h) fun _ h => by cases h
end

/-- What a judgment says about its type. -/
def TypeSame : Judg → Prop
  | .term _ Γ _ A _ _ | .same Γ _ _ A | .runs Γ A _ => ∀ σ τ, Suits Γ σ τ → Same (A.subst σ) (A.subst τ)
  | _ => True

theorem types_same {M : Module} (hM : Facts M) {j : Judg} (h : Ok M j) : TypeSame j := by
  -- A type that was checked itself.
  have sorted {Γ : Ctx} {A : Term} {s : Level} (h : Ok M (.term .erased Γ A (sort s) .total Uses.none)) (σ τ : Nat → Term) (f : Suits Γ σ τ) :
      Same (A.subst σ) (A.subst τ) := (sound hM h rfl σ τ f.fits).sort.same
  have equal {Γ : Ctx} {A B : Term} {s : Level} (h : Ok M (.same Γ A B (sort s))) (σ τ : Nat → Term) (f : Suits Γ σ τ) :
      Same (B.subst σ) (B.subst τ) := ((sound hM h σ σ f.fits.left).sort.same.symm).trans (sound hM h σ τ f.fits).sort.same
  have silent {Γ : Ctx} {t A : Term} (h : Ok M (.term .erased Γ t A .total Uses.none)) (kind : ∀ σ : Nat → Term, HasKind (A.subst σ) .silent) (σ τ : Nat → Term)
      (f : Suits Γ σ τ) : Same (A.subst σ) (A.subst τ) := by
    obtain ⟨P, h1, h2, _⟩ := sound hM h rfl σ τ f.fits
    exact .silent h1 h2 (kind σ) (kind τ)
  have void {Γ : Ctx} {b : Base} (σ τ : Nat → Term) (_ : Suits Γ σ τ) : Same ((base b).subst σ) ((base b).subst τ) := .base b
  induction h with
  | var hi | late hi => exact fun σ τ f => f.same _ _ hi
  | @prim _ _ f => intro σ τ _; rw [prim_subst, prim_subst]; obtain ⟨_, _, h⟩ := prim_tele f; exact h.same
  | @lit _ _ l => intro σ τ f; cases l <;> exact Same.base _
  | sort | base | falsum | tele | boxOf | nullable | such | effect | resumption | eqType | partType => exact fun _ _ _ => Same.sort _
  | lam h => exact fun σ τ f => ((sound hM h).2 σ τ f.fits).same
  | app _ _ _ _ _ ih | letProg _ _ _ _ _ _ _ _ _ ih | letAssigned _ _ _ _ _ _ _ ih | letRec _ _ _ _ _ _ _ ih | declare _ _ _ _ _ ih => exact ih
  | runsTotal h | runsProg h => exact sorted h
  | assign | setField | assert | appAny => exact void
  | letErased hA ht _ _ _ _ ih | letTotal _ hA ht _ _ _ _ ih =>
    intro σ τ f
    obtain ⟨P, h1, h2, ha⟩ := sound hM ht rfl σ τ f.fits
    rw [inst_cons, inst_cons]
    exact ih _ _ (f.add h1 h2 (sorted hA σ τ f) (fun _ => ha) (fun _ h => by cases h; exact .refl _) fun _ h => by cases h; exact .refl _)
  | iteTotal _ _ _ _ _ _ _ _ _ _ _ ih | iteTruthy _ _ _ _ _ _ _ _ _ _ _ _ _ ih | iteProg _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | refl h | proof _ h | absurd h | up _ _ h | widen _ _ h | down _ _ _ h | conv _ _ h => exact sorted h
  | passes h => exact silent (.passes h) fun _ => .eq _ _
  | cast _ _ hb hB =>
    intro σ τ f
    obtain ⟨P, h1, h2, h3⟩ := sound hM hb rfl σ τ f.fits
    rw [inst_cons, inst_cons]
    exact (sound hM hB rfl _ _ (f.fits.cons h1 h2 h3)).sort.same
  | data h => intro σ τ _; rw [(hM _ _ h).closed.subst_eq, (hM _ _ h).closed.subst_eq]; exact (hM _ _ h).same
  | ctor h hC => intro σ τ _; have facts := (hM _ _ h).ctors _ _ hC; rw [facts.closed.subst_eq, facts.closed.subst_eq]; exact facts.same
  | isData =>
    exact fun _ _ _ => (samePi (l := 0) (s := .type 0) (.base .any) (.base .any) ⟨_, rfl, rfl⟩ (.base _ _) fun _ _ _ =>
      sameRet .total (.base .bool) (.base .bool) (.base _ _) : SameTele (.type 0) (pi .many (base .any) (ret .total (base .bool))) _).same
  | matchTotal _ _ _ _ hB => exact sorted hB
  | matchProg _ _ _ _ _ _ ih | fieldProg _ _ _ _ _ _ _ _ _ ih | downData _ _ _ _ _ _ _ ih | perform _ _ _ _ _ ih | performFor _ _ _ _ _ ih
  | handle _ _ _ _ _ ih | guard _ _ _ _ _ ih => exact ih
  | field _ _ _ _ _ _ _ hA => exact sorted hA
  | fix h => exact fun σ τ f => ((sound hM h).2 σ τ f.fits).same
  | partField _ _ _ _ _ _ h | partRead _ _ _ _ _ _ h => exact sorted h
  | partTrans h h' => exact silent (.partTrans h h') fun _ => .part _ _
  | partNullable h => exact silent (.partNullable h) fun _ => .part _ _
  | asProg _ _ ih _ => exact ih
  | convSame _ h | sameConv _ h => exact equal h
  | sameRuns _ _ _ ih | sameEta _ _ _ ih | sameCalls _ _ _ _ _ ih | sameFields _ _ _ _ _ _ _ ih | sameProofs _ _ _ _ ih => exact ih
  | sameSymm _ ih | sameTrans _ _ ih _ => exact ih
  | sameInside ha _ iha iht =>
    intro σ τ f
    obtain ⟨P, h1, h2, h3⟩ := sound hM ha σ τ f.fits
    obtain ⟨P', h1', _, h3'⟩ := sound hM ha τ τ f.fits.right
    cases h2.unique h1'
    rw [inst_cons, inst_cons]
    exact iht _ _ (f.cons h1 h2 (iha σ τ f) (h1.good.2.1 _ _ _ h3 (h1.good.1 _ _ h3')))
  | _ => trivial

end Typekernel.Core
