import Typekernel.Levels

/-!
# Equality that knows types: what the rules say

`Sem` says what each judgment means: with equal values for the variables, a total term gives equal results. `RelationSound.lean` proves this for each
rule.
-/

namespace Typekernel.Core

set_option linter.unusedSectionVars false

variable [Decls]

open Term
open Typekernel.Interp (IsTele)

theorem _root_.Typekernel.Join.subst {a b : Term} (σ : Nat → Term) : Join a b → Join (a.subst σ) (b.subst σ) := by
  have go {a b : Term} (h : Steps a b) : Steps (a.subst σ) (b.subst σ) := by
    induction h with
    | refl => exact .refl _
    | head step _ ih => exact .head (step.subst fun _ => .refl _) ih
  exact fun ⟨_, h1, h2⟩ => ⟨_, go h1, go h2⟩

/-! ## Equal values for the variables -/

/-- `σ` and `τ` give equal values to each variable. A variable with a known value has that value. -/
structure Fits (Γ : Ctx) (σ τ : Nat → Term) : Prop where
  typed : ∀ (i : Nat) (e : Entry), Γ[i]? = some e →
    ∃ P, Means ((e.ty.shift (i + 1)).subst σ) P ∧ Means ((e.ty.shift (i + 1)).subst τ) P ∧ (e.late = false → P (σ i) (τ i))
  fills : Fills Γ σ
  fills' : Fills Γ τ

section
variable {Γ : Ctx} {σ τ ρ : Nat → Term}

theorem Fits.nil (σ τ : Nat → Term) : Fits [] σ τ := ⟨fun _ _ h => (by cases h), fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩

theorem fills_cons {e : Entry} {a : Term} (h : Fills Γ σ) (known : ∀ v, e.val = some v → Join a (v.subst σ)) : Fills (e :: Γ) (cons a σ) := by
  intro i e' v hi hv
  rw [shift_cons]
  cases i with
  | zero => cases hi; rw [shift_zero]; exact known v hv
  | succ i => exact h i e' v hi hv

theorem Fits.add (h : Fits Γ σ τ) {e : Entry} {a b : Term} {P : Meaning} (hσ : Means (e.ty.subst σ) P) (hτ : Means (e.ty.subst τ) P)
    (hab : e.late = false → P a b) (ha : ∀ v, e.val = some v → Join a (v.subst σ)) (hb : ∀ v, e.val = some v → Join b (v.subst τ)) :
    Fits (e :: Γ) (cons a σ) (cons b τ) := by
  refine ⟨?_, fills_cons h.fills ha, fills_cons h.fills' hb⟩
  intro i e' hi
  rw [shift_cons, shift_cons]
  cases i with
  | zero => cases hi; rw [shift_zero]; exact ⟨P, hσ, hτ, hab⟩
  | succ i => exact h.typed i e' hi

theorem Fits.cons (h : Fits Γ σ τ) {π : Count} {A a b : Term} {P : Meaning} (hσ : Means (A.subst σ) P) (hτ : Means (A.subst τ) P) (hab : P a b) :
    Fits (⟨π, A, none, false, false⟩ :: Γ) (cons a σ) (cons b τ) :=
  h.add hσ hτ (fun _ => hab) (fun _ h => by cases h) fun _ h => by cases h

theorem Fits.symm (h : Fits Γ σ τ) : Fits Γ τ σ := ⟨fun i e hi =>
  let ⟨P, h1, h2, h3⟩ := h.typed i e hi
  ⟨P, h2, h1, fun l => h1.good.1 _ _ (h3 l)⟩, h.fills', h.fills⟩

theorem Fits.trans (h : Fits Γ σ τ) (h' : Fits Γ τ ρ) : Fits Γ σ ρ := by
  refine ⟨fun i e hi => ?_, h.fills, h'.fills'⟩
  obtain ⟨P, h1, h2, h3⟩ := h.typed i e hi
  obtain ⟨Q, h4, h5, h6⟩ := h'.typed i e hi
  cases h2.unique h4
  exact ⟨P, h1, h5, fun l => h1.good.2.1 _ _ _ (h3 l) (h6 l)⟩

theorem Fits.left (h : Fits Γ σ τ) : Fits Γ σ σ := h.trans h.symm
theorem Fits.right (h : Fits Γ σ τ) : Fits Γ τ τ := h.symm.trans h
end

/-- `a` with the values `σ` and `b` with the values `τ` are equal at the type `A`, which is the same type for both. -/
def Related (σ τ : Nat → Term) (a b A : Term) : Prop := ∃ P, Means (A.subst σ) P ∧ Means (A.subst τ) P ∧ P (a.subst σ) (b.subst τ)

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

/-- The fields of `v` from field `i` on are `fs`. -/
def Has (v : Term) (i : Nat) (fs : Term) : Prop := ∀ k x, fs.nthArg k = some x → Join (field (i + k) v) x

/-- What a judgment says about equal values of its variables. Types never evaluate a term that is not total, so nothing is said about those. -/
def Sem : Judg → Prop
  | .term _ Γ t A ε _ => ε = .total → ∀ σ τ, Fits Γ σ τ → Related σ τ t t A
  | .same Γ a b A => ∀ σ τ, Fits Γ σ τ → Related σ τ a b A
  | .lams _ Γ t T _ => ∀ σ τ, Fits Γ σ τ → (t.subst σ).shape = some .function ∧ (t.subst τ).shape = some .function ∧
      ∀ R, Both (T.subst σ) (T.subst τ) R → R (fun as => app (t.subst σ) as) (fun as => app (t.subst τ) as)
  | .tele Γ T s => (∃ n, T.ending = some (s.proofs, n)) ∧ ∀ σ τ, Fits Γ σ τ → SameTele s (T.subst σ) (T.subst τ)
  | .args _ Γ as T B ε _ => IsTele T ∧ (ε = .total → ∀ σ τ, Fits Γ σ τ → ∀ R, Calls (T.subst σ) R → ∀ k k', R k k' →
      ∃ P, Means (B.subst σ) P ∧ P (k (as.subst σ)) (k' (as.subst τ)))
  | .runs Γ B _ => ∀ σ τ, Fits Γ σ τ → ∃ P, Means (B.subst σ) P ∧ Means (B.subst τ) P
  | .sub Γ A B => ∀ σ, Fits Γ σ σ → ∀ P Q, Means (A.subst σ) P → Means (B.subst σ) Q → ∀ a b, P a b → Q a b
  | .subTele Γ T T' => ∃ n, T.ending = some (false, n) ∧ T'.ending = some (false, n) ∧
      ∀ σ, Fits Γ σ σ → ∀ R R', Calls (T.subst σ) R → Calls (T'.subst σ) R' → ∀ k k', R k k' → R' k k'
  | .calls Γ f g as T => IsArgs as → ∀ σ τ, Fits Γ σ τ → ∀ R, Both (T.subst σ) (T.subst τ) R →
      R (fun rest => app (f.subst σ) (append (as.subst σ) rest)) (fun rest => app (g.subst τ) (append (as.subst τ) rest))
  | .parts Γ a b i T => ∀ σ τ, Fits Γ σ τ → ∀ l R, At l (T.subst σ) (.fields R) → ∀ fs gs, R fs fs → R gs gs →
      Has (a.subst σ) i fs → Has (b.subst τ) i gs → R fs gs
  | .cases _ Γ d ps v c cs arms B ε _ => ε = .total → ∀ (i : Nat) (C : Ctor), cs[i]? = some C → ∃ T arm s, ps.applyType C.ty = some T ∧
      arms.nthCase i = some arm ∧ ∀ σ τ, Fits Γ σ τ →
        SameTele s ((armType ε T v B (app (atom (.ctor d (c + i) C.cells)) ps)).subst σ) ((armType ε T v B (app (atom (.ctor d (c + i) C.cells)) ps)).subst τ) ∧
        ∀ R, Both ((armType ε T v B (app (atom (.ctor d (c + i) C.cells)) ps)).subst σ) ((armType ε T v B (app (atom (.ctor d (c + i) C.cells)) ps)).subst τ) R →
          R (fun as => app (arm.subst σ) as) (fun as => app (arm.subst τ) as)
  -- The type of each variable was checked, so it is the same type for equal values.
  | .context Γ => ∀ σ τ, Fits Γ σ τ → Suits Γ σ τ
  | _ => True

/-! ## Facts about meanings -/

section
variable {σ τ : Nat → Term}

theorem Related.sort {A B : Term} {s : Level} : Related σ τ A B (Term.sort s) → SameType s (A.subst σ) (B.subst τ) := fun ⟨_, h, _, hP⟩ => .of h hP

theorem SameType.related {A B : Term} {s : Level} (h : SameType s (A.subst σ) (B.subst τ)) : Related σ τ A B (Term.sort s) := by
  obtain ⟨P, h1, h2⟩ := h.member
  exact ⟨P, h1, h1, h2⟩

/-- A type with a sort has one meaning for equal values of its variables. -/
theorem Related.means {A B : Term} {s : Level} (h : Related σ τ A B (Term.sort s)) : ∃ P, Means (A.subst σ) P ∧ Means (B.subst τ) P :=
  let ⟨P, h1, h2, _⟩ := h.sort
  ⟨P, ⟨_, h1⟩, ⟨_, h2⟩⟩

theorem Related.join {a a' b b' A : Term} (h : Related σ τ a b A) (ja : Join (a.subst σ) (a'.subst σ)) (jb : Join (b.subst τ) (b'.subst τ)) :
    Related σ τ a' b' A := by
  obtain ⟨P, h1, h2, h3⟩ := h
  exact ⟨P, h1, h2, h1.good.join h3 ja jb⟩
end

theorem Calls.retTotal {B : Term} {R : CallRel} : Calls (ret .total B) R → ∃ P, Means B P ∧ R = fun k k' => P (k done) (k' done) :=
  fun ⟨l, h⟩ => let ⟨P, hP, e⟩ := h.retTotal_inv; ⟨P, ⟨l, hP⟩, e⟩

theorem Calls.all {B : Term} {R : CallRel} : Calls (Term.all B) R → ∃ P, Means B P ∧ R = fun k k' => P (k done) (k' done) :=
  fun ⟨l, h⟩ => let ⟨P, hP, e⟩ := h.all_inv; ⟨P, ⟨l, hP⟩, e⟩

theorem Calls.program {B : Term} {R : CallRel} : Calls (ret .prog B) R → ∀ k k', R k k' := fun ⟨_, h⟩ _ _ => by rw [h.retProg_inv]; trivial

theorem Calls.pi {π : Count} {A T : Term} {R : CallRel} : Calls (pi π A T) R → ∃ P, Means A P ∧ (∀ a, P a a → ∃ R', Calls (T.inst a) R') ∧
    ((∀ k k', (∀ a b R', P a b → Calls (T.inst a) R' → R' (fun as => k (arg π a as)) (fun as => k' (arg π b as))) → R k k') ∧
      ∀ k k', R k k' → ∀ a b R', P a b → Calls (T.inst a) R' → R' (fun as => k (arg π a as)) (fun as => k' (arg π b as))) := by
  rintro ⟨l, h⟩
  obtain ⟨P, F, hP, hF, _, hT, rfl⟩ := h.pi_inv
  have good := hP.good (univ_good _)
  refine ⟨P, ⟨l, hP⟩, fun a ha => ?_, fun k k' h a b R ha hab hR => h a b R hab ⟨l, hT a R ha hR⟩, fun k k' h a b R' hab hR' => ?_⟩
  · obtain ⟨R, hR⟩ := hF a ha; exact ⟨R, l, hT a R ha hR⟩
  · obtain ⟨R, hR⟩ := hF a (good.left hab)
    cases hR'.unique ⟨l, hT a R (good.left hab) hR⟩
    exact h a b _ (good.left hab) hab hR

/-- To relate two functions, relate their results for equal arguments. -/
theorem Calls.pi_intro {π : Count} {A T : Term} {R : CallRel} (h : Calls (Term.pi π A T) R) {k k' : Term → Term}
    (hk : ∀ P, Means A P → ∀ a b, P a b → ∀ R', Calls (T.inst a) R' → R' (fun as => k (arg π a as)) (fun as => k' (arg π b as))) : R k k' := by
  obtain ⟨P, hP, _, intro_, _⟩ := h.pi
  exact intro_ _ _ fun a b R' hab hR' => hk P hP a b hab R' hR'

theorem alike_lit (l : Lit) : Alike (lit l) (lit l) := ⟨_, _, _, .refl _, .refl _, rfl, rfl⟩

theorem lit_rel (l : Lit) : ∃ P, Means l.ty P ∧ P (lit l) (lit l) := by
  cases l with
  | other kind n => exact ⟨_, .base _, flat_iff.mpr ⟨.other kind n, by simp [Base.holds], .refl _, .refl _⟩⟩
  | _ => exact ⟨_, .base _, flat_iff.mpr ⟨_, rfl, .refl _, .refl _⟩⟩

theorem base_inv {b : Base} {P : Meaning} (h : Means (base b) P) {x y : Term} : P x y ↔ baseRel b x y := by
  rw [h.unique (Means.base b)]; exact flat_iff

theorem int_steps {a b : Term} : baseRel .int a b → ∃ n, Steps a (lit (.int n)) ∧ Steps b (lit (.int n)) := by
  rintro ⟨l, hl, h⟩
  cases l <;> first | exact ⟨_, h⟩ | cases hl

theorem string_steps {a b : Term} : baseRel .string a b → ∃ n, Steps a (lit (.string n)) ∧ Steps b (lit (.string n)) := by
  rintro ⟨l, hl, h⟩
  cases l <;> first | exact ⟨_, h⟩ | cases hl

theorem symbol_steps {kind : Nat} {a b : Term} : baseRel (.other kind) a b → ∃ n, Steps a (lit (.other kind n)) ∧ Steps b (lit (.other kind n)) := by
  rintro ⟨l, hl, h⟩
  cases l <;> first | cases hl | skip
  cases (beq_iff_eq.mp hl)
  exact ⟨_, h⟩

theorem bool_steps {a b : Term} : baseRel .bool a b → ∃ c, Steps a (lit (.bool c)) ∧ Steps b (lit (.bool c)) := by
  rintro ⟨l, hl, h⟩
  cases l <;> first | exact ⟨_, h⟩ | cases hl

theorem baseRel_alike {t : Base} {a b : Term} (h : baseRel t a b) : Alike a b := by
  by_cases ht : t = .any
  · subst ht; exact h
  · obtain ⟨l, _, h1, h2⟩ := (baseRel_iff ht).mp h; exact ⟨_, _, _, h1, h2, rfl, rfl⟩

theorem addresses_alike {a b : Term} : Addresses a b → Alike a b := fun ⟨_, h, h'⟩ => ⟨_, _, _, h, h', rfl, rfl⟩

/-! ## Primitives -/

theorem same_shift (A B a b : Term) : (A.shift 1).inst a = A ∧ (B.shift 1).inst b = B := ⟨shift_inst A a, shift_inst B b⟩

/-- The type of a primitive is a type. -/
theorem prim_tele (f : Prim) : ∃ s, s.proofs = false ∧ SameTele s f.ty f.ty := by
  have zero {b : Base} {T : Term} (hb : ∃ n, T.ending = some (false, n)) (h : ∀ a b, SameTele (.type 0) (T.inst a) (T.inst b)) :
      SameTele (.type 0) (pi .many (base b) T) (pi .many (base b) T) :=
    samePi (l := 0) (s := .type 0) (.base b) (.base b) (hb.imp fun _ h => ⟨h, h⟩) (.base _ _) fun a b _ => h a b
  have base0 (ε : Mode) (b : Base) : SameTele (.type 0) (ret ε (base b)) (ret ε (base b)) := sameRet ε (.base b) (.base b) (.base _ _)
  have small {A B : Term} (h : (flat (Univ 1 (.type 0))) A B) : ∃ P, At 0 A (.type P) ∧ At 0 B (.type P) ∧ (∀ a b, P a b → Alike a b) ∧ TwinAt 0 (.type A B) :=
    (univ_iff Nat.zero_lt_one).mp (flat_iff.mp h)
  have type1 : TwinAt 1 (.type type0 type0) := .sort (s := .type 0) Nat.zero_lt_one
  have poly {T : Term} (hb : ∃ n, T.ending = some (false, n))
      (h : ∀ A B P, At 0 A (.type P) → At 0 B (.type P) → TwinAt 0 (.type A B) → SameTele (.type 0) (T.inst A) (T.inst B)) :
      SameTele (.type 1) (pi .erased type0 T) (pi .erased type0 T) := by
    refine samePi (l := 1) (s := .type 0) (.sort Nat.zero_lt_one) (.sort Nat.zero_lt_one) (hb.imp fun _ h => ⟨h, h⟩) type1 fun A B hAB => ?_
    obtain ⟨P, h1, h2, _, twin⟩ := small hAB
    exact h A B P h1 h2 twin
  have anyBox : TwinAt 0 (.type (boxOf (base .any)) (boxOf (base .any))) := .box (.base _ _)
  have anyEffect : TwinAt 0 (.type (plainEffect (base .any) (base .any)) (plainEffect (base .any) (base .any))) := by
    refine .effect (.base _ _) fun P a b _ _ => ?_
    have one (a : Term) : Join (base .any) (answerTo (constant (base .any) (base .any)) a) := by
      have first : Par (answerTo (constant (base .any) (base .any)) a) (app (body .total (base .any)) done) :=
        .param (t := body .total ((base .any).shift 1)) (.refl _) (.refl _) (.refl _)
      exact ((Join.one first).trans (.one (.body (.refl _)))).symm
    exact (TwinAt.base 0 .any).join (one a) (one b)
  cases f with
  | add | less | same _ => exact ⟨.type 0, rfl, zero ⟨_, rfl⟩ fun _ _ => zero ⟨_, rfl⟩ fun _ _ => base0 _ _⟩
  | host _ takes gives =>
    refine ⟨.type 0, rfl, ?_⟩
    simp only [Prim.ty]
    induction takes with
    | nil => exact base0 _ _
    | cons b takes ih =>
      have e (a : Term) : (hostType takes gives).inst a = hostType takes gives := hostType_subst _ _ _
      exact zero (ih.1.imp fun _ h => h.1) fun a b => by rw [e, e]; exact ih
  | stringLength | is _ | freeze | copyTable | raise => exact ⟨.type 0, rfl, zero ⟨_, rfl⟩ fun _ _ => base0 _ _⟩
  | read => exact ⟨.type 0, rfl, zero ⟨_, rfl⟩ fun _ _ => zero ⟨_, rfl⟩ fun _ _ => base0 _ _⟩
  | write => exact ⟨.type 0, rfl, zero ⟨_, rfl⟩ fun _ _ => zero ⟨_, rfl⟩ fun _ _ => zero ⟨_, rfl⟩ fun _ _ => base0 _ _⟩
  | asBox => exact ⟨.type 0, rfl, zero ⟨_, rfl⟩ fun _ _ => sameRet .prog (.boxOf _ _) (.boxOf _ _) anyBox⟩
  | asEffect => exact ⟨.type 0, rfl, zero ⟨_, rfl⟩ fun _ _ => sameRet .prog (.effect _ _) (.effect _ _) anyEffect⟩
  | isNil | truthy =>
    exact ⟨.type 1, rfl, poly ⟨_, rfl⟩ fun A B P hA hB twin =>
      samePi (s := .type 0) (T := ret .total (base .bool)) (T' := ret .total (base .bool)) hA hB ⟨_, rfl, rfl⟩ twin fun _ _ _ => base0 _ _⟩
  | box =>
    refine ⟨.type 1, rfl, poly ⟨_, rfl⟩ fun A B P hA hB twin => samePi (s := .type 0) hA hB ⟨_, rfl, rfl⟩ twin fun a b _ => ?_⟩
    refine sameRet .prog (.boxOf _ _) (.boxOf _ _) ?_
    show TwinAt 0 (.type (boxOf ((A.shift 1).inst a)) (boxOf ((B.shift 1).inst b)))
    rw [shift_inst, shift_inst]
    exact .box twin
  | unbox =>
    refine ⟨.type 1, rfl, poly ⟨_, rfl⟩ fun A B P hA hB twin => ?_⟩
    refine samePi (l := 0) (s := .type 0) (A := boxOf A) (A' := boxOf B) (T := ret .prog (A.shift 1)) (T' := ret .prog (B.shift 1)) (.boxOf _ _) (.boxOf _ _)
      ⟨_, rfl, rfl⟩ (.box twin) fun a b _ => ?_
    rw [show (ret .prog (A.shift 1)).inst a = ret .prog A from congrArg (ret .prog) (shift_inst A a),
      show (ret .prog (B.shift 1)).inst b = ret .prog B from congrArg (ret .prog) (shift_inst B b)]
    exact sameRet .prog hA hB twin
  | setBox =>
    refine ⟨.type 1, rfl, poly ⟨_, rfl⟩ fun A B P hA hB twin => ?_⟩
    refine samePi (l := 0) (s := .type 0) (A := boxOf A) (A' := boxOf B) (T := pi .many (A.shift 1) (ret .prog (base .void)))
      (T' := pi .many (B.shift 1) (ret .prog (base .void))) (.boxOf _ _) (.boxOf _ _) ⟨_, rfl, rfl⟩ (.box twin) fun a b _ => ?_
    rw [show (pi .many (A.shift 1) (ret .prog (base .void))).inst a = pi .many A (ret .prog (base .void)) from
        congrArg (pi .many · (ret .prog (base .void))) (shift_inst A a),
      show (pi .many (B.shift 1) (ret .prog (base .void))).inst b = pi .many B (ret .prog (base .void)) from
        congrArg (pi .many · (ret .prog (base .void))) (shift_inst B b)]
    exact samePi (l := 0) (s := .type 0) hA hB ⟨_, rfl, rfl⟩ twin fun _ _ _ => base0 _ _
  | sameBox =>
    refine ⟨.type 1, rfl, poly ⟨_, rfl⟩ fun A B P hA hB twin => ?_⟩
    refine samePi (l := 0) (s := .type 0) (A := boxOf A) (A' := boxOf B) (T := pi .many (boxOf (A.shift 1)) (ret .total (base .bool)))
      (T' := pi .many (boxOf (B.shift 1)) (ret .total (base .bool))) (.boxOf _ _) (.boxOf _ _) ⟨_, rfl, rfl⟩ (.box twin) fun a b _ => ?_
    refine samePi (l := 0) (s := .type 0) (A := boxOf ((A.shift 1).inst a)) (A' := boxOf ((B.shift 1).inst b)) (T := ret .total (base .bool))
      (T' := ret .total (base .bool)) (.boxOf _ _) (.boxOf _ _) ⟨_, rfl, rfl⟩ ?_ fun _ _ _ => base0 _ _
    rw [shift_inst, shift_inst]
    exact .box twin
  | callcc =>
    refine ⟨.type 1, rfl, poly ⟨_, rfl⟩ fun A B P hA hB twin => ?_⟩
    have result (a b : Term) : SameTele (.type 0) ((ret .prog (A.shift 1)).inst a) ((ret .prog (B.shift 1)).inst b) := by
      rw [show (ret .prog (A.shift 1)).inst a = ret .prog A from congrArg (ret .prog) (shift_inst A a),
        show (ret .prog (B.shift 1)).inst b = ret .prog B from congrArg (ret .prog) (shift_inst B b)]
      exact sameRet .prog hA hB twin
    have inner : SameTele (.type 0) (pi .many A (ret .prog (base .never))) (pi .many B (ret .prog (base .never))) :=
      samePi (s := .type 0) hA hB ⟨_, rfl, rfl⟩ twin fun _ _ _ => base0 _ _
    obtain ⟨_, hI, hI', _, twin1⟩ := inner.type
    have middle : SameTele (.type 0) (pi .many (pi .many A (ret .prog (base .never))) (ret .prog (A.shift 1)))
        (pi .many (pi .many B (ret .prog (base .never))) (ret .prog (B.shift 1))) :=
      samePi (s := .type 0) hI hI' ⟨_, rfl, rfl⟩ twin1 fun _ _ _ => result _ _
    obtain ⟨_, hM, hM', _, twin2⟩ := middle.type
    exact samePi (s := .type 0) (T := ret .prog (A.shift 1)) (T' := ret .prog (B.shift 1)) hM hM' ⟨_, rfl, rfl⟩ twin2 fun _ _ _ => result _ _
  | makeEffect =>
    refine ⟨.type 1, rfl, samePi (l := 1) (s := .type 1) (.sort Nat.zero_lt_one) (.sort Nat.zero_lt_one) ⟨_, rfl, rfl⟩ type1 fun A B hAB => ?_⟩
    obtain ⟨P, hA, hB, _, twin⟩ := small hAB
    have family : SameTele (.type 1) (pi .many A (ret .total type0)) (pi .many B (ret .total type0)) :=
      samePi (l := 0) (s := .type 1) hA hB ⟨_, rfl, rfl⟩ twin fun _ _ _ => sameRet .total (.sort Nat.zero_lt_one) (.sort Nat.zero_lt_one) type1
    obtain ⟨Q, hQ, hQ', _, twin1⟩ := family.type
    refine samePi (l := 1) (s := .type 0) hQ hQ' ⟨_, rfl, rfl⟩ twin1 fun F G hFG => sameRet .prog (.effect _ _) (.effect _ _) ?_
    show TwinAt 0 (.type (effect ((A.shift 1).inst F) F) (effect ((B.shift 1).inst G) G))
    rw [shift_inst, shift_inst]
    refine .effect twin fun P' a b hP' hab => ?_
    obtain ⟨R, hR, rfl⟩ := Interp.function_inv (b := false) (n := 1) rfl hQ
    obtain ⟨P2, _, hP2, exist, _, hT, rfl⟩ := Interp.pi_inv (A := A) hR
    cases hP2.unique (univ_good _) (hP'.mono (Nat.zero_le 1)) trivial
    have ha := (hP2.good (univ_good _)).left hab
    obtain ⟨R', hR'⟩ := exist a ha
    have h := (flat_iff.mp hFG).2 a b R' ha hab hR'
    obtain ⟨S, hS, rfl⟩ := Interp.retTotal_inv (B := type0) (hT a R' ha hR')
    cases hS.unique (univ_good _) (.sort Nat.zero_lt_one) trivial
    exact (small h).choose_spec.2.2.2
  | copy =>
    refine ⟨.type 1, rfl, samePi (l := 1) (s := .type 1) (.sort Nat.zero_lt_one) (.sort Nat.zero_lt_one) ⟨_, rfl, rfl⟩ type1 fun A A' hA => ?_⟩
    refine samePi (l := 1) (s := .type 0) (.sort Nat.zero_lt_one) (.sort Nat.zero_lt_one) ⟨_, rfl, rfl⟩ type1 fun B B' hB => ?_
    have twin : TwinAt 0 (.type (resumption ((A.shift 1).inst B) B) (resumption ((A'.shift 1).inst B') B')) := by
      rw [shift_inst, shift_inst]
      exact .resumption (small hA).choose_spec.2.2.2 (small hB).choose_spec.2.2.2
    refine samePi (l := 0) (s := .type 0) (.resumption _ _) (.resumption _ _) ⟨_, rfl, rfl⟩ twin fun a a' _ => sameRet .prog (.resumption _ _) (.resumption _ _) ?_
    have back (A B a : Term) : (((resumption (var 2) (var 1)).subst (liftSubst (liftSubst (single A)))).subst (liftSubst (single B))).subst (single a) = resumption A B := by
      have first : ((((A.rename (· + 1)).rename (· + 1)).subst (liftSubst (single B))).subst (single a)) = A := by
        simp only [subst_rename, subst_subst]; exact subst_var A
      have second : ((B.rename (· + 1)).subst (single a)) = B := shift_inst B a
      show node .resumption _ _ = _
      exact congr (congrArg (node .resumption) first) second
    show TwinAt 0 (.type ((((resumption (var 2) (var 1)).subst (liftSubst (liftSubst (single A)))).subst (liftSubst (single B))).subst (single a))
      ((((resumption (var 2) (var 1)).subst (liftSubst (liftSubst (single A')))).subst (liftSubst (single B'))).subst (single a')))
    rw [back, back]
    rwa [shift_inst, shift_inst] at twin
  | cancel =>
    refine ⟨.type 1, rfl, samePi (l := 1) (s := .type 1) (.sort Nat.zero_lt_one) (.sort Nat.zero_lt_one) ⟨_, rfl, rfl⟩ type1 fun A A' hA => ?_⟩
    refine samePi (l := 1) (s := .type 0) (.sort Nat.zero_lt_one) (.sort Nat.zero_lt_one) ⟨_, rfl, rfl⟩ type1 fun B B' hB => ?_
    have twin : TwinAt 0 (.type (resumption ((A.shift 1).inst B) B) (resumption ((A'.shift 1).inst B') B')) := by
      rw [shift_inst, shift_inst]
      exact .resumption (small hA).choose_spec.2.2.2 (small hB).choose_spec.2.2.2
    exact samePi (l := 0) (s := .type 0) (.resumption _ _) (.resumption _ _) ⟨_, rfl, rfl⟩ twin fun _ _ _ => base0 _ _

/-- A primitive gives equal results for equal arguments. -/
theorem prim_rel (f : Prim) {R : CallRel} (h : Calls f.ty R) : R (fun as => app (prim f) as) fun as => app (prim f) as := by
  have result {b : Base} {R : CallRel} (h : Calls (ret .total (base b)) R) {k k' : Term → Term} {l : Lit} (hl : b.holds l = true) (hb : b ≠ .any)
      (hk : Steps (k done) (lit l)) (hk' : Steps (k' done) (lit l)) : R k k' := by
    obtain ⟨P, hP, rfl⟩ := h.retTotal
    exact (base_inv hP).mpr ((baseRel_iff hb).mpr ⟨l, hl, hk, hk'⟩)
  have two {a b x y : Term} (ha : Steps a x) (hb : Steps b y) (f : Prim) :
      Steps (app (prim f) (arg .many a (arg .many b done))) (app (prim f) (arg .many x (arg .many y done))) := .node (.refl _) (steps_args ha (steps_args hb (.refl _)))
  cases f with
  | add =>
    refine h.pi_intro fun P hP a a' ha R h => h.pi_intro fun Q hQ b b' hb R h => ?_
    obtain ⟨m, h1, h2⟩ := int_steps ((base_inv hP).mp ha)
    obtain ⟨n, h3, h4⟩ := int_steps ((base_inv (b := .int) hQ).mp hb)
    exact result (b := .int) h rfl (by decide) ((two h1 h3 _).trans (.one (.add m n))) ((two h2 h4 _).trans (.one (.add m n)))
  | less =>
    refine h.pi_intro fun P hP a a' ha R h => h.pi_intro fun Q hQ b b' hb R h => ?_
    obtain ⟨m, h1, h2⟩ := int_steps ((base_inv hP).mp ha)
    obtain ⟨n, h3, h4⟩ := int_steps ((base_inv (b := .int) hQ).mp hb)
    exact result (b := .bool) h rfl (by decide) ((two h1 h3 _).trans (.one (.less m n))) ((two h2 h4 _).trans (.one (.less m n)))
  | same kind =>
    refine h.pi_intro fun P hP a a' ha R h => h.pi_intro fun Q hQ b b' hb R h => ?_
    obtain ⟨m, h1, h2⟩ := symbol_steps ((base_inv hP).mp ha)
    obtain ⟨n, h3, h4⟩ := symbol_steps ((base_inv (b := .other kind) hQ).mp hb)
    exact result (b := .bool) h rfl (by decide) ((two h1 h3 _).trans (.one (.same kind m n))) ((two h2 h4 _).trans (.one (.same kind m n)))
  | sameBox =>
    refine h.pi_intro fun _ _ A A' _ R h => ?_
    have h : Calls (pi .many (boxOf A) (pi .many (boxOf (A.shift 1)) (ret .total (base .bool)))) R := h
    refine h.pi_intro fun P hP a a' ha R h => ?_
    have h : Calls (pi .many (boxOf ((A.shift 1).inst a)) (ret .total (base .bool))) R := h
    refine h.pi_intro fun Q hQ b b' hb R h => ?_
    rw [hP.unique ⟨0, .boxOf _ _⟩, flat_iff] at ha
    rw [hQ.unique ⟨0, .boxOf _ _⟩, flat_iff] at hb
    obtain ⟨m, h1, h2⟩ := ha
    obtain ⟨n, h3, h4⟩ := hb
    have run {A x y : Term} (h : Steps x (address m)) (h' : Steps y (address n)) :
        Steps (app (prim .sameBox) (arg .erased A (arg .many x (arg .many y done)))) (lit (.bool (decide (m = n)))) :=
      (Steps.node (.refl _) (steps_args (.refl A) (steps_args h (steps_args h' (.refl _))))).trans (.one (.sameBox m n))
    exact result (b := .bool) h rfl (by decide) (run h1 h3) (run h2 h4)
  | stringLength =>
    refine h.pi_intro fun P hP a a' ha R h => ?_
    obtain ⟨t, h1, h2⟩ := string_steps ((base_inv hP).mp ha)
    exact result (b := .int) h rfl (by decide) ((Steps.node (.refl _) (steps_args h1 (.refl _))).trans (.one (.stringLength t)))
      ((Steps.node (.refl _) (steps_args h2 (.refl _))).trans (.one (.stringLength t)))
  | is b =>
    refine h.pi_intro fun P hP a a' ha R h => ?_
    obtain ⟨v, w, s, h1, h2, h3, h4⟩ : Alike a a' := (base_inv hP).mp ha
    have ⟨b, hb⟩ : ∃ r, s.test (.is b) = some r := by cases s <;> exact ⟨_, rfl⟩
    exact result (b := .bool) h rfl (by decide) (test_result h1 h3 hb) (test_result h2 h4 hb)
  | host _ takes gives =>
    have go : ∀ (takes : List Base) {R : CallRel}, Calls (hostType takes gives) R → ∀ k k', R k k' := by
      intro takes
      induction takes with
      | nil => exact fun h k => h.program k
      | cons b takes ih =>
        intro R h k k'
        exact h.pi_intro fun _ _ a _ _ R h => ih (by rwa [show (hostType takes gives).inst a = hostType takes gives from hostType_subst _ _ _] at h) _ _
    exact go takes h _ _
  | isNil | truthy =>
    refine h.pi_intro fun P hP A A' hA R h => h.pi_intro fun Q hQ a a' ha R h => ?_
    obtain ⟨Q', hQ', _, alike, _⟩ := SameType.of hP hA
    cases hQ.unique ⟨_, hQ'⟩
    obtain ⟨v, w, s, h1, h2, h3, h4⟩ := alike a a' ha
    first
    | exact result (b := .bool) (l := .bool s.truthy) h rfl (by decide) (typedTest_result h1 h3 rfl) (typedTest_result h2 h4 rfl)
    | have ⟨b, hb⟩ : ∃ b, s.typedTest .isNil = some b := by unfold Shape.typedTest; split <;> simp_all
      exact result (b := .bool) h rfl (by decide) (typedTest_result h1 h3 hb) (typedTest_result h2 h4 hb)
  | box | unbox => exact h.pi_intro fun _ _ _ _ _ _ h => h.pi_intro fun _ _ _ _ _ _ h => h.program _ _
  | setBox => exact h.pi_intro fun _ _ _ _ _ _ h => h.pi_intro fun _ _ _ _ _ _ h => h.pi_intro fun _ _ _ _ _ _ h => h.program _ _
  | freeze | copyTable | raise | asBox | asEffect => exact h.pi_intro fun _ _ _ _ _ _ h => h.program _ _
  | write => exact h.pi_intro fun _ _ _ _ _ _ h => h.pi_intro fun _ _ _ _ _ _ h => h.pi_intro fun _ _ _ _ _ _ h => h.program _ _
  | callcc | makeEffect | read => exact h.pi_intro fun _ _ _ _ _ _ h => h.pi_intro fun _ _ _ _ _ _ h => h.program _ _
  | copy | cancel => exact h.pi_intro fun _ _ _ _ _ _ h => h.pi_intro fun _ _ _ _ _ _ h => h.pi_intro fun _ _ _ _ _ _ h => h.program _ _

/-! ### Functions and the functions that only call them -/

theorem snoc_isArgs {as : Term} (h : IsArgs as) (π : Count) (a : Term) : IsArgs (snoc π a as) := by
  induction h with
  | done => exact .arg .done
  | arg _ ih => exact .arg ih

theorem isArgs_shift {as : Term} (h : IsArgs as) (n : Nat) : IsArgs (as.shift n) := by
  unfold shift; rw [rename_eq_subst]; exact h.subst _

theorem expand_subst {T : Term} : ∀ {e : Bool × Nat} {f as : Term} {σ : Nat → Term}, T.ending = some e → IsArgs as →
    (expand T f as).subst σ = expand (T.subst σ) (f.subst σ) (as.subst σ) := by
  have down (t : Term) (σ : Nat → Term) : (t.shift 1).subst (liftSubst σ) = (t.subst σ).shift 1 := by
    simp only [shift, subst_rename, rename_subst]; rfl
  induction T with
  | var | atom => intro e f as σ h; cases h
  | node g _ _ => intro e f as σ h _; cases g <;> first | rfl | cases h
  | bind g A T _ ih =>
    intro e f as σ h hs
    cases g with
    | pi π =>
      obtain ⟨_, _, h', _⟩ := ending_pi_inv h
      show lam π _ ((expand T _ _).subst _) = lam π _ (expand _ _ _)
      rw [ih h' (snoc_isArgs (isArgs_shift hs 1) _ _), snoc_subst (isArgs_shift hs 1), down, down]
      rfl
    | _ => cases h

theorem expand_shape {T : Term} {e : Bool × Nat} (h : T.ending = some e) (f as : Term) : (expand T f as).shape = some .function := by
  cases T with
  | var | atom => cases h
  | node g _ _ => cases g <;> first | rfl | cases h
  | bind g _ _ => cases g <;> first | rfl | cases h

theorem expand_calls {f g T : Term} : ∀ {e : Bool × Nat} {as bs : Term} {σ τ : Nat → Term} {R : CallRel}, T.ending = some e → IsArgs as → IsArgs bs →
    Calls (T.subst σ) R → R (fun rest => app f (append as rest)) (fun rest => app g (append bs rest)) →
    R (fun rest => app f (append as rest)) (fun rest => app (expand (T.subst τ) g bs) rest) := by
  induction T with
  | var | atom => intro e as bs σ τ R h; cases h
  | node m B r _ _ =>
    intro e as bs σ τ R hb _ hs hR h
    have finish {P : Meaning} (hP : Means (B.subst σ) P) (h : P (app f (append as done)) (app g (append bs done))) :
        P (app f (append as done)) (app (Term.body .total (app g bs)) done) := by
      rw [append_done hs] at h
      exact hP.good.join h (.refl _) (Join.one (.body (.refl _))).symm
    cases m with
    | ret ε =>
      cases ε with
      | prog => obtain ⟨l, hR⟩ := hR; rw [hR.retProg_inv]; trivial
      | total => obtain ⟨l, hR⟩ := hR; obtain ⟨P, hP, rfl⟩ := hR.retTotal_inv; exact finish ⟨l, hP⟩ h
    | all => obtain ⟨l, hR⟩ := hR; obtain ⟨P, hP, rfl⟩ := hR.all_inv; exact finish ⟨l, hP⟩ h
    | _ => cases hb
  | bind m A T _ ih =>
    intro e as bs σ τ R hb has hs hR h
    cases m with
    | pi π =>
      obtain ⟨_, _, hb', _⟩ := ending_pi_inv hb
      obtain ⟨P, hP, hT, intro_, elim⟩ := Calls.pi hR
      refine intro_ _ _ fun a b R' hab hR' => ?_
      have h := elim _ _ h a b R' hab hR'
      rw [subst_cons] at hR'
      have := ih (τ := cons b τ) hb' (snoc_isArgs has π a) (snoc_isArgs hs π b) hR' (by simpa only [append_snoc has, append_snoc hs] using h)
      simp only [append_snoc has] at this
      refine hR'.good.1 _ _ (hR'.good.2.2 _ _ _ (hR'.good.1 _ _ this) fun rest => (Join.one ?_).symm)
      have step : Par (app (lam π (A.subst τ) (expand (T.subst (liftSubst τ)) (g.shift 1) (snoc π (var 0) (bs.shift 1)))) (arg π b rest))
          (app ((expand (T.subst (liftSubst τ)) (g.shift 1) (snoc π (var 0) (bs.shift 1))).inst b) rest) := .param (.refl _) (.refl _) (.refl _)
      rw [show (expand (T.subst (liftSubst τ)) (g.shift 1) (snoc π (var 0) (bs.shift 1))).inst b = expand (T.subst (cons b τ)) g (snoc π b bs) by
        rw [← subst_cons]
        have back : ((bs.shift 1).subst (single b)) = bs := shift_inst bs b
        have back' : ((g.shift 1).subst (single b)) = g := shift_inst g b
        show (expand _ _ _).subst (single b) = _
        rw [expand_subst (ending_subst hb') (snoc_isArgs (isArgs_shift hs 1) _ _), snoc_subst (isArgs_shift hs 1), back, back']
        rfl] at step
      exact step
    | _ => cases hb

/-! ### Tests -/

/-- What a proof of an equation says. -/
theorem Means.eq_inv {A a b : Term} {P : Meaning} : Means (eq A a b) P → ∃ Q, Means A Q ∧ ∀ {x y}, P x y ↔ Q a b := by
  rintro ⟨l, h⟩
  obtain ⟨Q, hQ, rfl⟩ := Interp.eq_inv (univ_good _) h
  exact ⟨Q, ⟨l, hQ⟩, flat_iff⟩

/-- A proof that a test gives `c`. -/
theorem test_inv {test c : Term} {x y : Term} {P : Meaning} (h : Means (eq (base .bool) test c) P) (hx : P x y) : baseRel .bool test c := by
  obtain ⟨Q, hQ, e⟩ := h.eq_inv
  exact (base_inv hQ).mp (e.mp hx)

theorem test_join {test : Term} {c : Bool} (h : baseRel .bool test (lit (.bool c))) : Steps test (lit (.bool c)) := by
  obtain ⟨b, h1, h2⟩ := bool_steps h
  cases h2.atom_inv
  exact h1

theorem rel_of_join {test : Term} {c : Bool} (h : Join test (lit (.bool c))) : baseRel .bool test (lit (.bool c)) := by
  obtain ⟨x, h1, h2⟩ := h
  rw [h2.atom_inv] at h1
  exact ⟨_, rfl, h1, .refl _⟩

end Typekernel.Core
