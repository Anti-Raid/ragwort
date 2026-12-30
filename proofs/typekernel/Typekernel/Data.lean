import Typekernel.Types

/-!
# Data types

What constructors, `match` arms and fields mean, given the meaning of the fields of each constructor. `DataFacts` collects what the proofs
about the rules need to know about one declaration. `Declared.lean` proves it for accepted declarations.
-/

namespace Typekernel

set_option linter.unusedSectionVars false

variable [Decls]

open Term Stage

/-! ## Closed terms -/

theorem subst_free (t : Term) : ∀ σ τ : Nat → Term, (∀ i, Free i t → σ i = τ i) → t.subst σ = t.subst τ := by
  induction t with
  | var i => exact fun _ _ h => h i rfl
  | atom => intros; rfl
  | node g a b iha ihb => intro σ τ h; simp only [subst]; rw [iha σ τ fun i h' => h i (.inl h'), ihb σ τ fun i h' => h i (.inr h')]
  | bind g a b iha ihb =>
    intro σ τ h
    simp only [subst]
    rw [iha σ τ fun i h' => h i (.inl h'), ihb (liftSubst σ) (liftSubst τ) fun i h' => ?_]
    cases i with
    | zero => rfl
    | succ i => exact congrArg _ (h i (.inr h'))

theorem Term.Closed.subst_eq {t : Term} (h : t.Closed) (σ : Nat → Term) : t.subst σ = t :=
  (subst_free t σ var fun i h' => absurd h' (h i)).trans (subst_var t)

theorem Term.Closed.shift_eq {t : Term} (h : t.Closed) (n : Nat) : t.shift n = t := by
  unfold shift
  rw [rename_eq_subst]
  exact h.subst_eq _

/-! ## Parameters -/

/-- `ps` fits the first parameters of the function type `T`. -/
inductive Applies : Term → Term → Prop where
  | done {T} : Applies done T
  | arg {a rest π A T} : Applies rest T → Applies (arg .erased a rest) (pi π A T)

theorem Applies.isArgs {ps T : Term} (h : Applies ps T) : IsArgs ps := by
  induction h with
  | done => exact .done
  | arg _ ih => exact .arg ih

theorem Applies.subst {ps T : Term} (h : Applies ps T) (σ : Nat → Term) : Applies (ps.subst σ) T := by
  induction h with
  | done => exact .done
  | arg _ ih => exact .arg ih

/-- The type of a constructor: parameters and fields, and then a result. -/
inductive Telescope : Term → Prop where
  | ret (ε B r) : Telescope (node (.ret ε) B r)
  | pi {π A T} : Telescope T → Telescope (pi π A T)

theorem Telescope.subst {T : Term} (h : Telescope T) : ∀ σ, Telescope (T.subst σ) := by
  induction h with
  | ret => exact fun _ => .ret _ _ _
  | pi _ ih => exact fun σ => .pi (ih _)

theorem Telescope.peel {T : Term} (h : Telescope T) : ∀ n, Telescope (peel n T) := by
  induction h with
  | ret => intro n; cases n <;> exact .ret _ _ _
  | pi h ih => intro n; cases n with | zero => exact .pi h | succ n => exact ih n

theorem applyType_eq {ps : Term} : ∀ {T0 T : Term} {τ : Nat → Term}, Telescope T0 → ps.applyType (T0.subst τ) = some T →
    Applies ps T0 ∧ T = (peel ps.argCount T0).subst (argsSubst ps τ) := by
  induction ps with
  | var => intro T0 T τ _ h; simp [applyType] at h
  | bind => intro T0 T τ _ h; simp [applyType] at h
  | atom a =>
    intro T0 T τ _ h
    cases a <;> simp [applyType] at h
    exact ⟨.done, h.symm⟩
  | node g a rest _ ih =>
    intro T0 T τ ht h
    cases ht with
    | ret => cases g with | arg π => cases π <;> cases h | _ => cases h
    | @pi π A T' ht =>
      cases g with
      | arg ρ =>
        cases ρ with
        | erased =>
          cases π with
          | erased =>
            simp only [Term.subst, applyType] at h
            rw [subst_cons] at h
            obtain ⟨h1, h2⟩ := ih ht h
            exact ⟨.arg h1, h2⟩
          | _ => cases h
        | _ => cases h
      | _ => cases h

theorem argsSubst_subst {ps : Term} (h : IsArgs ps) (σ : Nat → Term) : ∀ τ : Nat → Term,
    argsSubst (ps.subst σ) (fun i => (τ i).subst σ) = fun i => (argsSubst ps τ i).subst σ := by
  induction h with
  | done => intro τ; rfl
  | @arg π a rest _ ih =>
    intro τ
    show argsSubst (rest.subst σ) (cons (a.subst σ) fun i => (τ i).subst σ) = _
    have : cons (a.subst σ) (fun i => (τ i).subst σ) = fun i => (cons a τ i).subst σ := by funext i; cases i <;> rfl
    rw [this, ih]
    rfl

/-- The rest of a closed type depends only on the parameters. -/
theorem peel_subst {ps T : Term} (h : Applies ps T) : ∀ {σ τ : Nat → Term}, T.subst σ = T.subst τ →
    (peel ps.argCount T).subst (argsSubst ps σ) = (peel ps.argCount T).subst (argsSubst ps τ) := by
  induction h with
  | done => exact id
  | @arg a rest π A T _ ih =>
    intro σ τ e
    refine ih (σ := cons a σ) (τ := cons a τ) ?_
    rw [← subst_cons, ← subst_cons]
    exact congrArg (·.inst a) (Term.bind.inj e).2.2

theorem argCount_subst {ps : Term} (h : IsArgs ps) (σ : Nat → Term) : (ps.subst σ).argCount = ps.argCount := by
  induction h with
  | done => rfl
  | arg _ ih => exact congrArg (· + 1) ih

theorem fieldsFor_subst {C : Ctor} {ps : Term} (h : Applies ps C.ty) (hc : C.ty.Closed) (σ : Nat → Term) :
    (C.fieldsFor ps).subst σ = C.fieldsFor (ps.subst σ) := by
  unfold Ctor.fieldsFor
  rw [subst_subst, ← argsSubst_subst h.isArgs, argCount_subst h.isArgs]
  have := peel_subst (h.subst σ) ((hc.subst_eq fun i => (var i).subst σ).trans (hc.subst_eq var).symm)
  rwa [argCount_subst h.isArgs] at this

/-- What `applyType` gives for a constructor is the type of its fields. -/
theorem fields_of_apply {C : Ctor} {ps T : Term} {n : Nat} (hc : C.ty.Closed) (ht : Telescope C.ty) (h : ps.applyType (C.ty.shift n) = some T) :
    IsArgs ps ∧ Telescope T ∧ ∀ σ, T.subst σ = C.fieldsFor (ps.subst σ) := by
  rw [hc.shift_eq, ← hc.subst_eq var] at h
  obtain ⟨h1, rfl⟩ := applyType_eq ht h
  exact ⟨h1.isArgs, (ht.peel _).subst _, fun σ => fieldsFor_subst h1 hc σ⟩

/-! ## Lists of arguments -/

theorem Term.IsArgs.snoc {as : Term} (h : IsArgs as) (π : Count) (a : Term) : IsArgs (snoc π a as) := by
  induction h with
  | done => exact .arg .done
  | arg _ ih => exact .arg ih

theorem snoc_subst {as : Term} (h : IsArgs as) (π : Count) (a : Term) (σ : Nat → Term) :
    (snoc π a as).subst σ = snoc π (a.subst σ) (as.subst σ) := by
  induction h with
  | done => rfl
  | arg _ ih => exact congrArg _ ih

theorem isArgs_shift {as : Term} (h : IsArgs as) : IsArgs (as.shift 1) := by unfold shift; rw [rename_eq_subst]; exact h.subst _

/-- All arguments of `as` and then those of `rest`. -/
def append : Term → Term → Term
  | node (.arg π) a more, rest => arg π a (append more rest)
  | _, rest => rest

theorem append_done {as : Term} (h : IsArgs as) : append as done = as := by
  induction h with
  | done => rfl
  | arg _ ih => exact congrArg _ ih

theorem append_snoc {as : Term} (h : IsArgs as) (π : Count) (a rest : Term) : append (snoc π a as) rest = append as (arg π a rest) := by
  induction h with
  | done => rfl
  | arg _ ih => exact congrArg _ ih

theorem Splits.join {ps as fs : Term} (h : Splits ps as fs) : Join (append ps fs) as := by
  induction h with
  | done => exact .refl _
  | arg j _ ih => exact j.node ih

theorem Splits.drop {ps as fs : Term} (h : Splits ps as fs) : as.dropArgs ps.argCount = fs := by
  induction h with
  | done fs => cases fs <;> rfl
  | arg _ _ ih => exact ih

theorem Splits.nth {ps as fs : Term} (h : Splits ps as fs) (i : Nat) : as.nthArg (ps.argCount + i) = fs.nthArg i := by
  induction h with
  | done => show nthArg (0 + i) _ = _; rw [Nat.zero_add]
  | @arg p q ps as fs π _ _ ih =>
    show nthArg (ps.argCount + 1 + i) (Term.arg π q as) = _
    rw [Nat.add_right_comm]
    exact ih

theorem Splits.isArgs {ps as fs : Term} (h : Splits ps as fs) (hf : IsArgs fs) : IsArgs as := by
  induction h with
  | done => exact hf
  | arg _ _ ih => exact .arg (ih hf)

/-! ## Arms -/

theorem shift_subst (t : Term) (σ : Nat → Term) : (t.shift 1).subst (liftSubst σ) = (t.subst σ).shift 1 := by
  simp only [shift, subst_rename, rename_subst]
  rfl

theorem armType_subst {T : Term} (h : Telescope T) (ε : Mode) : ∀ (w : Option Term) (B as : Term) (k : Atom) (σ : Nat → Term), IsArgs as →
    (armType ε T w B (app (atom k) as)).subst σ =
      armType ε (T.subst σ) (w.map (·.subst σ)) (B.subst σ) (app (atom k) (as.subst σ)) := by
  induction h with
  | ret =>
    intro w B as k σ _
    cases w <;> simp only [armType, Term.subst, Option.map, shift_subst]
  | @pi π A T _ ih =>
    intro w B as k σ hs
    show Term.pi π (A.subst σ) ((armType ε T (w.map (·.shift 1)) (B.shift 1) (app (atom k) (snoc π (var 0) (as.shift 1)))).subst (liftSubst σ)) = _
    rw [ih _ _ _ _ _ ((isArgs_shift hs).snoc _ _), snoc_subst (isArgs_shift hs), shift_subst, shift_subst]
    cases w with
    | none => rfl
    | some w => simp only [Option.map, shift_subst]; rfl

theorem armType_inst {T : Term} (h : Telescope T) (ε : Mode) (w : Option Term) (B as : Term) (k : Atom) (π : Count) (σ : Nat → Term) (a : Term)
    (hs : IsArgs as) :
    (armType ε (T.subst (liftSubst σ)) (w.map (·.shift 1)) (B.shift 1) (addField π (app (atom k) as))).inst a =
      armType ε (T.subst (cons a σ)) w B (app (atom k) (snoc π a as)) := by
  have one (t : Term) : (t.shift 1).inst a = t := by
    simp only [inst, shift, subst_rename]
    exact subst_var t
  show (armType ε (T.subst (liftSubst σ)) (w.map (·.shift 1)) (B.shift 1) (app (atom k) (snoc π (var 0) (as.shift 1)))).inst a = _
  unfold inst
  rw [armType_subst (h.subst _) ε _ _ _ _ _ ((isArgs_shift hs).snoc _ _), snoc_subst (isArgs_shift hs)]
  have e1 : (T.subst (liftSubst σ)).subst (single a) = T.subst (cons a σ) := subst_cons T a σ
  have e2 : (B.shift 1).subst (single a) = B := one B
  have e3 : (as.shift 1).subst (single a) = as := one as
  rw [e1, e2, e3]
  cases w with
  | none => rfl
  | some w => rw [show (Option.map (·.subst (single a)) (Option.map (·.shift 1) (some w))) = some w from congrArg some (one w)]; rfl

section
variable {T : Term} {l : Nat} {PB : Meaning} {k : Atom} {ε : Mode}

/-- What the last parameter of an arm says: the value is this constructor with these fields. -/
def Learns (w : Option Term) (made : Term) : Prop := ∀ v, w = some v → Join v made

theorem arm_end {D r B as : Term} {δ : Mode} (w : Option Term) (hB : At l B (.type PB)) :
    ∃ D' x y, armType ε (node (.ret δ) D r) w B (app (atom k) as) = pi .erased (eq D' x y) (ret ε (B.shift 1)) ∧
      (Join x y ↔ Learns w (app (atom k) as)) ∧ ∀ a, At l ((ret ε (B.shift 1)).inst a) (.call (match ε with | .total => .retTotal PB | .prog => .retProg PB)) := by
  have one (a : Term) : (B.shift 1).inst a = B := by
    simp only [inst, shift, subst_rename]
    exact subst_var B
  have result (a : Term) : At l ((ret ε (B.shift 1)).inst a) (.call (match ε with | .total => .retTotal PB | .prog => .retProg PB)) := by
    show At l (ret ε ((B.shift 1).inst a)) _
    rw [one]
    cases ε with
    | total => exact .retTotal hB
    | prog => exact .retProg hB
  cases w with
  | none => exact ⟨_, _, _, rfl, ⟨fun _ _ h => (by cases h), fun _ => .refl _⟩, result⟩
  | some v => exact ⟨_, _, _, rfl, ⟨fun j _ h => (by cases h; exact j), fun h => h v rfl⟩, result⟩

theorem arm_exists (h : Telescope T) : ∀ {σ : Nat → Term} {R : FieldMeaning} {w : Option Term} {B as : Term}, IsArgs as →
    At l (T.subst σ) (.fields R) → At l B (.type PB) → ∃ R', At l (armType ε (T.subst σ) w B (app (atom k) as)) (.call R') := by
  induction h with
  | ret δ D r =>
    intro σ R w B as _ _ hB
    obtain ⟨D', x, y, e, _, result⟩ := arm_end (ε := ε) (k := k) (D := D.subst σ) (r := r.subst σ) (as := as) (δ := δ) w hB
    exact ⟨_, by
      show At l (armType ε (node (.ret δ) (D.subst σ) (r.subst σ)) w B (app (atom k) as)) _
      rw [e]
      exact .pi (F := fun _ R => R = _) (.eq _ _ _) (fun _ _ => ⟨_, rfl⟩) fun a R _ hR => by rw [hR]; exact result a⟩
  | @pi π A T ht ih =>
    intro σ R w B as hs hR hB
    obtain ⟨P, F, hP, hF, hT, rfl⟩ := hR.fieldsPi_inv
    refine ⟨_, .pi (F := fun a R' => At l ((armType ε (T.subst (liftSubst σ)) (w.map (·.shift 1)) (B.shift 1) (addField π (app (atom k) as))).inst a)
      (.call R')) hP (fun a ha => ?_) fun _ _ _ h => h⟩
    obtain ⟨R', hR'⟩ := hF a ha
    have hR' := hT a R' ha hR'
    rw [subst_cons] at hR'
    rw [armType_inst ht ε w B as k π σ a hs]
    exact ih (hs.snoc _ _) hR' hB

/-- Calls of an arm with right fields. -/
theorem arm_calls (h : Telescope T) : ∀ {σ : Nat → Term} {R : FieldMeaning} {w : Option Term} {B as : Term} {R' : CallMeaning}, IsArgs as →
    At l (T.subst σ) (.fields R) → At l B (.type PB) → At l (armType ε (T.subst σ) w B (app (atom k) as)) (.call R') → ∀ fs, R fs →
    Learns w (app (atom k) (append as fs)) → ∀ q : Term → Term,
    (R' q → ε = .total → PB (q (snoc .erased (proof (atom .refl)) fs))) ∧
      ∀ s c parts, R'.real s q c → s.Later (fun u => R.real u fs parts) → 0 < s.steps → ∀ frames,
        Accepts s frames (match ε with | .total => PB.Total (q (snoc .erased (proof (atom .refl)) fs)) | .prog => PB.Prog) →
        c (parts ++ [.hole]) s frames := by
  induction h with
  | ret δ D r =>
    intro σ R w B as R' hs hR hB hR' fs hfs learns q
    obtain ⟨D', x, y, e, same, result⟩ := arm_end (ε := ε) (k := k) (D := D.subst σ) (r := r.subst σ) (as := as) (δ := δ) w hB
    have hR : At l (node (.ret δ) (D.subst σ) (r.subst σ)) (.fields R) := hR
    cases hR.fieldsEnd_inv
    cases (show fs = done from hfs)
    rw [append_done hs] at learns
    have hR' : At l (armType ε (node (.ret δ) (D.subst σ) (r.subst σ)) w B (app (atom k) as)) (.call R') := hR'
    rw [e] at hR'
    have learned := same.mpr learns
    obtain ⟨R2, hR2, mem, real⟩ := Calls.pi_elim ⟨l, hR'⟩ ⟨0, .eq _ _ _⟩ (a := proof (atom .refl)) learned
    cases hR2.unique ⟨l, result _⟩
    refine ⟨fun hq hε => ?_, fun s c parts hc later hs frames hf => ?_⟩
    · subst hε
      exact mem q hq
    · obtain ⟨_, rfl⟩ := later 0 hs
      have := real s q c hc s (le_refl s) .hole (.inl ⟨rfl, rfl⟩)
      cases ε with
      | total => exact this s (le_refl s) frames hf
      | prog => exact this s (le_refl s) frames hf
  | @pi π A T ht ih =>
    intro σ R w B as R' hs hR hB hR' fs hfs learns q
    obtain ⟨P, F, hP, hF, hT, rfl⟩ := hR.fieldsPi_inv
    obtain ⟨a, rest, Ra, rfl, ha, hRa, hrest⟩ := hfs
    have hRa' := hT a Ra ha hRa
    rw [subst_cons] at hRa'
    have hR' : At l (Term.pi π (A.subst σ) (armType ε (T.subst (liftSubst σ)) (w.map (·.shift 1)) (B.shift 1) (addField π (app (atom k) as))))
      (.call R') := hR'
    obtain ⟨R2, ⟨l2, hR2⟩, mem, real⟩ := Calls.pi_elim ⟨l, hR'⟩ ⟨l, hP⟩ ha
    rw [armType_inst ht ε w B as k π σ a hs] at hR2
    obtain ⟨R3, hR3⟩ := arm_exists (ε := ε) (k := k) (w := w) ht (hs.snoc π a) hRa' hB
    cases Calls.unique ⟨l2, hR2⟩ ⟨l, hR3⟩
    have learns : Learns w (app (atom k) (append (snoc π a as) rest)) := by rw [append_snoc hs]; exact learns
    obtain ⟨h1, h2⟩ := ih (hs.snoc π a) hRa' hB hR3 rest hrest learns fun as => q (arg π a as)
    refine ⟨fun hq => h1 (mem q hq), fun s c parts hc later hs frames hf => ?_⟩
    obtain ⟨_, _, _, v, more, _, _, _, rfl, _⟩ := later 0 hs
    have split (u : Stage) (h : (FieldMeaning.cons π P F).real u (arg π a rest) (v :: more)) :
        ((π = .erased ∧ v = .hole) ∨ (π ≠ .erased ∧ P.real u a v)) ∧ Ra.real u rest more := by
      obtain ⟨_, _, Rb, _, _, e, _, hRb, e', hv, hr⟩ := h
      cases e
      cases e'
      have hRb := hT a Rb ha hRb
      rw [subst_cons] at hRb
      cases hRb.unique hRa' trivial
      exact ⟨hv, hr⟩
    refine h2 s (fun vs => c (v :: vs)) more (real s q c hc s (le_refl s) v ?_) (fun u hu => (split _ (later u hu)).2) hs frames hf
    rcases (split _ (later 0 hs)).1 with h | ⟨hπ, _⟩
    · exact .inl h
    · exact .inr ⟨hπ, fun u hu => ((split _ (later u hu)).1.resolve_left fun h => hπ h.1).2⟩
end

/-! ## Fields -/

theorem fields_isArgs {T : Term} (h : Telescope T) : ∀ {l : Nat} {σ : Nat → Term} {R : FieldMeaning}, At l (T.subst σ) (.fields R) →
    ∀ fs, R fs → IsArgs fs := by
  induction h with
  | ret ε D r =>
    intro l σ R hR fs hfs
    have hR : At l (node (.ret ε) (D.subst σ) (r.subst σ)) (.fields R) := hR
    cases hR.fieldsEnd_inv
    cases (show fs = done from hfs)
    exact .done
  | pi _ ih =>
    intro l σ R hR fs hfs
    obtain ⟨P, F, _, _, hT, rfl⟩ := hR.fieldsPi_inv
    obtain ⟨a, rest, Ra, rfl, ha, hRa, hrest⟩ := hfs
    have hRa := hT a Ra ha hRa
    rw [subst_cons] at hRa
    exact .arg (ih hRa rest hrest)

theorem At.steps {l : Nat} {A B : Term} {S : Sense} (h : Steps A B) (hB : At l B S) : At l A S := by
  induction h with
  | refl => exact hB
  | head step _ ih => exact .step step (ih hB)

theorem Steps.inst_arg (T : Term) {a b : Term} (h : Steps a b) : Steps (T.inst a) (T.inst b) := by
  induction h with
  | refl => exact .refl _
  | head step _ ih => exact .head ((Par.refl T).inst step) ih

/-- What a field holds: the field number `j` of `fs` has the meaning `P`, and so does its value. -/
def Holding (R : FieldMeaning) (fs : Term) (j : Nat) (π : Count) (P : Meaning) : Prop :=
  ∃ a, fs.nthArg j = some a ∧ P a ∧ ∀ s parts, R.real s fs parts → ∃ x, parts[j]? = some x ∧
    ((π = .erased ∧ x = .hole) ∨ (π ≠ .erased ∧ P.real s a x))

theorem Holding.here {π : Count} {P : Meaning} {F : Term → FieldMeaning → Prop} {fs : Term} (h : (FieldMeaning.cons π P F) fs) :
    Holding (.cons π P F) fs 0 π P := by
  obtain ⟨a, rest, _, rfl, ha, _, _⟩ := h
  refine ⟨a, rfl, ha, ?_⟩
  rintro s parts ⟨_, _, _, v, more, e, _, _, rfl, hv, _⟩
  cases e
  exact ⟨v, rfl, hv⟩

theorem Holding.later {ρ π : Count} {P Q : Meaning} {F : Term → FieldMeaning → Prop} {a rest : Term} {Ra : FieldMeaning} {j : Nat}
    (same : ∀ R, F a R → R = Ra) (h : Holding Ra rest j π Q) : Holding (.cons ρ P F) (arg ρ a rest) (j + 1) π Q := by
  obtain ⟨b, hb, hQ, real⟩ := h
  refine ⟨b, hb, hQ, ?_⟩
  rintro s parts ⟨_, _, R, v, more, e, _, hR, rfl, _, hr⟩
  cases e
  cases same R hR
  exact real s more hr

theorem fieldType_holds {v T A : Term} {n i : Nat} {π : Count} (h : FieldType v n T i π A) : n ≤ i ∧ ∀ {l σ R fs},
    At l (T.subst σ) (.fields R) → R fs → (∀ j a, n + j < i → fs.nthArg j = some a → Steps (field (n + j) (v.subst σ)) a) →
    ∃ P, At l (A.subst σ) (.type P) ∧ Holding R fs (i - n) π P := by
  induction h with
  | here =>
    refine ⟨Nat.le_refl _, fun hR hfs _ => ?_⟩
    obtain ⟨P, F, hP, _, _, rfl⟩ := hR.fieldsPi_inv
    rw [Nat.sub_self]
    exact ⟨P, hP, .here hfs⟩
  | @later n i π π' A A' T _ ih =>
    obtain ⟨hle, ih⟩ := ih
    refine ⟨by omega, fun {l σ R fs} hR hfs steps => ?_⟩
    obtain ⟨P, F, hP, hF, hT, rfl⟩ := hR.fieldsPi_inv
    obtain ⟨a, rest, Ra, rfl, ha, hRa, hrest⟩ := hfs
    have hRa' := hT a Ra ha hRa
    have first : Steps (field n (v.subst σ)) a := steps 0 a (by omega) rfl
    have hRa'' := At.steps (Steps.inst_arg (T.subst (liftSubst σ)) first) hRa'
    rw [subst_cons] at hRa''
    have e : (T.inst (field n v)).subst σ = T.subst (cons (field n (v.subst σ)) σ) := inst_cons T (field n v) σ
    rw [← e] at hRa''
    obtain ⟨Q, hQ, holds⟩ := ih hRa'' hrest fun j b hj hb => by
      have := steps (j + 1) b (by omega) hb
      rwa [show n + (j + 1) = n + 1 + j by omega] at this
    refine ⟨Q, hQ, ?_⟩
    rw [show i - n = i - (n + 1) + 1 by omega]
    exact .later (fun R hR => by cases (hT a R ha hR).unique hRa' trivial; rfl) holds

theorem plainFieldType_holds {T A : Term} {n i : Nat} {π : Count} (h : PlainFieldType n T i π A) : n ≤ i ∧ ∀ {l σ R fs},
    At l (T.subst σ) (.fields R) → R fs → ∃ P, At l (A.subst σ) (.type P) ∧ Holding R fs (i - n) π P := by
  induction h with
  | here =>
    refine ⟨Nat.le_refl _, fun hR hfs => ?_⟩
    obtain ⟨P, F, hP, _, _, rfl⟩ := hR.fieldsPi_inv
    rw [Nat.sub_self]
    exact ⟨P, hP, .here hfs⟩
  | @later n i π π' A A' T _ ih =>
    obtain ⟨hle, ih⟩ := ih
    refine ⟨by omega, fun {l σ R fs} hR hfs => ?_⟩
    obtain ⟨P, F, hP, hF, hT, rfl⟩ := hR.fieldsPi_inv
    obtain ⟨a, rest, Ra, rfl, ha, hRa, hrest⟩ := hfs
    have hRa' := hT a Ra ha hRa
    have hRa'' := hRa'
    rw [subst_cons, shift_cons, shift_zero] at hRa''
    obtain ⟨Q, hQ, holds⟩ := ih hRa'' hrest
    refine ⟨Q, hQ, ?_⟩
    rw [show i - n = i - (n + 1) + 1 by omega]
    exact .later (fun R hR => by cases (hT a R ha hR).unique hRa' trivial; rfl) holds

/-! ## Declarations -/

/-- What holds for constructor number `c` of the type `d`. -/
structure CtorFacts (d c : Nat) (C : Ctor) : Prop where
  closed : C.ty.Closed
  telescope : Telescope C.ty
  frozen : ∀ (i : Nat) (b : Bool), C.cells[i]? = some b → b = false
  typed : ∃ P, Means C.ty P ∧ P (atom (.ctor d c C.cells)) ∧ ∀ s, P.real s (atom (.ctor d c C.cells)) (.ctor d c C.cells)

/-- What holds for the data type `d`. -/
structure DataFacts (d : Nat) (D : Data) : Prop where
  declared : Decls.data d = some D
  closed : D.ty.Closed
  typed : ∃ P, Means D.ty P ∧ P (atom (.data d))
  ctors : ∀ (c : Nat) (C : Ctor), D.ctors[c]? = some C → CtorFacts d c C

/-- Every data type of the module is declared, and its declaration is right. -/
def Module.Facts (M : Module) : Prop := ∀ d D, M.data d = some D → DataFacts d D

/-- What a data type means, without knowing that its parameters are a proper list. -/
theorem data_meaning {d : Nat} {ps : Term} {P : Meaning} (h : Means (dataType d ps) P) {D : Data} (hD : Decls.data d = some D) :
    ∃ ps' R, P = .data d D ps' R := by
  obtain ⟨l, h⟩ := h
  generalize hA : dataType d ps = E at h
  generalize hS : Sense.type P = S at h
  induction h generalizing ps with
  | step s _ ih =>
    subst hA
    cases s with
    | node hf _ => cases hf; exact ih rfl hS
  | data hD' =>
    cases hA
    cases hS
    rw [hD] at hD'
    cases hD'
    exact ⟨_, _, rfl⟩
  | function h => subst hA; cases h
  | fieldsEnd | fieldsPi => cases hS
  | _ => cases hA

/-- A value of a data type is made by one of the constructors. -/
theorem made_by {d : Nat} {ps : Term} {P : Meaning} (h : Means (dataType d ps) P) {D : Data} (hD : Decls.data d = some D) {v : Term} (hv : P v) :
    ∃ (c : Nat) (C : Ctor), D.ctors[c]? = some C := by
  obtain ⟨_, _, rfl⟩ := data_meaning h hD
  obtain ⟨c, C, _, _, hC, _⟩ := hv
  exact ⟨c, C, hC⟩

theorem made_by' {d : Nat} {ps : Term} {P : Meaning} (h : Means (dataType d ps) P) {D : Data} (hD : Decls.data d = some D) {s : Stage} {v : Term}
    {x : Value} (hv : P.real s v x) : ∃ (c : Nat) (C : Ctor), D.ctors[c]? = some C := by
  obtain ⟨_, _, rfl⟩ := data_meaning h hD
  obtain ⟨c, C, _, _, _, hC, _⟩ := hv
  exact ⟨c, C, hC⟩

end Typekernel
