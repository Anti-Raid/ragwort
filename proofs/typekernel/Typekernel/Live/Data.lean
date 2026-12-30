import Typekernel.Live.Primitives

/-!
# Running programs with typed equality: fields and arms

What the fields of a value are at run time, and calls of the arms of a `match` with them.
-/

namespace Typekernel.Core.Live

set_option linter.unusedSectionVars false

variable [Decls]

open Term Stage

/-! ## Fields -/

theorem fields_isArgs {T : Term} (h : Telescope T) : ∀ {l : Nat} {cells : List Bool} {σ : Nat → Term} {R : FieldMeaning},
    At l (markCells cells (T.subst σ)) (.fields R) → ∀ fs, R fs → IsArgs fs := by
  induction h with
  | ret ε D r =>
    intro l cells σ R hR fs hfs
    have hR : At l (markCells cells (node (.ret ε) (D.subst σ) (r.subst σ))) (.fields R) := hR
    rw [mark_ret] at hR
    cases hR.fieldsEnd_inv
    cases (show fs = done from hfs)
    exact .done
  | @pi π A T ht ih =>
    intro l cells σ R hR fs hfs
    have plain {cells : List Bool} (hR : At l (pi π (A.subst σ) (markCells cells (T.subst (liftSubst σ)))) (.fields R)) : IsArgs fs := by
      obtain ⟨P, F, _, _, hT, rfl⟩ := hR.fieldsPi_inv
      obtain ⟨a, rest, Ra, rfl, ha, hRa, hrest⟩ := hfs
      have hRa := hT a Ra ha hRa
      rw [mark_inst ht] at hRa
      exact .arg (ih hRa rest hrest)
    match cells with
    | [] => exact plain (cells := []) (by rw [mark_nil]; rw [mark_nil] at hR; exact hR)
    | false :: cells => exact plain hR
    | true :: cells =>
      obtain ⟨_, R0, _, hT, rfl⟩ := Shown.fieldsCell_inv hR
      obtain ⟨a, rest, rfl, _, hrest⟩ := hfs
      have hRa := hT a
      rw [mark_inst ht] at hRa
      exact .arg (ih hRa rest hrest)

/-- The declared types have a meaning as well. -/
theorem unmarked {T : Term} (h : Telescope T) {l : Nat} : ∀ {cells : List Bool} {σ : Nat → Term} {R : FieldMeaning},
    At l (markCells cells (T.subst σ)) (.fields R) → ∃ R', At l (T.subst σ) (.fields R') := by
  induction h with
  | ret => exact fun _ => ⟨_, .fieldsEnd _ _ _⟩
  | @pi π A T ht ih =>
    intro cells σ R hR
    match cells with
    | [] => rw [mark_nil] at hR; exact ⟨R, hR⟩
    | false :: cells =>
      obtain ⟨P, F, hP, hF, hT, rfl⟩ := Shown.fieldsPi_inv hR
      refine ⟨_, .fieldsPi (F := fun a R => At l ((T.subst (liftSubst σ)).inst a) (.fields R)) hP (fun a ha => ?_) fun _ _ _ h => h⟩
      obtain ⟨Ra, hRa⟩ := hF a ha
      have hRa := hT a Ra ha hRa
      rw [mark_inst ht] at hRa
      rw [subst_cons]
      exact ih hRa
    | true :: cells =>
      obtain ⟨P, R0, hP, hT, rfl⟩ := Shown.fieldsCell_inv hR
      refine ⟨_, .fieldsPi (F := fun a R => At l ((T.subst (liftSubst σ)).inst a) (.fields R)) hP (fun a _ => ?_) fun _ _ _ h => h⟩
      have hRa := hT a
      rw [mark_inst ht] at hRa
      rw [subst_cons]
      exact ih hRa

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

theorem Holding.after_cell {π : Count} {A a rest : Term} {Q : Meaning} {R : FieldMeaning} {j : Nat} (h : Holding R rest j π Q) :
    Holding (.cell A R) (arg .many a rest) (j + 1) π Q := by
  obtain ⟨b, hb, hQ, real⟩ := h
  refine ⟨b, hb, hQ, ?_⟩
  rintro s parts ⟨_, _, _, _, more, e, _, _, _, rfl, hr⟩
  cases e
  exact real s more hr

/-- An immutable field. The earlier immutable ones have to be what reading them gives, since the type can mention them. -/
theorem fieldType_holds {v T A : Term} {n i : Nat} {π : Count} (h : FieldType v n T i π A) (ht : Telescope T) : n ≤ i ∧ ∀ {l cells σ R fs},
    At l (markCells cells (T.subst σ)) (.fields R) → R fs → cells[i - n]? ≠ some true →
    (∀ j a, n + j < i → cells[j]? ≠ some true → fs.nthArg j = some a → Steps (field (n + j) (v.subst σ)) a) →
    ∃ P, At l (A.subst σ) (.type P) ∧ Holding R fs (i - n) π P := by
  induction h with
  | @here n π A T =>
    refine ⟨Nat.le_refl _, fun {l cells σ R fs} hR hfs hc _ => ?_⟩
    rw [Nat.sub_self] at hc ⊢
    have plain {cells : List Bool} (hR : At l (pi π (A.subst σ) (markCells cells (T.subst (liftSubst σ)))) (.fields R)) :
        ∃ P, At l (A.subst σ) (.type P) ∧ Holding R fs 0 π P := by
      obtain ⟨P, F, hP, _, _, rfl⟩ := hR.fieldsPi_inv
      exact ⟨P, hP, .here hfs⟩
    match cells with
    | [] => exact plain (cells := []) (by rw [mark_nil]; rw [mark_nil] at hR; exact hR)
    | false :: cells => exact plain hR
    | true :: cells => exact absurd rfl hc
  | @later n i π π' A A' T _ ih =>
    cases ht with
    | pi ht =>
    obtain ⟨hle, ih⟩ := ih (ht.subst _)
    refine ⟨by omega, fun {l cells σ R fs} hR hfs hc steps => ?_⟩
    have e : (T.inst (field n v)).subst σ = T.subst (cons (field n (v.subst σ)) σ) := inst_cons T (field n v) σ
    have index : i - n = i - (n + 1) + 1 := by omega
    rw [index] at hc ⊢
    have shift {fs : Term} {a : Term} {cells : List Bool} {b : Bool}
        (steps : ∀ j a', n + j < i → (b :: cells)[j]? ≠ some true → (arg π' a fs).nthArg j = some a' → Steps (field (n + j) (v.subst σ)) a') :
        ∀ j a', n + 1 + j < i → cells[j]? ≠ some true → fs.nthArg j = some a' → Steps (field (n + 1 + j) (v.subst σ)) a' := by
      intro j a' hj hcj ha'
      have := steps (j + 1) a' (by omega) hcj ha'
      rwa [show n + (j + 1) = n + 1 + j by omega] at this
    have plain {cells : List Bool} (hR : At l (pi π' (A'.subst σ) (markCells cells (T.subst (liftSubst σ)))) (.fields R))
        (hc : cells[i - (n + 1)]? ≠ some true)
        (steps : ∀ j a, n + j < i → (false :: cells)[j]? ≠ some true → fs.nthArg j = some a → Steps (field (n + j) (v.subst σ)) a) :
        ∃ P, At l (A.subst σ) (.type P) ∧ Holding R fs (i - (n + 1) + 1) π P := by
      obtain ⟨P, F, hP, hF, hT, rfl⟩ := hR.fieldsPi_inv
      obtain ⟨a, rest, Ra, rfl, ha, hRa, hrest⟩ := hfs
      have hRa' := hT a Ra ha hRa
      have first : Steps (field n (v.subst σ)) a := steps 0 a (by omega) (by simp) rfl
      have hRa'' := Shown.join hRa' (Join.symm ⟨_, Steps.inst_arg (markCells cells (T.subst (liftSubst σ))) first, .refl _⟩)
      rw [mark_inst ht, ← e] at hRa''
      obtain ⟨Q, hQ, holds⟩ := ih hRa'' hrest hc (shift steps)
      exact ⟨Q, hQ, .later (fun R hR => by cases (hT a R ha hR).unique hRa' trivial; rfl) holds⟩
    match cells with
    | [] =>
      refine plain (cells := []) (by rw [mark_nil]; rw [mark_nil] at hR; exact hR) (by simp) fun j a hj _ ha => steps j a hj (by simp) ha
    | false :: cells => exact plain hR hc steps
    | true :: cells =>
      obtain ⟨P, R0, _, hT, rfl⟩ := Shown.fieldsCell_inv hR
      obtain ⟨a, rest, rfl, _, hrest⟩ := hfs
      have hRa := hT (field n (v.subst σ))
      rw [mark_inst ht, ← e] at hRa
      obtain ⟨Q, hQ, holds⟩ := ih hRa hrest hc fun j a' hj hcj ha' => by
        have := steps (j + 1) a' (by omega) hcj ha'
        rwa [show n + (j + 1) = n + 1 + j by omega] at this
      exact ⟨Q, hQ, holds.after_cell⟩

/-- A mutable field: its part is the address of a value of the type `A`. -/
def HoldingCell (R : FieldMeaning) (fs : Term) (j : Nat) (A : Term) : Prop :=
  ∀ s parts, R.real s fs parts → ∃ m B, parts[j]? = some (.cell m) ∧ s.world[m]? = some (.box B) ∧ Same A B

theorem plainFieldType_holds {T A : Term} {n i : Nat} {π : Count} (h : PlainFieldType n T i π A) (ht : Telescope T) : n ≤ i ∧
    ∀ {l cells σ R fs}, At l (markCells cells (T.subst σ)) (.fields R) → R fs →
      (cells[i - n]? ≠ some true ∧ ∃ P, At l (A.subst σ) (.type P) ∧ Holding R fs (i - n) π P) ∨
        (cells[i - n]? = some true ∧ HoldingCell R fs (i - n) (A.subst σ)) := by
  induction h with
  | @here n π A T =>
    refine ⟨Nat.le_refl _, fun {l cells σ R fs} hR hfs => ?_⟩
    rw [Nat.sub_self]
    have plain {cells : List Bool} (hR : At l (pi π (A.subst σ) (markCells cells (T.subst (liftSubst σ)))) (.fields R)) :
        ∃ P, At l (A.subst σ) (.type P) ∧ Holding R fs 0 π P := by
      obtain ⟨P, F, hP, _, _, rfl⟩ := hR.fieldsPi_inv
      exact ⟨P, hP, .here hfs⟩
    match cells with
    | [] => exact .inl ⟨by simp, plain (cells := []) (by rw [mark_nil]; rw [mark_nil] at hR; exact hR)⟩
    | false :: cells => exact .inl ⟨by simp, plain hR⟩
    | true :: cells =>
      refine .inr ⟨rfl, ?_⟩
      obtain ⟨P, R0, _, hT, rfl⟩ := Shown.fieldsCell_inv hR
      rintro s parts ⟨_, _, m, B, _, _, _, hw, j, rfl, _⟩
      exact ⟨m, B, rfl, hw, j⟩
  | @later n i π π' A A' T _ ih =>
    have ht : Telescope T := by
      cases ht with
      | pi ht =>
        have := ht.subst (single hole)
        have e : (T.shift 1).subst (single hole) = T := by simp only [shift, subst_rename]; exact subst_var T
        rwa [e] at this
    obtain ⟨hle, ih⟩ := ih ht
    refine ⟨by omega, fun {l cells σ R fs} hR hfs => ?_⟩
    rw [show i - n = i - (n + 1) + 1 by omega]
    have same (cells : List Bool) (a : Term) : (markCells cells ((T.shift 1).subst (liftSubst σ))).inst a = markCells cells (T.subst σ) := by
      have hs : Telescope (T.shift 1) := by unfold shift; rw [rename_eq_subst]; exact ht.subst _
      rw [mark_inst hs, shift_cons, shift_zero]
    have plain {cells : List Bool} (hR : At l (pi π' (A'.subst σ) (markCells cells ((T.shift 1).subst (liftSubst σ)))) (.fields R)) :
        (cells[i - (n + 1)]? ≠ some true ∧ ∃ P, At l (A.subst σ) (.type P) ∧ Holding R fs (i - (n + 1) + 1) π P) ∨
          (cells[i - (n + 1)]? = some true ∧ HoldingCell R fs (i - (n + 1) + 1) (A.subst σ)) := by
      obtain ⟨P, F, hP, hF, hT, rfl⟩ := hR.fieldsPi_inv
      obtain ⟨a, rest, Ra, rfl, ha, hRa, hrest⟩ := hfs
      have hRa' := hT a Ra ha hRa
      have only : ∀ R, F a R → R = Ra := fun R hR => by cases (hT a R ha hR).unique hRa' trivial; rfl
      rw [same] at hRa'
      rcases ih hRa' hrest with ⟨hc, Q, hQ, holds⟩ | ⟨hc, holds⟩
      · exact .inl ⟨hc, Q, hQ, .later only holds⟩
      · refine .inr ⟨hc, ?_⟩
        rintro s parts ⟨_, _, R, _, more, e, _, hR, rfl, _, hr⟩
        cases e
        cases only R hR
        exact holds s more hr
    match cells with
    | [] => exact .inl ⟨by simp, (plain (cells := []) (by rw [mark_nil]; rw [mark_nil] at hR; exact hR)).elim (·.2) fun h => by simp at h⟩
    | false :: cells => exact plain hR
    | true :: cells =>
      obtain ⟨P, R0, _, hT, rfl⟩ := Shown.fieldsCell_inv hR
      obtain ⟨a, rest, rfl, _, hrest⟩ := hfs
      have hRa := hT a
      rw [same] at hRa
      rcases ih hRa hrest with ⟨hc, Q, hQ, holds⟩ | ⟨hc, holds⟩
      · exact .inl ⟨hc, Q, hQ, holds.after_cell⟩
      · refine .inr ⟨hc, ?_⟩
        rintro s parts ⟨_, _, _, _, more, e, _, _, _, rfl, hr⟩
        cases e
        exact holds s more hr

/-- The first field and the later ones, at each stage. -/
theorem cons_later {π : Count} {P : Meaning} {F : Term → FieldMeaning → Prop} {a rest : Term} {Ra : FieldMeaning} {s : Stage} {parts : List Value}
    (only : ∀ R, F a R → R = Ra) (hs : 0 < s.steps) (later : s.Later fun u => (FieldMeaning.cons π P F).real u (arg π a rest) parts) :
    ∃ v more, parts = v :: more ∧ s.Later (fun u => (π = .erased ∧ v = .hole) ∨ (π ≠ .erased ∧ P.real u a v)) ∧
      s.Later fun u => Ra.real u rest more := by
  obtain ⟨_, _, _, v, more, _, _, _, rfl, _⟩ := later 0 hs
  have both (k : Nat) (hk : k < s.steps) : ((π = .erased ∧ v = .hole) ∨ (π ≠ .erased ∧ P.real (s.upto k) a v)) ∧ Ra.real (s.upto k) rest more := by
    obtain ⟨_, _, R, _, _, e, _, hR, e', hv, hr⟩ := later k hk
    cases e
    cases e'
    cases only R hR
    exact ⟨hv, hr⟩
  exact ⟨v, more, rfl, fun k hk => (both k hk).1, fun k hk => (both k hk).2⟩

/-! ## Arms -/

/-- An arm, called with the fields of a value. The last argument is a proof, which is not there at run time. `w` is the value, if the arm learns what it is,
and `as` are the arguments of the constructor so far. -/
theorem arm_real {d n i : Nat} {T : Term} {k : Atom} {ε : Mode} {PB : Meaning} (h : EndsIn d n i T) : ∀ {l : Nat} {σ : Nat → Term} {R : FieldMeaning}
    {w : Option Term} {B as : Term} {R' : CallMeaning}, IsArgs as → Means B PB → At l (T.subst σ) (.fields R) →
    Calls (armType ε (T.subst σ) w B (app (atom k) as)) R' → ∀ fs, R fs →
    (∀ v, w = some v → ∃ P, Core.Means (dataType d ((ownParams n i).subst σ)) P ∧ P v (app (atom k) (append as fs))) →
    ∀ (q : Term → Term) s c parts, R'.real s q c → s.Later (fun u => R.real u fs parts) → 0 < s.steps → ∀ frames,
      Accepts s frames (Out ε PB (q (snoc .erased (proof (atom .refl)) fs))) → c (parts ++ [.hole]) s frames := by
  induction h with
  | @done i ε' =>
    intro l σ R w B as R' hs hB hR hR' fs hfs learns q s c parts hc later hpos frames hf
    cases Shown.fieldsEnd_inv (ε := ε') (B := (dataType d (ownParams n i)).subst σ) hR
    cases (show fs = Term.done from hfs)
    rw [append_done hs] at learns
    obtain ⟨_, rfl⟩ := later 0 hpos
    -- The proof that the last parameter asks for.
    have proved : ∃ E, armType ε ((ret ε' (dataType d (ownParams n i))).subst σ) w B (app (atom k) as) = pi .erased E (ret ε (B.shift 1)) ∧
        ∀ P, Means E P → P (proof (atom .refl)) := by
      have eq_mem {A x y : Term} (h : ∃ P, Core.Means A P ∧ P x y) (P : Meaning) (hP : Means (eq A x y) P) : P (proof (atom .refl)) := by
        obtain ⟨P0, hP0⟩ := hP.known
        obtain ⟨Q, hQ, e⟩ := hP0.eq_inv
        obtain ⟨Q', hQ', h⟩ := h
        cases hQ.unique hQ'
        exact (hP.mem hP0 _).mpr (e.mpr h)
      cases w with
      | none => exact ⟨_, rfl, eq_mem ⟨_, .base .bool, flat_iff.mpr ⟨.bool true, rfl, .refl _, .refl _⟩⟩⟩
      | some v => exact ⟨_, rfl, eq_mem (learns v rfl)⟩
    obtain ⟨E, e, mem⟩ := proved
    rw [e] at hR'
    obtain ⟨PE, hPE⟩ : ∃ P, Means E P := let ⟨l, h⟩ := hR'; let ⟨P, _, hP, _⟩ := h.pi_inv; ⟨P, l, hP⟩
    obtain ⟨R2, hR2, real⟩ := Calls.pi_elim hR' hPE (mem PE hPE)
    have hR2 : Calls (ret ε ((B.shift 1).inst _)) R2 := hR2
    rw [shift_inst] at hR2
    have := real s q c hc s (le_refl s) .hole (.inl ⟨rfl, rfl⟩)
    cases ε with
    | total => obtain ⟨P, hP, rfl⟩ := hR2.retTotal; cases hP.unique hB; exact this s (le_refl s) frames hf
    | prog => obtain ⟨P, hP, rfl⟩ := hR2.retProg; cases hP.unique hB; exact this s (le_refl s) frames hf
  | @pi i π A T ht ih =>
    intro l σ R w B as R' hs hB hR hR' fs hfs learns q s c parts hc later hpos frames hf
    obtain ⟨P, F, hP, hF, hT, rfl⟩ := Shown.fieldsPi_inv (A := A.subst σ) hR
    obtain ⟨a, rest, Ra, rfl, ha, hRa, hrest⟩ := hfs
    have hRa' := hT a Ra ha hRa
    obtain ⟨v, more, rfl, hv, hmore⟩ := cons_later (fun R hR => by cases (hT a R ha hR).unique hRa' trivial; rfl) hpos later
    rw [subst_cons] at hRa'
    have hR' : Calls (Term.pi π (A.subst σ) (armType ε (T.subst (liftSubst σ)) (w.map (·.shift 1)) (B.shift 1) (addField π (app (atom k) as)))) R' := hR'
    obtain ⟨R2, hR2, real⟩ := Calls.pi_elim hR' ⟨l, hP⟩ ha
    rw [armType_inst ht.telescope ε w B as k π σ a hs] at hR2
    refine ih (hs.snoc π a) hB hRa' hR2 rest hrest (by rw [ownParams_shift, append_snoc hs]; exact learns) (fun as => q (arg π a as)) s (fun vs => c (v :: vs)) more
      (real s q c hc s (le_refl s) v ?_) hmore hpos frames hf
    rcases hv 0 hpos with h | ⟨hπ, _⟩
    · exact .inl h
    · exact .inr ⟨hπ, fun u hu => ((hv u hu).resolve_left fun h => hπ h.1).2⟩

/-- The result of a total arm belongs to its type. -/
theorem arm_member {d n i : Nat} {T : Term} {k : Atom} {PB : Core.Meaning} (h : EndsIn d n i T) : ∀ {l : Nat} {σ : Nat → Term} {R : FieldMeaning}
    {w : Option Term} {B as : Term} {R' : CallRel} {q : Term → Term}, IsArgs as → Core.Means B PB → At l (T.subst σ) (.fields R) →
    Core.Calls (armType .total (T.subst σ) w B (app (atom k) as)) R' → R' q q → ∀ fs, R fs →
    (∀ v, w = some v → ∃ P, Core.Means (dataType d ((ownParams n i).subst σ)) P ∧ P v (app (atom k) (append as fs))) →
    PB (q (snoc .erased (proof (atom .refl)) fs)) (q (snoc .erased (proof (atom .refl)) fs)) := by
  induction h with
  | @done i ε' =>
    intro l σ R w B as R' q hs hB hR hR' hq fs hfs learns
    cases Shown.fieldsEnd_inv (ε := ε') (B := (dataType d (ownParams n i)).subst σ) hR
    cases (show fs = Term.done from hfs)
    -- `arm_calls` for an arm without fields.
    exact Core.arm_calls (.done (ε := ε')) hs (R := endRel) (l := l) (.fieldsEnd _ _ _) (flat_iff.mpr ⟨rfl, rfl⟩) hB hR' hq learns
  | @pi i π A T ht ih =>
    intro l σ R w B as R' q hs hB hR hR' hq fs hfs learns
    obtain ⟨P, F, hP, _, hT, rfl⟩ := Shown.fieldsPi_inv (A := A.subst σ) hR
    obtain ⟨a, rest, Ra, rfl, ha, hRa, hrest⟩ := hfs
    have hRa := hT a Ra ha hRa
    rw [subst_cons] at hRa
    have hR' : Core.Calls (Term.pi π (A.subst σ) (armType .total (T.subst (liftSubst σ)) (w.map (·.shift 1)) (B.shift 1) (addField π (app (atom k) as)))) R' := hR'
    obtain ⟨Q, hQ, exist, _, elim⟩ := hR'.pi
    have ha := (Means.mem ⟨l, hP⟩ hQ a).mp ha
    obtain ⟨R2, hR2⟩ := exist a ha
    have hq := elim _ _ hq a a R2 ha hR2
    rw [armType_inst ht.telescope .total w B as k π σ a hs] at hR2
    exact ih (q := fun as => q (arg π a as)) (hs.snoc π a) hB hRa hR2 hq rest hrest (by rw [ownParams_shift, append_snoc hs]; exact learns)

end Typekernel.Core.Live
