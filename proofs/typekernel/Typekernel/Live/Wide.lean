import Typekernel.Live.Types

/-!
# Running programs with typed equality: wider types of data

A `(List Int)` is a `(List Number)`: the value is the same, and so is the term, since the constructors of a list do not compare the type that they name.
`similar_widens` shows it for all data types whose declarations say which parameters allow it. It follows the size of the value.
-/

namespace Typekernel.Core.Live

set_option linter.unusedSectionVars false

variable [Decls]

open Term Stage

/-- For less than `n` steps, the values of type `A` are values of type `B`. -/
def Widens (n : Nat) (A B : Term) : Prop := ∀ P Q, Means A P → Means B Q → ∀ a, P a → Q a ∧ ∀ s v, s.Genuine → s.steps < n → P.real s a v → Q.real s a v

theorem Widens.same {n : Nat} {A B : Term} (j : Join A B) : Widens n A B := by
  intro P Q hP hQ a ha
  cases (hP.join j).unique hQ
  exact ⟨ha, fun _ _ _ _ h => h⟩

/-! ## Types of the same form -/

inductive Pairing where
  | types (A B : Term)
  | args (covariant : List Bool) (ps qs : Term)
  | fields (T T' : Term)

/-- Two types have the same form, and where they differ, the second one is wider. -/
inductive Similar (n : Nat) : Pairing → Prop where
  | same {A B} : Join A B → Similar n (.types A B)
  | known {A B} : Widens n A B → Similar n (.types A B)
  | nullable {A B A' B' r r'} : Join A (Term.node .nullable A' r) → Join B (Term.node .nullable B' r') → Similar n (.types A' B') →
      Similar n (.types A B)
  | data {A B d D ps qs} : Join A (dataType d ps) → Join B (dataType d qs) → Decls.data d = some D → D.covariant.any id = true → IsArgs ps →
      IsArgs qs → Similar n (.args D.covariant ps qs) → Similar n (.types A B)
  | argsDone {covariant} : Similar n (.args covariant done done)
  | argsSame {covariant a b as bs} : Join a b → Similar n (.args covariant.tail as bs) →
      Similar n (.args covariant (arg .erased a as) (arg .erased b bs))
  | argsWide {covariant a b as bs} : covariant.headD false = true → Similar n (.types a b) → Similar n (.args covariant.tail as bs) →
      Similar n (.args covariant (arg .erased a as) (arg .erased b bs))
  | fieldsEnd {T T' ε ε' B B' r r'} : Join T (Term.node (.ret ε) B r) → Join T' (Term.node (.ret ε') B' r') → Similar n (.fields T T')
  | fieldsPi {T T' π A A' U U'} : Join T (Term.pi π A U) → Join T' (Term.pi π A' U') → Similar n (.types A A') →
      (∀ a a', Similar n (.fields (U.inst a) (U'.inst a'))) → Similar n (.fields T T')
  | fieldsCell {T T' A A' U U'} : Join T (Term.bind .cell A U) → Join T' (Term.bind .cell A' U') → Join A A' →
      (∀ a a', Similar n (.fields (U.inst a) (U'.inst a'))) → Similar n (.fields T T')

theorem Similar.join {n : Nat} {A B A' B' : Term} (h : Similar n (.types A B)) (jA : Join A' A) (jB : Join B B') : Similar n (.types A' B') := by
  cases h with
  | same j => exact .same (jA.trans (j.trans jB))
  | known w => exact .known fun P Q hP hQ => w P Q (hP.join jA) (hQ.join jB.symm)
  | nullable j j' h => exact .nullable (jA.trans j) (jB.symm.trans j') h
  | data j j' hD some hp hq h => exact .data (jA.trans j) (jB.symm.trans j') hD some hp hq h

theorem Similar.count {n : Nat} {covariant : List Bool} {ps qs : Term} (h : Similar n (.args covariant ps qs)) : ps.argCount = qs.argCount := by
  generalize hg : Pairing.args covariant ps qs = g at h
  induction h generalizing covariant ps qs with
  | argsDone => cases hg; rfl
  | argsSame _ _ ih => cases hg; exact congrArg (· + 1) (ih rfl)
  | argsWide _ _ _ _ ih => cases hg; exact congrArg (· + 1) (ih rfl)
  | _ => cases hg

/-! ## Declarations -/

/-- The two values of each variable: similar if `uses` names the variable, and equal otherwise. -/
structure Matching (n : Nat) (uses : List Bool) (σ τ : Nat → Term) : Prop where
  wide : ∀ i, uses[i]? = some true → Similar n (.types (σ i) (τ i))
  same : ∀ i, uses[i]? ≠ some true → Join (σ i) (τ i)

section
variable {n : Nat} {uses : List Bool} {σ τ : Nat → Term}

theorem Matching.plain (h : Matching n uses σ τ) {A : Term} (hA : ∀ i, uses[i]? = some true → ¬ Free i A) : Join (A.subst σ) (A.subst τ) :=
  join_env A fun i hi => h.same i fun hu => hA i hu hi

theorem Matching.next (h : Matching n uses σ τ) {use : Bool} {a b : Term} (wide : use = true → Similar n (.types a b)) (same : use = false → Join a b) :
    Matching n (use :: uses) (cons a σ) (cons b τ) := by
  constructor
  · intro i hi
    cases i with
    | zero => exact wide (by simpa using hi)
    | succ i => exact h.wide i hi
  · intro i hi
    cases i with
    | zero => exact same (by cases use <;> simp_all)
    | succ i => exact h.same i hi

theorem similar_of_covariant {look : Nat → Option Data} (known : ∀ e E, look e = some E → Decls.data e = some E) {c : Covariance}
    (h : Covariant look uses c) (alike : Matching n uses σ τ) :
    match c with
    | .type A => Similar n (.types (A.subst σ) (A.subst τ))
    | .args covariant ps => IsArgs ps ∧ Similar n (.args covariant (ps.subst σ) (ps.subst τ)) := by
  induction h with
  | plain hA => exact .same (alike.plain hA)
  | var hu => exact alike.wide _ hu
  | nullable _ ih => exact .nullable (.refl _) (.refl _) ih
  | data hE some _ ih => exact .data (.refl _) (.refl _) (known _ _ hE) some (ih.1.subst _) (ih.1.subst _) ih.2
  | done => exact ⟨.done, .argsDone⟩
  | same hp _ ih => exact ⟨.arg ih.1, .argsSame (alike.plain hp) ih.2⟩
  | wide hu _ _ ihp ih => exact ⟨.arg ih.1, .argsWide hu ihp ih.2⟩

theorem similar_fields {look : Nat → Option Data} (known : ∀ e E, look e = some E → Decls.data e = some E) {T : Term} {cells : List Bool}
    (h : CovariantFields look uses T cells) (alike : Matching n uses σ τ) :
    Similar n (.fields (markCells cells (T.subst σ)) (markCells cells (T.subst τ))) := by
  have inside {T : Term} (ht : Telescope T) (cells : List Bool) (σ : Nat → Term) (a : Term) :
      (markCells cells ((T.shift 1).subst (liftSubst σ))).inst a = markCells cells (T.subst σ) := by
    rw [mark_inst ht.shift, shift_cons, shift_zero]
  induction h with
  | done => rw [mark_nil, mark_nil]; exact .fieldsEnd (.refl _) (.refl _)
  | field hA hT ih =>
    refine .fieldsPi (.refl _) (.refl _) (similar_of_covariant known hA alike) fun a a' => ?_
    rw [inside hT.telescope, inside hT.telescope]
    exact ih
  | cell hA hT ih =>
    refine .fieldsCell (.refl _) (.refl _) (alike.plain hA) fun a a' => ?_
    rw [inside hT.telescope, inside hT.telescope]
    exact ih

theorem similar_ctor {look : Nat → Option Data} (known : ∀ e E, look e = some E → Decls.data e = some E) {K T : Term}
    {covariant cells : List Bool} (h : CovariantCtor look uses K covariant T cells) : ∀ {σ τ : Nat → Term} {ps qs : Term}, K.pis = ps.argCount →
    IsArgs ps → Similar n (.args covariant ps qs) → Matching n uses σ τ →
    Similar n (.fields (markCells (cells.drop ps.argCount) ((peel ps.argCount T).subst (argsSubst ps σ)))
      (markCells (cells.drop ps.argCount) ((peel ps.argCount T).subst (argsSubst qs τ)))) := by
  induction h with
  | fields hf =>
    intro σ τ ps qs count hp args alike
    cases hp with
    | arg => cases count
    | done => cases args; exact similar_fields known hf alike
  | param _ ih =>
    intro σ τ ps qs count hp args alike
    cases hp with
    | done => cases count
    | @arg _ a _ hp =>
      cases args with
      | @argsSame _ _ b _ bs j args =>
        exact ih (σ := cons a σ) (τ := cons b τ) (qs := bs) (Nat.succ.inj count) hp args (alike.next (fun _ => .same j) fun _ => j)
      | @argsWide _ _ b _ bs hu w args =>
        exact ih (σ := cons a σ) (τ := cons b τ) (qs := bs) (Nat.succ.inj count) hp args
          (alike.next (fun _ => w) fun h => by rw [hu] at h; cases h)
end

/-- The fields of two types of the same form have the same form. -/
theorem similar_data (cov : CovariantDecls) {n d : Nat} {D : Data} (hD : Decls.data d = some D) (wide : D.covariant.any id = true) {ps qs : Term}
    (hp : IsArgs ps) (count : D.ty.pis = ps.argCount) (args : Similar n (.args D.covariant ps qs)) {c : Nat} {C : Ctor}
    (hC : D.ctors[c]? = some C) : Similar n (.fields (C.fieldsFor ps) (C.fieldsFor qs)) := by
  have h := cov d D hD wide C (List.mem_of_getElem? hC)
  rw [fieldsFor_mark h.telescope, fieldsFor_mark h.telescope, ← args.count]
  exact similar_ctor (fun _ _ h => h) h count hp args ⟨fun i hi => by simp at hi, fun _ _ => .refl _⟩

/-! ## Values -/

/-- What `Similar` promises for a value whose size is at most `m`. -/
def Fit (n m : Nat) : Pairing → Prop
  | .types A B => ∀ l P0 P Q k a, Core.At l A (.type P0) → At l A (.type P) → At l B (.type Q) → k ≤ m → P0.sized k a a →
      Q a ∧ ∀ s v, s.Genuine → s.steps < n → P.real s a v → Q.real s a v
  | .fields T T' => ∀ l R0 R R' k fs, Core.At l T (.fields R0) → At l T (.fields R) → At l T' (.fields R') → k ≤ m → R0.sized k fs fs →
      R' fs ∧ ∀ s parts, s.Genuine → s.steps < n → R.real s fs parts → R'.real s fs parts
  | .args _ _ _ => True

theorem fields_fit {n m : Nat} (types : ∀ A B, Similar n (.types A B) → Fit n m (.types A B)) {g : Pairing} (h : Similar n g) :
    match g with | .fields T T' => Fit n m (.fields T T') | _ => True := by
  induction h with
  | fieldsEnd j j' =>
    intro l R0 R R' k fs h0 hR hR' _ hfs
    cases Interp.fieldsEnd_inv (h0.join (univ_good _) j)
    cases (Shown.join hR j).fieldsEnd_inv
    cases (Shown.join hR' j').fieldsEnd_inv
    exact ⟨hfs.2.1, fun _ _ _ _ h => h⟩
  | @fieldsPi T T' π A A' U U' j j' hA _ _ ih =>
    intro l R0 R R' k fs h0 hR hR' hk hfs
    obtain ⟨P0, F0, hP0, _, _, _, hT0, rfl⟩ := Interp.fieldsPi_inv (h0.join (univ_good _) j)
    obtain ⟨P, F, hP, hF, hT, rfl⟩ := (Shown.join hR j).fieldsPi_inv
    obtain ⟨Q, F', hQ, hF', hT', rfl⟩ := (Shown.join hR' j').fieldsPi_inv
    obtain ⟨a, b, rest, rest', i, i', R1, rfl, e, rfl, ha, hR1, hr⟩ := hfs
    cases e
    have ha0 : P0 a a := ⟨_, ha⟩
    have hPa : P a := (hP.agree hP0 a).mpr ha0
    obtain ⟨hQa, move⟩ := types _ _ hA l P0 P Q i a hP0 hP hQ (Nat.le_trans (Nat.le_max_left _ _) hk) ha
    obtain ⟨R2, hR2⟩ := hF a hPa
    obtain ⟨R3, hR3⟩ := hF' a hQa
    have next := ih a a l R1 R2 R3 i' rest (hT0 a R1 ha0 hR1) (hT a R2 hPa hR2) (hT' a R3 hQa hR3) (Nat.le_trans (Nat.le_max_right _ _) hk) hr
    refine ⟨⟨a, rest, R3, rfl, hQa, hR3, next.1⟩, ?_⟩
    rintro s parts hg hs ⟨_, _, R4, v, more, e, _, hR4, rfl, hv, hm⟩
    cases e
    cases (hT a R4 hPa hR4).unique (hT a R2 hPa hR2) trivial
    exact ⟨a, rest, R3, v, more, rfl, hQa, hR3, rfl, hv.imp id fun hv => ⟨hv.1, move s v hg hs hv.2⟩, next.2 s more hg hs hm⟩
  | @fieldsCell T T' A A' U U' j j' jA _ ih =>
    intro l R0 R R' k fs h0 hR hR' hk hfs
    obtain ⟨_, R1, _, hT0, rfl⟩ := Interp.fieldsCell_inv (h0.join (univ_good _) j)
    obtain ⟨_, R2, _, hT, rfl⟩ := (Shown.join hR j).fieldsCell_inv
    obtain ⟨_, R3, _, hT', rfl⟩ := (Shown.join hR' j').fieldsCell_inv
    obtain ⟨a, b, rest, rest', x, rfl, e, ha, _, hr⟩ := hfs
    cases e
    have next := ih a a l R1 R2 R3 k rest (hT0 a) (hT a) (hT' a) hk hr
    refine ⟨⟨a, rest, rfl, ⟨x, ha⟩, next.1⟩, ?_⟩
    rintro s parts hg hs ⟨_, _, y, B, more, e, hy, hw, same, rfl, hm⟩
    cases e
    exact ⟨a, rest, y, B, more, rfl, hy, hw, same.join jA (.refl _), rfl, next.2 s more hg hs hm⟩
  | _ => trivial

theorem data_fit (cov : CovariantDecls) {n m d l : Nat} {D : Data} (hD : Decls.data d = some D) (wide : D.covariant.any id = true) {ps qs : Term}
    (hp : IsArgs ps) (hq : IsArgs qs) (args : Similar n (.args D.covariant ps qs)) {P0 : Core.Meaning} {P Q : Meaning} {k : Nat} {a : Term}
    (h0 : Core.At l (dataType d ps) (.type P0)) (hP : At l (dataType d ps) (.type P)) (hQ : At l (dataType d qs) (.type Q))
    (fields : ∀ T T', Similar n (.fields T T') → ∀ i, i < m → Fit n i (.fields T T')) (hk : k ≤ m) (ha : P0.sized k a a) :
    Q a ∧ ∀ s v, s.Genuine → s.steps < n → P.real s a v → Q.real s a v := by
  obtain ⟨D0, R0, hD0, pis, hR0, mem0⟩ := Interp.data_inv (univ_good _) hp h0
  obtain ⟨D1, R, hD1, _, hR, _, real⟩ := data_parts hp hP
  obtain ⟨D2, R', hD2, _, hR', mem', real'⟩ := data_parts hq hQ
  rw [hD] at hD0 hD1 hD2
  cases hD0
  cases hD1
  cases hD2
  have count := args.count
  -- A constructor whose fields together are smaller than the value.
  have each {c : Nat} {C : Ctor} (hC : D.ctors[c]? = some C) {i : Nat} {fs : Term} (hi : i < m) (hf : (R0 c).sized i fs fs) :
      R' c fs ∧ ∀ s parts, s.Genuine → s.steps < n → (R c).real s fs parts → (R' c).real s fs parts :=
    fields _ _ (similar_data cov hD wide hp pis args hC) i hi l _ _ _ i fs (hR0 c C hC) (hR c C hC) (hR' c C hC) (Nat.le_refl i) hf
  have good0 : Graded P0 := h0.exact (univ_good _)
  constructor
  · obtain ⟨c, C, rs, rs', fs, gs, i, rfl, hC, hr, _, hn, _, j, j', hf⟩ := (mem0 k a a).mp ha
    have hf := ((hR0 c C hC).exact (univ_good _)).2.1 hf (((hR0 c C hC).exact (univ_good _)).1 hf)
    obtain ⟨x, h1, h2⟩ := j
    obtain ⟨as, rfl, hs⟩ := h2.ctor_inv
    obtain ⟨rs1, fs1, rfl, hr1, hn1, hs1⟩ := Steps.append_inv hr hs
    exact (mem' a).mpr ⟨c, C, _, rs1, fs1, hC, h1, hr1, by rw [hn1, hn, count], rfl, (At.respects (hR' c C hC)).1 _ _ (each hC hk hf.2).1 hs1⟩
  · intro s v hg hs hv
    obtain ⟨c, C, _, rs, fs, parts, hC, h1, hr, hn, rfl, hf, rfl, later⟩ := (real s hg a v).mp hv
    obtain ⟨i, hf0⟩ := ((hR c C hC).agree (hR0 c C hC) fs).mp hf
    have ha' : P0.sized (i + 1) a a := (mem0 _ a a).mpr ⟨c, C, rs, rs, fs, fs, i, rfl, hC, hr, hr, hn, hn, ⟨_, h1, .refl _⟩, ⟨_, h1, .refl _⟩, hf0⟩
    have e : k = i + 1 := (good0.trans ha ha').1
    subst e
    obtain ⟨hf', move⟩ := each hC hk hf0
    refine (real' s hg a _).mpr ⟨c, C, _, rs, fs, parts, hC, h1, hr, by rw [hn, count], rfl, hf', by rw [count], fun j hj => ?_⟩
    exact move _ parts (hg.mono (upto_le (Nat.le_of_lt hj))) (Nat.lt_trans hj hs) (later j hj)

theorem types_fit (cov : CovariantDecls) {n : Nat} (m : Nat) : ∀ A B, Similar n (.types A B) → Fit n m (.types A B) := by
  induction m using Nat.strongRecOn with
  | _ m outer =>
    intro A B h
    generalize hg : Pairing.types A B = g at h
    induction h generalizing A B with
    | same j =>
      cases hg
      exact fun l P0 P Q k a h0 hP hQ _ ha => Widens.same j P Q ⟨l, hP⟩ ⟨l, hQ⟩ a ((hP.agree h0 a).mpr ⟨k, ha⟩)
    | known w =>
      cases hg
      exact fun l P0 P Q k a h0 hP hQ _ ha => w P Q ⟨l, hP⟩ ⟨l, hQ⟩ a ((hP.agree h0 a).mpr ⟨k, ha⟩)
    | nullable j j' _ ih =>
      cases hg
      intro l P0 P Q k a h0 hP hQ hk ha
      obtain ⟨P1, h1, rfl⟩ := Interp.nullable_inv (h0.join (univ_good _) j)
      obtain ⟨P2, h2, rfl⟩ := (Shown.join hP j).nullable_inv
      obtain ⟨P3, h3, rfl⟩ := (Shown.join hQ j').nullable_inv
      by_cases nil : Steps a (lit .nil)
      · refine ⟨.inl nil, fun s v _ _ hv => .inl ⟨nil, ?_⟩⟩
        rcases hv with hv | hv
        · exact hv.2
        · exact lit_of_agrees (Means.agrees ⟨l, h2⟩ hv.2) nil
      · have ha := ha.resolve_left fun h => nil h.2.1
        obtain ⟨hb, move⟩ := ih _ _ rfl l P1 P2 P3 k a h1 h2 h3 hk ha
        exact ⟨.inr hb, fun s v hg hs hv => .inr ⟨hb, move s v hg hs (hv.resolve_left fun h => nil h.1).2⟩⟩
    | data j j' hD wide hp hq args =>
      cases hg
      intro l P0 P Q k a h0 hP hQ hk ha
      exact data_fit cov hD wide hp hq args (h0.join (univ_good _) j) (Shown.join hP j) (Shown.join hQ j')
        (fun T T' h i hi => fields_fit (outer i hi) h) hk ha
    | _ => cases hg

/-- **Types of the same form get wider where their parameters do.** -/
theorem similar_widens (cov : CovariantDecls) {n : Nat} {A B : Term} (h : Similar n (.types A B)) : Widens n A B := by
  intro P Q ⟨l, hP⟩ ⟨m, hQ⟩ a ha
  have hP := hP.mono (Nat.le_max_left l m)
  have hQ := hQ.mono (Nat.le_max_right l m)
  obtain ⟨P0, h0⟩ := hP.known
  obtain ⟨k, hk⟩ := (hP.agree h0 a).mp ha
  exact types_fit cov k A B h _ P0 P Q k a h0 hP hQ (Nat.le_refl k) hk

end Typekernel.Core.Live
