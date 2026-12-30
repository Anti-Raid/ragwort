import Typekernel.Data

/-!
# Wider types of data

A `(List Int)` is a `(List Number)`. The value is the same, but not the term: in types, the constructors of the list name the type `Int`. So
each term of the first type is changed into one of the second (`Widens`). `similar_widens` does that for all data types whose
declarations say which parameters allow it. It follows how the term was built, which takes finitely many constructors.
-/

namespace Typekernel

set_option linter.unusedSectionVars false

variable [Decls]

open Term Stage

/-- The value `v` keeps its type when `a` is replaced. -/
def Carries (n : Nat) (P Q : Meaning) (a : Term) : Prop := ∃ b, Q b ∧ ∀ s v, s.Good → s.steps < n → P.real s a v → Q.real s b v

/-- For less than `n` steps, the values of type `A` are values of type `B`. -/
def Widens (n : Nat) (A B : Term) : Prop := ∀ P Q, Means A P → Means B Q → ∀ a, P a → Carries n P Q a

theorem Carries.refl {n : Nat} {P : Meaning} {a : Term} (ha : P a) : Carries n P P a := ⟨a, ha, fun _ _ _ _ h => h⟩

theorem Widens.same {n : Nat} {A B : Term} (j : Join A B) : Widens n A B := by
  intro P Q hP hQ a ha
  cases (hP.join j).unique hQ
  exact .refl ha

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
structure Alike (n : Nat) (uses : List Bool) (σ τ : Nat → Term) : Prop where
  wide : ∀ i, uses[i]? = some true → Similar n (.types (σ i) (τ i))
  same : ∀ i, uses[i]? ≠ some true → Join (σ i) (τ i)

theorem join_env (A : Term) : ∀ {σ τ : Nat → Term}, (∀ i, Free i A → Join (σ i) (τ i)) → Join (A.subst σ) (A.subst τ) := by
  induction A with
  | var i => exact fun h => h i rfl
  | atom => exact fun _ => .refl _
  | node g a b iha ihb => exact fun h => (iha fun i hi => h i (.inl hi)).node (ihb fun i hi => h i (.inr hi))
  | bind g a b iha ihb =>
    intro σ τ h
    refine (iha fun i hi => h i (.inl hi)).bind (ihb fun i hi => ?_)
    cases i with
    | zero => exact .refl _
    | succ i => exact (h i (.inr hi)).rename _

theorem join_inst (T : Term) {a b : Term} (j : Join a b) : Join (T.inst a) (T.inst b) := by
  refine join_env T fun i _ => ?_
  cases i with
  | zero => exact j
  | succ i => exact .refl _

section
variable {n : Nat} {uses : List Bool} {σ τ : Nat → Term}

theorem Alike.plain (h : Alike n uses σ τ) {A : Term} (hA : ∀ i, uses[i]? = some true → ¬ Free i A) : Join (A.subst σ) (A.subst τ) :=
  join_env A fun i hi => h.same i fun hu => hA i hu hi

theorem Alike.next (h : Alike n uses σ τ) {use : Bool} {a b : Term} (wide : use = true → Similar n (.types a b)) (same : use = false → Join a b) :
    Alike n (use :: uses) (cons a σ) (cons b τ) := by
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
    (h : Covariant look uses c) (alike : Alike n uses σ τ) :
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

theorem Telescope.shift {T : Term} (h : Telescope T) : Telescope (T.shift 1) := by
  unfold Term.shift
  rw [rename_eq_subst]
  exact h.subst _

theorem CovariantFields.telescope {look : Nat → Option Data} {T : Term} {cells : List Bool} (h : CovariantFields look uses T cells) :
    Telescope T := by
  induction h with
  | done => exact .ret _ _ _
  | field _ _ ih | cell _ _ ih => exact .pi ih.shift

theorem similar_fields {look : Nat → Option Data} (known : ∀ e E, look e = some E → Decls.data e = some E) {T : Term} {cells : List Bool}
    (h : CovariantFields look uses T cells) (alike : Alike n uses σ τ) :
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

theorem CovariantCtor.telescope {look : Nat → Option Data} {K T : Term} {covariant cells : List Bool}
    (h : CovariantCtor look uses K covariant T cells) : Telescope T := by
  induction h with
  | fields h => exact h.telescope
  | param _ ih => exact .pi ih

theorem similar_ctor {look : Nat → Option Data} (known : ∀ e E, look e = some E → Decls.data e = some E) {K T : Term}
    {covariant cells : List Bool} (h : CovariantCtor look uses K covariant T cells) : ∀ {σ τ : Nat → Term} {ps qs : Term}, K.pis = ps.argCount →
    IsArgs ps → Similar n (.args covariant ps qs) → Alike n uses σ τ →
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

/-! ## Terms -/

/-- The forms in which two types can differ. -/
def Differ (n : Nat) (A B : Term) : Prop :=
  (∃ A' B' r r', Join A (Term.node .nullable A' r) ∧ Join B (Term.node .nullable B' r') ∧ Similar n (.types A' B')) ∨
  ∃ d D ps qs, Join A (dataType d ps) ∧ Join B (dataType d qs) ∧ Decls.data d = some D ∧ D.covariant.any id = true ∧ IsArgs ps ∧ IsArgs qs ∧
    Similar n (.args D.covariant ps qs)

theorem Differ.join {n : Nat} {A A' B : Term} (h : Differ n A B) (j : Join A' A) : Differ n A' B := by
  rcases h with ⟨_, _, _, _, h1, h⟩ | ⟨_, _, _, _, h1, h⟩
  · exact .inl ⟨_, _, _, _, j.trans h1, h⟩
  · exact .inr ⟨_, _, _, _, j.trans h1, h⟩

theorem Differ.not_plain {n : Nat} {A B : Term} (h : Differ n A B) (plain : Interp.Plain A) : False := by
  rcases h with ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩
  · exact plain.1 _ _ h
  · exact plain.2.1 _ _ h

/-- It is enough to look at the forms in which types differ. -/
theorem carries_of {n l : Nat} {A B a : Term} {P Q : Meaning} (hP : At l A (.type P)) (hQ : At l B (.type Q)) (ha : P a)
    (sim : Similar n (.types A B)) (h : Differ n A B → Carries n P Q a) : Carries n P Q a := by
  cases sim with
  | same j => exact Widens.same j P Q ⟨l, hP⟩ ⟨l, hQ⟩ a ha
  | known w => exact w P Q ⟨l, hP⟩ ⟨l, hQ⟩ a ha
  | nullable j j' h' => exact h (.inl ⟨_, _, _, _, j, j', h'⟩)
  | data j j' hD some hp hq h' => exact h (.inr ⟨_, _, _, _, j, j', hD, some, hp, hq, h'⟩)

theorem carries_nullable {n l : Nat} {A a : Term} {P Q : Meaning} (hP : At l A (.type P)) (ha : P.nullable a)
    (h : P a → Carries n P Q a) : Carries n P.nullable Q.nullable a := by
  by_cases nil : Steps a (lit .nil)
  · refine ⟨a, .inl nil, fun s v _ _ hv => .inl ⟨nil, ?_⟩⟩
    rcases hv with hv | hv
    · exact hv.2
    · exact lit_of_agrees (Means.agrees ⟨l, hP⟩ hv.2) nil
  · obtain ⟨b, hb, real⟩ := h (ha.resolve_left nil)
    refine ⟨b, .inr hb, fun s v hg hs hv => ?_⟩
    rcases hv with hv | hv
    · exact absurd hv.1 nil
    · exact .inr ⟨hb, real s v hg hs hv.2⟩

theorem splits_unique {ps as fs fs' : Term} (h : Splits ps as fs) (h' : Splits ps as fs') : fs = fs' := by
  induction h with
  | done => cases h'; rfl
  | arg _ _ ih => cases h' with | arg _ h' => exact ih h'

/-- Changes the fields of a value, and then puts the value together again. -/
theorem carries_data {n l d : Nat} {ps qs a : Term} {P Q : Meaning} (hp : IsArgs ps) (hq : IsArgs qs) (count : ps.argCount = qs.argCount)
    (hP : At l (dataType d ps) (.type P)) (hQ : At l (dataType d qs) (.type Q)) {D : Data} (hD : Decls.data d = some D) {c : Nat} {C : Ctor}
    (hC : D.ctors[c]? = some C) {fs : Term} (ha : Join a (app (atom (.ctor d c C.cells)) (append ps fs)))
    (fields : ∀ R R', At l (C.fieldsFor ps) (.fields R) → At l (C.fieldsFor qs) (.fields R') → ∃ fs', R' fs' ∧
      ∀ s parts x, s.Good → s.steps < n → Steps fs x → R.real s x parts → R'.real s fs' parts) : Carries n P Q a := by
  obtain ⟨D1, R, hD1, _, hR, _, real⟩ := data_parts hp hP
  obtain ⟨D2, R', hD2, _, hR', mem', real'⟩ := data_parts hq hQ
  rw [hD] at hD1 hD2
  cases hD1
  cases hD2
  obtain ⟨fs', hfs, move⟩ := fields _ _ (hR c C hC) (hR' c C hC)
  refine ⟨app (atom (.ctor d c C.cells)) (append qs fs'), (mem' _).mpr ⟨c, C, _, fs', hC, .refl _, .of_append hq fs', hfs⟩, fun s v hg hs hv => ?_⟩
  obtain ⟨c1, C1, as, fs1, parts, hC1, steps, split, hfs1, rfl, later⟩ := (real s hg a v).mp hv
  obtain ⟨x, h1, h2⟩ := ha
  obtain ⟨y, h3, h4⟩ := steps.meet h1
  obtain ⟨as1, rfl, inner⟩ := h3.ctor_inv
  obtain ⟨as2, e, h5⟩ := (h2.trans h4).ctor_inv
  obtain ⟨_, e1, e2⟩ := Term.node.inj e
  obtain ⟨_, rfl, _⟩ := Atom.ctor.inj (Term.atom.inj e1)
  rw [hC] at hC1
  cases hC1
  subst e2
  obtain ⟨z1, split1, h6⟩ := split.steps inner
  obtain ⟨z2, split2, h7⟩ := (Splits.of_append hp fs).steps h5
  have : z1 = z2 := splits_unique split1 split2
  subst this
  refine (real' s hg _ _).mpr ⟨_, C, _, fs', parts, hC, .refl _, .of_append hq fs', hfs, by rw [count], fun k hk => ?_⟩
  exact move _ parts _ (hg.mono (upto_le (Nat.le_of_lt hk))) (Nat.lt_trans hk hs) h7
    ((At.respects (hR _ C hC)).2.1 _ _ _ _ (later k hk) h6)

theorem similar_carries (cov : CovariantDecls) {n l : Nat} {A : Term} {S : Sense} (h : At l A S) :
    match S with
    | .type P => ∀ B Q, At l B (.type Q) → Differ n A B → ∀ a, P a → Carries n P Q a
    | _ => True := by
  generalize hU : Univ l = U at h
  induction h with
  | @step A A' S s _ ih =>
    cases S with
    | type => exact fun B Q hQ h => ih B Q hQ (h.join (Join.one s).symm)
    | _ => trivial
  | such => exact fun B Q _ h => (h.not_plain (.such _ _)).elim
  | base | falsum | sort => exact fun B Q _ h => (h.not_plain (.atom _)).elim
  | eq | part | boxOf | effect | resumption => exact fun B Q _ h => (h.not_plain (.node rfl (by decide) (fun _ _ => rfl) _ _)).elim
  | function he =>
    intro B Q _ h
    rcases h with ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩
    · exact absurd h (ending_not_nullable he)
    · exact absurd h (ending_not_data he)
  | nullable hA ih =>
    intro B Q hQ h a ha
    subst hU
    rcases h with ⟨_, _, _, _, j, j', sim⟩ | ⟨_, _, _, _, j, _⟩
    · obtain ⟨Q', hQ', rfl⟩ := (Interp.join hQ j').nullable_inv
      exact carries_nullable hA ha fun ha => carries_of hA hQ' ha (sim.join j.nullable_inv (.refl _)) fun h => ih _ _ hQ' h a ha
    · exact absurd j Join.nullable_data
  | @data d D ps K J hD hp hn leaves closed hJ ih =>
    intro B Q hQ h a ha
    subst hU
    have hP : At l (dataType d ps) _ := .data hD hp hn leaves closed hJ
    -- The leaves are smaller types, and everything else follows how the value was built.
    have go {g : Claimed} (hw : Within K g) : match g with
        | .term A a => Covered K J (.type A) → ∀ P, At l A (.type P) → ∀ B Q, At l B (.type Q) → Differ n A B → Carries n P Q a
        | .fields T fs => Covered K J (.fields T) → ∀ R, At l T (.fields R) → ∀ T' R', At l T' (.fields R') → Similar n (.fields T T') →
            ∃ fs', R' fs' ∧ ∀ s parts x, s.Good → s.steps < n → Steps fs x → R.real s x parts → R'.real s fs' parts
        | .calls _ _ => True := by
      induction hw with
      | leaf hK ha =>
        intro _ P hP B Q hQ h
        cases (leaves _ _ hK).unique hP trivial
        exact ih _ _ hK B Q hQ h _ ha
      | @nil A A' r a hn j ha =>
        intro hc P hP B Q hQ h
        rcases h with ⟨_, _, _, _, _, j', _⟩ | ⟨_, _, _, _, j', _⟩
        · obtain ⟨P', hP', rfl⟩ := (Interp.join hP j).nullable_inv
          obtain ⟨Q', hQ', rfl⟩ := (Interp.join hQ j').nullable_inv
          refine ⟨a, .inl ha, fun s v _ _ hv => .inl ⟨ha, ?_⟩⟩
          rcases hv with hv | hv
          · exact hv.2
          · exact lit_of_agrees (Means.agrees ⟨l, hP'⟩ hv.2) ha
        · exact absurd (j.symm.trans j') Join.nullable_data
      | @some A A' r a hn j ha iha =>
        intro hc P hP B Q hQ h
        rcases h with ⟨_, _, _, _, j1, j', sim⟩ | ⟨_, _, _, _, j', _⟩
        · obtain ⟨P', hP', rfl⟩ := (Interp.join hP j).nullable_inv
          obtain ⟨Q', hQ', rfl⟩ := (Interp.join hQ j').nullable_inv
          have hc' := hc.of_nullable closed hn j
          have mem := (hP'.settled.2 K J closed leaves hc' a).mp ha
          exact carries_nullable hP' (.inr mem) fun _ =>
            carries_of hP' hQ' mem (sim.join (j.symm.trans j1).nullable_inv (.refl _)) fun h => iha hc' _ hP' _ _ hQ' h
        · exact absurd (j.symm.trans j') Join.nullable_data
      | @data A e E ps1 c C fs a hn j hp1 hE hC ha hf ihf =>
        intro hc P hP B Q hQ h
        rcases h with ⟨_, _, _, _, j', _⟩ | ⟨e', E', ps2, qs, j1, j2, hE', some, hp2, hq, args⟩
        · exact absurd (j'.symm.trans j) Join.nullable_data
        · obtain ⟨rfl, jp⟩ := (j.symm.trans j1).data_inv
          rw [hE] at hE'
          cases hE'
          have count1 := jp.argCount hp1 hp2
          have hP := Interp.join hP j
          have hQ := Interp.join hQ j2
          have pis : E.ty.pis = ps2.argCount := by
            obtain ⟨E', _, hE', h, _⟩ := data_parts hp1 hP
            rw [hE] at hE'
            cases hE'
            rw [h, count1]
          refine carries_data hp1 hq (by rw [← args.count, count1]) hP hQ hE hC ha fun R R' hR hR' => ?_
          have sim := similar_data cov hE some hp2 pis args hC
          have jf := jp.fieldsFor hp1 hp2 C
          refine ihf (hc.of_data closed hn j hp1 hE hC) R hR _ R' hR' ?_
          cases sim with
          | fieldsEnd j j' => exact .fieldsEnd (jf.trans j) j'
          | fieldsPi j j' h h' => exact .fieldsPi (jf.trans j) j' h h'
          | fieldsCell j j' h h' => exact .fieldsCell (jf.trans j) j' h h'
      | function hn j hp ha =>
        intro hc P hP B Q hQ h
        obtain ⟨_, he⟩ := hp.ending
        rcases h with ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩
        · exact absurd (j.symm.trans h) (ending_not_nullable he)
        · exact absurd (j.symm.trans h) (ending_not_data he)
      | total hn j hp ha _ _ =>
        intro hc P hP B Q hQ h
        obtain ⟨_, he⟩ := hp.ending
        rcases h with ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩
        · exact absurd (j.symm.trans h) (ending_not_nullable he)
        · exact absurd (j.symm.trans h) (ending_not_data he)
      | callsEnd | callsPi => trivial
      | fieldsEnd j =>
        intro hc R hR T' R' hR' sim
        cases Interp.fieldsEnd_inv (Interp.join hR j)
        cases sim with
        | fieldsPi j' => exact absurd (j'.symm.trans j) Join.pi_ret
        | fieldsCell j' => exact absurd (j'.symm.trans j) Join.bind_ret
        | fieldsEnd _ j' =>
          cases Interp.fieldsEnd_inv (Interp.join hR' j')
          refine ⟨done, rfl, fun s parts x _ _ steps hr => ?_⟩
          rw [steps.atom_inv] at hr
          exact hr
      | @fieldsCons T π A U a rest j ha hr iha ihr =>
        intro hc R hR T' R' hR' sim
        obtain ⟨cA, cU⟩ := hc.of_pi closed j
        obtain ⟨P, F, hP, hF, hT, rfl⟩ := (Interp.join hR j).fieldsPi_inv
        cases sim with
        | fieldsEnd j' => exact absurd (j.symm.trans j') Join.pi_ret
        | fieldsCell j' => cases (j.symm.trans j').bind_inv.1
        | @fieldsPi _ _ π' A1 A1' U1 U1' j1 j2 simA simU =>
          obtain ⟨rfl, jA, jU⟩ := (j.symm.trans j1).pi_inv
          obtain ⟨P', F', hP', hF', hT', rfl⟩ := (Interp.join hR' j2).fieldsPi_inv
          have mem := (hP.settled.2 K J closed leaves cA a).mp ha
          obtain ⟨b, hb, move⟩ := carries_of hP hP' mem (simA.join jA (.refl _)) fun h => iha cA P hP _ _ hP' h
          obtain ⟨R1, hR1⟩ := hF a mem
          obtain ⟨R1', hR1'⟩ := hF' b hb
          have hU := hT a R1 mem hR1
          have simU : Similar n (.fields (U.inst a) (U1'.inst b)) := by
            have ju := jU.inst a
            cases simU a b with
            | fieldsEnd j j' => exact .fieldsEnd (ju.trans j) j'
            | fieldsPi j j' h h' => exact .fieldsPi (ju.trans j) j' h h'
            | fieldsCell j j' h h' => exact .fieldsCell (ju.trans j) j' h h'
          obtain ⟨rest', hrest, moveRest⟩ := ihr (cU a ha) R1 hU _ R1' (hT' b R1' hb hR1') simU
          refine ⟨arg π b rest', ⟨b, rest', R1', rfl, hb, hR1', hrest⟩, fun s parts x hg hs steps hr => ?_⟩
          obtain ⟨a2, rest2, R2, v, more, rfl, ha2, hR2, rfl, hv, hmore⟩ := hr
          obtain ⟨_, _, e, ha', hrest'⟩ := Steps.node_inv rfl steps
          cases e
          have ja : Join a a2 := ⟨a2, ha', .refl _⟩
          have : R2 = R1 := by
            have := (hT a2 R2 ha2 hR2).unique (Interp.join hU (join_inst U ja)) trivial
            injection this
          subst this
          exact ⟨b, rest', R1', v, more, rfl, hb, hR1', rfl, hv.imp id fun hv => ⟨hv.1, move s v hg hs
            ((Means.good ⟨l, hP⟩).2.1 _ _ _ _ hv.2 ja.symm)⟩, moveRest s more rest2 hg hs hrest' hmore⟩
      | @fieldsCell T A U a rest m j ha hr ihr =>
        intro hc R hR T' R' hR' sim
        obtain ⟨_, cU⟩ := hc.of_cell closed j
        obtain ⟨_, R1, _, hT, rfl⟩ := Interp.fieldsCell_inv (Interp.join hR j)
        cases sim with
        | fieldsEnd j' => exact absurd (j.symm.trans j') Join.bind_ret
        | fieldsPi j' => cases (j.symm.trans j').bind_inv.1
        | @fieldsCell _ _ A1 A1' U1 U1' j1 j2 jA' simU =>
          obtain ⟨_, jA, jU⟩ := (j.symm.trans j1).bind_inv
          obtain ⟨_, R1', _, hT', rfl⟩ := Interp.fieldsCell_inv (Interp.join hR' j2)
          have simU : Similar n (.fields (U.inst a) (U1'.inst a)) := by
            have ju := jU.inst a
            cases simU a a with
            | fieldsEnd j j' => exact .fieldsEnd (ju.trans j) j'
            | fieldsPi j j' h h' => exact .fieldsPi (ju.trans j) j' h h'
            | fieldsCell j j' h h' => exact .fieldsCell (ju.trans j) j' h h'
          obtain ⟨rest', hrest, moveRest⟩ := ihr (cU a) R1 (hT a) _ R1' (hT' a) simU
          refine ⟨arg .many a rest', ⟨a, rest', rfl, ⟨m, ha⟩, hrest⟩, fun s parts x hg hs steps hr => ?_⟩
          obtain ⟨a2, rest2, k, E, more, rfl, ha2, hw, jE, rfl, hmore⟩ := hr
          obtain ⟨_, _, e, ha', hrest'⟩ := Steps.node_inv rfl steps
          cases e
          exact ⟨a, rest', k, E, more, rfl, ha'.trans ha2, hw, (jA.trans jA').symm.trans jE, rfl, moveRest s more rest2 hg hs hrest' hmore⟩
    exact go ((hP.settled.2 K J closed leaves (.data hJ) a).mpr ha) (.data hJ) _ hP B Q hQ h
  | _ => trivial

/-- **Types of the same form get wider where their parameters do.** -/
theorem similar_widens (cov : CovariantDecls) {n : Nat} {A B : Term} (h : Similar n (.types A B)) : Widens n A B := by
  intro P Q ⟨l, hP⟩ ⟨m, hQ⟩ a ha
  have hP := At.mono (Nat.le_max_left l m) hP
  have hQ := At.mono (Nat.le_max_right l m) hQ
  exact carries_of hP hQ ha h fun h => similar_carries cov hP B Q hQ h a ha

end Typekernel
