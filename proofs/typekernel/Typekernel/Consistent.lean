import Typekernel.Recursion

/-!
# Nothing proves `False`

`sound` shows that each rule respects the meanings of `Model.lean`: a total term belongs to the meaning of its type, for all values of its
variables. `False` means no terms, so no total term has that type.

This needs facts about the data types of the module, which `Declared.lean` proves.
-/

namespace Typekernel

set_option linter.unusedSectionVars false

variable [Decls]

open Term
open Interp (IsTele)

/-! ## What each judgment means -/

/-- What a judgment says about all values of its variables. Terms that are not total are never evaluated by types, so nothing is said
about them. -/
def Sem : Judg → Prop
  | .term _ Γ t A ε _ => ε = .total → ∀ σ, Fits Γ σ → ∃ P, Means (A.subst σ) P ∧ P (t.subst σ)
  | .lams _ Γ t T _ => ∀ σ, Fits Γ σ → (t.subst σ).shape = some .function ∧ ∀ R, Calls (T.subst σ) R → R fun as => app (t.subst σ) as
  | .tele Γ T s => (∃ n, T.ending = some (s.proofs, n)) ∧ ∀ σ, Fits Γ σ → SemTele s (T.subst σ)
  | .args _ Γ as T B ε _ => IsTele T ∧ (ε = .total → ∀ σ, Fits Γ σ → ∀ R, Calls (T.subst σ) R → ∀ k, R k →
      ∃ P, Means (B.subst σ) P ∧ P (k (as.subst σ)))
  | .runs Γ B ε => ε = .prog → ∀ σ, Fits Γ σ → ∃ P, Means (B.subst σ) P
  | .sub Γ A B => ∀ σ, Fits Γ σ → ∀ P Q, Means (A.subst σ) P → Means (B.subst σ) Q →
      (∀ v, P v → Q v) ∧ ∀ n a v, n.Good → P a → P.real n a v → Q.real n a v
  | .subTele Γ T T' => ∃ n, T.ending = some (false, n) ∧ T'.ending = some (false, n) ∧
      ∀ σ, Fits Γ σ → ∀ R R', Calls (T.subst σ) R → Calls (T'.subst σ) R' → ∀ k, R k → R' k ∧ ∀ n c, n.Good → R.real n k c → R'.real n k c
  | .wide Γ A B => ∀ n σ, Fits Γ σ → Widens n (A.subst σ) (B.subst σ)
  | .wideArgs Γ covariant as bs => IsArgs as ∧ IsArgs bs ∧ ∀ n σ, Fits Γ σ → Similar n (.args covariant (as.subst σ) (bs.subst σ))
  | .wideTele Γ T T' => FunType .prog T ∧ FunType .prog T' ∧ (∃ e, T.ending = some e ∧ T'.ending = some e) ∧ ∀ n σ, Fits Γ σ →
      ∀ R R', Calls (T.subst σ) R → Calls (T'.subst σ) R' → ∀ s k k' c, s.Good → s.steps < n → R.real s k c → R'.real s k' c
  | .anySafe Γ A => ∀ n σ, Fills Γ σ → SafeVars n Γ σ → SafeBelow n (A.subst σ)
  | .safeArgs Γ exact as => IsArgs as ∧ ∀ n σ, Fills Γ σ → SafeVars n Γ σ → SafeList n exact (as.subst σ)
  | .cases _ Γ d ps v c cs arms B ε _ => ∀ (i : Nat) (C : Ctor), cs[i]? = some C → ∃ T arm, ps.applyType (C.ty.shift Γ.length) = some T ∧
      arms.nthCase i = some arm ∧ ∀ σ, Fits Γ σ →
        ∀ R, Calls ((armType ε T v B (app (atom (.ctor d (c + i) C.cells)) ps)).subst σ) R → R fun as => app (arm.subst σ) as
  | _ => True

theorem Means.head {T : Term} {P : Meaning} (h : Means T P) (ht : IsTele T) :
    ∃ R, Calls T R ∧ (∀ f, P f → R fun as => app f as) ∧ ∀ n f v, P.real n f v → R.real n (fun as => app f as) (Meaning.callOf v) := by
  obtain ⟨l, h⟩ := h
  obtain ⟨R, _, _, _, hR, rfl, _⟩ := h.function_head ht
  exact ⟨R, ⟨l, hR⟩, fun _ h => h.2, fun _ _ _ h => h.2.2⟩

theorem isTele_subst {T : Term} (h : IsTele T) (σ : Nat → Term) : IsTele (T.subst σ) := by
  unfold IsTele at h
  split at h <;> first | trivial | exact h.elim

/-- The type of the test `S?`. -/
theorem isData_type : ∃ R, At 0 (pi .many (base .any) (ret .total (base .bool))) (.call R) :=
  ⟨_, .pi (F := fun _ R => R = _) (.base .any) (fun _ _ => ⟨_, rfl⟩) fun _ _ _ h => by rw [h]; exact .retTotal (.base .bool)⟩

theorem isData_calls (d : Nat) {R : CallMeaning} (h : Calls (pi .many (base .any) (ret .total (base .bool))) R) :
    R fun as => app (atom (.isData d)) as := by
  refine h.pi_intro fun P hP a ha R h => ?_
  rw [Means.base_inv (b := .any) hP] at ha
  obtain ⟨w, s, hw, hs⟩ := ha
  obtain ⟨Q, hQ, rfl⟩ := Calls.retTotal (B := base .bool) h
  rw [Means.base_inv (b := .bool) hQ]
  exact ⟨_, (Steps.node (g := .app .total) (.refl (atom (.isData d))) (steps_args hw (.refl done))).trans (.one (.isData hs))⟩

section
variable {d : Nat} {D : Data} {ps v : Term} {P : Meaning}

/-- The arm that a value takes. -/
theorem match_value (facts : DataFacts d D) (frozen : D.frozen = true) {σ : Nat → Term} {n : Nat} {arms : Term} (hP : Means (dataType d (ps.subst σ)) P) (hps : IsArgs ps)
    (hv : P (v.subst σ)) (hs : ∀ (i : Nat) (C : Ctor), D.ctors[i]? = some C → ∃ T arm, ps.applyType (C.ty.shift n) = some T ∧ arms.nthCase i = some arm) :
    ∃ (c : Nat) (C : Ctor) (fs T arm : Term) (R : FieldMeaning) (l : Nat), D.ctors[c]? = some C ∧ ps.applyType (C.ty.shift n) = some T ∧ arms.nthCase c = some arm ∧ IsArgs fs ∧
      At l (T.subst σ) (.fields R) ∧ R fs ∧
      Join ((mat ps.argCount v arms).subst σ) (app (arm.subst σ) (snoc .erased (proof (atom .refl)) fs)) ∧
      Join (v.subst σ) (app (atom (.ctor d c C.cells)) (append (ps.subst σ) fs)) := by
  obtain ⟨l, hP⟩ := hP
  obtain ⟨D', R, hD', _, hR, mem, _⟩ := data_parts (hps.subst σ) hP
  rw [facts.declared] at hD'
  cases hD'
  obtain ⟨c, C, as, fs, hC, h, hf, hr⟩ := (mem _).mp hv
  obtain ⟨T, arm, hT, harm⟩ := hs c C hC
  obtain ⟨_, ht, same, _⟩ := fields_of_apply (facts.ctors c C hC).closed (facts.ctors c C hC).telescope hT
  have hR := hR c C hC
  rw [← same σ] at hR
  have hfs := fields_isArgs ht hR fs hr
  rw [mark_frozen (ht.subst σ) ((frozen_cells frozen hC).drop _)] at hR
  refine ⟨c, C, fs, T, arm, R c, l, hC, hT, harm, hfs, hR, hr, ?_, ?_⟩
  · have := (Join.node (g := .mat ps.argCount) ⟨_, h, .refl _⟩ (.refl (arms.subst σ))).trans
      (.one (.caseOf (n := ps.argCount) (hf.isArgs hfs) (nthCase_subst σ harm) (.refl _) (.refl _)))
    rwa [← argCount_subst hps σ, hf.drop, argCount_subst hps σ] at this
  · exact Join.trans ⟨_, h, .refl _⟩ (Join.node (.refl _) hf.join.symm)

/-- The value of a field. -/
theorem field_value (facts : DataFacts d D) {σ : Nat → Term} {n i : Nat} {C : Ctor} {T A : Term} {π : Count} (hC : D.ctors = [C])
    (hT : ps.applyType (C.ty.shift n) = some T) (hA : FieldType v ps.argCount T i π A) (cell : C.cells[i]? = some false)
    (hP : Means (dataType d (ps.subst σ)) P) (hv : P (v.subst σ)) :
    ∃ Q, Means (A.subst σ) Q ∧ Q (field i (v.subst σ)) ∧ ps.argCount ≤ i ∧
      ∀ s : Stage, s.Good → ∀ w, P.real s (v.subst σ) w → ∃ parts, w = .data d 0 (List.replicate ps.argCount .hole ++ parts) ∧
        s.Later fun u => ∃ x, parts[i - ps.argCount]? = some x ∧ ((π = .erased ∧ x = .hole) ∨ (π ≠ .erased ∧ Q.real u (field i (v.subst σ)) x)) := by
  have cf := facts.ctors 0 C (by rw [hC]; rfl)
  obtain ⟨hps, ht, same, _⟩ := fields_of_apply cf.closed cf.telescope hT
  obtain ⟨l, hP⟩ := hP
  obtain ⟨D', R, hD', _, hR, mem, reals⟩ := data_parts (hps.subst σ) hP
  rw [facts.declared] at hD'
  cases hD'
  have hR := hR 0 C (by rw [hC]; rfl)
  rw [← same σ] at hR
  obtain ⟨hle, typed⟩ := fieldType_holds hA ht
  have only {c : Nat} {C' : Ctor} (h : D.ctors[c]? = some C') : c = 0 ∧ C' = C := by
    rw [hC] at h
    cases c with
    | zero => cases h; exact ⟨rfl, rfl⟩
    | succ => simp at h
  have here : (C.cells.drop ps.argCount)[i - ps.argCount]? ≠ some true := by
    rw [List.getElem?_drop, show ps.argCount + (i - ps.argCount) = i by omega, cell]
    simp
  have core (as fs : Term) (h : Steps (v.subst σ) (app (atom (.ctor d 0 C.cells)) as)) (hf : Splits (ps.subst σ) as fs) (hr : (R 0) fs) :
      ∃ Q, At l (A.subst σ) (.type Q) ∧ Holding (R 0) fs (i - ps.argCount) π Q ∧
        ∀ a, fs.nthArg (i - ps.argCount) = some a → Join (field i (v.subst σ)) a := by
    have read (j : Nat) (a : Term) (hj : ps.argCount + j ≤ i) (hc : (C.cells.drop ps.argCount)[j]? ≠ some true) (ha : fs.nthArg j = some a) :
        Steps (field (ps.argCount + j) (v.subst σ)) a := by
      have hcell : C.cells[ps.argCount + j]? = some false := by
        have hi := (List.getElem?_eq_some_iff.mp cell).1
        have : C.cells[ps.argCount + j]? = some (C.cells[ps.argCount + j]'(by omega)) := List.getElem?_eq_getElem _
        rw [List.getElem?_drop, this] at hc
        rw [this]
        cases h : C.cells[ps.argCount + j]'(by omega) with
        | true => rw [h] at hc; exact absurd rfl hc
        | false => rfl
      have hn := hf.nth j
      rw [argCount_subst hps, ha] at hn
      exact (Steps.node h (.refl done)).trans (.one (.field hn hcell (.refl _)))
    obtain ⟨Q, hQ, holds⟩ := typed hR hr here fun j a hj hc ha => read j a (by omega) hc ha
    refine ⟨Q, hQ, holds, fun a ha => ⟨a, ?_, .refl _⟩⟩
    have := read (i - ps.argCount) a (by omega) here ha
    rwa [show ps.argCount + (i - ps.argCount) = i by omega] at this
  obtain ⟨c, C', as, fs, hc, h, hf, hr⟩ := (mem _).mp hv
  obtain ⟨rfl, rfl⟩ := only hc
  obtain ⟨Q, hQ, ⟨a, ha, hQa, _⟩, j⟩ := core _ _ h hf hr
  refine ⟨Q, ⟨l, hQ⟩, Means.respects ⟨l, hQ⟩ hQa (j a ha).symm, hle, ?_⟩
  intro s hs w hv
  obtain ⟨c, C', as', fs', parts, hc, h', hf', hr', hw, later⟩ := (reals s hs _ _).mp hv
  obtain ⟨rfl, rfl⟩ := only hc
  obtain ⟨Q', hQ', ⟨a, ha, _, real⟩, j⟩ := core _ _ h' hf' hr'
  cases Means.unique ⟨l, hQ⟩ ⟨l, hQ'⟩
  rw [argCount_subst hps] at hw
  refine ⟨parts, hw, fun u hu => ?_⟩
  obtain ⟨x, hx, hv⟩ := real _ parts (later u hu)
  exact ⟨x, hx, hv.imp id fun hv => ⟨hv.1, (Means.good ⟨l, hQ⟩).2.1 _ _ _ _ hv.2 (j a ha).symm⟩⟩
end

/-- A value of a data type may enter `Any` if untyped code may have its parts. -/
theorem data_any {d : Nat} {ps a : Term} {P : Meaning} {s : Stage} {v : Value} (hps : IsArgs ps)
    (hP : Means (dataType d ps) P) (hs : s.Good) (hv : P.real s a v) (keeps : s.Keeps v) (opens : Opens s v) : AnyReal s a v := by
  obtain ⟨l, hP⟩ := hP
  obtain ⟨D', R, hD', _, _, _, reals⟩ := data_parts hps hP
  obtain ⟨c, C, as, fs, parts, hC, h, hf, hr, rfl, later⟩ := (reals s hs _ _).mp hv
  refine anyReal_iff.mpr ⟨⟨_, _, h, rfl, rfl⟩, keeps, opens, fun t _ vs _ frames hf c heap hh => ?_⟩
  obtain ⟨message, hm⟩ := wrong_count ⟨c, frames, heap⟩ (v := .data d _ _) (vs := vs) (by simp [Value.arity])
  rw [hm]
  exact hf.fail hh c message

theorem SafeBelow.nullable {n : Nat} {A : Term} (h : SafeBelow n A) : SafeBelow n (nullable A) := by
  refine ⟨fun P ⟨l, hP⟩ a ha => ?_, fun P hP s a v hg hs _ hv => ?_, .none fun T' h => by obtain ⟨_, _, rfl, _, _⟩ := Steps.node_inv rfl h; rfl, .none fun T' h => by obtain ⟨_, _, rfl, _, _⟩ := Steps.node_inv rfl h; rfl⟩
  · obtain ⟨Q, hQ, rfl⟩ := hP.nullable_inv
    rcases ha with ha | ha
    · exact ⟨_, _, ha, rfl⟩
    · exact h.canon Q ⟨l, hQ⟩ a ha
  obtain ⟨l, hP⟩ := hP
  obtain ⟨Q, hQ, rfl⟩ := hP.nullable_inv
  rcases hv with ⟨ha, rfl⟩ | ⟨ha, hv⟩
  · exact (anyReal_lit s .nil).join ⟨_, .refl _, ha⟩
  · exact h.enters Q ⟨l, hQ⟩ s a v hg hs ha hv

theorem SafeBelow.box (n : Nat) : SafeBelow n (boxOf (base .any)) := by
  refine ⟨fun P hP a ha => by rw [hP.unique ⟨0, .boxOf _ _⟩] at ha; obtain ⟨_, ha⟩ := ha; exact ⟨_, _, ha, rfl⟩, fun P hP s a v _ _ _ hv => ?_, .none fun T' h => by obtain ⟨_, _, rfl, _, _⟩ := Steps.node_inv rfl h; rfl, .none fun T' h => by obtain ⟨_, _, rfl, _, _⟩ := Steps.node_inv rfl h; rfl⟩
  rw [hP.unique ⟨0, .boxOf _ _⟩] at hv
  obtain ⟨_, _, h, rfl, hw, j⟩ := hv
  refine anyReal_iff.mpr ⟨⟨_, _, h, rfl, rfl⟩, fun _ _ _ h => (by cases h),
    ⟨fun _ h => (by cases h; exact ⟨_, hw, j⟩), fun _ h => (by cases h), fun _ _ _ h => (by cases h)⟩, fun t _ vs _ frames hf c heap hh => ?_⟩
  obtain ⟨message, hm⟩ := wrong_count ⟨c, frames, heap⟩ (v := .box _) (vs := vs) (by simp [Value.arity])
  rw [hm]
  exact hf.fail hh c message

theorem fills_next {Γ : Ctx} {σ : Nat → Term} {e : Entry} (f : Fills Γ σ) (a : Term) (he : ∀ v, e.val = some v → Join a (v.subst σ)) :
    Fills (e :: Γ) (cons a σ) := by
  intro i e' v hi hv
  rw [shift_cons]
  cases i with
  | zero => cases hi; rw [shift_zero]; exact he v hv
  | succ i => exact f i e' v hi hv

theorem SafeVars.next {n : Nat} {Γ : Ctx} {σ : Nat → Term} {e : Entry} (f : SafeVars n Γ σ) {a : Term} (ha : e.safe = true → SafeBelow n a) :
    SafeVars n (e :: Γ) (cons a σ) := by
  intro i e' hi hs hv
  cases i with
  | zero => cases hi; exact ha hs
  | succ i => exact f i e' hi hs hv

theorem append_subst {ps : Term} (h : IsArgs ps) (fs : Term) (σ : Nat → Term) : (append ps fs).subst σ = append (ps.subst σ) (fs.subst σ) := by
  induction h with
  | done => rfl
  | arg _ ih => exact congrArg _ ih

theorem PartAt.subst {T fs A a : Term} (h : PartAt T fs A a) (σ : Nat → Term) : FieldAt (T.subst σ) (fs.subst σ) (A.subst σ) (a.subst σ) := by
  induction h with
  | here => exact .here (.refl _)
  | later _ ih => rw [inst_subst] at ih; exact .later (.refl _) ih

/-- **Each rule respects the meanings.** -/
theorem sound {M : Module} (hdata : M.Facts) {j : Judg} (h : Ok M j) : Sem j := by
  have single {Γ : Ctx} {σ : Nat → Term} {π : Count} {A a : Term} {P : Meaning} (f : Fits Γ σ) (hA : Means (A.subst σ) P) (ha : P a) :
      Fits (⟨π, A, none, false, false⟩ :: Γ) (cons a σ) := f.cons ⟨P, hA, fun _ => ha⟩ (fun _ h => by cases h) rfl
  have known {Γ : Ctx} {σ : Nat → Term} {π : Count} {A t : Term} {P : Meaning} (f : Fits Γ σ) (hA : Means (A.subst σ) P) (ha : P (t.subst σ)) :
      Fits (⟨π, A, some t, false, false⟩ :: Γ) (cons (t.subst σ) σ) := f.cons ⟨P, hA, fun _ => ha⟩ (fun _ h => by cases h; exact .refl _) rfl
  -- A branch runs with a proof of what the test gave.
  have branch {Γ : Ctx} {σ : Nat → Term} {test : Term} {b : Bool} (f : Fits Γ σ) (h : Steps (test.subst σ) (lit (.bool b))) :
      Fits (⟨.erased, eq (base .bool) test (lit (.bool b)), none, false, false⟩ :: Γ) (cons (proof (atom .refl)) σ) :=
    single f ⟨0, .eq _ _ _⟩ ⟨_, h, .refl _⟩
  induction h with
  | var hi hl => intro _ σ f; obtain ⟨P, hP, h⟩ := f.typed _ _ hi; exact ⟨P, hP, h hl⟩
  | late | asProg | downData | letProg | letAssigned | letRec | declare | assign | widen | iteProg | matchProg | fieldProg | setField | perform | performFor | handle | guard | assert
  | appAny => intro h; cases h
  | prim =>
    rename_i f
    intro _ σ _
    rw [prim_subst]
    obtain ⟨s, hs, ⟨_, hb⟩, R, hR, _⟩ := prim_type f
    exact ⟨_, .function hb ⟨_, hR⟩, fun _ => ⟨_, .refl _, rfl⟩, prim_calls f ⟨_, hR⟩⟩
  | lit =>
    rename_i l
    intro _ σ _
    have : l.ty.subst σ = l.ty := by cases l <;> rfl
    rw [this]
    exact lit_member l
  | sort => intro _ σ _; exact (semSort _).member
  | base => intro _ σ _; exact (semBase _).member
  | falsum => intro _ σ _; exact SemType.member (s := .prop 0) ⟨_, .falsum, fun _ _ h => h⟩
  | tele _ ih => intro _ σ f; exact (ih.2 σ f).type.member
  | teleRet _ ih =>
    refine ⟨⟨_, rfl⟩, fun σ f => ?_⟩
    obtain ⟨P, hP, _⟩ := SemType.of (ih rfl σ f)
    exact semRet _ hP
  | teleAll _ ih => exact ⟨⟨_, rfl⟩, fun σ f => semAll (.of (ih rfl σ f))⟩
  | telePi _ _ ihA ihT | telePiProof _ _ ihA ihT =>
    obtain ⟨⟨n, hb⟩, ihT⟩ := ihT
    refine ⟨by rw [above_proofs]; exact ⟨_, ending_pi hb⟩, fun σ f => ?_⟩
    obtain ⟨P, hP, _⟩ := SemType.of (ihA rfl σ f)
    refine semPi hP ⟨_, ending_subst hb⟩ fun a ha => ?_
    rw [subst_cons]
    exact ihT _ (single f ⟨_, hP⟩ ha)
  | boxOf => intro _ σ _; exact (semBox _ _ _).member
  | nullable _ ih => intro _ σ f; exact (semNullable (.of (ih rfl σ f))).member
  | such _ _ ih => intro _ σ f; exact (semSuch (.of (ih rfl σ f)) _).member
  | partType => intro _ σ _; exact SemType.member (s := .prop _) ⟨_, .part _ _, fun _ _ h => h⟩
  | partTrans _ _ ihq ihr =>
    intro _ σ f
    obtain ⟨P, hP, hq⟩ := ihq rfl σ f
    obtain ⟨Q, hQ, hr⟩ := ihr rfl σ f
    rw [hP.unique ⟨0, .part _ _⟩] at hq
    rw [hQ.unique ⟨0, .part _ _⟩] at hr
    exact ⟨_, ⟨0, .part _ _⟩, Relation.TransGen.trans hq hr⟩
  | @partField _ x q A d D c C ps fs T B a hD frozen hC _ _ hT field fits ihx ihq =>
    intro _ σ f
    have facts := hdata _ _ hD
    obtain ⟨P, ⟨l, hP⟩, _⟩ := ihx rfl σ f
    obtain ⟨E, hE, hq⟩ := ihq rfl σ f
    rw [hE.unique ⟨0, .eq _ _ _⟩] at hq
    have hq : Join (x.subst σ) ((app (atom (.ctor d c C.cells)) (append ps fs)).subst σ) := hq
    have cf := facts.ctors c C hC
    obtain ⟨hps, ht, same, _⟩ := fields_of_apply cf.closed cf.telescope hT
    obtain ⟨D', _, hD', count, _⟩ := data_parts (hps.subst σ) hP
    rw [facts.declared] at hD'
    cases hD'
    have same := same σ
    rw [mark_frozen (ht.subst σ) ((frozen_cells frozen hC).drop _)] at same
    refine ⟨_, ⟨0, .part _ _⟩, .single ⟨d, D, c, C, ps.subst σ, fs.subst σ, _, _, facts.declared, hC, hps.subst σ, count, ?_, same ▸ field.subst σ,
      (fits.subst σ).holdsData, .refl _⟩⟩
    rw [← append_subst hps]
    exact hq
  | @fix p Γ F T measure A o s U _ total fits _ _ ihT ihm ihF =>
    intro _ σ f
    obtain ⟨⟨_, hbT⟩, RT, hRT, _⟩ := ihT.2 σ f
    obtain ⟨P, hP, hF⟩ := ihF rfl σ f
    obtain ⟨b, hb⟩ := (total.addLast .many (selfType o measure T)).ending
    obtain ⟨RF, hRF, rfl⟩ := hP.function_inv (ending_subst hb)
    exact ⟨_, .function hbT ⟨_, hRT⟩, fun _ => ⟨_, .refl _, rfl⟩,
      fix_member total fits (fun as τ B hi => ihm rfl τ (Fits.scope hi f)) hRF hF.2 ⟨_, hRT⟩⟩
  | passes _ ih =>
    intro _ σ f
    obtain ⟨P, ⟨l, hP⟩, hw⟩ := ih rfl σ f
    obtain ⟨Q, _, rfl⟩ := hP.such_inv
    refine ⟨_, ⟨0, .eq _ _ _⟩, ?_⟩
    rw [inst_subst]
    exact hw.2
  | @cast _ _ _ _ _ a b _ _ _ B _ _ _ iht ihq _ =>
    intro h σ f
    obtain ⟨P, hP, ht⟩ := iht h σ f
    obtain ⟨E, hE, hq⟩ := ihq rfl σ f
    rw [hE.unique ⟨0, .eq _ _ _⟩] at hq
    have hq : Join (a.subst σ) (b.subst σ) := hq
    rw [inst_subst] at hP ⊢
    have hQ := hP.join (join_inst (B.subst (liftSubst σ)) hq)
    exact ⟨P, hQ, hQ.respects ht (Join.one (.down (.refl _))).symm⟩
  | effect => intro _ σ _; exact (semEffect _ _ _).member
  | resumption => intro _ σ _; exact (semResumption _ _ _).member
  | eqType => intro _ σ _; exact SemType.member (s := .prop _) ⟨_, .eq _ _ _, fun _ _ h => h⟩
  | lam _ _ ihT iht =>
    intro _ σ f
    obtain ⟨⟨_, hb⟩, R, hR, _⟩ := ihT.2 σ f
    obtain ⟨hs, ht⟩ := iht σ f
    exact ⟨_, .function hb ⟨_, hR⟩, fun _ => ⟨_, .refl _, hs⟩, ht R ⟨_, hR⟩⟩
  | @lamsBody _ _ δ ε t B _ _ fits ih =>
    intro σ f
    refine ⟨rfl, fun R h => ?_⟩
    cases ε with
    | prog => exact Calls.program h _
    | total =>
      cases δ with
      | prog => cases fits
      | total =>
        obtain ⟨P, hP, rfl⟩ := Calls.retTotal h
        obtain ⟨Q, hQ, ht⟩ := ih rfl σ f
        cases hP.unique hQ
        exact hP.respects ht (Join.one (.body (.refl _))).symm
  | lamsProof _ ih =>
    intro σ f
    refine ⟨rfl, fun R h => ?_⟩
    obtain ⟨P, hP, rfl⟩ := Calls.all h
    obtain ⟨Q, hQ, ht⟩ := ih rfl σ f
    cases hP.unique hQ
    exact hP.respects ht (Join.one (.body (.refl _))).symm
  | lamsLam _ _ ih =>
    intro σ f
    refine ⟨rfl, fun R h => Calls.pi_intro h fun P hP a ha R' hR' => ?_⟩
    rw [subst_cons] at hR'
    refine hR'.respects ((ih _ (single f hP ha)).2 R' hR') fun as => ?_
    rw [← subst_cons]
    exact (Join.one (.param (.refl _) (.refl _) (.refl _))).symm
  | @app _ _ _ _ _ _ δ ε _ _ _ _ _ ihf ihas _ =>
    intro h σ f
    have ⟨h1, h2⟩ : δ = .total ∧ ε = .total := by cases δ <;> cases ε <;> first | exact ⟨rfl, rfl⟩ | cases h
    subst h1 h2
    obtain ⟨P, hP, hf⟩ := ihf rfl σ f
    obtain ⟨R, hR, hcall, _⟩ := hP.head (isTele_subst ihas.1 σ)
    exact ihas.2 rfl σ f R hR _ (hcall _ hf)
  | argsDone =>
    refine ⟨trivial, fun h σ f R hR k hk => ?_⟩
    subst h
    obtain ⟨P, hP, rfl⟩ := Calls.retTotal hR
    exact ⟨P, hP, hk⟩
  | argsProof =>
    refine ⟨trivial, fun _ σ f R hR k hk => ?_⟩
    obtain ⟨P, hP, rfl⟩ := Calls.all hR
    exact ⟨P, hP, hk⟩
  | argsErased _ _ iha ihas =>
    refine ⟨trivial, fun h σ f R hR k hk => ?_⟩
    obtain ⟨P, hP, ha⟩ := iha rfl σ f
    obtain ⟨R', hR', hk', _⟩ := Calls.pi_elim hR hP ha
    rw [← inst_subst] at hR'
    exact ihas.2 h σ f R' hR' _ (hk' k hk)
  | argsTotal _ _ _ iha ihas =>
    refine ⟨trivial, fun h σ f R hR k hk => ?_⟩
    obtain ⟨P, hP, ha⟩ := iha rfl σ f
    obtain ⟨R', hR', hk', _⟩ := Calls.pi_elim hR hP ha
    rw [← inst_subst] at hR'
    exact ihas.2 h σ f R' hR' _ (hk' k hk)
  | argsProg => exact ⟨trivial, fun h => by cases h⟩
  | runsTotal => intro h; cases h
  | runsProg _ ih => intro _ σ f; exact (SemType.of (ih rfl σ f)).means
  | letErased _ _ _ _ _ iht ihu =>
    intro h σ f
    obtain ⟨P, hP, ht⟩ := iht rfl σ f
    obtain ⟨Q, hQ, hu⟩ := ihu h _ (known f hP ht)
    rw [inst_cons]
    refine ⟨Q, hQ, hQ.respects hu ?_⟩
    rw [← subst_cons]
    exact (Join.one (.letIn (.refl _) (.refl _))).symm
  | letTotal _ _ _ _ _ _ iht ihu =>
    intro h σ f
    obtain ⟨P, hP, ht⟩ := iht rfl σ f
    obtain ⟨Q, hQ, hu⟩ := ihu h _ (known f hP ht)
    rw [inst_cons]
    refine ⟨Q, hQ, hQ.respects hu ?_⟩
    rw [← subst_cons]
    exact (Join.one (.letIn (.refl _) (.refl _))).symm
  | iteTotal _ hP hQ _ _ _ _ _ ihb iht ihu _ =>
    subst hP hQ
    intro h σ f
    obtain ⟨P, hP, hb⟩ := ihb rfl σ f
    rw [Means.base_inv (b := .bool) hP] at hb
    obtain ⟨b, hb⟩ := hb
    have start (branches : Term) := Join.node (g := .ite) ⟨_, hb, .refl _⟩ (.refl branches)
    cases b with
    | true =>
      obtain ⟨P, hP, ht⟩ := iht h _ (branch f hb)
      rw [shift_cons, shift_zero] at hP
      refine ⟨P, hP, hP.respects ht ?_⟩
      rw [← subst_cons]
      exact ((start _).trans (.one (.iteTrue rfl rfl (.refl _)))).symm
    | false =>
      obtain ⟨P, hP, hu⟩ := ihu h _ (branch f hb)
      rw [shift_cons, shift_zero] at hP
      refine ⟨P, hP, hP.respects hu ?_⟩
      rw [← subst_cons]
      exact ((start _).trans (.one (.iteFalse rfl rfl (.refl _)))).symm
  | iteTruthy _ _ hP hQ _ _ _ _ _ ihA ihb iht ihu _ =>
    subst hP hQ
    intro h σ f
    obtain ⟨P, hP, canon⟩ := SemType.of (ihA rfl σ f)
    obtain ⟨P', hP', hb⟩ := ihb rfl σ f
    cases Means.unique ⟨_, hP⟩ hP'
    obtain ⟨w, s, hw, hs⟩ := canon _ hb
    have start (branches : Term) := Join.node (g := .ite) ⟨_, hw, .refl _⟩ (.refl branches)
    have result (A : Term) := typedTest_result (f := .truthy) (A := A) hw hs rfl
    cases hT : s.truthy with
    | true =>
      simp only [hT] at result
      obtain ⟨P, hP, ht⟩ := iht h _ (branch f (result _))
      rw [shift_cons, shift_zero] at hP
      refine ⟨P, hP, hP.respects ht ?_⟩
      rw [← subst_cons]
      exact ((start _).trans (.one (.iteTrue hs hT (.refl _)))).symm
    | false =>
      simp only [hT] at result
      obtain ⟨P, hP, hu⟩ := ihu h _ (branch f (result _))
      rw [shift_cons, shift_zero] at hP
      refine ⟨P, hP, hP.respects hu ?_⟩
      rw [← subst_cons]
      exact ((start _).trans (.one (.iteFalse hs hT (.refl _)))).symm
  | refl _ e _ => intro _ σ f; exact ⟨_, ⟨0, .eq _ _ _⟩, e.join f.fills⟩
  | proof _ _ ihq ihP =>
    intro _ σ f
    obtain ⟨P, hP, same⟩ := SemType.of (ihP rfl σ f)
    obtain ⟨P', hP', hq⟩ := ihq rfl σ f
    cases Means.unique ⟨_, hP⟩ hP'
    exact ⟨P, hP', same _ _ hq⟩
  | absurd _ _ _ ihq =>
    intro _ σ f
    obtain ⟨P, hP, hq⟩ := ihq rfl σ f
    rw [hP.unique ⟨0, .falsum⟩] at hq
    exact hq.elim
  | data h =>
    intro _ σ _
    rw [(hdata _ _ h).closed.shift_eq, (hdata _ _ h).closed.subst_eq]
    exact (hdata _ _ h).typed
  | ctor h hC =>
    intro _ σ _
    have facts := (hdata _ _ h).ctors _ _ hC
    rw [facts.closed.shift_eq, facts.closed.subst_eq]
    obtain ⟨P, hP, hc, _⟩ := facts.typed
    exact ⟨P, hP, hc⟩
  | @isData _ _ d =>
    intro _ σ _
    refine ⟨_, ⟨0, .function (n := 1) rfl (isData_type.choose_spec)⟩, fun _ => ⟨_, .refl _, rfl⟩, ?_⟩
    exact isData_calls d ⟨0, isData_type.choose_spec⟩
  | casesDone => intro i C h; simp at h
  | casesCase hT _ _ ih ihs =>
    intro i C h
    cases i with
    | zero => cases h; exact ⟨_, _, hT, rfl, fun σ f => (ih σ f).2⟩
    | succ i =>
      obtain ⟨T, arm, h1, h2, h3⟩ := ihs i C h
      refine ⟨T, arm, h1, h2, ?_⟩
      rwa [Nat.add_assoc, Nat.add_comm 1 i] at h3
  | @matchTotal _ Γ v d ps arms B _ ε U V D hD frozen _ _ _ _ ihv ihs ihB _ =>
    intro h σ f
    subst h
    obtain ⟨P, hP, hv⟩ := ihv rfl σ f
    obtain ⟨PB, l', hB⟩ := (SemType.of (ihB rfl σ f)).means
    refine ⟨PB, ⟨l', hB⟩, ?_⟩
    have hP : Means (dataType d (ps.subst σ)) P := hP
    have facts := hdata _ _ hD
    obtain ⟨c, C, hC⟩ := made_by hP facts.declared hv
    obtain ⟨T, _, hT, _⟩ := ihs c C hC
    have cf := facts.ctors c C hC
    obtain ⟨hps, _⟩ := fields_of_apply cf.closed cf.telescope hT
    obtain ⟨c, C, fs, T, arm, R, l, hC, hT, harm, hfs, hR, hr, same, learns⟩ := match_value facts frozen hP hps hv fun i C h => by
      obtain ⟨T, arm, h1, h2, _⟩ := ihs i C h
      exact ⟨T, arm, h1, h2⟩
    obtain ⟨T', arm', hT', harm', run⟩ := ihs c C hC
    rw [hT] at hT'
    cases hT'
    rw [harm] at harm'
    cases harm'
    rw [Nat.zero_add] at run
    have ht := (fields_of_apply (facts.ctors c C hC).closed (facts.ctors c C hC).telescope hT).2.1
    have run := run σ f
    rw [armType_subst ht _ _ _ _ _ _ hps] at run
    have hR := hR.mono (Nat.le_max_left l l')
    have hB' := hB.mono (Nat.le_max_right l l')
    obtain ⟨R', hR'⟩ := arm_exists (ε := .total) (k := .ctor d c C.cells) (w := some (v.subst σ)) ht (hps.subst σ) hR hB'
    have := (arm_calls (ε := .total) ht (hps.subst σ) hR hB' hR' fs hr (fun w h => by cases h; exact learns)
      fun as => app (arm.subst σ) as).1 (run R' ⟨_, hR'⟩) rfl
    exact Means.respects ⟨_, hB⟩ this same.symm
  | @field _ Γ v d ps C T i π A U D hD hC _ hT hA _ cell ihv =>
    intro _ σ f
    obtain ⟨P, hP, hv⟩ := ihv rfl σ f
    obtain ⟨Q, hQ, ha, _⟩ := field_value (hdata _ _ hD) hC hT hA cell hP hv
    exact ⟨Q, hQ, ha⟩
  | conv _ e _ iht _ =>
    intro h σ f
    obtain ⟨P, hP, ht⟩ := iht h σ f
    exact ⟨P, hP.join (e.join f.fills), ht⟩
  | up _ _ _ iht ihs ihB =>
    intro h σ f
    obtain ⟨P, hP, ht⟩ := iht h σ f
    obtain ⟨Q, hQ⟩ := (SemType.of (ihB rfl σ f)).means
    exact ⟨Q, hQ, hQ.respects ((ihs σ f P Q hP hQ).1 _ ht) (Join.one (.up (.refl _))).symm⟩
  | down _ n _ ihx ihq =>
    intro _ σ f
    obtain ⟨P, hP, hx⟩ := ihx rfl σ f
    obtain ⟨E, hE, hq⟩ := ihq rfl σ f
    rw [hE.unique ⟨0, .eq _ _ _⟩] at hq
    obtain ⟨Q, hQ, hx, _⟩ := (n.subst σ).sound hP hx hq
    exact ⟨Q, hQ, hQ.respects hx (Join.one (.down (.refl _))).symm⟩
  | subEqual e =>
    intro σ f P Q hP hQ
    cases (hP.join (e.join f.fills)).unique hQ
    exact ⟨fun _ h => h, fun _ _ _ _ _ h => h⟩
  | subTrans _ _ _ ihB ih1 ih2 =>
    intro σ f P Q hP hQ
    obtain ⟨P', hP'⟩ := (SemType.of (ihB rfl σ f)).means
    have h1 := ih1 σ f _ _ hP hP'
    have h2 := ih2 σ f _ _ hP' hQ
    exact ⟨fun v hv => h2.1 v (h1.1 v hv), fun n a v hn ha hv => h2.2 n a v hn (h1.1 a ha) (h1.2 n a v hn ha hv)⟩
  | subNever =>
    intro σ f P Q hP _
    rw [Means.base_inv (b := .never) hP]
    exact ⟨fun _ h => h.elim, fun _ _ _ _ h => h.elim⟩
  | @subBase _ a b h =>
    intro σ f P Q hP hQ
    rw [Means.base_inv (b := a) hP, Means.base_inv (b := b) hQ]
    have ha : a ≠ .any := by rintro rfl; cases h
    have hb : b ≠ .any := by rintro rfl; cases a <;> cases h
    have wider (v : Term) (hv : baseMem a v) : baseMem b v := by
      obtain ⟨l, hl, hv⟩ := (baseMem_iff ha).mp hv
      exact (baseMem_iff hb).mpr ⟨l, Base.within_holds h hl, hv⟩
    refine ⟨wider, fun n x v _ hx hv => ?_⟩
    have : ∃ l, Steps x (lit l) ∧ v = .lit l := by cases a <;> first | exact absurd rfl ha | exact hv.2
    cases b <;> first | exact absurd rfl hb | exact ⟨wider x hx, this⟩
  | subNil =>
    intro σ f P Q hP hQ
    rw [Means.base_inv (b := .nil) hP]
    obtain ⟨_, hQ⟩ := hQ
    obtain ⟨_, _, rfl⟩ := hQ.nullable_inv
    refine ⟨fun _ h => .inl h, fun n a v _ ha hv => .inl ⟨ha, ?_⟩⟩
    obtain ⟨_, l, hl, rfl⟩ := hv
    exact lit_of_agrees ⟨_, _, hl, rfl, rfl⟩ ha
  | subSuch =>
    intro σ f P Q ⟨l, hP⟩ hQ
    obtain ⟨P', hP', rfl⟩ := hP.such_inv
    cases Means.unique ⟨l, hP'⟩ hQ
    exact ⟨fun _ h => h.1, fun _ _ _ _ _ h => h.1⟩
  | subSome =>
    intro σ f P Q hP hQ
    obtain ⟨_, hQ⟩ := hQ
    obtain ⟨Q, hQ', rfl⟩ := hQ.nullable_inv
    cases hP.unique ⟨_, hQ'⟩
    exact ⟨fun _ h => .inr h, fun _ _ _ _ ha h => .inr ⟨ha, h⟩⟩
  | @subResumption Γ R B =>
    intro σ f P Q hP hQ
    rw [hP.unique ⟨0, .resumption _ _⟩]
    obtain ⟨l, hQ⟩ := hQ
    obtain ⟨C, hC, rfl⟩ := hQ.function_inv (b := false) (n := 1) rfl
    have hC : Calls _ C := ⟨l, hC⟩
    refine ⟨fun a ⟨n, ha⟩ => ⟨fun _ => ⟨address n, ha, rfl⟩, hC.pi_intro fun _ _ _ _ _ h => h.program _⟩, fun s a v hs _ hv => ?_⟩
    obtain ⟨inner, used, R', B', ha, rfl, hw, jR, jB, go⟩ := hv
    refine ⟨⟨_, _, ha, rfl, rfl⟩, rfl, hC.pi_intro_real fun P1 hP1 b hb C1 h t ht x hx => ?_⟩
    obtain ⟨P2, hP2, rfl⟩ := h.retProg
    have hP2 : Means (((B.shift 1).subst (liftSubst σ)).inst b) P2 := hP2
    rw [subst_cons, shift_cons, shift_zero] at hP2
    intro u hu outer ho c heap checked hh
    have hgu := hs.mono (Stage.le_trans hu ht)
    refine go u (Stage.le_trans hu ht) used (Stage.lookup (Stage.le_trans hu ht) hw) x ?_ outer (ho.answered hgu (Stage.le_refl u) (hP2.join jB)) c heap
      checked hh
    exact hgu.value.mpr ⟨P1, b, hP1.join jR, hb, ((hx.resolve_left fun h => by cases h.1).2).mono (hP1.good.2.2 b x) hu⟩
  | subNullable _ ih =>
    intro σ f P Q hP hQ
    obtain ⟨_, hP⟩ := hP
    obtain ⟨_, hQ⟩ := hQ
    obtain ⟨P, hP', rfl⟩ := hP.nullable_inv
    obtain ⟨Q, hQ', rfl⟩ := hQ.nullable_inv
    have h := ih σ f P Q ⟨_, hP'⟩ ⟨_, hQ'⟩
    exact ⟨fun v hv => hv.imp id (h.1 v), fun n a v hn _ hv => hv.imp id fun hv => ⟨h.1 a hv.1, h.2 n a v hn hv.1 hv.2⟩⟩
  | @subLevel _ l m hlm =>
    intro σ f P Q hP hQ
    refine ⟨fun v hv => ?_, fun n a v _ _ hv => ?_⟩
    · obtain ⟨S, hS, extra⟩ := hP.sort_member hv
      rw [hQ.unique (Means.sort _)]
      refine Univ.intro (At.mono hlm hS) ?_
      cases m with
      | zero => cases Nat.le_zero.mp hlm; exact extra
      | succ => trivial
    · rw [hP.unique (Means.sort _)] at hv
      exact hv.elim
  | subFunction _ ih =>
    intro σ f P Q hP hQ
    obtain ⟨n, hT, hT', ih⟩ := ih
    obtain ⟨R, hR, rfl⟩ := hP.function_inv (ending_subst hT)
    obtain ⟨R', hR', rfl⟩ := hQ.function_inv (ending_subst hT')
    refine ⟨fun v hv => ⟨hv.1, (ih σ f R R' hR hR' _ hv.2).1⟩, fun n a v hn ha hv => ⟨hv.1, hv.2.1, ?_⟩⟩
    exact (ih σ f R R' hR hR' _ ha.2).2 n _ hn hv.2.2
  | @subRet _ δ ε _ _ fits _ ih =>
    refine ⟨_, rfl, rfl, fun σ f R R' hR hR' k hk => ?_⟩
    cases ε with
    | prog =>
      obtain ⟨Q, hQ, rfl⟩ := Calls.retProg hR'
      refine ⟨trivial, fun n c hn hc j hj frames hf => ?_⟩
      cases δ with
      | prog =>
        obtain ⟨P, hP, rfl⟩ := Calls.retProg hR
        have h := ih σ f P Q hP hQ
        exact hc j hj frames (hf.weakenFrom fun i v hi ⟨a, ha, hv⟩ => ⟨a, h.1 a ha, h.2 i a v (hn.mono (Stage.le_trans hi hj)) ha hv⟩)
      | total =>
        obtain ⟨P, hP, rfl⟩ := Calls.retTotal hR
        have h := ih σ f P Q hP hQ
        exact hc j hj frames (hf.weakenFrom fun i v hi hv => ⟨_, h.1 _ hk, h.2 i _ v (hn.mono (Stage.le_trans hi hj)) hk hv⟩)
    | total =>
      cases δ with
      | prog => cases fits
      | total =>
        obtain ⟨P, hP, rfl⟩ := Calls.retTotal hR
        obtain ⟨Q, hQ, rfl⟩ := Calls.retTotal hR'
        have h := ih σ f P Q hP hQ
        exact ⟨h.1 _ hk, fun n c hn hc j hj frames hf => hc j hj frames (hf.weakenFrom fun i v hi hv => h.2 i _ v (hn.mono (Stage.le_trans hi hj)) hk hv)⟩
  | @subPi _ π _ _ _ _ _ _ ihA ihT =>
    obtain ⟨n, hT, hT', ihT⟩ := ihT
    refine ⟨_, ending_pi hT, ending_pi hT', fun σ f R R' hR hR' k hk => ?_⟩
    obtain ⟨l, h⟩ := hR
    obtain ⟨Q, _, hQ, _⟩ := h.pi_inv
    constructor
    · refine Calls.pi_intro hR' fun P hP a ha S' hS' => ?_
      obtain ⟨S, hS, hk', _⟩ := Calls.pi_elim ⟨l, h⟩ ⟨_, hQ⟩ ((ihA σ f P Q hP ⟨_, hQ⟩).1 a ha)
      rw [subst_cons] at hS hS'
      exact (ihT _ (single f hP ha) S S' hS hS' _ (hk' k hk)).1
    · refine fun n c hn hc => Calls.pi_intro_real hR' fun P hP a ha S' hS' m hm v hv => ?_
      have hA := ihA σ f P Q hP ⟨_, hQ⟩
      obtain ⟨S, hS, hk', hr⟩ := Calls.pi_elim ⟨l, h⟩ ⟨_, hQ⟩ (hA.1 a ha)
      rw [subst_cons] at hS hS'
      refine (ihT _ (single f hP ha) S S' hS hS' _ (hk' k hk)).2 m _ (hn.mono hm) (hr n k c hc m hm v ?_)
      exact hv.imp id fun hv => ⟨hv.1, fun k hk => hA.2 _ a v ((hn.mono hm).mono (Stage.upto_le (Nat.le_of_lt hk))) ha (hv.2 k hk)⟩
  | subAny _ _ ihA ihs =>
    intro σ f P Q hP hQ
    obtain ⟨P', hP', canon⟩ := SemType.of (ihA rfl σ f)
    cases hP.unique ⟨_, hP'⟩
    rw [Means.base_inv (b := .any) hQ]
    exact ⟨canon, fun n a v hn ha hv => (ihs (n.steps + 1) σ f.fills (f.safeVars _)).enters _ hP n a v hn (Nat.lt_succ_self _) ha hv⟩
  | @safeBase _ b =>
    intro _ σ _ _
    refine ⟨fun P hP a ha => ?_, fun P hP n a v hn _ _ hv => ?_, .none fun T' h => by rw [h.atom_inv]; rfl, .none fun T' h => by rw [h.atom_inv]; rfl⟩
    · rw [Means.base_inv (b := b) hP] at ha
      by_cases hb : b = .any
      · subst hb; exact ha
      · obtain ⟨l, _, h⟩ := (baseMem_iff hb).mp ha; exact ⟨_, _, h, rfl⟩
    rw [Means.base_inv (b := b) hP] at hv
    cases b with
    | any => exact hv
    | _ =>
      obtain ⟨_, l, hl, rfl⟩ := hv
      exact (anyReal_lit n l).join ⟨_, .refl _, hl⟩
  | safeEqual e _ ih =>
    intro n σ f g
    exact (ih n σ f g).join (e.join f)
  | safeSuch _ ih =>
    intro n σ f g
    have h := ih n σ f g
    have plain {A test : Term} : ∀ T', Steps (such A test) T' → T'.ending = none := fun T' h => by obtain ⟨_, _, rfl, _, _⟩ := Steps.bind_inv h; rfl
    refine ⟨fun P ⟨l, hP⟩ a ha => ?_, fun P ⟨l, hP⟩ s a v hg hs ha hv => ?_, .none plain, .none plain⟩ <;> obtain ⟨Q, hQ, rfl⟩ := hP.such_inv
    · exact h.canon Q ⟨l, hQ⟩ a ha.1
    · exact h.enters Q ⟨l, hQ⟩ s a v hg hs ha.1 hv.1
  | safeNullable _ ih => exact fun n σ f g => (ih n σ f g).nullable
  | safeBox => exact fun n _ _ _ => .box n
  | safeEffect =>
    intro _ σ _ _
    refine ⟨fun P hP a ha => by rw [hP.unique ⟨0, .effect _ _⟩] at ha; obtain ⟨_, ha⟩ := ha; exact ⟨_, _, ha, rfl⟩,
      fun P hP n a v _ _ _ hv => ?_, .none fun T' h => by obtain ⟨_, _, rfl, _, _⟩ := Steps.node_inv rfl h; rfl, .none fun T' h => by obtain ⟨_, _, rfl, _, _⟩ := Steps.node_inv rfl h; rfl⟩
    rw [hP.unique ⟨0, .effect _ _⟩] at hv
    obtain ⟨_, _, _, h, rfl, hw, jQ, jR⟩ := hv
    refine anyReal_iff.mpr ⟨⟨_, _, h, rfl, rfl⟩, fun _ _ _ h => (by cases h),
      ⟨fun _ h => (by cases h), fun _ h => (by cases h; exact ⟨_, _, hw, jQ, jR⟩), fun _ _ _ h => (by cases h)⟩, fun t _ vs _ frames hf c heap hh => ?_⟩
    obtain ⟨message, hm⟩ := wrong_count ⟨c, frames, heap⟩ (v := .effect _) (vs := vs) (by simp [Value.arity])
    rw [hm]
    exact hf.fail hh c message
  | @safeRet Γ B _ ih =>
    intro m σ f g
    have calls : AnyCalls m ((ret .prog B).subst σ) := by
      intro R hR T' b k hT hb n q c hn hs hc j hj vs hk hvs frames hf
      obtain ⟨_, _, rfl, _, _⟩ := Steps.node_inv rfl hT
      cases hb
      cases List.length_eq_zero_iff.mp hk
      obtain ⟨P, hP, rfl⟩ := Calls.retProg hR
      exact hc j hj frames (hf.weakenFrom fun i v hi ⟨a, ha, hv⟩ => ⟨a, (ih m σ f g).enters P hP i a v (hn.mono (Stage.le_trans hi hj)) (Nat.lt_of_le_of_lt (Stage.le_trans hi hj).steps hs) ha hv⟩)
    have proof : NotProof ((ret .prog B).subst σ) := fun T' k hT he => by
      obtain ⟨_, _, rfl, _, _⟩ := Steps.node_inv rfl hT
      cases he
    exact ⟨fun P hP a ha => proof.canon trivial hP ha, fun P hP n a v hn hs _ hv => calls.real trivial hP hn hs hv, calls, proof⟩
  | @safePi Γ T _ ih =>
    intro m σ f g
    have calls : AnyCalls m ((pi .many (base .any) T).subst σ) := by
      intro R hR T' b k hT hb n q c hn hs hc j hj vs hk hvs frames hf
      obtain ⟨_, T', rfl, _, hT⟩ := hT.bind_inv
      obtain ⟨b, k, hb', h⟩ := ending_pi_inv hb
      cases h
      match vs, hk with
      | v :: vs, hk =>
        obtain ⟨a, ha, hv⟩ := hvs v (List.mem_cons_self ..)
        have ha : baseMeaning .any a := ha
        obtain ⟨R', hR', _, hr⟩ := Calls.pi_elim hR ⟨0, .base .any⟩ ha
        have inner := (ih m _ (fills_next f a fun _ h => by cases h) (g.next fun h => by cases h)).calls
        rw [← subst_cons] at inner
        exact inner R' hR' _ b k (hT.inst a) (ending_subst hb') j _ _ (hn.mono hj) (Nat.lt_of_le_of_lt hj.steps hs) (hr n q c hc j hj v (.inr ⟨by decide, hv⟩)) j (Stage.le_refl j) vs
          (Nat.succ.inj hk) (fun x hx => hvs x (List.mem_cons_of_mem _ hx)) frames hf
    have proof : NotProof ((pi .many (base .any) T).subst σ) := fun S k hT he => by
      obtain ⟨_, T', rfl, _, hT⟩ := hT.bind_inv
      obtain ⟨b, k, hb, h⟩ := ending_pi_inv he
      cases h
      have inner := (ih m _ (fills_next f (lit .nil) fun _ h => by cases h) (g.next fun h => by cases h)).notProof
      rw [← subst_cons] at inner
      exact inner _ k (hT.inst _) (ending_subst hb)
    exact ⟨fun P hP a ha => proof.canon trivial hP ha, fun P hP n a v hn hs _ hv => calls.real trivial hP hn hs hv, calls, proof⟩
  | wideSub _ ih =>
    intro n σ f P Q hP hQ a ha
    have h := ih σ f P Q hP hQ
    exact ⟨a, h.1 a ha, fun s v hg _ hv => h.2 s a v hg ha hv⟩
  | wideTrans hB _ _ ihB ih1 ih2 =>
    intro n σ f P Q hP hQ a ha
    obtain ⟨P', hP', _⟩ := SemType.of (ihB rfl σ f)
    obtain ⟨b, hb, h1⟩ := ih1 n σ f P P' hP ⟨_, hP'⟩ a ha
    obtain ⟨c, hc, h2⟩ := ih2 n σ f P' Q ⟨_, hP'⟩ hQ b hb
    exact ⟨c, hc, fun s v hg hs hv => h2 s v hg hs (h1 s v hg hs hv)⟩
  | wideNullable _ ih =>
    intro n σ f P Q ⟨l, hP⟩ ⟨m, hQ⟩ a ha
    obtain ⟨P', hP', rfl⟩ := hP.nullable_inv
    obtain ⟨Q', hQ', rfl⟩ := hQ.nullable_inv
    exact carries_nullable hP' ha fun ha => ih n σ f P' Q' ⟨l, hP'⟩ ⟨m, hQ'⟩ a ha
  | wideData hD wide _ ih =>
    intro n σ f
    have facts := hdata _ _ hD
    exact similar_widens facts.wide (.data (.refl _) (.refl _) facts.declared wide (ih.1.subst σ) (ih.2.1.subst σ) (ih.2.2 n σ f))
  | wideArgsDone => exact ⟨.done, .done, fun _ _ _ => .argsDone⟩
  | wideArgsSame e _ ih => exact ⟨.arg ih.1, .arg ih.2.1, fun n σ f => .argsSame (e.join f.fills) (ih.2.2 n σ f)⟩
  | wideArgsWide hu _ _ ihw ih => exact ⟨.arg ih.1, .arg ih.2.1, fun n σ f => .argsWide hu (.known (ihw n σ f)) (ih.2.2 n σ f)⟩
  | wideFunction _ ih =>
    intro n σ f P Q hP hQ a ha
    obtain ⟨prog, prog', ⟨⟨b, k⟩, h1, h2⟩, real⟩ := ih
    obtain ⟨R, hR, rfl⟩ := hP.function_inv (ending_subst h1)
    obtain ⟨R', ⟨l, hR'⟩, rfl⟩ := hQ.function_inv (ending_subst h2)
    exact ⟨a, ⟨ha.1, hR'.prog_all (prog'.subst σ) _⟩, fun s v hg hs hv => ⟨hv.1, hv.2.1, real n σ f R R' hR ⟨l, hR'⟩ s _ _ _ hg hs hv.2.2⟩⟩
  | wideRet _ ih =>
    refine ⟨.ret _ _, .ret _ _, ⟨_, rfl, rfl⟩, fun n σ f R R' hR hR' s k k' c hg hs hc => ?_⟩
    obtain ⟨P, hP, rfl⟩ := Calls.retProg hR
    obtain ⟨Q, hQ, rfl⟩ := Calls.retProg hR'
    intro t ht frames hf
    refine hc t ht frames (hf.weakenFrom fun u v hu ⟨a, ha, hv⟩ => ?_)
    have hu := Stage.le_trans hu ht
    obtain ⟨b, hb, move⟩ := ih n σ f P Q hP hQ a ha
    exact ⟨b, hb, move u v (hg.mono hu) (Nat.lt_of_le_of_lt hu.steps hs) hv⟩
  | @widePi Γ π A A' T T' _ _ ihA ih =>
    obtain ⟨prog, prog', ⟨⟨b, k⟩, h1, h2⟩, real⟩ := ih
    have shift {T : Term} (h : FunType .prog T) : FunType .prog (T.shift 1) := by
      unfold Term.shift; rw [rename_eq_subst]; exact h.subst _
    have ending {T : Term} {e : Bool × Nat} (h : T.ending = some e) : (T.shift 1).ending = some e := by
      unfold Term.shift; rw [rename_eq_subst]; exact ending_subst h
    refine ⟨.pi (shift prog), .pi (shift prog'), ⟨_, ending_pi (ending h1), ending_pi (ending h2)⟩, fun n σ f R R' hR hR' s k k' c hg hs hc => ?_⟩
    refine Calls.pi_intro_real (A := A'.subst σ) hR' fun P' hP' a' ha' S' hS' t ht v hv => ?_
    obtain ⟨_, ⟨l, hP⟩⟩ : ∃ P, Means (A.subst σ) P := by
      obtain ⟨l, hR⟩ := hR
      obtain ⟨P, _, hP, _⟩ := hR.pi_inv
      exact ⟨P, l, hP⟩
    obtain ⟨a, ha, move⟩ := ihA n σ f P' _ hP' ⟨l, hP⟩ a' ha'
    obtain ⟨S, hS, _, hr⟩ := Calls.pi_elim hR ⟨l, hP⟩ ha
    rw [subst_cons, shift_cons, shift_zero] at hS hS'
    refine real n σ f S S' hS hS' t _ _ _ (hg.mono ht) (Nat.lt_of_le_of_lt ht.steps hs) (hr s k c hc t ht v (hv.imp id fun hv => ⟨hv.1, fun j hj => ?_⟩))
    have hj' := Stage.upto_le (Nat.le_of_lt hj)
    exact move _ v ((hg.mono ht).mono hj') (Nat.lt_trans hj (Nat.lt_of_le_of_lt ht.steps hs)) (hv.2 j hj)
  | safeArgsDone => exact ⟨.done, fun _ _ _ _ => trivial⟩
  | safeArgsArg _ he _ iha ih => exact ⟨.arg ih.1, fun n σ f g => ⟨rfl, iha n σ f g, fun h => (he h).join f, ih.2 n σ f g⟩⟩
  | safeData h hs _ ih => exact fun n σ f g => (hdata _ _ h).safe hs n _ (ih.1.subst σ) (ih.2 n σ f g)
  | safeVar hi hs hv => exact fun n σ _ g => g _ _ hi hs hv
  | _ => trivial

end Typekernel
