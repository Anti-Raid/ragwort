import Typekernel.TrackedEval
import Typekernel.TwinLevels

/-!
# How the kernel compares: the second stage can be trusted

`compare_right` shows that each answer of `compare` is true in the model.
-/

namespace Typekernel.Core

set_option linter.unusedSectionVars false

variable [Decls]

open Term
open Typekernel.Interp (IsTele)

/-! ## Reading off types -/

section
variable {M : Module} {Γ : Ctx} {A B T : Term}

theorem Tracked.tele_ending (h : Tracked M (.tele Γ T)) : ∃ e, T.ending = some e := by
  generalize hj : Seen.tele Γ T = j at h
  induction h generalizing Γ T with
  | pi _ _ _ ih => cases hj; obtain ⟨⟨b, n⟩, h⟩ := ih rfl; exact ⟨_, ending_pi h⟩
  | ret => cases hj; exact ⟨_, rfl⟩
  | all => cases hj; exact ⟨_, rfl⟩
  | _ => cases hj

/-- What is known about the parts of a type. -/
def Parts (M : Module) (Γ : Ctx) : Term → Prop
  | .node .nullable A _ | .node .boxOf A _ => Tracked M (.type Γ A)
  | .node .resumption R B => Tracked M (.type Γ R) ∧ Tracked M (.type Γ B)
  | .node .effect Q F => Tracked M (.type Γ Q) ∧ Tracked M (.term Γ F (pi .many Q (ret .total type0)))
  | .node .eq A (.node .sides a b) => Tracked M (.type Γ A) ∧ Tracked M (.term Γ a A) ∧ Tracked M (.term Γ b A)
  | .bind .such A t => Tracked M (.type Γ A) ∧ Tracked M (.term (plain .many A :: Γ) t (base .bool))
  | _ => True

theorem Tracked.parts (h : Tracked M (.term Γ T A)) : Parts M Γ T := by
  generalize hj : Seen.term Γ T A = j at h
  induction h generalizing A with
  | conv _ _ ih => cases hj; exact ih rfl
  | var | atom | app | field => cases hj; exact trivial
  | fn h => cases hj; cases h <;> exact trivial
  | written h => cases hj; unfold Core.written at h; split at h <;> first | exact trivial | cases h
  | other h =>
    cases hj
    unfold Parts
    split <;> first | exact trivial | cases h
  | function h => cases hj; cases h <;> exact trivial
  | nullable h | boxOf h => cases hj; exact h
  | resumption h1 h2 | effect h1 h2 | such h1 h2 => cases hj; exact ⟨h1, h2⟩
  | eq h1 h2 h3 => cases hj; exact ⟨h1, h2, h3⟩
  | _ => cases hj

theorem Tracked.tele_of (h : Tracked M (.term Γ T A)) {e : Bool × Nat} (he : T.ending = some e) : Tracked M (.tele Γ T) := by
  have form : (∃ π A S, T = Term.pi π A S) ∨ (∃ ε B r, T = Term.node (.ret ε) B r) ∨ ∃ B r, T = Term.node .all B r := by
    unfold Term.ending at he
    split at he
    · exact .inl ⟨_, _, _, rfl⟩
    · exact .inr (.inl ⟨_, _, _, rfl⟩)
    · exact .inr (.inr ⟨_, _, rfl⟩)
    · cases he
  generalize hj : Seen.term Γ T A = j at h
  induction h generalizing A with
  | conv _ _ ih => cases hj; exact ih rfl
  | function h => cases hj; exact h
  | fn h => cases hj; rcases form with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases h
  | written h | other h => cases hj; rcases form with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases h
  | var | atom | app | field | nullable | boxOf | resumption | effect | eq | such => cases hj; rcases form with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  | _ => cases hj

theorem Tracked.type_inv (h : Tracked M (.type Γ A)) : ∃ s, Tracked M (.term Γ A (Term.sort s)) := by cases h; exact ⟨_, ‹_›⟩

/-- `A` and `B` are twins at a level that does not depend on the values of the variables. -/
def TwinsIn (Γ : Ctx) (A B : Term) : Prop := ∃ l, ∀ σ τ, Suits Γ σ τ → TwinAt l (.type (A.subst σ) (B.subst τ))

theorem TwinsIn.same (h : TwinsIn Γ A B) : SameIn Γ A B := fun σ τ f => ⟨_, h.choose_spec σ τ f⟩

theorem TwinsIn.of_sort {s : Level} (h : EqualIn Γ A B (Term.sort s)) : TwinsIn Γ A B := ⟨s.number, fun σ τ f => (h σ τ f).sort.choose_spec.2.2.2⟩

theorem TwinsIn.equal {A' B' : Term} (h : TwinsIn Γ A B) (a : Equal Γ A A') (b : Equal Γ B B') : TwinsIn Γ A' B' :=
  let ⟨l, h⟩ := h; ⟨l, fun σ τ f => (h σ τ f).join (a.join f.fits.fills) (b.join f.fits.fills')⟩

theorem Tracked.twins (h : Tracked M (.type Γ A)) : TwinsIn Γ A A := let ⟨_, h⟩ := h.type_inv; .of_sort h.equal

/-- Twins that are both types of a sort are equal types of that sort. -/
theorem TwinsIn.at_sort {s : Level} (h : TwinsIn Γ A B) (hA : EqualIn Γ A A (Term.sort s)) (hB : EqualIn Γ B B (Term.sort s)) : EqualIn Γ A B (Term.sort s) := by
  obtain ⟨l, h⟩ := h
  intro σ τ f
  obtain ⟨P, p1, _, extra, _⟩ := (hA σ τ f).sort
  obtain ⟨_, _, _, _, twinA⟩ := (hA σ σ f.left).sort
  obtain ⟨Q, q1, _, _, twinB⟩ := (hB τ τ f.right).sort
  have h := h σ τ f
  obtain ⟨R, r1, r2⟩ := h.means
  cases At.same_meaning p1 r1
  cases At.same_meaning q1 r2
  exact SameType.related ⟨_, p1, q1, extra, TwinAt.lower twinA twinB h⟩
end

/-! ## Arguments and calls -/

section
variable {M : Module} {Γ : Ctx} {A B T S f g as bs : Term}

/-- Equal functions, called with equal arguments, give equal results. `args` is about the type of the first function. -/
def Applied (Γ : Ctx) (as bs T B : Term) : Prop := ∀ σ τ, Suits Γ σ τ → ∀ R, Calls (T.subst σ) R → ∀ k k', R k k' →
  ∃ P, Means (B.subst σ) P ∧ P (k (as.subst σ)) (k' (bs.subst τ))

theorem Applied.call (h : Applied Γ as bs T B) (he : IsTele T) (hf : EqualIn Γ f g T) (sB : SameIn Γ B B) :
    EqualIn Γ (app f as) (app g bs) B := by
  intro σ τ u
  obtain ⟨P, h1, _, h3⟩ := hf σ τ u
  obtain ⟨_, R, hR, rfl⟩ := h1.head (isTele_subst he σ)
  obtain ⟨Q, h4, h5⟩ := h σ τ u R hR _ _ (flat_iff.mp h3).2
  obtain ⟨Q', h6, h7⟩ := (sB σ τ u).means
  cases h4.unique h6
  exact ⟨Q, h6, h7, h5⟩

theorem Applied.none (g : Gives S B) : Applied Γ done done S B := by
  intro σ τ _ R hR k k' hk
  cases g with
  | ret =>
    obtain ⟨l, hR⟩ := hR
    obtain ⟨P, hP, rfl⟩ := Interp.retTotal_inv (B := B.subst σ) hR
    exact ⟨P, ⟨l, hP⟩, hk⟩
  | all =>
    obtain ⟨l, hR⟩ := hR
    obtain ⟨P, hP, rfl⟩ := Interp.all_inv (B := B.subst σ) hR
    exact ⟨P, ⟨l, hP⟩, hk⟩

theorem Applied.next {π : Count} {a b : Term} (h : EqualIn Γ a b A) (hs : Applied Γ as bs (T.inst a) B) : Applied Γ (arg π a as) (arg π b bs) (pi π A T) B := by
  intro σ τ f R hR k k' hk
  obtain ⟨P, hP, hT, _, elim⟩ := Calls.pi (A := A.subst σ) (T := T.subst (liftSubst σ)) hR
  obtain ⟨Q, h1, _, h3⟩ := h σ τ f
  cases hP.unique h1
  obtain ⟨R', hR'⟩ := hT _ (hP.good.left h3)
  have hk := elim _ _ hk _ _ R' h3 hR'
  rw [← inst_subst] at hR'
  exact hs σ τ f R' hR' _ _ hk

/-- The arguments of a tracked call. -/
theorem Tracked.applied (h : Tracked M (.args Γ as T S)) (g : Gives S B) : Applied Γ as as T B := by
  generalize hj : Seen.args Γ as T S = j at h
  induction h generalizing as T with
  | done => cases hj; exact .none g
  | arg ha _ _ ih => cases hj; exact .next ha.equal (ih rfl)
  | _ => cases hj

theorem Tracked.isArgs (h : Tracked M (.args Γ as T S)) : IsArgs as := by
  generalize hj : Seen.args Γ as T S = j at h
  induction h generalizing as T with
  | done => cases hj; exact .done
  | arg _ _ _ ih => cases hj; exact .arg (ih rfl)
  | _ => cases hj

/-- One more argument at the end. -/
theorem Tracked.snoc {π : Count} {a : Term} (h : Tracked M (.args Γ as T (Term.pi π A S))) (ha : Tracked M (.term Γ a A)) : Tracked M (.args Γ (Term.snoc π a as) T (S.inst a)) := by
  generalize hj : Seen.args Γ as T (Term.pi π A S) = j at h
  induction h generalizing as T with
  | done => cases hj; exact .arg ha .done
  | arg hb _ _ ih => cases hj; exact .arg hb (ih rfl)
  | _ => cases hj

theorem Tracked.weaken_args (h : Tracked M (.args Γ as T S)) (e : Entry) : Tracked M (.args (e :: Γ) (as.shift 1) (T.shift 1) (S.shift 1)) := by
  rw [shift_eq_subst, shift_eq_subst, shift_eq_subst]
  exact h.moved (K := Renames) Renames.lift Renames.moves _ _ (weakens e)

/-- A function type below its first parameter, seen with that parameter as a variable. -/
theorem inst_new (T : Term) : (T.rename (liftName (· + 1))).inst (var 0) = T := by
  simp only [Term.inst, subst_rename]
  rw [show (fun i => Term.single (var 0) (liftName (· + 1) i)) = var from by funext i; cases i <;> rfl]
  exact subst_var T

theorem CallsIn.under {π : Count} (h : CallsIn Γ (pi π A T) (pi π A T)) : CallsIn (plain π A :: Γ) T T := by
  intro σ τ f
  obtain ⟨P, h1, _, h3, _⟩ := f.head
  have := (h _ _ f.tail).pi.2 P _ _ h1 h3
  rw [subst_cons, subst_cons, ← split_env, ← split_env] at this
  exact this
end

/-! ## Structs -/

section
variable {M : Module} {Γ : Ctx} {A T v a b ps : Term} {i d : Nat} {D : Data} {C : Ctor}

theorem twin_fields {l d : Nat} {D : Data} (hD : Decls.data d = some D) {ps qs : Term} (hp : IsArgs ps) (hq : IsArgs qs)
    (h : TwinAt l (.type (dataType d ps) (dataType d qs))) {c : Nat} {C : Ctor} (hC : D.ctors[c]? = some C) : TwinAt l (.fields (C.fieldsFor ps) (C.fieldsFor qs)) := by
  obtain ⟨_, k, V, V', j, j', i⟩ := h.look
  cases (HasKind.data _ _).join (i.kinds (univ_good _)).1 j
  cases i with
  | data hD' h1 h2 _ hf =>
    rw [hD] at hD'
    cases hD'
    exact (hf c C hC).joinFields (j.data_inv.2.symm.fieldsFor h1 hp C) (j'.data_inv.2.symm.fieldsFor h2 hq C)

/-- `v` and `w` have equal fields from field `i` on, at the types in `T`, which are the same as those in `T'`. -/
def FieldsIn (Γ : Ctx) (v w : Term) (i : Nat) (T T' : Term) : Prop := ∀ σ τ, Suits Γ σ τ →
  (∃ l R fs gs, At l (T.subst σ) (.fields R) ∧ R fs gs ∧ Has (v.subst σ) i fs ∧ Has (w.subst τ) i gs) ∧ ∃ l, TwinAt l (.fields (T.subst σ) (T'.subst τ))

theorem DataFacts.fields_of {w ps' T' : Term} (facts : DataFacts d D) (hC : D.ctors = [C]) (frozen : D.frozen = true) (hT : ps.applyType C.ty = some T)
    (hT' : ps'.applyType C.ty = some T') (h : EqualIn Γ v w (dataType d ps)) (s : SameIn Γ (dataType d ps) (dataType d ps')) : FieldsIn Γ v w ps.argCount T T' := by
  have h0 : D.ctors[0]? = some C := by rw [hC]; rfl
  have cf := facts.ctors 0 C h0
  obtain ⟨hps, ht, same⟩ := cf.fields hT
  obtain ⟨hps', ht', same'⟩ := cf.fields hT'
  have cells (n : Nat) : Frozen (C.cells.drop n) := (frozen_cells frozen h0).drop _
  have pis : C.ty.pis = ps.argCount + T.pis := by
    obtain ⟨happ, rfl⟩ := applyType_eq (τ := var) cf.telescope (by rw [cf.closed.subst_eq]; exact hT)
    rw [happ.pis, pis_subst (cf.telescope.peel _)]
  intro σ τ f
  refine ⟨?_, ?_⟩
  · obtain ⟨P, hP, _, n, hv⟩ := h σ τ f
    obtain ⟨l, R, _, hR, mem⟩ := data_value facts.declared (hps.subst σ) hP
    have hR := hR 0 C h0
    rw [same, mark_frozen (ht.subst σ) (cells _)] at hR
    obtain ⟨c, C', qs, qs', fs, gs, m, _, hC', h1, h1', h2, h2', j, j', hr⟩ := (mem _ _ _).mp hv
    obtain ⟨rfl, rfl⟩ := only_ctor hC hC'
    rw [argCount_subst hps] at h2 h2'
    have good := hR.exact (univ_good _)
    have read {x qs fs gs : Term} {m : Nat} (h1 : IsArgs qs) (h2 : qs.argCount = ps.argCount) (j : Join x (app (atom (.ctor d 0 C'.cells)) (append qs fs)))
        (hr : (R 0).sized m fs gs) : Has x ps.argCount fs := by
      intro k y hy
      have hk := fields_length ht hR ⟨_, hr⟩ k y hy
      rw [← h2]
      refine read_field h1 j hy ?_
      have inside : qs.argCount + k < C'.cells.length := by rw [cf.length, pis, h2]; omega
      rw [List.getElem?_eq_getElem inside]
      exact congrArg some (frozen_cells frozen h0 _ _ (List.getElem?_eq_getElem inside))
    exact ⟨l, R 0, fs, gs, hR, ⟨m, hr⟩, read h1 h2 j hr, read h1' h2' j' (good.1 hr)⟩
  · obtain ⟨l, twin⟩ := s σ τ f
    have := twin_fields facts.declared (hps.subst σ) (hps'.subst τ) twin h0
    rw [same, same', mark_frozen (ht.subst σ) (cells _), mark_frozen (ht'.subst τ) (cells _)] at this
    exact ⟨l, this⟩

theorem fields_pi {π ρ : Count} {A A' T T' : Term} {l : Nat} (h : TwinAt l (.fields (pi π A T) (pi ρ A' T'))) :
    TwinAt l (.type A A') ∧ ∀ P a b, Means A P → P a b → TwinAt l (.fields (T.inst a) (T'.inst b)) := by
  obtain ⟨V, V', j, j', i⟩ := h.look
  cases i with
  | ret => exact absurd j Join.pi_ret
  | cell => cases j.bind_inv.1
  | pi hA hT =>
    obtain ⟨rfl, a, u⟩ := j.pi_inv
    obtain ⟨_, a', u'⟩ := j'.pi_inv
    have hA := hA.join (univ_good _) a.symm a'.symm
    refine ⟨hA, fun P x y hP hxy => ?_⟩
    obtain ⟨Q, hQ, _⟩ := hA.means
    cases hP.unique ⟨l, hQ⟩
    exact (hT P x y (hQ.join (univ_good _) a) hxy).joinFields (u.symm.inst x) (u'.symm.inst y)

theorem FieldsIn.first {π ρ : Count} {w A' T' : Term} (h : FieldsIn Γ v w i (pi π A T) (pi ρ A' T')) : EqualIn Γ (field i v) (field i w) A ∧ SameIn Γ A A' := by
  have s : SameIn Γ A A' := by
    intro σ τ f
    obtain ⟨_, m, twin⟩ := h σ τ f
    exact ⟨m, (fields_pi (A := A.subst σ) (A' := A'.subst τ) twin).1⟩
  refine ⟨fun σ τ f => ?_, s⟩
  obtain ⟨⟨l, R, fs, gs, hR, hr, h1, h2⟩, _⟩ := h σ τ f
  obtain ⟨P, F, hP, _, _, _, _, rfl⟩ := Interp.fieldsPi_inv (A := A.subst σ) hR
  obtain ⟨x, y, _, _, _, rfl, rfl, hxy, _⟩ := consRel_iff.mp hr
  obtain ⟨Q, q1, q2⟩ := (s.left σ τ f).means
  cases Means.unique ⟨l, hP⟩ q1
  exact ⟨P, q1, q2, q1.good.join hxy h1.first.symm h2.first.symm⟩

/-- The types of the later fields mention the field `i`. They may be seen with any terms that are equal to it. -/
theorem FieldsIn.rest {π ρ : Count} {w A' T' x y : Term} (h : FieldsIn Γ v w i (pi π A T) (pi ρ A' T')) (e : EqualIn Γ x (field i v) A) (e' : EqualIn Γ x y A) :
    FieldsIn Γ v w (i + 1) (T.inst x) (T'.inst y) := by
  intro σ τ f
  obtain ⟨P1, h1, _, h3⟩ := e σ σ f.left
  obtain ⟨P2, h1', _, h3'⟩ := e' σ τ f
  cases h1.unique h1'
  obtain ⟨⟨l, R, fs, gs, hR, hr, h4, h5⟩, m, twin⟩ := h σ τ f
  obtain ⟨P, F, hP, _, _, moves, hT, rfl⟩ := Interp.fieldsPi_inv (A := A.subst σ) hR
  obtain ⟨y', z, more, more', R', rfl, rfl, hyz, hF, hmore⟩ := consRel_iff.mp hr
  cases Means.unique ⟨l, hP⟩ h1
  have good := h1.good
  have back : P1 y' (x.subst σ) := good.1 _ _ (good.join h3 (.refl _) h4.first)
  refine ⟨⟨l, R', more, more', ?_, hmore, h4.rest, h5.rest⟩, m, ?_⟩
  · rw [inst_subst]; exact hT _ R' (good.right back) (moves _ _ _ back hF)
  · rw [inst_subst, inst_subst]; exact (fields_pi (A := A.subst σ) (A' := A'.subst τ) twin).2 P1 _ _ h1 h3'

/-- The types that `fieldAt` finds. -/
theorem FieldsIn.at {w : Term} : ∀ {k i : Nat} {T T' A A' : Term}, FieldsIn Γ v w i T T' → fieldAt v k i T = some A → fieldAt w k i T' = some A' →
    EqualIn Γ (field (i + k) v) (field (i + k) w) A ∧ SameIn Γ A A' := by
  intro k
  induction k with
  | zero =>
    intro i T T' A A' h h1 h2
    obtain ⟨_, _, rfl⟩ := fieldAt_zero h1
    obtain ⟨_, _, rfl⟩ := fieldAt_zero h2
    exact h.first
  | succ k ih =>
    intro i T T' A A' h h1 h2
    obtain ⟨_, _, _, rfl, h1⟩ := fieldAt_succ h1
    obtain ⟨_, _, _, rfl, h2⟩ := fieldAt_succ h2
    have := ih (h.rest h.first.1.left h.first.1) h1 h2
    rwa [show i + 1 + k = i + (k + 1) by omega] at this

/-- Two data types that are the same come from one declaration, with as many arguments. -/
theorem same_data_args {d e : Nat} {ps qs : Term} (hp : IsArgs ps) (hq : IsArgs qs) (h : Same (dataType d ps) (dataType e qs)) : d = e ∧ qs.argCount = ps.argCount := by
  obtain ⟨l, h⟩ := h
  obtain ⟨_, k, V, V', j, j', i⟩ := h.look
  cases (HasKind.data _ _).join (i.kinds (univ_good _)).1 j
  cases i with
  | data hD h1 h2 count hf =>
    obtain ⟨_, j⟩ := j.data_inv
    obtain ⟨e', j'⟩ := j'.data_inv
    have c1 := Join.argCount hp h1 j
    have c2 := Join.argCount hq h2 j'
    exact ⟨e'.symm, by omega⟩

/-- Field `i` of equal structs, whose data types may be written differently. -/
theorem DataFacts.field_equal {w ps' T' A' : Term} {e : Nat} {D' : Data} {C' : Ctor} (facts : DataFacts d D) (hD : Decls.data d = some D) (hD' : Decls.data e = some D')
    (hC : D.ctors = [C]) (hC' : D'.ctors = [C']) (frozen : D.frozen = true) (hT : ps.applyType C.ty = some T) (hT' : ps'.applyType C'.ty = some T')
    (h : EqualIn Γ v w (dataType d ps)) (s : SameIn Γ (dataType d ps) (dataType e ps')) (facts' : DataFacts e D') (le : ps.argCount ≤ i)
    (at1 : fieldAt v (i - ps.argCount) ps.argCount T = some A) (at2 : fieldAt w (i - ps'.argCount) ps'.argCount T' = some A') :
    EqualIn Γ (Term.field i v) (Term.field i w) A ∧ SameIn Γ A A' := by
  have hps := ((facts.ctors 0 C (by rw [hC]; rfl)).fields hT).1
  have hps' := ((facts'.ctors 0 C' (by rw [hC']; rfl)).fields hT').1
  suffices all : ∀ σ τ, Suits Γ σ τ → EqualIn Γ (Term.field i v) (Term.field i w) A ∧ SameIn Γ A A' from
    ⟨fun σ τ f => (all σ τ f).1 σ τ f, fun σ τ f => (all σ τ f).2 σ τ f⟩
  intro σ τ f
  obtain ⟨rfl, count⟩ := same_data_args (hps.subst σ) (hps'.subst τ) (s σ τ f)
  rw [argCount_subst hps, argCount_subst hps'] at count
  rw [hD] at hD'
  cases hD'
  rw [hC] at hC'
  cases hC'
  rw [count] at at2
  have := (facts.fields_of hC frozen hT hT' h s).at at1 at2
  rwa [Nat.add_sub_cancel' le] at this

/-- The structs `a` and `b` have equal fields from field `i` on. -/
def PartsIn (Γ : Ctx) (a b : Term) (i : Nat) (T : Term) : Prop := ∀ σ τ, Suits Γ σ τ → ∀ l R, At l (T.subst σ) (.fields R) → ∀ fs gs, R fs fs → R gs gs →
  Has (a.subst σ) i fs → Has (b.subst τ) i gs → R fs gs

theorem PartsIn.next {π : Count} (h : EqualIn Γ (field i a) (field i b) A) (hs : PartsIn Γ a b (i + 1) (T.inst (field i a))) : PartsIn Γ a b i (pi π A T) := by
  intro σ τ f l R hR fs gs h1 h2 ha hb
  obtain ⟨P, F, hP, _, one, moves, hT, rfl⟩ := Interp.fieldsPi_inv (A := A.subst σ) hR
  obtain ⟨x, _, m, _, R1, rfl, e, hx, hR1, h1⟩ := consRel_iff.mp h1
  cases e
  obtain ⟨y, _, n, _, R2, rfl, e, _, hR2, h2⟩ := consRel_iff.mp h2
  cases e
  obtain ⟨Q, q1, _, q3⟩ := h σ τ f
  cases Means.unique ⟨_, hP⟩ q1
  have hxy := q1.good.join q3 ha.first hb.first
  cases one _ _ _ (moves _ _ _ hxy hR1) hR2
  have next := At.inst_join (hT x R1 hx hR1) ha.first.symm
  exact consRel_iff.mpr ⟨x, y, m, n, R1, rfl, rfl, hxy, hR1, hs σ τ f l R1 (by rw [inst_subst]; exact next) m n h1 h2 ha.rest hb.rest⟩
end

/-- A family of types, as for the answers of an effect, gives equal types for equal requests. -/
theorem family_twin {l : Nat} {Q F F' : Term} {P PQ : Meaning} (h : Means (pi .many Q (ret .total type0)) P) (hF : P F F') (hQ : At l Q (.type PQ)) {a b : Term} (hab : PQ a b) :
    TwinAt 0 (.type (answerTo F a) (answerTo F' b)) := by
  obtain ⟨R, hR, rfl⟩ := h.function_inv (b := false) (n := 1) rfl
  obtain ⟨P2, hP2, exist, _, elim⟩ := hR.pi
  cases hP2.unique ⟨_, hQ⟩
  obtain ⟨R', hR'⟩ := exist a (hP2.good.left hab)
  have h := elim _ _ (flat_iff.mp hF).2 a b R' hab hR'
  obtain ⟨S, hS, rfl⟩ := Calls.retTotal (B := type0) hR'
  exact (SameType.of hS h).choose_spec.2.2.2

/-! ## Statements -/

section
variable {Γ : Ctx} {A a b : Term}

/-- All proofs of a statement are equal. -/
theorem statement_equal (h : isStatement A = true) (ha : EqualIn Γ a a A) (hb : EqualIn Γ b b A) : EqualIn Γ a b A := by
  intro σ τ f
  obtain ⟨P, h1, h2, h3⟩ := ha σ τ f
  obtain ⟨Q, h4, _, h6⟩ := hb σ τ f
  cases h1.unique h4
  refine ⟨P, h1, h2, ?_⟩
  unfold isStatement at h
  split at h
  · obtain ⟨l, h1⟩ := h1
    rcases h1.atom_inv with ⟨_, h, _⟩ | ⟨_, rfl⟩ | ⟨_, h, _⟩
    · cases h
    · exact (flat_iff.mp h3).elim
    · cases h
  · have h1 : Means (Term.eq _ _ _) P := h1
    obtain ⟨_, _, e⟩ := h1.eq_inv
    exact e.mpr (e.mp h3)
  · have h1 : Means (partOf _ _ _ _) P := h1
    obtain ⟨_, _, _, _, e⟩ := h1.part_inv
    exact e.mpr (e.mp h3)
  · cases h
end

end Typekernel.Core
