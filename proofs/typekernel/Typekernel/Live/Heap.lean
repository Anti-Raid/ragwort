import Typekernel.Live.Model

/-!
# Running programs with typed equality: meanings and the heap

A heap is right for a stage if each address holds a value of its type, and data is right if its
fields are. These values have to be right only for fewer steps than the stage has left, so the definition does not go in circles.
-/

namespace Typekernel.Core.Live

set_option linter.unusedSectionVars false

variable [Decls]

open Term Stage
open Typekernel.Interp (IsTele)

abbrev At (l : Nat) : Term → Sense → Prop := Shown l

/-- The type `A` has the meaning `P` at run time, at some level. -/
def Means (A : Term) (P : Meaning) : Prop := ∃ l, At l A (.type P)

/-- Calls of functions of type `T` have the meaning `R` at run time, at some level. -/
def Calls (T : Term) (R : CallMeaning) : Prop := ∃ l, At l T (.call R)

theorem Means.unique {A : Term} {P Q : Meaning} : Means A P → Means A Q → P = Q := by
  rintro ⟨l, h⟩ ⟨m, h'⟩
  cases (h.mono (Nat.le_max_left l m)).unique (h'.mono (Nat.le_max_right l m)) trivial
  rfl

theorem Means.join {A B : Term} {P : Meaning} : Means A P → Join A B → Means B P := fun ⟨l, h⟩ j => ⟨l, h.join j⟩
theorem Calls.join {T T' : Term} {R : CallMeaning} : Calls T R → Join T T' → Calls T' R := fun ⟨l, h⟩ j => ⟨l, h.join j⟩

/-- Types that are the same have the same meaning. -/
theorem Means.same {A B : Term} {P : Meaning} : Means A P → Same A B → Means B P := fun ⟨l, h⟩ ⟨m, h'⟩ =>
  ⟨max l m, Shown.twin (h.mono (Nat.le_max_left l m)) (h'.mono (Nat.le_max_right l m))⟩

/-- A type that is the same as itself has a meaning. -/
theorem _root_.Typekernel.Core.Same.shown {A B : Term} (h : Same A B) : ∃ P, Means A P := by
  obtain ⟨l, h⟩ := h.left
  obtain ⟨_, h1, _⟩ := h.means
  obtain ⟨P, hP⟩ := Shown.exist h1 h
  exact ⟨P, l, hP⟩

/-- The terms of a type are the members of its relation. -/
theorem Means.mem {A : Term} {P : Meaning} : Means A P → ∀ {P' : Core.Meaning}, Core.Means A P' → ∀ a, P a ↔ P' a a := by
  rintro ⟨l, h⟩ P' ⟨m, h'⟩
  exact (h.mono (Nat.le_max_left l m)).agree (h'.mono (Nat.le_max_right l m))

theorem Means.known {A : Term} {P : Meaning} : Means A P → ∃ P', Core.Means A P' := fun ⟨l, h⟩ => let ⟨P', h'⟩ := h.known; ⟨P', l, h'⟩

theorem Means.function_inv {T : Term} {P : Meaning} {b : Bool} {n : Nat} (hb : T.ending = some (b, n)) (h : Means T P) :
    ∃ P' R, Core.Means T P' ∧ Calls T R ∧ P = .function (fun a => P' a a) n R := by
  obtain ⟨l, h⟩ := h
  obtain ⟨P', R, h', hR, hP⟩ := h.function_inv hb
  exact ⟨P', R, ⟨l, h'⟩, ⟨l, hR⟩, hP⟩

/-! ## Terms with a common result have the same values -/

theorem AnyReal.join {s : Stage} {a b : Term} {v : Value} (h : AnyReal s a v) (j : Join a b) : AnyReal s b v :=
  anyReal_iff.mpr ⟨h.agrees.join j, (anyReal_iff.mp h).2⟩

theorem baseReal_join {b : Base} {s : Stage} {a a' : Term} {v : Value} (h : baseReal b s a v) (j : Join a a') : baseReal b s a' v := by
  cases b with
  | any => exact AnyReal.join h j
  | _ => obtain ⟨hm, l, hl, hv⟩ := h; exact ⟨baseMeaning_join hm j, l, j.atom hl, hv⟩

/-- A meaning respects evaluation, and what holds at a stage holds at each later one. -/
def Respects : Sense → Prop
  | .type P => (∀ v w, P v → Join v w → P w) ∧ (∀ s a b v, P.real s a v → Join a b → P.real s b v) ∧
      ∀ a v, Lasting fun s => P.real s a v
  | .call R => (∀ s k k' c, (∀ as, Join (k as) (k' as)) → R.real s k c → R.real s k' c) ∧ ∀ k c, Lasting fun s => R.real s k c
  | .fields R => (∀ as as', R as → Steps as as' → R as') ∧ (∀ s as as' parts, R.real s as parts → Steps as as' → R.real s as' parts) ∧
      ∀ as parts, Lasting fun s => R.real s as parts

/-- The members of a relation, seen as terms of a type. -/
theorem members_join {l : Nat} {A : Term} {P : Core.Meaning} (h : Core.At l A (.type P)) (v w : Term) (hv : P v v) (j : Join v w) : P w w :=
  (h.good (univ_good _)).join hv j j

theorem At.respects {l : Nat} {A : Term} {S : Sense} (h : At l A S) : Respects S := by
  induction h with
  | step _ _ ih => exact ih
  | base b =>
    refine ⟨fun v w => baseMeaning_join, fun s a b v => baseReal_join, fun a v => ?_⟩
    cases b with
    | any => exact AnyReal.lasting a v
    | _ => exact fun _ _ h _ => h
  | silent h => exact ⟨members_join h, fun _ _ _ _ h _ => h, fun _ _ _ _ h _ => h⟩
  | effect =>
    refine ⟨fun v w ⟨n, h⟩ j => ⟨n, j.atom h⟩, fun s a b v ⟨n, Q', R', h, hv⟩ j => ⟨n, Q', R', j.atom h, hv⟩, ?_⟩
    rintro a v s t ⟨n, Q', R', h, hv, hw, j⟩ ht
    exact ⟨n, Q', R', h, hv, Stage.lookup ht hw, j⟩
  | resumption =>
    refine ⟨fun v w ⟨n, h⟩ j => ⟨n, j.atom h⟩, fun s a b v ⟨inner, used, R', B', h, hv⟩ j => ⟨inner, used, R', B', j.atom h, hv⟩, ?_⟩
    rintro a v s t ⟨inner, used, R', B', h, hv, hw, jR, jB, go⟩ ht
    exact ⟨inner, used, R', B', h, hv, Stage.lookup ht hw, jR, jB, fun u hu => go u (Stage.le_trans hu ht)⟩
  | boxOf =>
    refine ⟨fun v w ⟨n, h⟩ j => ⟨n, j.atom h⟩, fun s a b v ⟨n, A', h, hv⟩ j => ⟨n, A', j.atom h, hv⟩, ?_⟩
    rintro a v s t ⟨n, A', h, hv, hw, j⟩ ht
    exact ⟨n, A', h, hv, Stage.lookup ht hw, j⟩
  | @such A test P _ ih =>
    have move {a b : Term} (j : Join a b) : Join (test.inst b) (test.inst a) := (join_inst test j).symm
    exact ⟨fun v w ⟨h, t⟩ j => ⟨ih.1 v w h j, (move j).trans t⟩, fun s a b v ⟨⟨h, t⟩, hv⟩ j => ⟨⟨ih.1 a b h j, (move j).trans t⟩, ih.2.1 _ _ _ _ hv j⟩,
      fun a v s t ⟨h, hv⟩ ht => ⟨h, ih.2.2 _ _ _ _ hv ht⟩⟩
  | nullable _ ih =>
    refine ⟨?_, ?_, ?_⟩
    · rintro v w (h | h) j
      · exact .inl (j.atom h)
      · exact .inr (ih.1 v w h j)
    · rintro n a b v (⟨h, hv⟩ | ⟨h, hv⟩) j
      · exact .inl ⟨j.atom h, hv⟩
      · exact .inr ⟨ih.1 _ _ h j, ih.2.1 _ _ _ _ hv j⟩
    · rintro a v s t (h | ⟨h, hv⟩) ht
      · exact .inl h
      · exact .inr ⟨h, ih.2.2 _ _ _ _ hv ht⟩
  | function _ h _ ih =>
    refine ⟨members_join h, ?_, ?_⟩
    · rintro n a b v ⟨ha, hk, hR⟩ j
      exact ⟨ha.join j, hk, ih.1 _ _ _ _ (fun as => j.node (.refl as)) hR⟩
    · rintro a v s t ⟨ha, hk, hR⟩ ht
      exact ⟨ha, hk, ih.2 _ _ _ _ hR ht⟩
  | retProg _ _ => exact ⟨fun _ _ _ _ _ h => h, fun _ _ _ _ h ht u hu => h u (Stage.le_trans hu ht)⟩
  | retTotal _ ih | all _ ih =>
    refine ⟨fun s k k' c j h t ht frames hf => ?_, fun _ _ _ _ h ht u hu => h u (Stage.le_trans hu ht)⟩
    exact h t ht frames (hf.weaken fun u v hv => ih.2.1 _ _ _ _ hv (j done))
  | pi _ _ _ _ ihT =>
    refine ⟨?_, fun _ _ _ _ h ht a R ha hR u hu => h a R ha hR u (Stage.le_trans hu ht)⟩
    exact fun s k k' c j h a R ha hR t ht v hv => (ihT a R ha hR).1 _ _ _ _ (fun as => j (arg _ a as)) (h a R ha hR t ht v hv)
  | data h =>
    refine ⟨members_join h, ?_, ?_⟩
    · rintro s a b v ⟨qs, rs, D, c, C, fs, parts, same, hq, hr, count, hD, hC, ha, hv, right⟩ j
      exact ⟨qs, rs, D, c, C, fs, parts, same, hq, hr, count, hD, hC, j.symm.trans ha, hv, right⟩
    · rintro a v s t ⟨qs, rs, D, c, C, fs, parts, same, hq, hr, count, hD, hC, ha, hv, right⟩ ht
      exact ⟨qs, rs, D, c, C, fs, parts, same, hq, hr, count, hD, hC, ha, hv, fun u hu => right u (Stage.le_trans hu ht)⟩
  | fieldsEnd =>
    refine ⟨?_, ?_, fun _ _ _ _ h _ => h⟩
    · rintro as as' rfl h
      exact h.atom_inv
    · rintro s as as' parts ⟨rfl, hv⟩ h
      exact ⟨h.atom_inv, hv⟩
  | @fieldsPi π A T P F _ hF hT ihA ihT =>
    -- The later types mention a field only up to evaluation.
    have same {a a' : Term} {R : FieldMeaning} (ha : P a) (ha' : P a') (hR : F a R) (h : Steps a a') : F a' R := by
      obtain ⟨R', hR'⟩ := hF a' ha'
      cases (Shown.join (hT a R ha hR) ⟨_, Steps.inst_arg T h, .refl _⟩).unique (hT a' R' ha' hR') trivial
      exact hR'
    refine ⟨?_, ?_, ?_⟩
    · rintro as as' ⟨a, rest, R, rfl, ha, hR, hr⟩ h
      obtain ⟨a', rest', rfl, h1, h2⟩ := Steps.node_inv rfl h
      have ha' := ihA.1 _ _ ha ⟨a', h1, .refl _⟩
      exact ⟨a', rest', R, rfl, ha', same ha ha' hR h1, (ihT a R ha hR).1 _ _ hr h2⟩
    · rintro s as as' parts ⟨a, rest, R, v, more, rfl, ha, hR, hp, hv, hr⟩ h
      obtain ⟨a', rest', rfl, h1, h2⟩ := Steps.node_inv rfl h
      have j : Join a a' := ⟨a', h1, .refl _⟩
      have ha' := ihA.1 _ _ ha j
      exact ⟨a', rest', R, v, more, rfl, ha', same ha ha' hR h1, hp, hv.imp id fun hv => ⟨hv.1, ihA.2.1 _ _ _ _ hv.2 j⟩,
        (ihT a R ha hR).2.1 _ _ _ _ hr h2⟩
    · rintro as parts s t ⟨a, rest, R, v, more, e, ha, hR, hp, hv, hr⟩ ht
      exact ⟨a, rest, R, v, more, e, ha, hR, hp, hv.imp id fun hv => ⟨hv.1, ihA.2.2 _ _ _ _ hv.2 ht⟩, (ihT a R ha hR).2.2 _ _ _ _ hr ht⟩
  | fieldsCell _ _ _ ihT =>
    have ih := ihT hole
    have move {a a' : Term} {n : Nat} (ha : Steps a (address n)) (h : Steps a a') : Steps a' (address n) := Join.atom ⟨a', h, .refl _⟩ ha
    refine ⟨?_, ?_, ?_⟩
    · rintro as as' ⟨a, rest, rfl, ⟨n, ha⟩, hr⟩ h
      obtain ⟨a', rest', rfl, h1, h2⟩ := Steps.node_inv rfl h
      exact ⟨a', rest', rfl, ⟨n, move ha h1⟩, ih.1 _ _ hr h2⟩
    · rintro s as as' parts ⟨a, rest, n, B, more, rfl, ha, hw, j, hp, hr⟩ h
      obtain ⟨a', rest', rfl, h1, h2⟩ := Steps.node_inv rfl h
      exact ⟨a', rest', n, B, more, rfl, move ha h1, hw, j, hp, ih.2.1 _ _ _ _ hr h2⟩
    · rintro as parts s t ⟨a, rest, n, B, more, e, ha, hw, j, hp, hr⟩ ht
      exact ⟨a, rest, n, B, more, e, ha, Stage.lookup ht hw, j, hp, ih.2.2 _ _ _ _ hr ht⟩

theorem Means.good {A : Term} {P : Meaning} : Means A P → Respects (.type P) := fun ⟨_, h⟩ => At.respects h
theorem Calls.good {T : Term} {R : CallMeaning} : Calls T R → Respects (.call R) := fun ⟨_, h⟩ => At.respects h

/-- Values look like the terms that they stand for. -/
theorem Means.agrees {A : Term} {P : Meaning} (h : Means A P) {s : Stage} {a : Term} {v : Value} (hv : P.real s a v) : Agrees a v := by
  obtain ⟨l, h⟩ := h
  generalize hS : Sense.type P = S at h
  induction h generalizing P with
  | step _ _ ih => exact ih hv hS
  | base b =>
    cases hS
    cases b with
    | any => exact AnyReal.agrees hv
    | _ => obtain ⟨_, l, hl, rfl⟩ := hv; exact ⟨_, _, hl, rfl, rfl⟩
  | nullable _ ih =>
    cases hS
    rcases hv with ⟨h, rfl⟩ | ⟨_, hv⟩
    · exact ⟨_, _, h, rfl, rfl⟩
    · exact ih hv rfl
  | such _ ih => cases hS; exact ih hv.2 rfl
  | function => cases hS; exact hv.1
  | boxOf => cases hS; obtain ⟨_, _, h, rfl, _⟩ := hv; exact ⟨_, _, h, rfl, rfl⟩
  | effect => cases hS; obtain ⟨_, _, _, h, rfl, _⟩ := hv; exact ⟨_, _, h, rfl, rfl⟩
  | resumption => cases hS; obtain ⟨_, _, _, _, h, rfl, _⟩ := hv; exact ⟨_, _, h, rfl, rfl⟩
  | silent => cases hS; exact hv.elim
  | retProg | retTotal | all | pi | fieldsEnd | fieldsPi | fieldsCell => cases hS
  | data =>
    cases hS
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, h1, h2⟩, rfl, _⟩ := hv
    obtain ⟨_, rfl, _⟩ := h2.ctor_inv
    exact ⟨_, _, h1, rfl, rfl⟩

/-! ## The heap -/

/-- As soon as one step is taken, `v` stands for some term of type `A`. -/
def Holds (s : Stage) (A : Term) (v : Value) : Prop := ∃ P x, Means A P ∧ P x ∧ s.Later fun u => P.real u x v

/-- As soon as one step is taken, `v` stands for the term `a` of type `A`. -/
def Stands (s : Stage) (A a : Term) (v : Value) : Prop := ∃ P, Means A P ∧ P a ∧ s.Later fun u => P.real u a v

/-- What an address may hold. -/
def _root_.Typekernel.Slot.MayHold (slot : Slot) (s : Stage) (v : Value) : Prop := slot.allows v ∨ Holds s slot.type v

def ClaimStep (H : Nat → World → Claim → Prop) (n : Nat) (W : World) : Claim → Prop
  | .heap h => h.length = W.length ∧ ∀ (a : Nat) slot, W[a]? = some slot → ∃ v, h[a]? = some v ∧ slot.MayHold ⟨H, W, n⟩ v
  -- No value tells what its parameters are, so they are `Any` here.
  | .data d v => ∀ D qs, Decls.data d = some D → anyArgs D.ty D.covariant D.exact = some qs → ∀ l P, At l (dataType d qs) (.type P) →
      ∃ c C R fs parts, D.ctors[c]? = some C ∧ At l (C.fieldsFor qs) (.fields R) ∧ R fs ∧
      v = .data d c (List.replicate qs.argCount .hole ++ parts) ∧ Later ⟨H, W, n⟩ fun u => R.real u fs parts
  | .fields d c ps fs parts => ∃ D C l R, Decls.data d = some D ∧ D.ctors[c]? = some C ∧ At l (C.fieldsFor ps) (.fields R) ∧ R fs ∧
      Later ⟨H, W, n⟩ fun u => R.real u fs parts
  | .value A v => Holds ⟨H, W, n⟩ A v
  | .stands A a v => Stands ⟨H, W, n⟩ A a v

def Right (n : Nat) (W : World) (claim : Claim) : Prop := ClaimStep (fun m W claim => ∃ _ : m < n, Right m W claim) n W claim
termination_by n

theorem Holds.of_le {s t : Stage} {A : Term} {v : Value} (h : Holds s A v) (hle : ∀ k, k < t.steps → t.upto k ≤ s.upto k)
    (hs : t.steps ≤ s.steps) : Holds t A v := by
  obtain ⟨P, x, hP, hx, hv⟩ := h
  exact ⟨P, x, hP, hx, fun k hk => hP.good.2.2 _ _ _ _ (hv k (Nat.lt_of_lt_of_le hk hs)) (hle k hk)⟩

theorem Stands.of_le {s t : Stage} {A a : Term} {v : Value} (h : Stands s A a v) (hle : ∀ k, k < t.steps → t.upto k ≤ s.upto k)
    (hs : t.steps ≤ s.steps) : Stands t A a v := by
  obtain ⟨P, hP, ha, hv⟩ := h
  exact ⟨P, hP, ha, fun k hk => hP.good.2.2 _ _ _ _ (hv k (Nat.lt_of_lt_of_le hk hs)) (hle k hk)⟩

theorem _root_.Typekernel.Slot.MayHold.of_le {slot : Slot} {s t : Stage} {v : Value} (h : slot.MayHold s v) (hle : ∀ k, k < t.steps → t.upto k ≤ s.upto k)
    (hs : t.steps ≤ s.steps) : slot.MayHold t v := h.imp id fun h => h.of_le hle hs

theorem _root_.Typekernel.Slot.MayHold.mono {slot : Slot} {s t : Stage} {v : Value} (h : slot.MayHold s v) (ht : t ≤ s) : slot.MayHold t v :=
  h.of_le (fun _ hk => upto_mono ht (Nat.le_of_lt hk)) ht.steps

theorem claimStep_congr {H H' : Nat → World → Claim → Prop} {n : Nat} {W : World} {claim : Claim}
    (same : ∀ m, m < n → ∀ W claim, H m W claim ↔ H' m W claim) : ClaimStep H n W claim ↔ ClaimStep H' n W claim := by
  have go {H H' : Nat → World → Claim → Prop} (same : ∀ m, m < n → ∀ W claim, H m W claim ↔ H' m W claim) (hh : ClaimStep H n W claim) :
      ClaimStep H' n W claim := by
    have earlier (k : Nat) (hk : k < n) : (⟨H', W, k⟩ : Stage) ≤ ⟨H, W, k⟩ :=
      ⟨⟨[], by simp⟩, Nat.le_refl k, fun m hm W claim => (same m (Nat.lt_of_le_of_lt hm hk) W claim).symm⟩
    cases claim with
    | heap h =>
      refine ⟨hh.1, fun a slot ha => ?_⟩
      obtain ⟨v, hv, content⟩ := hh.2 a slot ha
      exact ⟨v, hv, content.of_le earlier (Nat.le_refl n)⟩
    | data d v =>
      intro D qs hD hq l P hP
      obtain ⟨c, C, R, fs, parts, hC, hR, hfs, hv, later⟩ := hh D qs hD hq l P hP
      exact ⟨c, C, R, fs, parts, hC, hR, hfs, hv, fun k hk => hR.respects.2.2 fs parts _ _ (later k hk) (earlier k hk)⟩
    | fields d c ps fs parts =>
      obtain ⟨D, C, l, R, hD, hC, hR, hfs, later⟩ := hh
      exact ⟨D, C, l, R, hD, hC, hR, hfs, fun k hk => hR.respects.2.2 fs parts _ _ (later k hk) (earlier k hk)⟩
    | value A v => exact Holds.of_le hh earlier (Nat.le_refl n)
    | stands A a v => exact Stands.of_le hh earlier (Nat.le_refl n)
  exact ⟨go same, go fun m hm W claim => (same m hm W claim).symm⟩

theorem right_iff {n : Nat} {W : World} {claim : Claim} : Right n W claim ↔ ClaimStep Right n W claim := by
  rw [Right]
  exact claimStep_congr fun m hm W claim => ⟨fun ⟨_, h⟩ => h, fun h => ⟨hm, h⟩⟩

/-- The stage means the real definition of what is right. -/
def _root_.Typekernel.Stage.Genuine (s : Stage) : Prop := ∀ m, m ≤ s.steps → ∀ W claim, s.right m W claim ↔ Right m W claim

theorem _root_.Typekernel.Stage.Genuine.mono {s t : Stage} (h : s.Genuine) (ht : t ≤ s) : t.Genuine :=
  fun m hm W claim => (ht.right m hm W claim).trans (h m (Nat.le_trans hm ht.steps) W claim)

theorem _root_.Typekernel.Stage.Genuine.claim {s : Stage} (h : s.Genuine) {claim : Claim} : s.right s.steps s.world claim ↔ ClaimStep s.right s.steps s.world claim :=
  ((h s.steps (Nat.le_refl _) _ _).trans right_iff).trans
    (claimStep_congr fun m hm W claim => (h m (Nat.le_of_lt hm) W claim).symm)

theorem _root_.Typekernel.Stage.Genuine.fine {s : Stage} (h : s.Genuine) {heap : List Value} : s.Fine heap ↔ ClaimStep s.right s.steps s.world (.heap heap) := h.claim

theorem _root_.Typekernel.Stage.Genuine.value {s : Stage} (h : s.Genuine) {A : Term} {v : Value} : s.right s.steps s.world (.value A v) ↔ Holds s A v := h.claim

theorem _root_.Typekernel.Stage.Genuine.stands {s : Stage} (h : s.Genuine) {A a : Term} {v : Value} : s.right s.steps s.world (.stands A a v) ↔ Stands s A a v := h.claim

/-- An answer has the type of the effect's answers. -/
theorem _root_.Typekernel.Stage.Genuine.answer {s w : Stage} (h : s.Genuine) (hw : w ≤ s) (hs : w.steps < s.steps) {R : Term} {v : Value} (hv : s.Answers R w v) {P : Meaning}
    (hP : Means R P) : ∃ a, P a ∧ P.real w a v := by
  obtain ⟨P', a, hP', ha, later⟩ := right_iff.mp ((h (w.steps + 1) hs _ _).mp hv)
  cases hP.unique hP'
  exact ⟨a, ha, hP.good.2.2 a v _ _ (later w.steps (Nat.lt_succ_self _)) ⟨⟨[], by simp [upto]⟩, Nat.le_refl _, h.mono hw⟩⟩

theorem _root_.Typekernel.Stage.Genuine.answers {s t : Stage} (h : s.Genuine) (ht : t ≤ s) {R : Term} {v : Value} (hv : Holds t R v) :
    t.Later fun w => s.Answers R w v := by
  intro k hk
  have := ht.steps
  refine (h (k + 1) (by omega) _ _).mpr (right_iff.mpr (hv.of_le (fun j hj => ?_) hk))
  have hj : j < k + 1 := hj
  exact ⟨⟨[], by simp [upto]⟩, Nat.le_refl _, fun m hm W claim => ((h.mono ht) m (by simp only [upto] at hm; omega) W claim).symm⟩

/-- A right heap stays right when steps pass. -/
theorem _root_.Typekernel.Stage.Genuine.pass {s : Stage} (h : s.Genuine) {heap : List Value} (hh : s.Fine heap) {k : Nat} (hk : k ≤ s.steps) : (s.upto k).Fine heap := by
  have hle := upto_le hk
  rw [(h.mono hle).fine]
  rw [h.fine] at hh
  refine ⟨hh.1, fun a slot ha => ?_⟩
  obtain ⟨v, hv, content⟩ := hh.2 a slot ha
  exact ⟨v, hv, content.mono hle⟩

theorem _root_.Typekernel.Stage.Genuine.length {s : Stage} (h : s.Genuine) {heap : List Value} (hh : s.Fine heap) : heap.length = s.world.length := (h.fine.mp hh).1

theorem _root_.Typekernel.Stage.Genuine.new {s : Stage} (h : s.Genuine) {heap : List Value} (hh : s.Fine heap) (slot : Slot) :
    (s.grow slot).world[heap.length]? = some slot := by
  rw [h.length hh]
  simp [grow]

theorem _root_.Typekernel.Stage.Genuine.read {s : Stage} (h : s.Genuine) {heap : List Value} (hh : s.Fine heap) {a : Nat} {slot : Slot} (ha : s.world[a]? = some slot) :
    ∃ v, heap[a]? = some v ∧ slot.MayHold s v := (h.fine.mp hh).2 a slot ha

/-- A write to a known address does not go wrong. -/
theorem _root_.Typekernel.Stage.Genuine.put {s : Stage} (h : s.Genuine) {c : Control} {frames : List Frame} {heap : List Value} (hh : s.Fine heap) {a : Nat} {slot : Slot}
    (ha : s.world[a]? = some slot) (v : Value) (control : Control) : State.put ⟨c, frames, heap⟩ a v control = .next ⟨control, frames, heap.set a v⟩ := by
  obtain ⟨_, hw, _⟩ := h.read hh ha
  exact ite_eq_left (List.getElem?_eq_some_iff.mp hw).1

theorem _root_.Typekernel.Stage.Genuine.add {s : Stage} (h : s.Genuine) {heap : List Value} (hh : s.Fine heap) {slot : Slot} {v : Value} (hv : slot.MayHold s v) :
    (s.grow slot).Fine (heap ++ [v]) := by
  have hle := s.grow_le slot
  have length := h.length hh
  rw [(h.mono hle).fine]
  refine ⟨by simp [grow, length], fun a slot' ha => ?_⟩
  by_cases hlt : a < s.world.length
  · have ha : s.world[a]? = some slot' := by simpa [grow, List.getElem?_append_left hlt] using ha
    obtain ⟨w, hw, content⟩ := h.read hh ha
    exact ⟨w, by rw [List.getElem?_append_left (by omega)]; exact hw, content.mono hle⟩
  · have ha' := (List.getElem?_eq_some_iff.mp ha).1
    have : a = s.world.length := by simp [grow] at ha'; omega
    subst this
    have : slot' = slot := by simpa [grow] using ha.symm
    subst this
    exact ⟨v, by rw [← length]; simp, hv.mono hle⟩

theorem _root_.Typekernel.Stage.Genuine.write {s : Stage} (h : s.Genuine) {heap : List Value} (hh : s.Fine heap) {a : Nat} {slot : Slot} (ha : s.world[a]? = some slot)
    {v : Value} (hv : slot.MayHold s v) : s.Fine (heap.set a v) := by
  rw [h.fine]
  refine ⟨by simp [h.length hh], fun b slot' hb => ?_⟩
  obtain ⟨w, hw, content⟩ := h.read hh hb
  by_cases hab : a = b
  · subst hab
    rw [ha] at hb
    cases hb
    exact ⟨v, by simp [(List.getElem?_eq_some_iff.mp hw).1], hv⟩
  · exact ⟨w, by rw [List.getElem?_set_ne hab]; exact hw, content⟩

theorem _root_.Typekernel.Steps.append_inv {rs : Term} (h : IsArgs rs) : ∀ {fs as : Term}, Steps (append rs fs) as →
    ∃ rs' fs', as = append rs' fs' ∧ IsArgs rs' ∧ rs'.argCount = rs.argCount ∧ Steps fs fs' := by
  induction h with
  | done => exact fun s => ⟨done, _, rfl, .done, rfl, s⟩
  | arg _ ih =>
    intro fs as s
    obtain ⟨a', rest, rfl, _, hr⟩ := Steps.node_inv rfl s
    obtain ⟨rs', fs', rfl, h, count, hs⟩ := ih hr
    exact ⟨arg _ a' rs', fs', rfl, .arg h, congrArg (· + 1) count, hs⟩

/-- Data types that are the same have the same types of fields. -/
theorem same_fields {l d : Nat} {D : Data} (hD : Decls.data d = some D) {ps qs : Term} (hp : IsArgs ps) (hq : IsArgs qs)
    (h : TwinAt l (.type (dataType d ps) (dataType d qs))) {c : Nat} {C : Ctor} (hC : D.ctors[c]? = some C) :
    TwinAt l (.fields (C.fieldsFor ps) (C.fieldsFor qs)) := by
  obtain ⟨_, k, V, V', j, j', i⟩ := h.look
  cases (HasKind.data _ _).join (i.kinds (univ_good _)).1 j
  cases i with
  | data hD' h1 h2 _ hf =>
    rw [hD] at hD'
    cases hD'
    exact (hf c C hC).joinFields (j.data_inv.2.symm.fieldsFor h1 hp C) (j'.data_inv.2.symm.fieldsFor h2 hq C)

/-- A value of a data type is a constructor with right fields, also at run time. -/
theorem data_parts {l d : Nat} {ps : Term} (hp : IsArgs ps) {P : Meaning} (h : At l (dataType d ps) (.type P)) :
    ∃ (D : Data) (R : Nat → FieldMeaning), Decls.data d = some D ∧ D.ty.pis = ps.argCount ∧
      (∀ c C, D.ctors[c]? = some C → At l (C.fieldsFor ps) (.fields (R c))) ∧ (∀ a, P a ↔ (Meaning.parts d D ps R) a) ∧
      ∀ s : Stage, s.Genuine → ∀ a v, P.real s a v ↔ (Meaning.parts d D ps R).real s a v := by
  obtain ⟨P', h', twin, rfl⟩ := h.data_inv hp
  obtain ⟨D, R', hD, hn, hR', mem⟩ := Interp.data_inv (univ_good _) hp h'
  have each (c : Nat) : ∃ R : FieldMeaning, ∀ C, D.ctors[c]? = some C → At l (C.fieldsFor ps) (.fields R) := by
    cases hC : D.ctors[c]? with
    | none => exact ⟨.nil, fun _ h => by cases h⟩
    | some C =>
      obtain ⟨R, hR⟩ := Shown.exist (hR' c C hC) (same_fields hD hp hp twin hC)
      exact ⟨R, fun _ h => by cases h; exact hR⟩
  have hR (c : Nat) (C : Ctor) (hC : D.ctors[c]? = some C) := (each c).choose_spec C hC
  -- Evaluation of a value only changes the arguments.
  have split {a rs fs : Term} {c : Nat} {C : Ctor} (hr : IsArgs rs) (ha : Join a (app (atom (.ctor d c C.cells)) (append rs fs))) :
      ∃ rs' fs', Steps a (app (atom (.ctor d c C.cells)) (append rs' fs')) ∧ IsArgs rs' ∧ rs'.argCount = rs.argCount ∧ Steps fs fs' := by
    obtain ⟨x, h1, h2⟩ := ha
    obtain ⟨as, rfl, hs⟩ := h2.ctor_inv
    obtain ⟨rs', fs', rfl, h, count, hs'⟩ := Steps.append_inv hr hs
    exact ⟨rs', fs', h1, h, count, hs'⟩
  refine ⟨D, fun c => (each c).choose, hD, hn, hR, fun a => ⟨?_, ?_⟩, fun s hs a v => ⟨?_, ?_⟩⟩
  · rintro ⟨n, ha⟩
    obtain ⟨c, C, rs, rs', fs, gs, m, _, hC, hr, hr', count, _, h1, h2, h3⟩ := (mem n a a).mp ha
    obtain ⟨rs1, fs1, s1, hr1, count1, hs1⟩ := split hr h1
    have good := (hR' c C hC).exact (univ_good _)
    exact ⟨c, C, _, rs1, fs1, hC, s1, hr1, count1.trans count, rfl,
      ((hR c C hC).agree (hR' c C hC) fs1).mpr (((hR' c C hC).good (univ_good _)).2.1 _ _ _ ⟨m, good.2.2 h3 hs1⟩ ⟨m, good.1 (good.2.2 h3 hs1)⟩)⟩
  · rintro ⟨c, C, _, rs, fs, hC, s1, hr, count, rfl, hf⟩
    obtain ⟨m, hf⟩ := ((hR c C hC).agree (hR' c C hC) fs).mp hf
    exact ⟨m + 1, (mem _ a a).mpr ⟨c, C, rs, rs, fs, fs, m, rfl, hC, hr, hr, count, count, ⟨_, s1, .refl _⟩, ⟨_, s1, .refl _⟩, hf⟩⟩
  · rintro ⟨qs, rs, D', c, C, fs, parts, ⟨m, same⟩, hq, hr, count, hD', hC, ha, hv, right⟩
    rw [hD] at hD'
    cases hD'
    obtain ⟨D', C', l', R1, hD', hC', hR1, hfs, later⟩ := hs.claim.mp (right s (le_refl s))
    rw [hD] at hD'
    cases hD'
    rw [hC] at hC'
    cases hC'
    have hR2 : At (max l' m) (C.fieldsFor ps) (.fields R1) :=
      Shown.twin (hR1.mono (Nat.le_max_left l' m)) (Twin.symm (univ_good _) ((same_fields hD hp hq same hC).mono (Nat.le_max_right l' m)))
    have e := ((hR c C hC).mono (Nat.le_max_left l (max l' m))).unique (hR2.mono (Nat.le_max_right l (max l' m))) trivial
    injection e with e
    obtain ⟨rs', fs', h1, h2, h3, h4⟩ := split hr ha
    have good := At.respects (hR c C hC)
    refine ⟨c, C, _, rs', fs', parts, hC, h1, h2, h3.trans count, rfl, ?_, hv, fun k hk => ?_⟩
    · exact good.1 _ _ (by rw [e]; exact hfs) h4
    · exact good.2.1 _ _ _ _ (by rw [e]; exact later k hk) h4
  · rintro ⟨c, C, _, rs, fs, parts, hC, ha, hr, count, rfl, hf, hv, later⟩
    refine ⟨ps, rs, D, c, C, fs, parts, ⟨l, twin⟩, hp, hr, count, hD, hC, ⟨_, ha, .refl _⟩, hv, fun t ht => ?_⟩
    exact (hs.mono ht).claim.mpr ⟨D, C, l, _, hD, hC, hR c C hC, hf, later.mono ((At.respects (hR c C hC)).2.2 fs parts) ht⟩

/-- Pending work for the values of a type accepts them also as answers. -/
theorem Accepts.answered {s t : Stage} (hg : s.Genuine) (ht : t ≤ s) {B : Term} {P : Meaning} (hP : Means B P) {frames : List Frame}
    (hf : Accepts t frames P.Prog) : Accepts t frames (s.Answers B) :=
  hf.weakenLater fun w v hw hs hv => by
    have := ht.steps
    exact hg.answer (le_trans hw ht) (by omega) hv hP

theorem Accepts.unanswered {s t : Stage} (hg : s.Genuine) (ht : t ≤ s) {B : Term} {P : Meaning} (hP : Means B P) {frames : List Frame}
    (hf : Accepts t frames (s.Answers B)) : Accepts t frames P.Prog :=
  hf.weakenLater fun w v hw hs hv => by
    have := ht.steps
    obtain ⟨a, ha, hv⟩ := hv
    refine (hg (w.steps + 1) (by omega) _ _).mpr (right_iff.mpr ⟨P, a, hP, ha, fun j hj => ?_⟩)
    have hj : j < w.steps + 1 := hj
    exact hP.good.2.2 a v _ _ hv ⟨⟨[], by simp [upto]⟩, by simp only [upto]; omega,
      fun m hm W claim => ((hg.mono (le_trans hw ht)) m (by simp only [upto] at hm; omega) W claim).symm⟩

/-- The start of a run: an empty heap. -/
def start (n : Nat) : Stage := ⟨Right, [], n⟩

theorem start_good (n : Nat) : (start n).Genuine := fun _ _ _ _ => Iff.rfl

theorem start_fine (n : Nat) : (start n).Fine [] := (start_good n).fine.mpr ⟨rfl, fun a slot h => by simp [start] at h⟩

end Typekernel.Core.Live
