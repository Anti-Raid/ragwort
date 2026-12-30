import Typekernel.Model

/-!
# The heap

A heap is right for a stage if each address holds a value of its type, and data is right if its fields are. These values have to be right only for fewer steps than the stage has
left, so the definition does not go in circles.
-/

namespace Typekernel

set_option linter.unusedSectionVars false

variable [Decls]

open Term Stage

def Slot.type : Slot → Term
  | .box A | .cell A => A
  | .effect _ _ | .mark => base .any

/-- What the address may hold besides a value of its type. -/
def Slot.allows : Slot → Value → Prop
  | .box _, _ => False
  | .cell _, v => v = .hole
  | .effect _ _, _ | .mark, _ => True

/-- As soon as one step is taken, `v` stands for some term of type `A`. -/
def Holds (s : Stage) (A : Term) (v : Value) : Prop := ∃ P x, Means A P ∧ P x ∧ s.Later fun u => P.real u x v

/-- As soon as one step is taken, `v` stands for the term `a` of type `A`. -/
def Stands (s : Stage) (A a : Term) (v : Value) : Prop := ∃ P, Means A P ∧ P a ∧ s.Later fun u => P.real u a v

/-- What an address may hold. -/
def Slot.Content (slot : Slot) (s : Stage) (v : Value) : Prop := slot.allows v ∨ Holds s slot.type v

def ClaimStep (H : Nat → World → Claim → Prop) (n : Nat) (W : World) : Claim → Prop
  | .heap h => h.length = W.length ∧ ∀ (a : Nat) slot, W[a]? = some slot → ∃ v, h[a]? = some v ∧ slot.Content ⟨H, W, n⟩ v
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

theorem Slot.Content.of_le {slot : Slot} {s t : Stage} {v : Value} (h : slot.Content s v) (hle : ∀ k, k < t.steps → t.upto k ≤ s.upto k)
    (hs : t.steps ≤ s.steps) : slot.Content t v := h.imp id fun h => h.of_le hle hs

theorem Slot.Content.mono {slot : Slot} {s t : Stage} {v : Value} (h : slot.Content s v) (ht : t ≤ s) : slot.Content t v :=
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

namespace Stage

/-- The stage means the real definition of what is right. -/
def Good (s : Stage) : Prop := ∀ m, m ≤ s.steps → ∀ W claim, s.right m W claim ↔ Right m W claim

theorem Good.mono {s t : Stage} (h : s.Good) (ht : t ≤ s) : t.Good :=
  fun m hm W claim => (ht.right m hm W claim).trans (h m (Nat.le_trans hm ht.steps) W claim)

theorem Good.claim {s : Stage} (h : s.Good) {claim : Claim} : s.right s.steps s.world claim ↔ ClaimStep s.right s.steps s.world claim :=
  ((h s.steps (Nat.le_refl _) _ _).trans right_iff).trans
    (claimStep_congr fun m hm W claim => (h m (Nat.le_of_lt hm) W claim).symm)

theorem Good.fine {s : Stage} (h : s.Good) {heap : List Value} : s.Fine heap ↔ ClaimStep s.right s.steps s.world (.heap heap) := h.claim

theorem Good.value {s : Stage} (h : s.Good) {A : Term} {v : Value} : s.right s.steps s.world (.value A v) ↔ Holds s A v := h.claim

theorem Good.stands {s : Stage} (h : s.Good) {A a : Term} {v : Value} : s.right s.steps s.world (.stands A a v) ↔ Stands s A a v := h.claim

/-- An answer has the type of the effect's answers. -/
theorem Good.answer {s w : Stage} (h : s.Good) (hw : w ≤ s) (hs : w.steps < s.steps) {R : Term} {v : Value} (hv : s.Answers R w v) {P : Meaning}
    (hP : Means R P) : ∃ a, P a ∧ P.real w a v := by
  obtain ⟨P', a, hP', ha, later⟩ := right_iff.mp ((h (w.steps + 1) hs _ _).mp hv)
  cases hP.unique hP'
  exact ⟨a, ha, hP.good.2.2 a v _ _ (later w.steps (Nat.lt_succ_self _)) ⟨⟨[], by simp [upto]⟩, Nat.le_refl _, h.mono hw⟩⟩

theorem Good.answers {s t : Stage} (h : s.Good) (ht : t ≤ s) {R : Term} {v : Value} (hv : Holds t R v) :
    t.Later fun w => s.Answers R w v := by
  intro k hk
  have := ht.steps
  refine (h (k + 1) (by omega) _ _).mpr (right_iff.mpr (hv.of_le (fun j hj => ?_) hk))
  have hj : j < k + 1 := hj
  exact ⟨⟨[], by simp [upto]⟩, Nat.le_refl _, fun m hm W claim => ((h.mono ht) m (by simp only [upto] at hm; omega) W claim).symm⟩

/-- A right heap stays right when steps pass. -/
theorem Good.pass {s : Stage} (h : s.Good) {heap : List Value} (hh : s.Fine heap) {k : Nat} (hk : k ≤ s.steps) : (s.upto k).Fine heap := by
  have hle := upto_le hk
  rw [(h.mono hle).fine]
  rw [h.fine] at hh
  refine ⟨hh.1, fun a slot ha => ?_⟩
  obtain ⟨v, hv, content⟩ := hh.2 a slot ha
  exact ⟨v, hv, content.mono hle⟩

/-- The stage after a new address was added. -/
def grow (s : Stage) (slot : Slot) : Stage := { s with world := s.world ++ [slot] }

theorem grow_le (s : Stage) (slot : Slot) : s.grow slot ≤ s := ⟨⟨[slot], rfl⟩, Nat.le_refl _, fun _ _ _ _ => Iff.rfl⟩

theorem Good.length {s : Stage} (h : s.Good) {heap : List Value} (hh : s.Fine heap) : heap.length = s.world.length := (h.fine.mp hh).1

theorem Good.new {s : Stage} (h : s.Good) {heap : List Value} (hh : s.Fine heap) (slot : Slot) :
    (s.grow slot).world[heap.length]? = some slot := by
  rw [h.length hh]
  simp [grow]

theorem Good.read {s : Stage} (h : s.Good) {heap : List Value} (hh : s.Fine heap) {a : Nat} {slot : Slot} (ha : s.world[a]? = some slot) :
    ∃ v, heap[a]? = some v ∧ slot.Content s v := (h.fine.mp hh).2 a slot ha

theorem Good.add {s : Stage} (h : s.Good) {heap : List Value} (hh : s.Fine heap) {slot : Slot} {v : Value} (hv : slot.Content s v) :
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

theorem Good.write {s : Stage} (h : s.Good) {heap : List Value} (hh : s.Fine heap) {a : Nat} {slot : Slot} (ha : s.world[a]? = some slot)
    {v : Value} (hv : slot.Content s v) : s.Fine (heap.set a v) := by
  rw [h.fine]
  refine ⟨by simp [h.length hh], fun b slot' hb => ?_⟩
  obtain ⟨w, hw, content⟩ := h.read hh hb
  by_cases hab : a = b
  · subst hab
    rw [ha] at hb
    cases hb
    exact ⟨v, by simp [(List.getElem?_eq_some_iff.mp hw).1], hv⟩
  · exact ⟨w, by rw [List.getElem?_set_ne hab]; exact hw, content⟩

end Stage

/-- A value of a data type is a constructor with right fields, also at run time. -/
theorem data_parts {l d : Nat} {ps : Term} (hp : IsArgs ps) {P : Meaning} (h : At l (dataType d ps) (.type P)) :
    ∃ (D : Data) (R : Nat → FieldMeaning), Decls.data d = some D ∧ D.ty.pis = ps.argCount ∧
      (∀ c C, D.ctors[c]? = some C → At l (C.fieldsFor ps) (.fields (R c))) ∧ (∀ a, P a ↔ (Meaning.parts d D ps R) a) ∧
      ∀ s : Stage, s.Good → ∀ a v, P.real s a v ↔ (Meaning.parts d D ps R).real s a v := by
  obtain ⟨D, R, hD, hn, hR, hP, mem⟩ := h.data_inv hp
  -- Evaluation of a value only changes the fields.
  have split {qs a fs : Term} {c : Nat} {C : Ctor} (hq : IsArgs qs) (jq : Join ps qs)
      (ha : Join a (app (atom (.ctor d c C.cells)) (append qs fs))) :
      ∃ as fs', Steps a (app (atom (.ctor d c C.cells)) as) ∧ Splits ps as fs' ∧ Steps fs fs' := by
    obtain ⟨x, h1, h2⟩ := ha.trans ((Join.refl _).node (jq.symm.append hq hp fs))
    obtain ⟨as, rfl, hs⟩ := h2.ctor_inv
    obtain ⟨fs', hf, hs'⟩ := (Splits.of_append hp fs).steps hs
    exact ⟨as, fs', h1, hf, hs'⟩
  refine ⟨D, R, hD, hn, hR, fun a => (mem a).trans ⟨?_, ?_⟩, fun s hs a v => ?_⟩
  · rintro ⟨c, C, fs, hC, ha, hf⟩
    obtain ⟨as, fs', h1, h2, h3⟩ := split hp (.refl _) ha
    exact ⟨c, C, as, fs', hC, h1, h2, (At.respects (hR c C hC)).1 _ _ hf h3⟩
  · rintro ⟨c, C, as, fs, hC, ha, hf, hr⟩
    exact ⟨c, C, fs, hC, Join.trans ⟨_, ha, .refl _⟩ ((Join.refl _).node hf.join.symm), hr⟩
  rw [hP]
  constructor
  · rintro ⟨qs, D', c, C, fs, parts, jq, hq, hD', hC, ha, hv, right⟩
    rw [hD] at hD'
    cases hD'
    obtain ⟨D', C', l', R', hD', hC', hR', hfs, later⟩ := hs.claim.mp (right s (le_refl s))
    rw [hD] at hD'
    cases hD'
    rw [hC] at hC'
    cases hC'
    have hR1 := At.mono (Nat.le_max_left l l') (hR c C hC)
    have hR2 : At (max l l') (C.fieldsFor ps) (.fields R') :=
      Interp.join (At.mono (Nat.le_max_right l l') hR') (jq.symm.fieldsFor hq hp C)
    have same := hR1.unique hR2 trivial
    injection same with same
    subst same
    obtain ⟨as, fs', h1, h2, h3⟩ := split hq jq ha
    have good := At.respects (hR c C hC)
    exact ⟨c, C, as, fs', parts, hC, h1, h2, good.1 _ _ hfs h3, hv, fun k hk => good.2.1 _ _ _ _ (later k hk) h3⟩
  · rintro ⟨c, C, as, fs, parts, hC, ha, hf, hr, hv, later⟩
    refine ⟨ps, D, c, C, fs, parts, .refl _, hp, hD, hC, Join.trans ⟨_, ha, .refl _⟩ ((Join.refl _).node hf.join.symm), hv, fun t ht => ?_⟩
    exact (hs.mono ht).claim.mpr ⟨D, C, l, R c, hD, hC, hR c C hC, hr, later.mono ((At.respects (hR c C hC)).2.2 fs parts) ht⟩

/-- Pending work for the values of a type accepts them also as answers. -/
theorem Accepts.answered {s t : Stage} (hg : s.Good) (ht : t ≤ s) {B : Term} {P : Meaning} (hP : Means B P) {frames : List Frame}
    (hf : Accepts t frames P.Prog) : Accepts t frames (s.Answers B) :=
  hf.weakenLater fun w v hw hs hv => by
    have := ht.steps
    exact hg.answer (le_trans hw ht) (by omega) hv hP

theorem Accepts.unanswered {s t : Stage} (hg : s.Good) (ht : t ≤ s) {B : Term} {P : Meaning} (hP : Means B P) {frames : List Frame}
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

theorem start_good (n : Nat) : (start n).Good := fun _ _ _ _ => Iff.rfl

theorem start_fine (n : Nat) : (start n).Fine [] := (start_good n).fine.mpr ⟨rfl, fun a slot h => by simp [start] at h⟩

end Typekernel
