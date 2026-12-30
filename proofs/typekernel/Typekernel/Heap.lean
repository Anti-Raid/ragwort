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

/-- Whether the address may still be without a value. -/
def Slot.unset : Slot → Prop
  | .box _ => False
  | .cell _ => True

/-- As soon as one step is taken, `v` stands for some term of type `A`. -/
def Holds (s : Stage) (A : Term) (v : Value) : Prop := ∃ P x, Means A P ∧ P x ∧ s.Later fun u => P.real u x v

/-- What an address may hold. -/
def Slot.Content (slot : Slot) (s : Stage) (v : Value) : Prop := (slot.unset ∧ v = .hole) ∨ Holds s slot.type v

def ClaimStep (H : Nat → World → Claim → Prop) (n : Nat) (W : World) : Claim → Prop
  | .heap h => h.length = W.length ∧ ∀ (a : Nat) slot, W[a]? = some slot → ∃ v, h[a]? = some v ∧ slot.Content ⟨H, W, n⟩ v
  -- `Any` promises nothing about the fields of a type with parameters, since no value tells what they are.
  | .data d v => ∀ D, Decls.data d = some D → D.ty = ret .total type0 → ∃ c C l R fs parts, D.ctors[c]? = some C ∧
      At l (C.fieldsFor done) (.fields R) ∧ R fs ∧ v = .data d c parts ∧ Later ⟨H, W, n⟩ fun u => R.real u fs parts

def Right (n : Nat) (W : World) (claim : Claim) : Prop := ClaimStep (fun m W claim => ∃ _ : m < n, Right m W claim) n W claim
termination_by n

theorem Holds.of_le {s t : Stage} {A : Term} {v : Value} (h : Holds s A v) (hle : ∀ k, k < t.steps → t.upto k ≤ s.upto k)
    (hs : t.steps ≤ s.steps) : Holds t A v := by
  obtain ⟨P, x, hP, hx, hv⟩ := h
  exact ⟨P, x, hP, hx, fun k hk => hP.good.2.2 _ _ _ _ (hv k (Nat.lt_of_lt_of_le hk hs)) (hle k hk)⟩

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
      intro D hD hT
      obtain ⟨c, C, l, R, fs, parts, hC, hR, hfs, hv, later⟩ := hh D hD hT
      exact ⟨c, C, l, R, fs, parts, hC, hR, hfs, hv, fun k hk => hR.respects.2.2 fs parts _ _ (later k hk) (earlier k hk)⟩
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

/-- The start of a run: an empty heap. -/
def start (n : Nat) : Stage := ⟨Right, [], n⟩

theorem start_good (n : Nat) : (start n).Good := fun _ _ _ _ => Iff.rfl

theorem start_fine (n : Nat) : (start n).Fine [] := (start_good n).fine.mpr ⟨rfl, fun a slot h => by simp [start] at h⟩

end Typekernel
