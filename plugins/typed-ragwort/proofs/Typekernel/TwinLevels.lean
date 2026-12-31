import Typekernel.Levels

/-!
# Equality that knows types: twins and levels

Two types that exist at a level, and that are twins at some other level, are twins at their own level too.
-/

namespace Typekernel.Core

set_option linter.unusedSectionVars false

variable [Decls]

open Term

theorem At.same_meaning {l m : Nat} {A : Term} {P Q : Meaning} (h : At l A (.type P)) (h' : At m A (.type Q)) : P = Q := Means.unique ⟨l, h⟩ ⟨m, h'⟩

/-- Both sides exist at level `m`, and they are twins at level `l`. -/
def Lower (l m : Nat) : Covering → Prop
  | .type A B => TwinAt m (.type A A) ∧ TwinAt m (.type B B) ∧ TwinAt l (.type A B)
  | .calls A B => TwinAt m (.calls A A) ∧ TwinAt m (.calls B B) ∧ TwinAt l (.calls A B)
  | .fields A B => TwinAt m (.fields A A) ∧ TwinAt m (.fields B B) ∧ TwinAt l (.fields A B)
  | .total _ _ => False

section
variable {l m : Nat}

/-- The parts of a type that is its own twin. -/
theorem TwinAt.self_calls {T V : Term} (h : TwinAt m (.calls T T)) (j : Join T V) : ∃ W W', Join V W ∧ Join V W' ∧ InnerCalls (Univ m) m (Twin (Univ m) m) W W' := by
  obtain ⟨W, W', j1, j2, i⟩ := h.look; exact ⟨W, W', j.symm.trans j1, j.symm.trans j2, i⟩
theorem TwinAt.self_fields {T V : Term} (h : TwinAt m (.fields T T)) (j : Join T V) : ∃ W W', Join V W ∧ Join V W' ∧ InnerFields (Univ m) m (Twin (Univ m) m) W W' := by
  obtain ⟨W, W', j1, j2, i⟩ := h.look; exact ⟨W, W', j.symm.trans j1, j.symm.trans j2, i⟩

private theorem self_pi_calls {π : Count} {A T V : Term} (h : TwinAt m (.calls V V)) (j : Join V (pi π A T)) :
    TwinAt m (.type A A) ∧ ∀ P a, Means A P → P a a → TwinAt m (.calls (T.inst a) (T.inst a)) := by
  obtain ⟨W, W', j1, j2, i⟩ := TwinAt.self_calls h j
  cases i with
  | ret => exact absurd j1 Join.pi_ret
  | all => exact absurd j1 (Join.bind_node rfl)
  | pi hA hT =>
    obtain ⟨_, a1, t1⟩ := j1.pi_inv
    obtain ⟨_, a2, t2⟩ := j2.pi_inv
    refine ⟨hA.join (univ_good _) a1.symm a2.symm, fun P a hP ha => ?_⟩
    obtain ⟨Q, hQ, _⟩ := hA.means
    cases (hP.join a1).unique ⟨m, hQ⟩
    exact (hT P a a hQ ha).joinCalls (t1.symm.inst a) (t2.symm.inst a)

private theorem self_pi_fields {π : Count} {A T V : Term} (h : TwinAt m (.fields V V)) (j : Join V (pi π A T)) :
    TwinAt m (.type A A) ∧ ∀ P a, Means A P → P a a → TwinAt m (.fields (T.inst a) (T.inst a)) := by
  obtain ⟨W, W', j1, j2, i⟩ := TwinAt.self_fields h j
  cases i with
  | ret => exact absurd j1 Join.pi_ret
  | cell => cases j1.bind_inv.1
  | pi hA hT =>
    obtain ⟨_, a1, t1⟩ := j1.pi_inv
    obtain ⟨_, a2, t2⟩ := j2.pi_inv
    refine ⟨hA.join (univ_good _) a1.symm a2.symm, fun P a hP ha => ?_⟩
    obtain ⟨Q, hQ, _⟩ := hA.means
    cases (hP.join a1).unique ⟨m, hQ⟩
    exact (hT P a a hQ ha).joinFields (t1.symm.inst a) (t2.symm.inst a)

private theorem self_cell {A T V : Term} (h : TwinAt m (.fields V V)) (j : Join V (bind .cell A T)) :
    TwinAt m (.type A A) ∧ ∀ a, TwinAt m (.fields (T.inst a) (T.inst a)) := by
  obtain ⟨W, W', j1, j2, i⟩ := TwinAt.self_fields h j
  cases i with
  | ret => exact absurd j1 Join.bind_ret
  | pi => cases j1.bind_inv.1
  | cell hA hT =>
    obtain ⟨_, a1, t1⟩ := j1.bind_inv
    obtain ⟨_, a2, t2⟩ := j2.bind_inv
    exact ⟨hA.join (univ_good _) a1.symm a2.symm, fun a => (hT a a).joinFields (t1.symm.inst a) (t2.symm.inst a)⟩

private theorem self_ret {g : Tag} {B r V : Term} (hg : Par.Fixed g = true) (_ : (∃ ε, g = .ret ε) ∨ g = .all) (h : TwinAt m (.calls V V)) (j : Join V (node g B r)) :
    TwinAt m (.type B B) := by
  obtain ⟨W, W', j1, j2, i⟩ := TwinAt.self_calls h j
  cases i with
  | ret hB => exact hB.join (univ_good _) (j1.node_inv hg rfl).2.1.symm (j2.node_inv hg rfl).2.1.symm
  | all hB => exact hB.join (univ_good _) (j1.node_inv hg rfl).2.1.symm (j2.node_inv hg rfl).2.1.symm
  | pi => exact absurd j1.symm (Join.bind_node hg)

/-- **Twins at one level are twins at each level where both types exist.** -/
theorem TwinAt.lower {A B : Term} (hA : TwinAt m (.type A A)) (hB : TwinAt m (.type B B)) (h : TwinAt l (.type A B)) : TwinAt m (.type A B) := by
  refine ⟨Lower l m, fun g h => ?_, ⟨hA, hB, h⟩⟩
  cases g with
  | type A B =>
    obtain ⟨hA, hB, h⟩ := h
    obtain ⟨⟨P, p1, p2⟩, k, V, W, j1, j2, inner⟩ := h.look
    obtain ⟨⟨Q, q1, _⟩, kA, V1, V2, a1, a2, iA⟩ := hA.look
    obtain ⟨⟨Q', q2, _⟩, kB, W1, W2, b1, b2, iB⟩ := hB.look
    cases At.same_meaning q1 p1
    cases At.same_meaning q2 p2
    have v1 : Join V V1 := j1.symm.trans a1
    have v2 : Join V V2 := j1.symm.trans a2
    have w1 : Join W W1 := j2.symm.trans b1
    have w2 : Join W W2 := j2.symm.trans b2
    cases (inner.kinds (univ_good _)).1.join (iA.kinds (univ_good _)).1 v1
    cases (inner.kinds (univ_good _)).2.join (iB.kinds (univ_good _)).1 w1
    refine ⟨⟨_, q1, q2⟩, k, V, W, j1, j2, ?_⟩
    have good := univ_good m
    cases inner with
    | base => exact .base _
    | nullable h => cases iA with | nullable hA => cases iB with | nullable hB =>
      exact .nullable ⟨hA.join good v1.nullable_inv.symm v2.nullable_inv.symm, hB.join good w1.nullable_inv.symm w2.nullable_inv.symm, h⟩
    | such h => cases iA with | such hA => cases iB with | such hB =>
      exact .such ⟨hA.join good v1.bind_inv.2.1.symm v2.bind_inv.2.1.symm, hB.join good w1.bind_inv.2.1.symm w2.bind_inv.2.1.symm, h⟩
    | box h => cases iA with | box hA => cases iB with | box hB =>
      exact .box ⟨hA.join good (v1.node_inv rfl rfl).2.1.symm (v2.node_inv rfl rfl).2.1.symm, hB.join good (w1.node_inv rfl rfl).2.1.symm (w2.node_inv rfl rfl).2.1.symm, h⟩
    | resumption h h' => cases iA with | resumption hA hA' => cases iB with | resumption hB hB' =>
      obtain ⟨_, x1, y1⟩ := v1.node_inv rfl rfl
      obtain ⟨_, x2, y2⟩ := v2.node_inv rfl rfl
      obtain ⟨_, x3, y3⟩ := w1.node_inv rfl rfl
      obtain ⟨_, x4, y4⟩ := w2.node_inv rfl rfl
      exact .resumption ⟨hA.join good x1.symm x2.symm, hB.join good x3.symm x4.symm, h⟩ ⟨hA'.join good y1.symm y2.symm, hB'.join good y3.symm y4.symm, h'⟩
    | effect h h' => cases iA with | effect hA hA' => cases iB with | effect hB hB' =>
      obtain ⟨_, x1, y1⟩ := v1.node_inv rfl rfl
      obtain ⟨_, x2, y2⟩ := v2.node_inv rfl rfl
      obtain ⟨_, x3, y3⟩ := w1.node_inv rfl rfl
      obtain ⟨_, x4, y4⟩ := w2.node_inv rfl rfl
      refine .effect ⟨hA.join good x1.symm x2.symm, hB.join good x3.symm x4.symm, h⟩ fun R a b hR hab => ?_
      obtain ⟨S, s1, s2⟩ := h.means
      cases At.same_meaning hR s1
      have g := s1.good (univ_good _)
      obtain ⟨S1, t1, _⟩ := hB.means
      cases Means.unique ⟨m, t1⟩ (Means.join ⟨l, s2⟩ x3)
      exact ⟨(hA' R a a (hR.join good x1) (g.left hab)).join good (y1.symm.node (.refl _)) (y2.symm.node (.refl _)),
        (hB' R b b t1 (g.right hab)).join good (y3.symm.node (.refl _)) (y4.symm.node (.refl _)), h' R a b s1 hab⟩
    | data hD hp hp' count hf => cases iA with | data hD1 hq1 hq1' _ hA => cases iB with | data hD2 hq2 hq2' _ hB =>
      rw [hD] at hD1 hD2
      cases hD1
      cases hD2
      refine .data hD hp hp' count fun c C hC => ⟨?_, ?_, hf c C hC⟩
      · exact (hA c C hC).joinFields (v1.data_inv.2.symm.fieldsFor hq1 hp C) (v2.data_inv.2.symm.fieldsFor hq1' hp C)
      · exact (hB c C hC).joinFields (w1.data_inv.2.symm.fieldsFor hq2 hp' C) (w2.data_inv.2.symm.fieldsFor hq2' hp' C)
    | function he he' h => cases iA with | function _ _ hA => cases iB with | function _ _ hB =>
      exact .function he he' ⟨hA.joinCalls v1.symm v2.symm, hB.joinCalls w1.symm w2.symm, h⟩
    | silent h h' => exact .silent h h'
  | calls A B =>
    obtain ⟨hA, hB, h⟩ := h
    obtain ⟨V, W, j1, j2, inner⟩ := h.look
    refine ⟨V, W, j1, j2, ?_⟩
    cases inner with
    | ret h => exact .ret ⟨self_ret rfl (.inl ⟨_, rfl⟩) hA j1, self_ret rfl (.inl ⟨_, rfl⟩) hB j2, h⟩
    | all h => exact .all ⟨self_ret rfl (.inr rfl) hA j1, self_ret rfl (.inr rfl) hB j2, h⟩
    | pi h h' =>
      obtain ⟨hA, hT⟩ := self_pi_calls hA j1
      obtain ⟨hB, hS⟩ := self_pi_calls hB j2
      refine .pi ⟨hA, hB, h⟩ fun R a b hR hab => ?_
      obtain ⟨S, s1, s2⟩ := h.means
      cases At.same_meaning hR s1
      have g := s1.good (univ_good _)
      exact ⟨hT R a ⟨_, hR⟩ (g.left hab), hS R b ⟨_, s2⟩ (g.right hab), h' R a b s1 hab⟩
  | fields A B =>
    obtain ⟨hA, hB, h⟩ := h
    obtain ⟨V, W, j1, j2, inner⟩ := h.look
    refine ⟨V, W, j1, j2, ?_⟩
    cases inner with
    | ret => exact .ret
    | pi h h' =>
      obtain ⟨hA, hT⟩ := self_pi_fields hA j1
      obtain ⟨hB, hS⟩ := self_pi_fields hB j2
      refine .pi ⟨hA, hB, h⟩ fun R a b hR hab => ?_
      obtain ⟨S, s1, s2⟩ := h.means
      cases At.same_meaning hR s1
      have g := s1.good (univ_good _)
      exact ⟨hT R a ⟨_, hR⟩ (g.left hab), hS R b ⟨_, s2⟩ (g.right hab), h' R a b s1 hab⟩
    | cell h h' =>
      obtain ⟨hA, hT⟩ := self_cell hA j1
      obtain ⟨hB, hS⟩ := self_cell hB j2
      exact .cell ⟨hA, hB, h⟩ fun a b => ⟨hT a, hS b, h' a b⟩
  | total => exact h.elim
end

end Typekernel.Core
