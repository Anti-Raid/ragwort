import Typekernel.TrackedSteps
import Typekernel.SumsSound

/-!
# How the kernel compares: each answer is right

The proof follows `compare`, question by question. The limit only makes it end.
-/

namespace Typekernel.Core

set_option linter.unusedSectionVars false

variable [Decls]

open Term

/-- `v` is a struct, and `T` is what is left of the type of its constructor from field `i` on. -/
def StructAt (M : Module) (Γ : Ctx) (v : Term) (i : Nat) (T : Term) : Prop := ∃ (d : Nat) (ps : Term) (D : Data) (C : Ctor) (T0 : Term) (m : Nat),
  Tracked M (.term Γ v (dataType d ps)) ∧ M.data d = some D ∧ D.ctors = [C] ∧ (∀ σ, C.ty.subst σ = C.ty) ∧ ps.applyType C.ty = some T0 ∧ i = ps.argCount + m ∧
    ∀ k, fieldAt v (m + k) ps.argCount T0 = fieldAt v k i T

theorem StructAt.first {M : Module} {Γ : Ctx} {v A T : Term} {i : Nat} {π : Count} (h : StructAt M Γ v i (pi π A T)) (e : EqualIn Γ (field i v) (field i v) A)
    (s : SameIn Γ A A) : Tracked M (.term Γ (field i v) A) := by
  obtain ⟨d, ps, D, C, T0, m, hv, hD, hC, closed, hT, rfl, steps⟩ := h
  refine .field hv hD hC closed hT (Nat.le_add_right _ _) ?_ e s
  rw [Nat.add_sub_cancel_left]
  exact steps 0

theorem StructAt.rest {M : Module} {Γ : Ctx} {v A T : Term} {i : Nat} {π : Count} (h : StructAt M Γ v i (pi π A T)) : StructAt M Γ v (i + 1) (T.inst (field i v)) := by
  obtain ⟨d, ps, D, C, T0, m, hv, hD, hC, closed, hT, rfl, steps⟩ := h
  exact ⟨d, ps, D, C, T0, m + 1, hv, hD, hC, closed, hT, rfl, fun k => by rw [show m + 1 + k = m + (k + 1) by omega, steps (k + 1)]; rfl⟩

/-- What an answer to a question means, if the terms in the question are tracked. -/
def Right (M : Module) : Ask → Term → Prop
  | .same Γ a b A, _ => Tracked M (.term Γ a A) → Tracked M (.term Γ b A) → SameIn Γ A A → EqualIn Γ a b A
  | .calls Γ a b as T, _ => ∀ (T0 : Term) (e : Bool × Nat), T0.ending = some e → Tracked M (.term Γ a T0) → Tracked M (.term Γ b T0) → Tracked M (.args Γ as T0 T) →
      CallsIn Γ T T → ∀ σ τ, Suits Γ σ τ → ∀ R, Calls (T.subst σ) R →
        R (fun rest => app (a.subst σ) (append (as.subst σ) rest)) fun rest => app (b.subst τ) (append (as.subst τ) rest)
  -- `S` has the types of the fields of `b`, as they mention the earlier fields of `b` and not those of `a`.
  | .fields Γ a b i T, _ => ∀ S, StructAt M Γ a i T → StructAt M Γ b i S → Telescope T → Telescope S → T.pis = S.pis →
      FieldsIn Γ a a i T T → FieldsIn Γ b b i S T → PartsIn Γ a b i T
  | .types Γ A B, _ => Tracked M (.type Γ A) → Tracked M (.type Γ B) → TwinsIn Γ A B
  | .teles Γ T S, _ => Tracked M (.tele Γ T) → Tracked M (.tele Γ S) → ∃ s n, T.ending = some (s.proofs, n) ∧ S.ending = some (s.proofs, n) ∧
      ∀ σ τ, Suits Γ σ τ → SameTele s (T.subst σ) (S.subst τ)
  | .heads Γ a b, T => ∀ A B, Tracked M (.term Γ a A) → Tracked M (.term Γ b B) → EqualIn Γ a b T ∧ SameIn Γ T A ∧ SameIn Γ T B
  | .args Γ as bs T, B => ∀ T1 S1 B1 T2 S2 B2, Tracked M (.args Γ as T1 S1) → Gives S1 B1 → Tracked M (.args Γ bs T2 S2) → Gives S2 B2 →
      CallsIn Γ T T1 → CallsIn Γ T T2 → SameIn Γ B B1 ∧ SameIn Γ B B2 ∧ Applied Γ as bs T1 B1
  | .waiting Γ a b A, _ => Tracked M (.term Γ a A) → Tracked M (.term Γ b A) → SameIn Γ A A → EqualIn Γ a b A
  | .arms Γ d ps v arms arms' A i Cs, _ => ∀ (j : Nat) (C : Ctor), Cs[j]? = some C → ∃ T arm arm', ps.applyType C.ty = some T ∧ arms.nthCase (i + j) = some arm ∧
      arms'.nthCase (i + j) = some arm' ∧ (Tracked M (.term Γ arm (armFor d (i + j) C T v A ps)) → Tracked M (.term Γ arm' (armFor d (i + j) C T v A ps)) →
        SameIn Γ (armFor d (i + j) C T v A ps) (armFor d (i + j) C T v A ps) → EqualIn Γ arm arm' (armFor d (i + j) C T v A ps))
  -- `T` is the type of the recursive function, whose body has one more parameter of the type `X`. The arguments were checked with `T1`, which is the same.
  | .params Γ as bs t, _ => ∀ T0 T0' X X' T T' T1 T1' S S' B, Tracked M (.fn Γ t T0) → Tracked M (.fn Γ t T0') → CallsIn Γ T0 (addLast .many X T) →
      CallsIn Γ T0' (addLast .many X' T') → TotalType T → TotalType T' → CallsIn Γ T T1 → CallsIn Γ T' T1' → Tracked M (.args Γ as T1 S) → Gives S B →
      Tracked M (.args Γ bs T1' S') → Applied Γ as bs T1 B
  -- The rules say nothing about the results of a program, so all programs of one type count as equal in types.
  | .progs .., _ | .progArgs .., _ => True

def Ask.context : Ask → Ctx
  | .same Γ .. | .calls Γ .. | .fields Γ .. | .types Γ .. | .teles Γ .. | .heads Γ .. | .args Γ .. | .waiting Γ .. | .arms Γ .. | .params Γ .. | .progs Γ .. | .progArgs Γ .. => Γ

/-- Each answer with the limit `n` is right. -/
def Trusted (M : Module) (n : Nat) : Prop := ∀ (ask : Ask) (r : Term), compare M n ask = some r → KnownValues M ask.context → Right M ask r

theorem sameEnd {l : Nat} {B B' r r' : Term} {P : Meaning} (ε : Mode) (h : At l B (.type P)) (h' : At l B' (.type P)) (twin : TwinAt l (.type B B')) :
    SameTele (.type l) (node (.ret ε) B r) (node (.ret ε) B' r') := by
  refine ⟨⟨_, rfl, rfl⟩, .of ⟨_, _, .refl _, .refl _, .ret twin⟩, ?_⟩
  cases ε with
  | total => exact ⟨_, .retTotal h, .retTotal h', .total ⟨l, h⟩ ⟨l, h'⟩, fun h => by cases h⟩
  | prog => exact ⟨_, .retProg h, .retProg h', .prog ⟨l, h⟩ ⟨l, h'⟩, fun h => by cases h⟩

/-- The rest of a function type, where the first parameter gets another type that is the same. -/
theorem Tracked.retype {M : Module} {Γ : Ctx} {π : Count} {A B S : Term} (h : Tracked M (.tele (plain π B :: Γ) S)) (s : SameIn Γ A B) :
    Tracked M (.tele (plain π A :: Γ) S) := by
  have := h.move _ _ (s.moves (π := π) (ρ := π))
  rwa [subst_var] at this

section
variable {M : Module} {n : Nat} (ih : Trusted M n) {Γ : Ctx} (k : KnownValues M Γ)

theorem holds_some {o : Option Term} (h : o.isSome = true) : ∃ r, o = some r := Option.isSome_iff_exists.mp h
theorem when_true {b : Bool} {r : Term} (h : (if b = true then some done else none) = some r) : b = true := by
  cases b with
  | true => rfl
  | false => cases h

include ih k

theorem trusted_same {a b A : Term} (h : (compare M n (.same Γ a b A)).isSome = true) (ha : Tracked M (.term Γ a A)) (hb : Tracked M (.term Γ b A)) (s : SameIn Γ A A) :
    EqualIn Γ a b A := let ⟨r, h⟩ := holds_some h; ih _ r h k ha hb s

theorem trusted_types {A B : Term} (h : (compare M n (.types Γ A B)).isSome = true) (hA : Tracked M (.type Γ A)) (hB : Tracked M (.type Γ B)) : TwinsIn Γ A B :=
  let ⟨r, h⟩ := holds_some h; ih _ r h k hA hB

theorem trusted_heads {a b T A B : Term} (h : compare M n (.heads Γ a b) = some T) (ha : Tracked M (.term Γ a A)) (hb : Tracked M (.term Γ b B)) :
    EqualIn Γ a b T ∧ SameIn Γ T A ∧ SameIn Γ T B := ih _ T h k A B ha hb

/-! ### Neutral terms and arguments -/

theorem right_args {as bs T B : Term} (h : compare M (n + 1) (.args Γ as bs T) = some B) : Right M (.args Γ as bs T) B := by
  intro T1 S1 B1 T2 S2 B2 h1 g1 h2 g2 s1 s2
  simp only [compare] at h
  split at h
  · split at h
    · rename_i c
      simp only [Bool.and_eq_true, decide_eq_true_eq] at c
      obtain ⟨⟨rfl, rfl⟩, c⟩ := c
      cases h1 with
      | arg ha has =>
        cases h2 with
        | arg hb hbs =>
          have sA := s1.param
          have sB := s2.param
          have ha' := ha.conv sA.symm
          have hb' := hb.conv sB.symm
          have e := trusted_same ih k c ha' hb' sA.left
          obtain ⟨r1, r2, r3⟩ := ih _ B h k _ _ _ _ _ _ has g1 hbs g2 (s1.inst ha'.equal) (s2.inst e)
          exact ⟨r1, r2, .next (e.conv sA) r3⟩
    · cases h
  · cases h
    cases h1
    cases h2
    exact ⟨s1.gives (.ret _ _) g1, s2.gives (.ret _ _) g2, .none g1⟩
  · cases h
    cases h1
    cases h2
    exact ⟨s1.gives (.all _ _) g1, s2.gives (.all _ _) g2, .none g1⟩
  · cases h

omit ih k in
/-- The parts of a sum have the type of the sum. -/
theorem sumOf_tracked (hM : Facts M) {row : NumRow} (hrow : row = .fixed ∨ row = .exact) (n : Nat) (possible : Possible Γ) (k : KnownValues M Γ) :
    ∀ {t : Term}, Tracked M (.term Γ t (base row.base)) → ∀ p ∈ (sumOf false row n Γ t).parts, ∀ u ∈ p.2, Tracked M (.term Γ u (base row.base)) := by
  let Typed (l : List (Int × List Term)) : Prop := ∀ p ∈ l, ∀ u ∈ p.2, Tracked M (.term Γ u (base row.base))
  have alone {t : Term} (h : Tracked M (.term Γ t (base row.base))) : Typed (Poly.part t).parts := by
    intro p hp u hu; cases List.mem_singleton.mp hp; cases List.mem_singleton.mp hu; exact h
  have both {l r : List (Int × List Term)} (hl : Typed l) (hr : Typed r) : Typed (l ++ r) := fun p hp => (List.mem_append.mp hp).elim (hl p) (hr p)
  have times {l : List (Int × List Term)} (c : Int) (t : List Term) (ht : ∀ u ∈ t, Tracked M (.term Γ u (base row.base))) (hl : Typed l) : Typed (timesPart c t l) := by
    intro p hp u hu
    obtain ⟨q, hq, e⟩ := List.mem_map.mp hp
    cases e
    exact (List.mem_append.mp hu).elim (ht u) (hl q hq u)
  have combined {op : NumOp} {l r : Poly} {whole : Term} (hl : Typed l.parts) (hr : Typed r.parts) (hw : Tracked M (.term Γ whole (base row.base))) :
      Typed (l.combine op r whole).parts := by
    unfold Poly.combine
    split
    · exact both hl hr
    · exact both hl (times (-1) [] (fun _ h => by cases h) hr)
    · split
      · intro p hp
        obtain ⟨c, hp⟩ := merged_mem (c := p.1) (t := p.2) hp
        show ∀ u ∈ (c, p.2).2, _
        refine both (both (times _ [] (fun _ h => by cases h) hr) (times _ [] (fun _ h => by cases h) hl)) (fun q hq => ?_) _ hp
        obtain ⟨o, ho, hq⟩ := List.mem_flatMap.mp hq
        exact times _ _ (hl o ho) hr q hq
      · exact alone hw
    · exact alone hw
  induction n with
  | zero => exact alone
  | succ n ih =>
    intro t h
    have h := bare_tracked (eval_tracked hM possible k n h)
    unfold sumOf
    generalize bare (eval false n Γ t) = u at h
    split
    · split
      · intro p hp; cases hp
      · exact alone h
    · rename_i op row' a b
      dsimp only
      split
      · subst_vars
        obtain ⟨T, S, B, hf, tele, hargs, _, _, _⟩ := h.app_inv
        obtain ⟨_, s⟩ := hf.atom_inv (T := (Prim.arith op row').ty) rfl
        have calls := (s.symm.calls' tele).symm
        obtain ⟨A1, T1, rfl, ha, hargs⟩ := hargs.arg_inv
        have ha := ha.conv calls.param.symm
        obtain ⟨A2, T2, e, hb, _⟩ := hargs.arg_inv
        have hb := hb.conv (CallsIn.param (e ▸ calls.inst ha.equal)).symm
        exact combined (ih ha) (ih hb) h
      · exact alone h
    · exact alone h

theorem right_heads (hM : Facts M) {a b T : Term} (h : compare M (n + 1) (.heads Γ a b) = some T) : Right M (.heads Γ a b) T := by
  intro A B ha hb
  -- If the variables have no values, then all terms are equal.
  by_cases possible : Possible Γ
  case neg => exact ⟨fun σ τ f => (possible ⟨σ, τ, f⟩).elim, fun σ τ f => (possible ⟨σ, τ, f⟩).elim, fun σ τ f => (possible ⟨σ, τ, f⟩).elim⟩
  simp only [compare] at h
  split at h
  · split at h
    · subst_vars
      obtain ⟨e, hi, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨e1, h1, hl, s1⟩ := ha.var_inv
      obtain ⟨e2, h2, _, s2⟩ := hb.var_inv
      rw [hi] at h1 h2
      cases h1
      cases h2
      exact ⟨(Tracked.var (M := M) hi hl).equal, s1, s2⟩
    · cases h
  · split at h
    · subst_vars
      obtain ⟨h1, s1⟩ := ha.atom_inv h
      obtain ⟨_, s2⟩ := hb.atom_inv h
      exact ⟨h1.equal, s1, s2⟩
    · cases h
  · obtain ⟨T0, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨T1, S1, B1, f1, he1, as1, g1, _, s1⟩ := ha.app_inv
    obtain ⟨T2, S2, B2, f2, he2, as2, g2, _, s2⟩ := hb.app_inv
    obtain ⟨eq, t1, t2⟩ := trusted_heads ih k h1 f1 f2
    have step := eval_equal true n Γ T0
    have c1 : CallsIn Γ (eval true n Γ T0) T1 := ((t1.symm.equal step).calls' he1).symm
    have c2 : CallsIn Γ (eval true n Γ T0) T2 := ((t2.symm.equal step).calls' he2).symm
    obtain ⟨r1, r2, r3⟩ := ih _ T h2 k _ _ _ _ _ _ as1 g1 as2 g2 c1 c2
    exact ⟨(r3.call he1 (eq.conv t1) s1.left).conv r1.symm, r1.trans s1, r2.trans s2⟩
  · split at h
    · subst_vars
      obtain ⟨S, h1, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨d1, ps1, T1, A1, D1, C1, v1, hD1, hC1, hT1, _, at1, s1⟩ := ha.field_inv
      obtain ⟨d2, ps2, T2, A2, D2, C2, v2, hD2, hC2, hT2, _, at2, s2⟩ := hb.field_inv
      obtain ⟨e, t1, t2⟩ := trusted_heads ih k h1 (eval_tracked hM possible k n v1) (eval_tracked hM possible k n v2)
      have e := (e.equalLeft (eval_equal false n Γ _).symm).equal (eval_equal false n Γ _).symm
      have step := eval_equal true n Γ S
      split at h
      · rename_i d ps hS
        rw [hS] at step
        split at h
        · rename_i D hD
          split at h
          · rename_i C T0 hC hT
            rw [hC] at hT
            have hT : ps.applyType C.ty = some T0 := hT
            split at h
            · rename_i c
              simp only [Bool.and_eq_true, decide_eq_true_eq] at c
              have sS := t1.left.equal step
              have t1 := (t1.symm.equal step).symm
              have t2 := (t2.symm.equal step).symm
              have e := e.conv sS
              have fact {d : Nat} {D : Data} (hD : M.data d = some D) := (hM d D hD).declared
              obtain ⟨_, x1⟩ := (hM _ _ hD).field_equal (fact hD) (fact hD1) hC hC1 c.1 hT hT1 e.left t1 (hM _ _ hD1) c.2 h at1
              obtain ⟨x2, x3⟩ := (hM _ _ hD).field_equal (fact hD) (fact hD2) hC hC2 c.1 hT hT2 e t2 (hM _ _ hD2) c.2 h at2
              exact ⟨x2, x1.trans s1, x3.trans s2⟩
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · split at h
    · rename_i A' v B' w c
      cases h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at c
      obtain ⟨v1, a1, s1⟩ := ha.the_inv
      obtain ⟨v2, b1, s2⟩ := hb.the_inv
      have sAB : SameIn Γ T B' := by
        rcases c.1 with q | q
        · exact v1.sameType.equal (quick_equal n q)
        · exact (trusted_types ih k q a1 b1).same
      have e : EqualIn Γ v w T := by
        rcases c.2 with q | q
        · exact v1.equal.equal (quick_equal n q)
        · exact trusted_same ih k q v1 (v2.conv sAB.symm) sAB.left
      have s1' : Equal Γ v (the T v) := .symm .the
      have s2' : Equal Γ w (the B' w) := .symm .the
      exact ⟨(e.equal s2').equalLeft s1', s1, sAB.trans s2⟩
    · cases h
  · split at h
    · rename_i A' v B' w c
      cases h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at c
      obtain ⟨B1, v1, wide, s1⟩ := ha.up_inv
      obtain ⟨B2, v2, _, s2⟩ := hb.up_inv
      have step := quick_equal n c.1
      have e : EqualIn Γ v w B1 := by
        rcases c.2 with q | q
        · exact v1.equal.equal (quick_equal n q)
        · obtain ⟨S, q⟩ := holds_some q
          obtain ⟨e, t1, _⟩ := trusted_heads ih k q (eval_tracked hM possible k n v1) (eval_tracked hM possible k n v2)
          exact ((e.equalLeft (eval_equal false n Γ v).symm).equal (eval_equal false n Γ w).symm).conv t1
      refine ⟨fun σ τ f => ?_, s1, (s2.symm.equal step.symm).symm⟩
      obtain ⟨P, h1, _, h3⟩ := e σ τ f
      obtain ⟨Q, h4, h5⟩ := (s1.left σ τ f).means
      exact ⟨Q, h4, h5, h4.good.join (wide σ τ f P Q h1 h4 _ _ h3) (Join.one (.up (.refl _))).symm (Join.one (.up (.refl _))).symm⟩
    · cases h
  · obtain ⟨W, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨W', h2, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · rename_i q
      simp only [Bool.and_eq_true] at q
      cases h
      obtain ⟨e1, s1⟩ := ha.written_inv h1
      obtain ⟨_, s2⟩ := hb.written_inv h2
      exact ⟨e1.equal (quick_equal n q.1), s1, (s2.symm.equal (quick_equal n q.2).symm).symm⟩
    · cases h

/-! ### Types -/

theorem right_teles {T S r : Term} (h : compare M (n + 1) (.teles Γ T S) = some r) : Right M (.teles Γ T S) r := by
  intro hT hS
  simp only [compare] at h
  split at h
  · have h := when_true h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, h1⟩, h2⟩ := h
    cases hT with
    | pi hA hT =>
      cases hS with
      | pi hB hS =>
        obtain ⟨l, tA⟩ := trusted_types ih k h1 hA hB
        obtain ⟨r, h2⟩ := holds_some h2
        have same := TwinsIn.same ⟨l, tA⟩
        obtain ⟨s, m, e1, e2, tT⟩ := ih _ r h2 k.add hT (hS.retype same)
        refine ⟨s.above l, m + 1, by rw [above_proofs]; exact ending_pi e1, by rw [above_proofs]; exact ending_pi e2, fun σ τ f => ?_⟩
        obtain ⟨P, p1, p2⟩ := (tA σ τ f).means
        refine samePi p1 p2 ⟨m, ending_subst e1, ending_subst e2⟩ (tA σ τ f) fun a b hab => ?_
        rw [subst_cons, subst_cons]
        obtain ⟨P', p3, p4⟩ := (same.left σ τ f).means
        cases Means.unique ⟨l, p1⟩ p3
        exact tT _ _ (f.cons p3 p4 (same.left σ τ f) hab)
  · have h := when_true h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, h2⟩ := h
    cases hT with
    | ret hA =>
      cases hS with
      | ret hB =>
        obtain ⟨l, t⟩ := trusted_types ih k h2 hA hB
        refine ⟨.type l, 0, rfl, rfl, fun σ τ f => ?_⟩
        obtain ⟨P, p1, p2⟩ := (t σ τ f).means
        exact sameEnd _ p1 p2 (t σ τ f)
  · cases hT with
    | all hA =>
      cases hS with
      | all hB =>
        obtain ⟨l, t⟩ := ih _ r h k (.type hA) (.type hB)
        rename_i m _
        refine ⟨.prop (max l m), 0, rfl, rfl, fun σ τ f => ?_⟩
        obtain ⟨P, p1, p2⟩ := (t σ τ f).means
        obtain ⟨Q, q1, _, extra, _⟩ := (hA.equal σ τ f).sort
        cases At.same_meaning p1 q1
        have p1 := At.mono (Nat.le_max_left l m) p1
        have p2 := At.mono (Nat.le_max_left l m) p2
        exact ⟨⟨0, rfl, rfl⟩, .of ⟨_, _, .refl _, .refl _, .all ((t σ τ f).mono (Nat.le_max_left l m))⟩, _, .all p1, .all p2, .all ⟨_, p1⟩ ⟨_, p2⟩,
          fun _ _ _ _ _ h => extra _ _ _ _ h⟩
  · cases h

theorem right_types (hM : Facts M) {A B r : Term} (h : compare M (n + 1) (.types Γ A B) = some r) : Right M (.types Γ A B) r := by
  intro hA hB
  by_cases possible : Possible Γ
  case neg => exact ⟨0, fun σ τ f => (possible ⟨σ, τ, f⟩).elim⟩
  simp only [compare] at h
  have h := when_true h
  obtain ⟨s, hA⟩ := hA.type_inv
  obtain ⟨s', hB⟩ := hB.type_inv
  have eA := eval_equal false n Γ A
  have eB := eval_equal false n Γ B
  have hA' := eval_tracked hM possible k n hA
  have hB' := eval_tracked hM possible k n hB
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with (h | ⟨⟨h1, h2⟩, h⟩) | h
  · exact .of_sort (hA.equal.equal (quick_equal n h))
  · refine TwinsIn.equal ?_ eA.symm eB.symm
    obtain ⟨e1, h1⟩ := Option.isSome_iff_exists.mp h1
    obtain ⟨e2, h2⟩ := Option.isSome_iff_exists.mp h2
    obtain ⟨r, h⟩ := holds_some h
    obtain ⟨s, _, _, _, t⟩ := ih _ r h k (hA'.tele_of h1) (hB'.tele_of h2)
    exact ⟨s.number, fun σ τ f => (t σ τ f).type.choose_spec.2.2.2⟩
  · refine TwinsIn.equal ?_ eA.symm eB.symm
    generalize eval false n Γ A = A' at h hA'
    generalize eval false n Γ B = B' at h hB'
    have pA := hA'.parts
    have pB := hB'.parts
    split at h
    · obtain ⟨l, t⟩ := trusted_types ih k h pA pB
      refine ⟨l, fun σ τ f => ?_⟩
      have t := t σ τ f
      obtain ⟨_, p1, p2⟩ := t.means
      exact .of ⟨⟨_, .nullable p1, .nullable p2⟩, _, _, _, .refl _, .refl _, .nullable t⟩
    · obtain ⟨l, t⟩ := trusted_types ih k h pA pB
      exact ⟨l, fun σ τ f => .of ⟨⟨_, .boxOf _ _, .boxOf _ _⟩, _, _, _, .refl _, .refl _, .box (t σ τ f)⟩⟩
    · simp only [Bool.and_eq_true] at h
      obtain ⟨l, t1⟩ := trusted_types ih k h.1 pA.1 pB.1
      obtain ⟨m, t2⟩ := trusted_types ih k h.2 pA.2 pB.2
      exact ⟨max l m, fun σ τ f => .resumption ((t1 σ τ f).mono (Nat.le_max_left l m)) ((t2 σ τ f).mono (Nat.le_max_right l m))⟩
    · rename_i Q F R G
      simp only [Bool.and_eq_true] at h
      obtain ⟨l, t1⟩ := trusted_types ih k h.1 pA.1 pB.1
      have family {Q R : Term} {l : Nat} (t : ∀ σ τ, Suits Γ σ τ → TwinAt l (.type (Q.subst σ) (R.subst τ))) :
          SameIn Γ (pi .many Q (ret .total type0)) (pi .many R (ret .total type0)) := by
        intro σ τ f
        obtain ⟨P, p1, p2⟩ := (t σ τ f).means
        exact (samePi (s := .type 1) p1 p2 ⟨0, rfl, rfl⟩ (t σ τ f) fun _ _ _ =>
          sameRet .total (.sort Nat.zero_lt_one) (.sort Nat.zero_lt_one) (.sort Nat.zero_lt_one) : SameTele _ (pi .many (Q.subst σ) (ret .total type0)) _).same
      have s := family t1
      have e := trusted_same ih k h.2 pA.2 (pB.2.conv s.symm) s.left
      refine ⟨l, fun σ τ f => .effect (t1 σ τ f) fun P a b hP hab => ?_⟩
      obtain ⟨P', h1, _, h3⟩ := e σ τ f
      exact (family_twin h1 h3 hP hab).mono (Nat.zero_le l)
    · rename_i A a b B c d
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      obtain ⟨l, t⟩ := trusted_types ih k h1 pA.1 pB.1
      have s := TwinsIn.same ⟨l, t⟩
      have e1 := trusted_same ih k h2 pA.2.1 (pB.2.1.conv s.symm) s.left
      have e2 := trusted_same ih k h3 pA.2.2 (pB.2.2.conv s.symm) s.left
      refine ⟨l, fun σ τ f => ?_⟩
      obtain ⟨P, p1, p2⟩ := (t σ τ f).means
      obtain ⟨P1, q1, _, x1⟩ := e1 σ τ f
      obtain ⟨P2, q2, _, x2⟩ := e2 σ τ f
      cases Means.unique ⟨l, p1⟩ q1
      cases Means.unique ⟨l, p1⟩ q2
      have good := p1.good (univ_good _)
      have same : P (c.subst τ) (d.subst τ) = P (a.subst σ) (b.subst σ) :=
        propext ⟨fun h => good.2.1 _ _ _ x1 (good.2.1 _ _ _ h (good.1 _ _ x2)), fun h => good.2.1 _ _ _ (good.1 _ _ x1) (good.2.1 _ _ _ h x2)⟩
      have right : At l ((Term.eq B c d).subst τ) (.type (flat fun _ _ => P (c.subst τ) (d.subst τ))) := .eq _ _ p2
      rw [same] at right
      exact .silent (.eq _ _ p1) right (.eq _ _) (.eq _ _)
    · rename_i A t B u
      simp only [Bool.and_eq_true] at h
      obtain ⟨l, tw⟩ := trusted_types ih k h.1 pA.1 pB.1
      have s := TwinsIn.same ⟨l, tw⟩
      have moved : Tracked M (.term (plain .many A :: Γ) u (base .bool)) := by
        have := pB.2.move _ _ (s.moves (π := .many) (ρ := .many)); rwa [subst_var] at this
      have e := trusted_same ih k.add h.2 pA.2 moved fun _ _ _ => .base _
      refine ⟨l, fun σ τ f => ?_⟩
      obtain ⟨P, p1, p2⟩ := (tw σ τ f).means
      have good := p1.good (univ_good _)
      obtain ⟨P', p3, p4⟩ := (s.left σ τ f).means
      cases Means.unique ⟨l, p1⟩ p3
      have both (a : Term) (ha : P a a) : Join ((t.subst (liftSubst σ)).inst a) yes ↔ Join ((u.subst (liftSubst τ)).inst a) yes := by
        obtain ⟨Q, h3, _, h⟩ := e _ _ (f.cons p3 p4 (s.left σ τ f) ha)
        obtain ⟨c, h5, h6⟩ := bool_steps ((base_inv (b := .bool) h3).mp h)
        rw [subst_cons, subst_cons]
        exact ⟨fun j => by cases bool_eq h5 j; exact ⟨_, h6, .refl _⟩, fun j => by cases bool_eq h6 j; exact ⟨_, h5, .refl _⟩⟩
      have same : P.such (t.subst (liftSubst σ)) = P.such (u.subst (liftSubst τ)) := by
        refine Meaning.ext ?_
        funext n a b
        refine propext ⟨fun ⟨h, ha, hb⟩ => ?_, fun ⟨h, ha, hb⟩ => ?_⟩
        · exact ⟨h, (both a (good.left ⟨n, h⟩)).mp ha, (both b (good.right ⟨n, h⟩)).mp hb⟩
        · exact ⟨h, (both a (good.left ⟨n, h⟩)).mpr ha, (both b (good.right ⟨n, h⟩)).mpr hb⟩
      have right : At l (Term.such (B.subst τ) (u.subst (liftSubst τ))) (.type (P.such (t.subst (liftSubst σ)))) := by rw [same]; exact .such p2
      exact .of ⟨⟨_, .such p1, right⟩, _, _, _, .refl _, .refl _, .such (tw σ τ f)⟩
    · split at h
      · rename_i S hS
        obtain ⟨e, _, _⟩ := trusted_heads ih k hS hA' hB'
        have step := eval_equal true n Γ S
        split at h
        · rename_i s hs
          rw [hs] at step
          refine .of_sort (s := s) fun σ τ f => ?_
          obtain ⟨P, p1, p2, p3⟩ := e σ τ f
          exact ⟨P, p1.join (step.join f.fits.fills), p2.join (step.join f.fits.fills'), p3⟩
        · cases h
      · cases h

/-! ### Values -/

theorem right_fields {a b T r : Term} {i : Nat} (h : compare M (n + 1) (.fields Γ a b i T) = some r) : Right M (.fields Γ a b i T) r := by
  intro S sa sb hT hS count ha hb
  simp only [compare] at h
  split at h
  · rename_i A T
    have h := when_true h
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    cases hT with
    | pi hT =>
    cases hS with
    | ret => cases count
    | pi hS =>
      have fb := hb.first
      have e := trusted_same ih k h1 (sa.first ha.first.1 ha.first.2) ((sb.first fb.1 fb.2.left).conv fb.2) ha.first.2
      obtain ⟨r, h2⟩ := holds_some h2
      refine .next e (ih _ r h2 k _ sa.rest sb.rest (hT.subst _) (hS.subst _) ?_ (ha.rest ha.first.1 ha.first.1) (hb.rest fb.1 (e.symm.conv fb.2.symm)))
      rw [Term.inst, Term.inst, pis_subst hT, pis_subst hS]
      exact Nat.succ.inj count
  · intro σ τ _ l R hR fs gs h h' _ _
    cases Interp.fieldsEnd_inv hR
    exact flat_iff.mpr ⟨(flat_iff.mp h).1, (flat_iff.mp h').1⟩
  · cases h

theorem right_calls {a b as T r : Term} (h : compare M (n + 1) (.calls Γ a b as T) = some r) : Right M (.calls Γ a b as T) r := by
  intro T0 e he ha hb has sT σ τ f R hR
  have args := has.isArgs
  simp only [compare] at h
  split at h
  · rename_i π A T
    refine Calls.pi_intro (A := A.subst σ) (T := T.subst (liftSubst σ)) hR fun P hP x y hxy R' hR' => ?_
    have sA := sT.param
    obtain ⟨P', p1, p2⟩ := (sA σ τ f).means
    cases hP.unique p1
    have ha' := ha.weaken (plain π A)
    have hb' := hb.weaken (plain π A)
    have he' : (T0.shift 1).ending = some e := by rw [shift_eq_subst]; exact ending_subst he
    have has' := (has.weaken_args (plain π A)).snoc (π := π) (S := T.rename (liftName (· + 1))) (.var (i := 0) (e := plain π A) rfl rfl)
    rw [inst_new] at has'
    rw [subst_cons] at hR'
    have := ih _ r h k.add (T0.shift 1) e he' ha' hb' has' sT.under _ _ (f.cons p1 p2 (sA σ τ f) hxy) R' hR'
    simpa only [snoc_subst (isArgs_shift args 1), shift_cons, shift_zero, append_snoc (args.subst _), Term.subst, Typekernel.cons] using this
  · rename_i B r'
    obtain ⟨l, hR⟩ := hR
    rw [Interp.retProg_inv (B := B.subst σ) (r := r'.subst σ) hR]
    trivial
  · rename_i B r'
    have g := Gives.ret B r'
    have sB := sT.gives g g
    have call {c : Term} (hc : Tracked M (.term Γ c T0)) : Tracked M (.term Γ (app c as) B) := .app hc (isTele_of he) has g ((has.applied g).call (isTele_of he) hc.equal sB) sB
    obtain ⟨P, h1, _, h3⟩ := ih _ r h k (call ha) (call hb) sB σ τ f
    obtain ⟨l, hR⟩ := hR
    obtain ⟨P', hP', rfl⟩ := Interp.retTotal_inv (B := B.subst σ) hR
    cases h1.unique ⟨l, hP'⟩
    show P (app _ (append _ done)) (app _ (append _ done))
    rw [append_done (args.subst σ), append_done (args.subst τ)]
    exact h3
  · rename_i B r'
    have g := Gives.all B r'
    have sB := sT.gives g g
    have call {c : Term} (hc : Tracked M (.term Γ c T0)) : Tracked M (.term Γ (app c as) B) := .app hc (isTele_of he) has g ((has.applied g).call (isTele_of he) hc.equal sB) sB
    obtain ⟨P, h1, _, h3⟩ := ih _ r h k (call ha) (call hb) sB σ τ f
    obtain ⟨l, hR⟩ := hR
    obtain ⟨P', hP', rfl⟩ := Interp.all_inv (B := B.subst σ) hR
    cases h1.unique ⟨l, hP'⟩
    show P (app _ (append _ done)) (app _ (append _ done))
    rw [append_done (args.subst σ), append_done (args.subst τ)]
    exact h3
  · cases h

/-! ### Terms that wait for a value -/

theorem right_arms {d i : Nat} {ps v arms arms' A r : Term} {Cs : List Ctor} (h : compare M (n + 1) (.arms Γ d ps v arms arms' A i Cs) = some r) :
    Right M (.arms Γ d ps v arms arms' A i Cs) r := by
  intro j C hC
  simp only [compare] at h
  split at h
  · simp at hC
  · split at h
    · rename_i T arm arm' hT harm harm'
      have h := when_true h
      simp only [Bool.and_eq_true] at h
      cases j with
      | zero => cases hC; exact ⟨T, arm, arm', hT, harm, harm', fun ha hb s => trusted_same ih k h.1 ha hb s⟩
      | succ j =>
        obtain ⟨r, h⟩ := holds_some h.2
        have := ih _ r h k j C hC
        rwa [show i + 1 + j = i + (j + 1) by omega] at this
    · cases h

theorem right_params {as bs t r : Term} (h : compare M (n + 1) (.params Γ as bs t) = some r) : Right M (.params Γ as bs t) r := by
  intro T0 T0' X X' T T' T1 T1' S S' B ht ht' s0 s0' total total' s s' has g hbs
  simp only [compare] at h
  split at h
  · rename_i a as _ b bs _ A t
    have h := when_true h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, h1⟩, h2⟩ := h
    obtain ⟨r, h2⟩ := holds_some h2
    cases has with
    | arg ha has =>
    cases hbs with
    | arg hb hbs =>
    cases ht with
    | lam hA ht =>
    cases ht' with
    | lam _ ht' =>
    cases total with
    | ret => intro σ τ f; exact ((s σ τ f).ends (.inl rfl)).elim
    | all => intro σ τ f; exact ((s σ τ f).ends (.inr rfl)).elim
    | @pi _ A1 T total =>
    cases total' with
    | ret => intro σ τ f; exact ((s' σ τ f).ends (.inl rfl)).elim
    | all => intro σ τ f; exact ((s' σ τ f).ends (.inr rfl)).elim
    | @pi _ A2 T' total' =>
      have s0 : CallsIn Γ (Term.pi _ A _) (Term.pi _ A1 (addLast .many X T)) := s0
      have s0' : CallsIn Γ (Term.pi _ A _) (Term.pi _ A2 (addLast .many X' T')) := s0'
      have sA := s0.param.trans s.param
      have ha := ha.conv sA.symm
      have hb := hb.conv (s0'.param.trans s'.param).symm
      have e := trusted_same ih k h1 ha hb sA.left
      have n1 := s0.inst ha.equal
      have n2 := s0'.inst e
      obtain ⟨Y, y⟩ := addLast_subst total .many X (Term.single a)
      obtain ⟨Y', y'⟩ := addLast_subst total' .many X' (Term.single b)
      unfold Term.inst at n1 n2
      rw [y] at n1
      rw [y'] at n2
      exact .next (e.conv sA) (ih _ r h2 k _ _ _ _ _ _ _ _ _ _ _ (ht.move _ _ (ha.single sA.left)) (ht'.move _ _ (ha.single sA.left)) n1 n2 (pis_subst_total total _).2 (pis_subst_total total' _).2
        (s.inst (ha.equal.conv s0.param)) (s'.inst ((hb.equal).conv s0'.param)) has g hbs)
  · cases has
    cases hbs
    exact .none g
  · cases h

omit ih k in
/-- An `if` that tests a function is equal to its first branch. -/
theorem taken_right {a t A : Term} (h : taken n Γ a = some t) (ha : Tracked M (.term Γ a A)) : Tracked M (.term Γ t A) ∧ EqualIn Γ a t A := by
  unfold taken at h
  split at h
  · rename_i v D F w y t _ u
    split at h
    · rename_i m he
      split at h
      · subst_vars
        cases h
        obtain ⟨hP, _, decides, B, ht, _, s⟩ := ha.ite_inv
        -- The test belongs to a function type.
        have hv : EqualIn Γ w w F := by
          obtain ⟨_, p⟩ := hP.type_inv
          obtain ⟨T, S, _, hf, htele, has, _, _, _⟩ := p.parts.2.1.app_inv
          have calls := ((hf.atom_inv (T := Prim.ty .truthy) rfl).2.symm.calls' htele).symm
          obtain ⟨A1, T1, rfl, hF, has⟩ := has.arg_inv
          obtain ⟨A2, T2, e, hv, _⟩ := has.arg_inv
          have calls : CallsIn Γ (Term.pi .erased type0 (Term.pi .many (var 0) (ret .total (base .bool)))) (Term.pi .erased A1 T1) := calls
          have := calls.inst (hF.equal.conv calls.param.symm)
          rw [e] at this
          exact hv.equal.conv (CallsIn.param (π := .many) (A := F) (T := ret .total (base .bool)) this).symm
        have truth (σ τ : Nat → Term) (f : Suits Γ σ τ) : ∃ x, Steps (w.subst σ) x ∧ x.shape = some .function := by
          obtain ⟨R, h1, _, h3⟩ := hv σ τ f
          have step := (eval_equal true n Γ F).join f.fits.fills
          obtain ⟨_, _, rfl⟩ := (h1.join step).function_inv (b := false) (n := m) (ending_subst he)
          exact ((flat_iff.mp h3).1 rfl).1
        have known (σ τ : Nat → Term) (f : Suits Γ σ τ) : Holds ((eq D (app (prim .truthy) (arg .erased F (arg .many w done))) y).subst σ) := by
          obtain ⟨x, _, s, h1, _, h3, _, h4, _⟩ := decides σ τ f
          obtain ⟨x', h5, h6⟩ := truth σ τ f
          cases shape_unique h1 h5 h3 h6
          exact h4.mp rfl
        have ht := ht.move _ _ (hP.learn known)
        rw [show (B.shift 1).subst (Term.single shown) = B from shift_inst B _] at ht
        have ht := ht.conv s
        refine ⟨ht, fun σ τ f => ?_⟩
        obtain ⟨x, h5, h6⟩ := truth σ τ f
        refine (ht.equal σ τ f).join ?_ (.refl _)
        rw [show (t.subst (Term.single shown)).subst σ = (t.subst (liftSubst σ)).inst shown from inst_subst t shown σ]
        exact ((Join.node (g := .ite) ⟨_, h5, .refl _⟩ (.refl _)).trans (.one (.iteTrue h6 rfl (.refl _)))).symm
      · cases h
    · cases h
  · cases h

theorem right_waiting (hM : Facts M) {a b A r : Term} (h : compare M (n + 1) (.waiting Γ a b A) = some r) : Right M (.waiting Γ a b A) r := by
  intro ha hb sA
  by_cases possible : Possible Γ
  case neg => exact fun σ τ f => (possible ⟨σ, τ, f⟩).elim
  simp only [compare] at h
  split at h
  · have step {c : Term} (hc : Tracked M (.term Γ c A)) : Tracked M (.term Γ ((taken n Γ c).getD c) A) ∧ EqualIn Γ c ((taken n Γ c).getD c) A := by
      cases ht : taken n Γ c with
      | none => exact ⟨hc, hc.equal⟩
      | some t => exact taken_right ht hc
    exact (step ha).2.trans ((ih _ r h k (step ha).1 (step hb).1 sA).trans (step hb).2.symm)
  split at h
  · have h := when_true h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨_, h1⟩, h2⟩, h3⟩, h4⟩ := h
    obtain ⟨p1, q1, d1, B1, t1, u1, s1⟩ := ha.ite_inv
    obtain ⟨p2, q2, d2, B2, t2, u2, s2⟩ := hb.ite_inv
    have sP := (trusted_types ih k h1 p1 p2).same
    have sQ := (trusted_types ih k h2 q1 q2).same
    have t2 := t2.move _ _ (sP.moves (π := .erased) (ρ := .erased))
    have u2 := u2.move _ _ (sQ.moves (π := .erased) (ρ := .erased))
    rw [subst_var, subst_var] at t2 u2
    exact ite_equal d1 d2 sP sQ (trusted_same ih k.add h3 (t1.conv (s1.weaken _)) (t2.conv (s2.weaken _)) (sA.weaken _))
      (trusted_same ih k.add h4 (u1.conv (s1.weaken _)) (u2.conv (s2.weaken _)) (sA.weaken _))
  · rename_i c v arms c' v' arms' _
    obtain ⟨S, h1, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · rename_i d ps hS
      split at h
      · rename_i D hD
        have h := when_true h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨rfl, rfl⟩, frozen⟩, h2⟩ := h
        obtain ⟨r, h2⟩ := holds_some h2
        obtain ⟨d1, ps1, B1, D1, v1, hD1, _, arms1, _, s1⟩ := ha.mat_inv
        obtain ⟨d2, ps2, B2, D2, v2, hD2, _, arms2, _, s2⟩ := hb.mat_inv
        obtain ⟨e, t1, t2⟩ := trusted_heads ih k h1 (eval_tracked hM possible k n v1) (eval_tracked hM possible k n v2)
        have step := eval_equal true n Γ S
        rw [hS] at step
        have sS := t1.left.equal step
        have e := ((e.equalLeft (eval_equal false n Γ v).symm).equal (eval_equal false n Γ v').symm).conv sS
        have t1 := (t1.symm.equal step).symm
        have t2 := (t2.symm.equal step).symm
        have found := ih _ r h2 k
        intro σ τ f
        have facts := hM d D hD
        obtain ⟨P, p1, _, p3⟩ := e σ τ f
        obtain ⟨PB, b1, b2⟩ := (sA σ τ f).means
        refine ⟨PB, b1, b2, facts.arms frozen p1 p3 b1 fun i C hC => ?_⟩
        obtain ⟨T, arm, arm', hT, harm, harm', eq⟩ := found i C hC
        rw [Nat.zero_add] at harm harm' eq
        have hps := ((facts.ctors i C hC).fields hT).1
        -- Both scrutinees have the data type `d`, seen with these values of the variables.
        have look {d1 : Nat} {ps1 B1 v0 arm0 arms0 : Term} {D1 : Data} (hD1 : M.data d1 = some D1) (t1 : SameIn Γ (dataType d ps) (dataType d1 ps1)) (s1 : SameIn Γ B1 A)
            (h0 : EqualIn Γ v0 v (dataType d ps)) (harm : arms0.nthCase i = some arm0)
            (arms1 : ∀ (i : Nat) (C : Ctor), D1.ctors[i]? = some C → ∃ T arm, ps1.applyType C.ty = some T ∧ Telescope T ∧ IsArgs ps1 ∧ ps.argCount = ps1.argCount ∧
              arms0.nthCase i = some arm ∧ Tracked M (.term Γ arm (armFor d1 i C T v0 B1 ps1))) : Tracked M (.term Γ arm0 (armFor d i C T v A ps)) := by
          cases same_data_name (t1 σ τ f)
          rw [hD] at hD1
          cases hD1
          obtain ⟨T1, _, hT1, _, _, _, harm1, h1⟩ := arms1 i C hC
          cases harm.symm.trans harm1
          exact h1.conv (facts.arms_same hC frozen hT1 hT (h0.conv t1) t1.symm s1)
        have t := eq (look hD1 t1 s1 e.left harm arms1) (look hD2 t2 s2 e.symm harm' arms2) (facts.arms_same hC frozen hT hT e.left sS.right sA)
        obtain ⟨R, r1, _, r3⟩ := t σ τ f
        obtain ⟨_, R, hR, rfl⟩ := r1.head (isTele_subst (by have := ((facts.ctors i C hC).fields hT).2.1; cases this <;> exact trivial) σ)
        exact ⟨T, arm, arm'.subst τ, R, hT, harm, nthCase_subst τ harm', hR, (flat_iff.mp r3).2⟩
      · cases h
    · cases h
  · split at h
    · rename_i _ F as _ G bs π T t ht
      have h := when_true h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨rfl, rfl⟩, h2⟩ := h
      obtain ⟨r, h2⟩ := holds_some h2
      obtain ⟨T1, S1, B1, f1, he1, as1, g1, _, s1⟩ := ha.app_inv
      obtain ⟨T2, S2, B2, f2, he2, as2, g2, _, s2⟩ := hb.app_inv
      obtain ⟨U1, X1, _, F1, total1, _, t1⟩ := f1.fix_inv
      obtain ⟨U2, X2, _, F2, total2, _, t2⟩ := f2.fix_inv
      have F1 := bare_tracked (eval_tracked hM possible k n F1)
      have F2 := bare_tracked (eval_tracked hM possible k n F2)
      rw [ht] at F1 F2
      obtain ⟨V1, _, v1, e1, w1⟩ := F1.fn_form (.inl ⟨_, _, _, rfl⟩)
      obtain ⟨V2, _, v2, e2, w2⟩ := F2.fn_form (.inl ⟨_, _, _, rfl⟩)
      obtain ⟨_, y1⟩ := total1.ending
      obtain ⟨_, y2⟩ := total2.ending
      have := ih _ r h2 k _ _ _ _ _ _ _ _ _ _ _ v1 v2 (w1.calls e1) (w2.calls e2) total1 total2 (t1.calls y1) (t2.calls y2) as1 g1 as2
      exact (this.call he1 f1.equal s1.left).conv s1
    · cases h
  · cases h

theorem right_same (hM : Facts M) {a b A r : Term} (h : compare M (n + 1) (.same Γ a b A) = some r) : Right M (.same Γ a b A) r := by
  intro ha hb s
  by_cases possible : Possible Γ
  case neg => exact fun σ τ f => (possible ⟨σ, τ, f⟩).elim
  simp only [compare] at h
  have h := when_true h
  have step := eval_equal true n Γ A
  have s := s.equal step
  suffices e : EqualIn Γ a b (eval true n Γ A) from e.conv s.symm
  have ha := ha.conv s
  have hb := hb.conv s
  have s := s.right
  generalize eval true n Γ A = A' at h ha hb s
  have tidy {t A : Term} (h : Tracked M (.term Γ t A)) : EqualIn Γ (eval true n Γ t) (eval true n Γ t) A :=
    (h.equal.equal (eval_equal true n Γ t)).equalLeft (eval_equal true n Γ t)
  have out (t : Term) : Equal Γ (bare (eval false n Γ t)) t := .symm (.trans (eval_equal false n Γ t) (bare_equal _))
  simp only [Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact ha.equal.equal (quick_equal n h)
  · exact statement_equal h ha.equal hb.equal
  split at h
  · simp only [Bool.or_eq_true] at h
    rcases h with h | h
    · exact (trusted_types ih k h (.type ha) (.type hb)).at_sort ha.equal hb.equal
    · obtain ⟨r, h⟩ := holds_some h
      exact (((ih _ r h k (bare_tracked (eval_tracked hM possible k n ha)) (bare_tracked (eval_tracked hM possible k n hb)) s).equalLeft (out a)).equal (out b))
  · split at h
    · rename_i he
      obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp he
      simp only [Bool.or_eq_true] at h
      rcases h with h | h
      case inr =>
        obtain ⟨r, h⟩ := holds_some h
        exact (((ih _ r h k (bare_tracked (eval_tracked hM possible k n ha)) (bare_tracked (eval_tracked hM possible k n hb)) s).equalLeft (out a)).equal (out b))
      obtain ⟨r, h⟩ := holds_some h
      have calls := ih _ r h k A' e he ha hb .done (s.calls he)
      intro σ τ f
      obtain ⟨P, h1, h2, h3⟩ := ha.equal σ τ f
      obtain ⟨Q, h4, _, h6⟩ := hb.equal σ τ f
      cases h1.unique h4
      obtain ⟨R, hR, rfl⟩ := h1.function_inv (b := e.1) (n := e.2) (ending_subst he)
      exact ⟨_, h1, h2, flat_iff.mpr ⟨fun e => ⟨((flat_iff.mp h3).1 e).1, ((flat_iff.mp h6).1 e).2⟩, calls σ τ f R hR⟩⟩
    · simp only [Bool.or_eq_true] at h
      rcases h with (h | h | h) | h
      · obtain ⟨T, h⟩ := holds_some h
        obtain ⟨e, t, _⟩ := trusted_heads ih k h ha hb
        exact e.conv t
      · obtain ⟨T, h⟩ := holds_some (Bool.and_eq_true _ _ ▸ h).2
        obtain ⟨e, t, _⟩ := trusted_heads ih k h (eval_tracked hM possible k n ha) (eval_tracked hM possible k n hb)
        exact ((e.conv t).equalLeft (eval_equal false n Γ a).symm).equal (eval_equal false n Γ b).symm
      · obtain ⟨r, h⟩ := holds_some h
        exact (((ih _ r h k (bare_tracked (eval_tracked hM possible k n ha)) (bare_tracked (eval_tracked hM possible k n hb)) s).equalLeft (out a)).equal (out b))
      · split at h
        · split at h
          · split at h
            · rename_i d ps _ _ _ D hD _ _ C T hC hT
              rw [hC] at hT
              have hT : ps.applyType C.ty = some T := hT
              simp only [Bool.and_eq_true] at h
              obtain ⟨⟨frozen, _⟩, h⟩ := h
              obtain ⟨r, h⟩ := holds_some h
              have facts := hM _ _ hD
              have cf := facts.ctors 0 C (by rw [hC]; rfl)
              have start {v : Term} (hv : Tracked M (.term Γ v (dataType d ps))) : StructAt M Γ v ps.argCount T :=
                ⟨d, ps, D, C, T, 0, hv, hD, hC, cf.closed.subst_eq, hT, rfl, fun k => by rw [Nat.zero_add]⟩
              have ht := (cf.fields hT).2.1
              have parts := ih _ r h k T (start ha) (start hb) ht ht rfl (facts.fields_of hC frozen hT hT ha.equal s) (facts.fields_of hC frozen hT hT hb.equal s)
              intro σ τ f
              obtain ⟨P, h1, h2, h3⟩ := ha.equal σ τ f
              obtain ⟨Q, h4, _, h6⟩ := hb.equal σ τ f
              cases h1.unique h4
              have good := h1.good
              exact ⟨P, h1, h2, facts.extensional hC frozen hT h1 (good.left h3) (good.right h6) (parts σ τ f)⟩
            · cases h
          · cases h
        · refine sums_equal (.inl rfl) (fun σ τ f => sameSum_counts (.inl rfl) f (fun t u ht hu same => ?_) h) ha.equal hb.equal
          have parts {t : Term} := sumOf_tracked hM (.inl rfl) n possible k (t := t)
          have typed {t : Term} (h : ∃ p ∈ (sumOf false .fixed n Γ a).parts ++ (sumOf false .fixed n Γ b).parts, t ∈ p.2) : Tracked M (.term Γ t _) :=
            h.elim fun p h => (List.mem_append.mp h.1).elim (fun hp => parts ha p hp t h.2) fun hp => parts hb p hp t h.2
          exact equal_values (.inl rfl) (trusted_same ih k same (typed ht) (typed hu) s) f
        · simp only [Bool.and_eq_true] at h
          have parts {t : Term} := sumOf_tracked hM (.inr rfl) n possible k (t := t)
          have typed {t : Term} (h : ∃ p ∈ (sumOf false .exact n Γ a).parts ++ (sumOf false .exact n Γ b).parts, t ∈ p.2) : Tracked M (.term Γ t _) :=
            h.elim fun p h => (List.mem_append.mp h.1).elim (fun hp => parts ha p hp t h.2) fun hp => parts hb p hp t h.2
          have e : EqualIn Γ (eval true n Γ a) (eval true n Γ b) (base .bigInt) := by
            refine sums_equal (.inr ⟨rfl, h.1.1, h.1.2⟩) (fun σ τ f x y hx hy => ?_) (tidy ha) (tidy hb)
            refine sameSum_counts (.inr rfl) f (fun t u ht hu same => ?_) h.2 x y (hx.join ((eval_equal true n Γ a).symm.join f.fits.fills')) (hy.join ((eval_equal true n Γ b).symm.join f.fits.fills'))
            exact equal_values (.inr rfl) (trusted_same ih k same (typed ht) (typed hu) s) f
          exact (e.equalLeft (eval_equal true n Γ a).symm).equal (eval_equal true n Γ b).symm
        · cases h
end

/-- **Each answer of `compare` is right**, whatever the limit is. -/
theorem compare_right {M : Module} (hM : Facts M) (n : Nat) : Trusted M n := by
  induction n with
  | zero => intro ask r h; simp only [compare] at h; cases h
  | succ n ih =>
    intro ask r h k
    cases ask with
    | same => exact right_same ih k hM h
    | calls => exact right_calls ih k h
    | fields => exact right_fields ih k h
    | types => exact right_types ih k hM h
    | teles => exact right_teles ih k h
    | heads => exact right_heads ih k hM h
    | args => exact right_args ih k h
    | waiting => exact right_waiting ih k hM h
    | arms => exact right_arms ih k h
    | params => exact right_params ih k h
    | progs | progArgs => exact trivial

/-- **Two terms that the kernel finds equal are equal.** -/
theorem equalAt_right {M : Module} (hM : Facts M) {n : Nat} {Γ : Ctx} {a b A : Term} (h : equalAt M n Γ a b A = true) (k : KnownValues M Γ)
    (ha : Tracked M (.term Γ a A)) (hb : Tracked M (.term Γ b A)) (s : SameIn Γ A A) : EqualIn Γ a b A :=
  trusted_same (compare_right hM n) k h ha hb s

end Typekernel.Core
