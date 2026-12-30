import Typekernel.CompareSound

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

def Ask.context : Ask → Ctx
  | .same Γ _ _ _ | .calls Γ _ _ _ _ | .fields Γ _ _ _ _ | .types Γ _ _ | .teles Γ _ _ | .heads Γ _ _ | .args Γ _ _ _ => Γ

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

theorem right_heads (hM : Facts M) {a b T : Term} (h : compare M (n + 1) (.heads Γ a b) = some T) : Right M (.heads Γ a b) T := by
  intro A B ha hb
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
      obtain ⟨e, t1, t2⟩ := trusted_heads ih k h1 (eval_tracked k n v1) (eval_tracked k n v2)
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

theorem right_types {A B r : Term} (h : compare M (n + 1) (.types Γ A B) = some r) : Right M (.types Γ A B) r := by
  intro hA hB
  simp only [compare] at h
  have h := when_true h
  obtain ⟨s, hA⟩ := hA.type_inv
  obtain ⟨s', hB⟩ := hB.type_inv
  have eA := eval_equal false n Γ A
  have eB := eval_equal false n Γ B
  have hA' := eval_tracked k n hA
  have hB' := eval_tracked k n hB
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

theorem right_same (hM : Facts M) {a b A r : Term} (h : compare M (n + 1) (.same Γ a b A) = some r) : Right M (.same Γ a b A) r := by
  intro ha hb s
  simp only [compare] at h
  have h := when_true h
  have step := eval_equal true n Γ A
  have s := s.equal step
  suffices e : EqualIn Γ a b (eval true n Γ A) from e.conv s.symm
  have ha := ha.conv s
  have hb := hb.conv s
  have s := s.right
  generalize eval true n Γ A = A' at h ha hb s
  simp only [Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact ha.equal.equal (quick_equal n h)
  · exact statement_equal h ha.equal hb.equal
  split at h
  · exact (trusted_types ih k h (.type ha) (.type hb)).at_sort ha.equal hb.equal
  · split at h
    · rename_i he
      obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp he
      obtain ⟨r, h⟩ := holds_some h
      have calls := ih _ r h k A' e he ha hb .done (s.calls he)
      intro σ τ f
      obtain ⟨P, h1, h2, h3⟩ := ha.equal σ τ f
      obtain ⟨Q, h4, _, h6⟩ := hb.equal σ τ f
      cases h1.unique h4
      obtain ⟨R, hR, rfl⟩ := h1.function_inv (b := e.1) (n := e.2) (ending_subst he)
      exact ⟨_, h1, h2, flat_iff.mpr ⟨fun e => ⟨((flat_iff.mp h3).1 e).1, ((flat_iff.mp h6).1 e).2⟩, calls σ τ f R hR⟩⟩
    · simp only [Bool.or_eq_true] at h
      rcases h with (h | h) | h
      · obtain ⟨T, h⟩ := holds_some h
        obtain ⟨e, t, _⟩ := trusted_heads ih k h ha hb
        exact e.conv t
      · obtain ⟨T, h⟩ := holds_some (Bool.and_eq_true _ _ ▸ h).2
        obtain ⟨e, t, _⟩ := trusted_heads ih k h (eval_tracked k n ha) (eval_tracked k n hb)
        exact ((e.conv t).equalLeft (eval_equal false n Γ a).symm).equal (eval_equal false n Γ b).symm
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
    | types => exact right_types ih k h
    | teles => exact right_teles ih k h
    | heads => exact right_heads ih k hM h
    | args => exact right_args ih k h

/-- **Two terms that the kernel finds equal are equal.** -/
theorem equalAt_right {M : Module} (hM : Facts M) {n : Nat} {Γ : Ctx} {a b A : Term} (h : equalAt M n Γ a b A = true) (k : KnownValues M Γ)
    (ha : Tracked M (.term Γ a A)) (hb : Tracked M (.term Γ b A)) (s : SameIn Γ A A) : EqualIn Γ a b A :=
  trusted_same (compare_right hM n) k h ha hb s

end Typekernel.Core
