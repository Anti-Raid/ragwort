import Typekernel.Twins

/-!
# Equality that knows types: levels

`Univ` says when two types of a sort are equal: they relate the same terms, and they have the same structure. So `(Box Int)` and `(Box String)` are
different, although boxes are only addresses in types.
-/

namespace Typekernel.Core

set_option linter.unusedSectionVars false

variable [Decls]

open Term
open Typekernel.Interp (IsTele)

/-! ## Levels -/

/-- What else holds for the types of a sort. Equal values of small types pass the same tests, and all proofs of a statement are equal. -/
def Extra : Level → Meaning → Prop
  | .type 0, P => ∀ a b, P a b → Alike a b
  | .type _, _ => True
  | .prop _, P => ∀ a b c d, P a b → P c d

/-- Two types are equal if they have the same meaning and the same structure. -/
def Univ : Nat → Level → Rel
  | 0, _, _, _ => False
  | n + 1, s, A, B => (s.number < n ∧ Univ n s A B) ∨
      (s.number = n ∧ ∃ P, Interp (Univ n) n A (.type P) ∧ Interp (Univ n) n B (.type P) ∧ Extra s P ∧ Twin (Univ n) n (.type A B))

abbrev At (l : Nat) : Term → Sense → Prop := Interp (Univ l) l
abbrev TwinAt (l : Nat) : Covering → Prop := Twin (Univ l) l

theorem univ_iff {n : Nat} {s : Level} (h : s.number < n) {A B : Term} :
    Univ n s A B ↔ ∃ P, At s.number A (.type P) ∧ At s.number B (.type P) ∧ Extra s P ∧ TwinAt s.number (.type A B) := by
  induction n with
  | zero => exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    simp only [Univ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h' | h'
    · rw [ih h']
      constructor
      · rintro (⟨_, h⟩ | ⟨e, _⟩)
        · exact h
        · exact absurd e (Nat.ne_of_lt h')
      · exact fun h => .inl ⟨h', h⟩
    · subst h'
      constructor
      · rintro (⟨h, _⟩ | ⟨_, h⟩)
        · exact absurd h (Nat.lt_irrefl _)
        · exact h
      · exact fun h => .inr ⟨rfl, h⟩

theorem univ_good (n : Nat) : ∀ s : Level, s.number < n → Graded (flat (Univ n s)) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro s hs
    have hU := ih s.number hs
    have same : Univ n s = fun A B => ∃ P, At s.number A (.type P) ∧ At s.number B (.type P) ∧ Extra s P ∧ TwinAt s.number (.type A B) := by
      funext A B; exact propext (univ_iff hs)
    rw [same]
    refine flat_graded (fun A B ⟨P, hA, hB, e, t⟩ => ⟨P, hB, hA, e, t.symm hU⟩) ?_ fun A A' B ⟨P, hA, hB, e, t⟩ j => ⟨P, hA.join hU j, hB, e, t.join hU j (.refl _)⟩
    rintro A B C ⟨P, hA, hB, e, t⟩ ⟨Q, hB', hC, _, t'⟩
    cases hB.unique hU hB' trivial
    exact ⟨P, hA, hC, e, t.trans hU t'⟩

theorem univ_same {m n : Nat} {s : Level} (hm : s.number < m) (hn : s.number < n) : Univ m s = Univ n s := by
  funext A B
  exact propext ((univ_iff hm).trans (univ_iff hn).symm)

theorem At.mono {l m : Nat} (hlm : l ≤ m) {A : Term} {S : Sense} (h : At l A S) : At m A S := by
  induction h with
  | step s _ ih => exact .step s ih
  | base b => exact .base b
  | falsum => exact .falsum
  | eq a b _ ih => exact .eq a b ih
  | part y x _ _ ih ih' => exact .part y x ih ih'
  | nullable _ ih => exact .nullable ih
  | such _ ih => exact .such ih
  | boxOf => exact .boxOf _ _
  | effect => exact .effect _ _
  | resumption => exact .resumption _ _
  | sort h => rw [univ_same h (Nat.lt_of_lt_of_le h hlm)]; exact .sort (Nat.lt_of_lt_of_le h hlm)
  | function h _ ih => exact .function h ih
  | retProg _ ih => exact .retProg ih
  | retTotal _ ih => exact .retTotal ih
  | all _ ih => exact .all ih
  | pi _ hF moves _ ihA ihT => exact .pi ihA hF moves ihT
  | data hD hp hn _ hu hg closed hJ ih => exact .data hD hp hn ih hu hg closed hJ
  | fieldsEnd => exact .fieldsEnd _ _ _
  | fieldsPi _ hF one moves _ ihA ihT => exact .fieldsPi ihA hF one moves ihT
  | fieldsCell _ _ ihA ihT => exact .fieldsCell ihA ihT

theorem TwinAt.mono {l m : Nat} (hlm : l ≤ m) {g : Covering} (h : TwinAt l g) : TwinAt m g := by
  refine ⟨TwinAt l, fun g h => ?_, h⟩
  have low {A A' : Term} (h : TwinAt l (.type A A')) {P : Meaning} (hP : At m A (.type P)) : At l A (.type P) := by
    obtain ⟨Q, h1, _⟩ := h.means
    cases (At.mono hlm h1).unique (univ_good _) hP trivial
    exact h1
  cases g with
  | type A A' =>
    obtain ⟨⟨P, h1, h2⟩, k, B, B', j, j', i⟩ := h.look
    refine ⟨⟨P, At.mono hlm h1, At.mono hlm h2⟩, k, B, B', j, j', ?_⟩
    cases i with
    | effect hQ hF => exact .effect hQ fun P a b hP hab => hF P a b (low hQ hP) hab
    | base => exact .base _
    | nullable h => exact .nullable h
    | such h => exact .such h
    | box h => exact .box h
    | resumption h h' => exact .resumption h h'
    | data hD hp hp' count hf => exact .data hD hp hp' count hf
    | function h h' hT => exact .function h h' hT
    | silent h h' => exact .silent h h'
  | calls T T' =>
    obtain ⟨V, V', j, j', i⟩ := h.look
    refine ⟨V, V', j, j', ?_⟩
    cases i with
    | ret h => exact .ret h
    | all h => exact .all h
    | pi hA hT => exact .pi hA fun P a b hP hab => hT P a b (low hA hP) hab
  | fields T T' =>
    obtain ⟨V, V', j, j', i⟩ := h.look
    refine ⟨V, V', j, j', ?_⟩
    cases i with
    | ret => exact .ret
    | pi hA hT => exact .pi hA fun P a b hP hab => hT P a b (low hA hP) hab
    | cell hA hT => exact .cell hA hT
  | total => exact h.look

def Means (A : Term) (P : Meaning) : Prop := ∃ l, At l A (.type P)
def Calls (T : Term) (R : CallRel) : Prop := ∃ l, At l T (.call R)

theorem Means.unique {A : Term} {P Q : Meaning} : Means A P → Means A Q → P = Q := by
  rintro ⟨l, h⟩ ⟨m, h'⟩
  cases (h.mono (Nat.le_max_left l m)).unique (univ_good _) (h'.mono (Nat.le_max_right l m)) trivial
  rfl

theorem Calls.unique {T : Term} {R R' : CallRel} : Calls T R → Calls T R' → R = R' := by
  rintro ⟨l, h⟩ ⟨m, h'⟩
  cases (h.mono (Nat.le_max_left l m)).unique (univ_good _) (h'.mono (Nat.le_max_right l m)) trivial
  rfl

theorem Means.good {A : Term} {P : Meaning} : Means A P → Good (.type P) := fun ⟨_, h⟩ => h.good (univ_good _)
theorem Calls.good {T : Term} {R : CallRel} : Calls T R → Good (.call R) := fun ⟨_, h⟩ => h.good (univ_good _)

theorem Means.function_inv {T : Term} {P : Meaning} {b : Bool} {n : Nat} (hb : T.ending = some (b, n)) : Means T P → ∃ R, Calls T R ∧ P = flat (funRel b R) := by
  rintro ⟨l, h⟩
  obtain ⟨R, hR, hP⟩ := h.function_inv hb
  exact ⟨R, ⟨l, hR⟩, hP⟩

theorem Means.head {T : Term} {P : Meaning} : Means T P → IsTele T → ∃ b R, Calls T R ∧ P = flat (funRel b R) := by
  rintro ⟨l, h⟩
  generalize hS : Sense.type P = S at h
  induction h with
  | step s _ ih =>
    intro ht
    obtain ⟨b, R, ⟨m, hR⟩, hP⟩ := ih hS (ht.par s)
    exact ⟨b, R, ⟨m, .step s hR⟩, hP⟩
  | function _ h => cases hS; intro _; exact ⟨_, _, ⟨l, h⟩, rfl⟩
  | retProg | retTotal | all | pi | fieldsEnd | fieldsPi | fieldsCell => cases hS
  | _ => intro ht; exact ht.elim

theorem Means.join {A B : Term} {P : Meaning} : Means A P → Join A B → Means B P := fun ⟨l, h⟩ j => ⟨l, h.join (univ_good _) j⟩

theorem Means.base (b : Base) : Means (Term.base b) (flat (baseRel b)) := ⟨0, .base b⟩
theorem Means.sort (s : Level) : Means (Term.sort s) (flat (Univ (s.number + 1) s)) := ⟨s.number + 1, .sort (Nat.lt_succ_self _)⟩

/-- `Both T T' R`: `T` and `T'` are equal function types with the meaning `R`, parameter by parameter. -/
inductive Both : Term → Term → CallRel → Prop where
  | prog {B B' r r' P} : Means B P → Means B' P → Both (node (.ret .prog) B r) (node (.ret .prog) B' r') fun _ _ => True
  | total {B B' r r' P} : Means B P → Means B' P → Both (node (.ret .total) B r) (node (.ret .total) B' r') fun k k' => P (k done) (k' done)
  | all {B B' r r' P} : Means B P → Means B' P → Both (node .all B r) (node .all B' r') fun k k' => P (k done) (k' done)
  | pi {π A A' T T' P} {F : Term → CallRel → Prop} : Means A P → Means A' P → (∀ a, P a a → ∃ R, F a R) → (∀ a b R, P a b → F a R → F b R) →
      (∀ a b R, P a b → F a R → Both (T.inst a) (T'.inst b) R) → Both (pi π A T) (pi π A' T') (piRel π P F)

theorem Both.good {T T' : Term} {R : CallRel} (h : Both T T' R) : Good (.call R) := by
  induction h with
  | prog => exact ⟨fun _ _ _ => trivial, fun _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩
  | total h | all h => exact ret_good h.good
  | pi hA _ _ moves _ ih => exact piRel_good hA.good moves fun a R ha hR => ih a a R ha hR

/-- `A` and `B` are equal types of sort `s`. -/
def SameType (s : Level) (A B : Term) : Prop := ∃ P, At s.number A (.type P) ∧ At s.number B (.type P) ∧ Extra s P ∧ TwinAt s.number (.type A B)

/-- The same for function types. -/
def SameTele (s : Level) (T T' : Term) : Prop := (∃ n, T.ending = some (s.proofs, n) ∧ T'.ending = some (s.proofs, n)) ∧ TwinAt s.number (.calls T T') ∧
  ∃ R, At s.number T (.call R) ∧ At s.number T' (.call R) ∧ Both T T' R ∧ (s.proofs = true → ∀ k k' h h', R k k' → R h h')

theorem SameType.member {s : Level} {A B : Term} (h : SameType s A B) : ∃ P, Means (sort s) P ∧ P A B :=
  ⟨_, Means.sort s, flat_iff.mpr ((univ_iff (Nat.lt_succ_self _)).mpr h)⟩

theorem SameType.of {s : Level} {A B : Term} {P : Meaning} (h : Means (sort s) P) (hP : P A B) : SameType s A B := by
  rw [h.unique (Means.sort s)] at hP
  exact (univ_iff (Nat.lt_succ_self _)).mp (flat_iff.mp hP)

theorem _root_.Typekernel.Core.IsFunction.alike {f g : Term} : IsFunction f → IsFunction g → Alike f g :=
  fun ⟨v, hv, hs⟩ ⟨w, hw, hs'⟩ => ⟨v, w, _, hv, hw, hs, hs'⟩

theorem SameTele.type {s : Level} {T T' : Term} : SameTele s T T' → SameType s T T' := by
  rintro ⟨⟨_, hb, hb'⟩, twin, R, hR, hR', _, same⟩
  have means : ∃ P, At s.number T (.type P) ∧ At s.number T' (.type P) := ⟨_, .function hb hR, .function hb' hR'⟩
  refine ⟨_, .function hb hR, .function hb' hR', ?_, .of ⟨means, _, T, T', .refl _, .refl _, .function hb hb' twin⟩⟩
  match s with
  | .type 0 => exact fun f g h => IsFunction.alike ((flat_iff.mp h).1 rfl).1 ((flat_iff.mp h).1 rfl).2
  | .type (_ + 1) => trivial
  | .prop _ => exact fun f g f' g' h => flat_iff.mpr ⟨fun e => (by cases e), same rfl _ _ _ _ (flat_iff.mp h).2⟩

theorem samePi {l : Nat} {s : Level} {π : Count} {A A' T T' : Term} {P : Meaning} (hA : At l A (.type P)) (hA' : At l A' (.type P))
    (hb : ∃ n, T.ending = some (s.proofs, n) ∧ T'.ending = some (s.proofs, n)) (twin : TwinAt l (.type A A'))
    (hT : ∀ a b, P a b → SameTele s (T.inst a) (T'.inst b)) : SameTele (s.above l) (pi π A T) (pi π A' T') := by
  have good := hA.good (univ_good _)
  refine ⟨?_, ?_, ?_⟩
  · rw [above_proofs]; obtain ⟨n, hb, hb'⟩ := hb; exact ⟨_, ending_pi hb, ending_pi hb'⟩
  · rw [above_number]
    refine .of ⟨_, _, .refl _, .refl _, .pi (twin.mono (Nat.le_max_left _ _)) fun Q a b hQ hab => ?_⟩
    cases (hA.mono (Nat.le_max_left l s.number)).unique (univ_good _) hQ trivial
    exact (hT a b hab).2.1.mono (Nat.le_max_right _ _)
  rw [above_proofs, above_number]
  have hm := Nat.le_max_right l s.number
  let F := fun a R => At (max l s.number) (T.inst a) (.call R) ∧ At (max l s.number) (T'.inst a) (.call R) ∧
    (s.proofs = true → ∀ k k' h h', R k k' → R h h')
  have hF : ∀ a, P a a → ∃ R, F a R := fun a ha => by
    obtain ⟨_, _, R, hR, hR', _, same⟩ := hT a a ha
    exact ⟨R, hR.mono hm, hR'.mono hm, same⟩
  have moves : ∀ a b R, P a b → F a R → F b R := by
    rintro a b R hab ⟨h1, _, same⟩
    obtain ⟨_, _, R1, h3, h4, _⟩ := hT a b hab
    cases h1.unique (univ_good _) (h3.mono hm) trivial
    obtain ⟨_, _, R2, h5, h6, _⟩ := hT b b (good.right hab)
    cases h4.unique (univ_good _) h6 trivial
    exact ⟨h5.mono hm, h6.mono hm, same⟩
  refine ⟨piRel π P F, .pi (hA.mono (Nat.le_max_left _ _)) hF moves fun a R _ h => h.1,
    .pi (hA'.mono (Nat.le_max_left _ _)) hF moves fun a R _ h => h.2.1, .pi ⟨_, hA⟩ ⟨_, hA'⟩ hF moves ?_, ?_⟩
  · rintro a b R hab ⟨h1, _, _⟩
    obtain ⟨_, _, R1, h3, _, both, _⟩ := hT a b hab
    cases h1.unique (univ_good _) (h3.mono hm) trivial
    exact both
  · intro hs k k' h h' hk a b R ha hab hR
    exact hR.2.2 hs _ _ _ _ (hk a b R ha hab hR)

/-! ### Twins, one look at a time -/

theorem TwinAt.base (l : Nat) (b : Base) : TwinAt l (.type (Term.base b) (Term.base b)) :=
  .of ⟨⟨_, .base b, .base b⟩, _, _, _, .refl _, .refl _, .base b⟩

theorem TwinAt.silent {l : Nat} {A A' : Term} {P : Meaning} (h : At l A (.type P)) (h' : At l A' (.type P)) (k : HasKind A .silent) (k' : HasKind A' .silent) :
    TwinAt l (.type A A') := .of ⟨⟨P, h, h'⟩, _, _, _, .refl _, .refl _, .silent k k'⟩

theorem TwinAt.sort {l : Nat} {s : Level} (h : s.number < l) : TwinAt l (.type (Term.sort s) (Term.sort s)) := .silent (.sort h) (.sort h) (.sort s) (.sort s)

theorem TwinAt.nullable {l : Nat} {A A' : Term} (h : TwinAt l (.type A A')) : TwinAt l (.type (Term.nullable A) (Term.nullable A')) :=
  let ⟨_, h1, h2⟩ := h.means
  .of ⟨⟨_, .nullable h1, .nullable h2⟩, _, _, _, .refl _, .refl _, .nullable h⟩

theorem TwinAt.box {l : Nat} {A A' : Term} (h : TwinAt l (.type A A')) : TwinAt l (.type (boxOf A) (boxOf A')) :=
  .of ⟨⟨_, .boxOf _ _, .boxOf _ _⟩, _, _, _, .refl _, .refl _, .box h⟩

theorem TwinAt.effect {l : Nat} {Q Q' F F' : Term} (hQ : TwinAt l (.type Q Q'))
    (hF : ∀ P a b, At l Q (.type P) → P a b → TwinAt l (.type (answerTo F a) (answerTo F' b))) : TwinAt l (.type (Term.effect Q F) (Term.effect Q' F')) :=
  .of ⟨⟨_, .effect _ _, .effect _ _⟩, _, _, _, .refl _, .refl _, .effect hQ hF⟩

theorem TwinAt.resumption {l : Nat} {R R' B B' : Term} (hR : TwinAt l (.type R R')) (hB : TwinAt l (.type B B')) :
    TwinAt l (.type (Term.resumption R B) (Term.resumption R' B')) := .of ⟨⟨_, .resumption _ _, .resumption _ _⟩, _, _, _, .refl _, .refl _, .resumption hR hB⟩

theorem TwinAt.join {l : Nat} {A A' B B' : Term} (h : TwinAt l (.type A A')) (j : Join A B) (j' : Join A' B') : TwinAt l (.type B B') :=
  Twin.join h (univ_good _) j j'

theorem TwinAt.left {l : Nat} {A A' : Term} (h : TwinAt l (.type A A')) : TwinAt l (.type A A) := Twin.trans (univ_good _) h (Twin.symm (univ_good _) h)

theorem sameRet {l : Nat} {B B' : Term} {P : Meaning} (ε : Mode) (h : At l B (.type P)) (h' : At l B' (.type P)) (twin : TwinAt l (.type B B')) :
    SameTele (.type l) (ret ε B) (ret ε B') := by
  refine ⟨⟨_, rfl, rfl⟩, .of ⟨_, _, .refl _, .refl _, .ret twin⟩, ?_⟩
  cases ε with
  | total => exact ⟨_, .retTotal h, .retTotal h', .total ⟨l, h⟩ ⟨l, h'⟩, fun h => by cases h⟩
  | prog => exact ⟨_, .retProg h, .retProg h', .prog ⟨l, h⟩ ⟨l, h'⟩, fun h => by cases h⟩

/-! ### The same type, at any level -/

/-- `A` and `B` are equal types of the same structure. -/
def Same (A B : Term) : Prop := ∃ l, TwinAt l (.type A B)

theorem Same.symm {A B : Term} : Same A B → Same B A := fun ⟨l, h⟩ => ⟨l, Twin.symm (univ_good _) h⟩

theorem Same.trans {A B C : Term} : Same A B → Same B C → Same A C := fun ⟨l, h⟩ ⟨m, h'⟩ =>
  ⟨max l m, Twin.trans (univ_good _) (TwinAt.mono (Nat.le_max_left l m) h) (TwinAt.mono (Nat.le_max_right l m) h')⟩

theorem Same.left {A B : Term} (h : Same A B) : Same A A := h.trans h.symm

theorem Same.join {A A' B B' : Term} : Same A A' → Join A B → Join A' B' → Same B B' := fun ⟨l, h⟩ j j' => ⟨l, h.join j j'⟩

theorem Same.means {A B : Term} : Same A B → ∃ P, Means A P ∧ Means B P := fun ⟨l, h⟩ => let ⟨P, h1, h2⟩ := h.means; ⟨P, ⟨l, h1⟩, ⟨l, h2⟩⟩

theorem Same.base (b : Base) : Same (Term.base b) (Term.base b) := ⟨0, .base 0 b⟩
theorem Same.sort (s : Level) : Same (Term.sort s) (Term.sort s) := ⟨s.number + 1, .sort (Nat.lt_succ_self _)⟩

theorem Same.silent {A A' : Term} {P : Meaning} : Means A P → Means A' P → HasKind A .silent → HasKind A' .silent → Same A A' := fun ⟨l, h⟩ ⟨m, h'⟩ k k' =>
  ⟨max l m, .silent (h.mono (Nat.le_max_left l m)) (h'.mono (Nat.le_max_right l m)) k k'⟩

theorem SameType.same {s : Level} {A B : Term} : SameType s A B → Same A B := fun ⟨_, _, _, _, h⟩ => ⟨_, h⟩
theorem SameTele.same {s : Level} {A B : Term} (h : SameTele s A B) : Same A B := h.type.same

end Typekernel.Core
