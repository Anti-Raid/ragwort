import Typekernel.Relations

/-!
# Equality that knows types: types with the same structure

In types, a box is only its address, so the relations of `(Box Int)` and `(Box String)` are the same. At run time they are different. `Twin` also compares
what is inside: two boxes, effects, functions or data types are twins if their parts are. A data type can contain itself, so `Twin` is the largest relation that
passes the check of `Step`, and not one that is built up in finitely many steps.
-/

namespace Typekernel.Core

set_option linter.unusedSectionVars false

variable [Decls]

open Term

theorem _root_.Typekernel.Join.node_inv {g g' : Tag} {a b a' b' : Term} (hg : Par.Fixed g = true) (hg' : Par.Fixed g' = true) :
    Join (Term.node g a b) (Term.node g' a' b') → g = g' ∧ Join a a' ∧ Join b b' := by
  rintro ⟨x, h1, h2⟩
  obtain ⟨_, _, rfl, ha, hb⟩ := Steps.node_inv hg h1
  obtain ⟨_, _, e, ha', hb'⟩ := Steps.node_inv hg' h2
  cases e
  exact ⟨rfl, ⟨_, ha, ha'⟩, ⟨_, hb, hb'⟩⟩

theorem _root_.Typekernel.Join.bind_node {g : Binder} {h : Tag} {A T a b : Term} (hg : Par.Fixed h = true) : ¬ Join (Term.bind g A T) (Term.node h a b) := by
  rintro ⟨x, h1, h2⟩
  obtain ⟨_, _, rfl, _, _⟩ := Steps.bind_inv h1
  obtain ⟨_, _, e, _, _⟩ := Steps.node_inv hg h2
  cases e

/-- What a type looks like from outside. Values of a `silent` type do not exist at run time. -/
inductive Kind where
  | base (b : Base)
  | nullable
  | such
  | box
  | effect
  | resumption
  | data (d : Nat)
  | function (e : Bool × Nat)
  | silent

/-- For a type that is evaluated far enough to see it. -/
inductive HasKind : Term → Kind → Prop where
  | base (b) : HasKind (base b) (.base b)
  | nullable (A r) : HasKind (node .nullable A r) .nullable
  | such (A test) : HasKind (bind .such A test) .such
  | box (A r) : HasKind (node .boxOf A r) .box
  | effect (Q F) : HasKind (effect Q F) .effect
  | resumption (R B) : HasKind (resumption R B) .resumption
  | data (d ps) : HasKind (dataType d ps) (.data d)
  | function {T e} : T.ending = some e → HasKind T (.function e)
  | falsum : HasKind (atom .false) .silent
  | sort (s) : HasKind (sort s) .silent
  | eq (A ab) : HasKind (node .eq A ab) .silent
  | part (y x) : HasKind (node .part y x) .silent

omit [Decls] in
theorem HasKind.par {A B : Term} {k : Kind} (h : HasKind A k) (s : Par A B) : HasKind B k := by
  cases h with
  | base | falsum | sort => cases s; constructor
  | nullable | box | effect | resumption | eq | part => obtain ⟨_, _, rfl, _, _⟩ := Par.node_inv rfl s; constructor
  | such => obtain ⟨_, _, rfl, _, _⟩ := Par.bind_inv s; constructor
  | data => cases s with | node hf _ => cases hf; constructor
  | function h => exact .function (s.ending h)

omit [Decls] in
theorem HasKind.steps {A B : Term} {k : Kind} (h : HasKind A k) (s : Steps A B) : HasKind B k := by
  induction s with
  | refl => exact h
  | head step _ ih => exact ih (h.par step)

omit [Decls] in
theorem HasKind.unique {A : Term} {k k' : Kind} (h : HasKind A k) (h' : HasKind A k') : k = k' := by
  cases h with
  | function h =>
    cases h' with
    | function h' => rw [h] at h'; cases h'; rfl
    | _ => cases h
  | _ => cases h' with
    | function h' => cases h'
    | _ => rfl

omit [Decls] in
theorem HasKind.join {A B : Term} {k k' : Kind} (h : HasKind A k) (h' : HasKind B k') : Join A B → k = k' :=
  fun ⟨_, h1, h2⟩ => (h.steps h1).unique (h'.steps h2)

section
variable (U : Level → Rel) (l : Nat) (L : Covering → Prop)

/-- The parts of two types of the same kind are related by `L`. -/
inductive Inner : Kind → Term → Term → Prop where
  | base (b) : Inner (.base b) (base b) (base b)
  | nullable {A A' r r'} : L (.type A A') → Inner .nullable (node .nullable A r) (node .nullable A' r')
  | such {A A' t t'} : L (.type A A') → Inner .such (bind .such A t) (bind .such A' t')
  | box {A A' r r'} : L (.type A A') → Inner .box (node .boxOf A r) (node .boxOf A' r')
  | effect {Q Q' F F'} : L (.type Q Q') → (∀ P a b, Interp U l Q (.type P) → P a b → L (.type (answerTo F a) (answerTo F' b))) →
      Inner .effect (effect Q F) (effect Q' F')
  | resumption {R R' B B'} : L (.type R R') → L (.type B B') → Inner .resumption (resumption R B) (resumption R' B')
  | data {d D ps ps'} : Decls.data d = some D → IsArgs ps → IsArgs ps' → ps'.argCount = ps.argCount →
      (∀ (c : Nat) (C : Ctor), D.ctors[c]? = some C → L (.fields (C.fieldsFor ps) (C.fieldsFor ps'))) → Inner (.data d) (dataType d ps) (dataType d ps')
  | function {T T' e} : T.ending = some e → T'.ending = some e → L (.calls T T') → Inner (.function e) T T'
  | silent {A A'} : HasKind A .silent → HasKind A' .silent → Inner .silent A A'

inductive InnerCalls : Term → Term → Prop where
  | ret {ε B B' r r'} : L (.type B B') → InnerCalls (node (.ret ε) B r) (node (.ret ε) B' r')
  | all {B B' r r'} : L (.type B B') → InnerCalls (node .all B r) (node .all B' r')
  | pi {π A A' T T'} : L (.type A A') → (∀ P a b, Interp U l A (.type P) → P a b → L (.calls (T.inst a) (T'.inst b))) →
      InnerCalls (pi π A T) (pi π A' T')

inductive InnerFields : Term → Term → Prop where
  | ret {ε B B' r r'} : InnerFields (node (.ret ε) B r) (node (.ret ε) B' r')
  | pi {π A A' T T'} : L (.type A A') → (∀ P a b, Interp U l A (.type P) → P a b → L (.fields (T.inst a) (T'.inst b))) →
      InnerFields (pi π A T) (pi π A' T')
  | cell {A A' T T'} : L (.type A A') → (∀ a b, L (.fields (T.inst a) (T'.inst b))) → InnerFields (bind .cell A T) (bind .cell A' T')

/-- One look at two types: they have the same meaning and the same form, and their parts are related by `L`. -/
def Step : Covering → Prop
  | .type A A' => (∃ P, Interp U l A (.type P) ∧ Interp U l A' (.type P)) ∧ ∃ k B B', Join A B ∧ Join A' B' ∧ Inner U l L k B B'
  | .calls T T' => ∃ V V', Join T V ∧ Join T' V' ∧ InnerCalls U l L V V'
  | .fields T T' => ∃ V V', Join T V ∧ Join T' V' ∧ InnerFields U l L V V'
  | .total _ _ => False

/-- Two types have the same structure, however deep one looks. -/
def Twin (g : Covering) : Prop := ∃ L, (∀ g, L g → Step U l L g) ∧ L g
end

section
variable {U : Level → Rel} {l : Nat}

theorem Inner.mono {L L' : Covering → Prop} (h : ∀ g, L g → L' g) {k : Kind} {A A' : Term} (i : Inner U l L k A A') : Inner U l L' k A A' := by
  cases i with
  | base => exact .base _
  | nullable hA => exact .nullable (h _ hA)
  | such hA => exact .such (h _ hA)
  | box hA => exact .box (h _ hA)
  | effect hQ hF => exact .effect (h _ hQ) fun P a b hP hab => h _ (hF P a b hP hab)
  | resumption hR hB => exact .resumption (h _ hR) (h _ hB)
  | data hD hp hp' count hf => exact .data hD hp hp' count fun c C hC => h _ (hf c C hC)
  | function he he' hT => exact .function he he' (h _ hT)
  | silent hA hA' => exact .silent hA hA'

theorem Step.mono {L L' : Covering → Prop} (h : ∀ g, L g → L' g) {g : Covering} (s : Step U l L g) : Step U l L' g := by
  cases g with
  | type A A' => obtain ⟨hP, k, B, B', j, j', i⟩ := s; exact ⟨hP, k, B, B', j, j', i.mono h⟩
  | calls T T' =>
    obtain ⟨V, V', j, j', i⟩ := s
    refine ⟨V, V', j, j', ?_⟩
    cases i with
    | ret hB => exact .ret (h _ hB)
    | all hB => exact .all (h _ hB)
    | pi hA hT => exact .pi (h _ hA) fun P a b hP hab => h _ (hT P a b hP hab)
  | fields T T' =>
    obtain ⟨V, V', j, j', i⟩ := s
    refine ⟨V, V', j, j', ?_⟩
    cases i with
    | ret => exact .ret
    | pi hA hT => exact .pi (h _ hA) fun P a b hP hab => h _ (hT P a b hP hab)
    | cell hA hT => exact .cell (h _ hA) fun a b => h _ (hT a b)
  | total => exact s

theorem Twin.look {g : Covering} : Twin U l g → Step U l (Twin U l) g := fun ⟨L, hL, hg⟩ => (hL g hg).mono fun _ h => ⟨L, hL, h⟩

/-- To show that two types are twins, look once. -/
theorem Twin.of {g : Covering} (h : Step U l (Twin U l) g) : Twin U l g := ⟨Step U l (Twin U l), fun _ h => h.mono fun _ h => h.look, h⟩

/-- To show that two types are twins, look once, and find twins or types that are related by `L` again. -/
theorem Twin.by {L : Covering → Prop} (hL : ∀ g, L g → Step U l (fun g => L g ∨ Twin U l g) g) {g : Covering} (h : L g) : Twin U l g :=
  ⟨fun g => L g ∨ Twin U l g, fun g h => h.elim (hL g) fun h => h.look.mono fun _ h => .inr h, .inl h⟩

theorem Twin.means {A A' : Term} (h : Twin U l (.type A A')) : ∃ P, Interp U l A (.type P) ∧ Interp U l A' (.type P) := h.look.1

/-- Evaluation changes nothing. -/
theorem Twin.join {A A' B B' : Term} (h : Twin U l (.type A A')) (hU : ∀ s, s.number < l → Graded (flat (U s))) (j : Join A B) (j' : Join A' B') :
    Twin U l (.type B B') := by
  obtain ⟨⟨P, h1, h2⟩, k, V, V', i, i', inner⟩ := h.look
  exact .of ⟨⟨P, h1.join hU j, h2.join hU j'⟩, k, V, V', j.symm.trans i, j'.symm.trans i', inner⟩

theorem Twin.joinCalls {T T' V V' : Term} (h : Twin U l (.calls T T')) (j : Join T V) (j' : Join T' V') : Twin U l (.calls V V') := by
  obtain ⟨W, W', i, i', inner⟩ := h.look
  exact .of ⟨W, W', j.symm.trans i, j'.symm.trans i', inner⟩

theorem Twin.joinFields {T T' V V' : Term} (h : Twin U l (.fields T T')) (j : Join T V) (j' : Join T' V') : Twin U l (.fields V V') := by
  obtain ⟨W, W', i, i', inner⟩ := h.look
  exact .of ⟨W, W', j.symm.trans i, j'.symm.trans i', inner⟩

def _root_.Typekernel.Core.Covering.swap : Covering → Covering
  | .type A A' => .type A' A
  | .calls T T' => .calls T' T
  | .fields T T' => .fields T' T
  | .total T T' => .total T' T

variable (hU : ∀ s, s.number < l → Graded (flat (U s)))
include hU

/-- Related values for a type are related for its twin, in the other order. -/
theorem Twin.flip {A A' : Term} (h : Twin U l (.type A A')) {P : Meaning} (hP : Interp U l A' (.type P)) {a b : Term} (hab : P a b) :
    ∃ P, Interp U l A (.type P) ∧ P b a := by
  obtain ⟨Q, h1, h2⟩ := h.means
  cases hP.unique hU h2 trivial
  exact ⟨P, h1, (h1.good hU).1 _ _ hab⟩

theorem Twin.symm {g : Covering} (h : Twin U l g) : Twin U l g.swap := by
  refine ⟨fun g => Twin U l g.swap, fun g h => ?_, by cases g <;> exact h⟩
  cases g with
  | type A A' =>
    obtain ⟨⟨P, h1, h2⟩, k, V, V', i, i', inner⟩ := h.look
    refine ⟨⟨P, h2, h1⟩, k, V', V, i', i, ?_⟩
    cases inner with
    | base => exact .base _
    | nullable hA => exact .nullable hA
    | such hA => exact .such hA
    | box hA => exact .box hA
    | effect hQ hF => exact .effect hQ fun P a b hP hab => by obtain ⟨Q, hQ', h⟩ := hQ.flip hU hP hab; exact hF Q b a hQ' h
    | resumption hR hB => exact .resumption hR hB
    | data hD hp hp' count hf => exact .data hD hp' hp count.symm hf
    | function he he' hT => exact .function he' he hT
    | silent hA hA' => exact .silent hA' hA
  | calls T T' =>
    obtain ⟨V, V', i, i', inner⟩ := h.look
    refine ⟨V', V, i', i, ?_⟩
    cases inner with
    | ret hB => exact .ret hB
    | all hB => exact .all hB
    | pi hA hT => exact .pi hA fun P a b hP hab => by obtain ⟨Q, hQ', h⟩ := hA.flip hU hP hab; exact hT Q b a hQ' h
  | fields T T' =>
    obtain ⟨V, V', i, i', inner⟩ := h.look
    refine ⟨V', V, i', i, ?_⟩
    cases inner with
    | ret => exact .ret
    | pi hA hT => exact .pi hA fun P a b hP hab => by obtain ⟨Q, hQ', h⟩ := hA.flip hU hP hab; exact hT Q b a hQ' h
    | cell hA hT => exact .cell hA fun a b => hT b a
  | total => exact h.look

/-- Two types with a twin in common. -/
def Between (U : Level → Rel) (l : Nat) : Covering → Prop
  | .type A C => ∃ B, Twin U l (.type A B) ∧ Twin U l (.type B C)
  | .calls A C => ∃ B, Twin U l (.calls A B) ∧ Twin U l (.calls B C)
  | .fields A C => ∃ B, Twin U l (.fields A B) ∧ Twin U l (.fields B C)
  | .total _ _ => False

theorem Inner.kinds {L : Covering → Prop} {k : Kind} {A A' : Term} (i : Inner U l L k A A') : HasKind A k ∧ HasKind A' k := by
  cases i with
  | function h h' => exact ⟨.function h, .function h'⟩
  | silent h h' => exact ⟨h, h'⟩
  | _ => constructor <;> constructor

theorem Twin.between {g : Covering} (h : Between U l g) : Twin U l g := by
  refine ⟨Between U l, fun g h => ?_, h⟩
  -- The same arguments, seen at the type in the middle.
  have middle {A B : Term} (h : Twin U l (.type A B)) {P : Meaning} (hP : Interp U l A (.type P)) {a b : Term} (hab : P a b) :
      Interp U l B (.type P) ∧ P b b := by
    obtain ⟨Q, h1, h2⟩ := h.means
    cases h1.unique hU hP trivial
    exact ⟨h2, (h1.good hU).right hab⟩
  cases g with
  | type A C =>
    obtain ⟨B, h1, h2⟩ := h
    obtain ⟨⟨P, p1, p2⟩, k, V, W, i1, i2, inner⟩ := h1.look
    obtain ⟨⟨Q, q1, q2⟩, k', W', X, i3, i4, inner'⟩ := h2.look
    cases p2.unique hU q1 trivial
    have j : Join W W' := i2.symm.trans i3
    cases (inner.kinds hU).2.join (inner'.kinds hU).1 j
    refine ⟨⟨P, p1, q2⟩, k, V, X, i1, i4, ?_⟩
    cases inner with
    | base => cases inner'; exact .base _
    | nullable hA => cases inner' with | nullable hB => exact .nullable ⟨_, hA, hB.join hU j.nullable_inv.symm (.refl _)⟩
    | such hA => cases inner' with | such hB => exact .such ⟨_, hA, hB.join hU j.bind_inv.2.1.symm (.refl _)⟩
    | box hA =>
      cases inner' with
      | box hB => obtain ⟨_, a, _⟩ := j.node_inv rfl rfl; exact .box ⟨_, hA, hB.join hU a.symm (.refl _)⟩
    | effect hQ hF =>
      cases inner' with
      | effect hQ' hF' =>
        obtain ⟨_, a, b⟩ := j.node_inv rfl rfl
        refine .effect ⟨_, hQ, hQ'.join hU a.symm (.refl _)⟩ fun P x y hP hxy => ?_
        obtain ⟨hP', hyy⟩ := middle hQ hP hxy
        exact ⟨_, hF P x y hP hxy, (hF' P y y (hP'.join hU a) hyy).join hU (b.symm.node (.refl _)) (.refl _)⟩
    | resumption hR hB =>
      cases inner' with
      | resumption hR' hB' =>
        obtain ⟨_, a, b⟩ := j.node_inv rfl rfl
        exact .resumption ⟨_, hR, hR'.join hU a.symm (.refl _)⟩ ⟨_, hB, hB'.join hU b.symm (.refl _)⟩
    | data hD hp hp' count hf =>
      cases inner' with
      | data hD' hq hq' count' hf' =>
        rw [hD] at hD'
        cases hD'
        have jp := j.data_inv.2
        exact .data hD hp hq' (count'.trans ((jp.argCount hp' hq).trans count)) fun c C hC =>
          ⟨_, hf c C hC, (hf' c C hC).joinFields (jp.symm.fieldsFor hq hp' C) (.refl _)⟩
    | function he he' hT => cases inner' with | function hf hf' hT' => exact .function he hf' ⟨_, hT, hT'.joinCalls j.symm (.refl _)⟩
    | silent hA => cases inner' with | silent _ hC => exact .silent hA hC
  | calls A C =>
    obtain ⟨B, h1, h2⟩ := h
    obtain ⟨V, W, i1, i2, inner⟩ := h1.look
    obtain ⟨W', X, i3, i4, inner'⟩ := h2.look
    have j : Join W W' := i2.symm.trans i3
    refine ⟨V, X, i1, i4, ?_⟩
    cases inner with
    | ret hB =>
      cases inner' with
      | ret hB' => obtain ⟨rfl, a⟩ := j.ret_inv; exact .ret ⟨_, hB, hB'.join hU a.symm (.refl _)⟩
      | all => cases (j.node_inv rfl rfl).1
      | pi => exact absurd j.symm Join.pi_ret
    | all hB =>
      cases inner' with
      | ret => cases (j.node_inv rfl rfl).1
      | all hB' => exact .all ⟨_, hB, hB'.join hU (j.node_inv rfl rfl).2.1.symm (.refl _)⟩
      | pi => exact absurd j.symm (Join.bind_node rfl)
    | pi hA hT =>
      cases inner' with
      | ret => exact absurd j Join.pi_ret
      | all => exact absurd j (Join.bind_node rfl)
      | pi hA' hT' =>
        obtain ⟨rfl, a, t⟩ := j.pi_inv
        refine .pi ⟨_, hA, hA'.join hU a.symm (.refl _)⟩ fun P x y hP hxy => ?_
        obtain ⟨hP', hyy⟩ := middle hA hP hxy
        exact ⟨_, hT P x y hP hxy, (hT' P y y (hP'.join hU a) hyy).joinCalls (t.symm.inst y) (.refl _)⟩
  | fields A C =>
    obtain ⟨B, h1, h2⟩ := h
    obtain ⟨V, W, i1, i2, inner⟩ := h1.look
    obtain ⟨W', X, i3, i4, inner'⟩ := h2.look
    have j : Join W W' := i2.symm.trans i3
    refine ⟨V, X, i1, i4, ?_⟩
    cases inner with
    | ret =>
      cases inner' with
      | ret => obtain ⟨rfl, a⟩ := j.ret_inv; exact .ret
      | pi => exact absurd j.symm Join.pi_ret
      | cell => exact absurd j.symm Join.bind_ret
    | pi hA hT =>
      cases inner' with
      | ret => exact absurd j Join.pi_ret
      | cell => cases j.bind_inv.1
      | pi hA' hT' =>
        obtain ⟨rfl, a, t⟩ := j.pi_inv
        refine .pi ⟨_, hA, hA'.join hU a.symm (.refl _)⟩ fun P x y hP hxy => ?_
        obtain ⟨hP', hyy⟩ := middle hA hP hxy
        exact ⟨_, hT P x y hP hxy, (hT' P y y (hP'.join hU a) hyy).joinFields (t.symm.inst y) (.refl _)⟩
    | cell hA hT =>
      cases inner' with
      | ret => exact absurd j Join.bind_ret
      | pi => cases j.bind_inv.1
      | cell hA' hT' =>
        obtain ⟨_, a, t⟩ := j.bind_inv
        exact .cell ⟨_, hA, hA'.join hU a.symm (.refl _)⟩ fun x y => ⟨_, hT x y, (hT' y y).joinFields (t.symm.inst y) (.refl _)⟩
  | total => exact h

theorem Twin.trans {A B C : Term} (h : Twin U l (.type A B)) (h' : Twin U l (.type B C)) : Twin U l (.type A C) := .between hU ⟨B, h, h'⟩
end

end Typekernel.Core
