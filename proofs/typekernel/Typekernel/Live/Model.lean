import Typekernel.Live.Real

/-!
# Running programs with typed equality: what values a type has at run time

`Relations.lean` says which terms are equal at a type. This file says which values of the machine stand for a term of a type. `Shown l A S` gives `A` the
meaning `S`: the terms of the type, and at each stage of a run the values that stand for them.

Where a type mentions what an address holds, as in `(Box Int)`, the type in the world only has to be the same type (`Same`): equal, with the same structure.
So types that are the same have the same values (`Shown.twin`).
-/

namespace Typekernel.Core.Live

set_option linter.unusedSectionVars false

open Term Stage
open Typekernel.Interp (IsTele)

@[ext] structure Meaning where
  /-- The terms of the type. -/
  mem : Term → Prop
  /-- `real s a v`: at stage `s` of a run, `v` stands for the term `a`. -/
  real : Stage → Term → Value → Prop

instance : CoeFun Meaning fun _ => Term → Prop := ⟨Meaning.mem⟩

/-- What a call with these arguments does with the pending work, at some stage. -/
abbrev Comp := List Value → Stage → List Frame → Prop

/-- The meaning of a function type is about calls. For terms, a call is built from the rest of its arguments. -/
structure CallMeaning where
  real : Stage → (Term → Term) → Comp → Prop

/-- The meaning of the fields of a constructor is about lists of arguments, and about the parts of a value. -/
@[ext] structure FieldMeaning where
  mem : Term → Prop
  real : Stage → Term → List Value → Prop

instance : CoeFun FieldMeaning fun _ => Term → Prop := ⟨FieldMeaning.mem⟩

inductive Sense where
  | type (P : Meaning)
  | call (R : CallMeaning)
  | fields (R : FieldMeaning)

def Sense.sameKind : Sense → Sense → Prop
  | .type _, .type _ | .call _, .call _ | .fields _, .fields _ => True
  | _, _ => False

def baseReal : Base → Stage → Term → Value → Prop
  | .any, s, a, v => AnyReal s a v
  | b, _, a, v => baseMem b a ∧ ∃ l, Steps a (lit l) ∧ v = .lit l

def baseMeaning (b : Base) : Meaning := ⟨baseMem b, baseReal b⟩

namespace Meaning

/-- Proofs and types do not exist at run time. -/
def terms (P : Term → Prop) : Meaning := ⟨P, fun _ _ _ => False⟩

variable [Decls]

/-- A box is its address, so total code can tell boxes apart. It cannot read them. -/
def box (A : Term) : Meaning where
  mem a := ∃ n, Steps a (address n)
  real s a v := ∃ n A', Steps a (address n) ∧ v = .box n ∧ s.world[n]? = some (.box A') ∧ Same A A'

/-- An effect is its address, as a box is. The world has the types of its requests and answers. -/
def effect (Q R : Term) : Meaning where
  mem a := ∃ n, Steps a (address n)
  real s a v := ∃ n Q' R', Steps a (address n) ∧ v = .effect n ∧ s.world[n]? = some (.effect Q' R') ∧ Same (Term.effect Q R) (Term.effect Q' R')

/-- Continuations with the pending work `inner` take an `R` and give a `B`, whatever address tells that they were used. So a copy, which
gets an address of its own, does the same. -/
def Continues (s : Stage) (R B : Term) (inner : List Frame) : Prop :=
  ∀ t, t ≤ s → ∀ used : Nat, t.world[used]? = some .mark → ∀ x, t.right t.steps t.world (.value R x) → ∀ frames, Accepts t frames (t.Answers B) →
    ∀ c heap checked, t.Fine heap → OutSafe t.steps (State.call ⟨c, frames, heap⟩ checked (.resume inner used) [x])

/-- A continuation of a handler. In terms, it is an address, as an effect is. -/
def resumption (R B : Term) : Meaning where
  mem a := ∃ n, Steps a (address n)
  real s a v := ∃ inner used R' B', Steps a (address used) ∧ v = .resume inner used ∧ s.world[used]? = some .mark ∧ Same R R' ∧ Same B B' ∧
    Continues s R' B' inner

/-- The values that constructors with the parameters `ps` make of right fields. `R` says for each constructor which fields are right.
At run time, a parameter is a hole, and a term does not have to have the same parameters. -/
def parts (d : Nat) (D : Data) (ps : Term) (R : Nat → FieldMeaning) : Meaning where
  mem a := ∃ c C as rs fs, D.ctors[c]? = some C ∧ Steps a (app (atom (.ctor d c C.cells)) as) ∧ IsArgs rs ∧ rs.argCount = ps.argCount ∧
    as = append rs fs ∧ R c fs
  real s a v := ∃ c C as rs fs parts, D.ctors[c]? = some C ∧ Steps a (app (atom (.ctor d c C.cells)) as) ∧ IsArgs rs ∧ rs.argCount = ps.argCount ∧
    as = append rs fs ∧ R c fs ∧ v = .data d c (List.replicate ps.argCount .hole ++ parts) ∧ s.Later fun u => (R c).real u fs parts

def nullable (P : Meaning) : Meaning :=
  ⟨fun a => Steps a (lit .nil) ∨ P a, fun s a v => (Steps a (lit .nil) ∧ v = .lit .nil) ∨ (P a ∧ P.real s a v)⟩

/-- The values that pass a test. -/
def such (P : Meaning) (test : Term) : Meaning :=
  ⟨fun a => P a ∧ Join (test.inst a) yes, fun s a v => (P a ∧ Join (test.inst a) yes) ∧ P.real s a v⟩

/-- A call of the value `v`, whether or not it is untyped. -/
def callOf (v : Value) : Comp :=
  fun vs s frames => ∀ c heap checked, s.Fine heap → OutSafe s.steps (State.call ⟨c, frames, heap⟩ checked v vs)

/-- `params` is the number of parameters. -/
def function (members : Term → Prop) (params : Nat) (R : CallMeaning) : Meaning where
  mem := members
  real s f v := Agrees f v ∧ v.arity = some params ∧ R.real s (fun as => app f as) (callOf v)

/-- What a total computation of the term `a` gives. -/
def Total (P : Meaning) (a : Term) (s : Stage) (v : Value) : Prop := P.real s a v

/-- What a program of this type gives: a value that stands for some term. -/
def Prog (P : Meaning) (s : Stage) (v : Value) : Prop := ∃ a, P a ∧ P.real s a v

/-- What arrives for a parameter with count `π`. -/
def Passed (P : Meaning) (π : Count) (s : Stage) (a : Term) (v : Value) : Prop :=
  (π = .erased ∧ v = .hole) ∨ (π ≠ .erased ∧ s.Later fun u => P.real u a v)

/-- The meaning of a data type, whose total terms are `members`. A stage says which fields are right, and it says less about fields than
about the value, so this does not go in circles. -/
def data (d : Nat) (ps : Term) (members : Term → Prop) : Meaning where
  mem := members
  real s a v := ∃ qs rs D c C fs parts, Same (dataType d ps) (dataType d qs) ∧ IsArgs qs ∧ IsArgs rs ∧ rs.argCount = ps.argCount ∧ Decls.data d = some D ∧
    D.ctors[c]? = some C ∧ Join a (app (atom (.ctor d c C.cells)) (append rs fs)) ∧ v = .data d c (List.replicate ps.argCount .hole ++ parts) ∧
    ∀ t, t ≤ s → t.right t.steps t.world (.fields d c qs fs parts)

theorem such_congr {P : Meaning} {test test' : Term} (h : ∀ a, P a → (Join (test.inst a) yes ↔ Join (test'.inst a) yes)) : P.such test = P.such test' := by
  have same (a : Term) : (P a ∧ Join (test.inst a) yes) = (P a ∧ Join (test'.inst a) yes) := propext (and_congr_right (h a))
  simp only [such, same]

theorem box_congr {A A' : Term} (h : ∀ B, Same A B ↔ Same A' B) : box A = box A' := by simp only [box, h]

theorem effect_congr {Q Q' R R' : Term} (h : ∀ B, Same (Term.effect Q R) B ↔ Same (Term.effect Q' R') B) : effect Q R = effect Q' R' := by
  simp only [effect, h]

theorem resumption_congr {R R' B B' : Term} (hR : ∀ A, Same R A ↔ Same R' A) (hB : ∀ A, Same B A ↔ Same B' A) : resumption R B = resumption R' B' := by
  simp only [resumption, hR, hB]

theorem data_congr {d : Nat} {ps ps' : Term} {I I' : Term → Prop} (h : ∀ B, Same (dataType d ps) B ↔ Same (dataType d ps') B)
    (count : ps'.argCount = ps.argCount) (h' : ∀ a, I a ↔ I' a) : data d ps I = data d ps' I' := by
  have : I = I' := funext fun a => propext (h' a)
  subst this
  unfold data
  simp only [h, count]

end Meaning

namespace CallMeaning

def retTotal (P : Meaning) : CallMeaning :=
  ⟨fun s k c => ∀ t, t ≤ s → ∀ frames, Accepts t frames (P.Total (k done)) → c [] t frames⟩

/-- Total code cannot call a program, so nothing is said about the terms. -/
def retProg (P : Meaning) : CallMeaning :=
  ⟨fun s _ c => ∀ t, t ≤ s → ∀ frames, Accepts t frames P.Prog → c [] t frames⟩

/-- `F` relates each argument to the meaning of the rest of the function type. -/
def pi (π : Count) (P : Meaning) (F : Term → CallMeaning → Prop) : CallMeaning where
  real s k c := ∀ a R, P a → F a R → ∀ t, t ≤ s → ∀ v, P.Passed π t a v → R.real t (fun as => k (arg π a as)) fun vs => c (v :: vs)

theorem pi_congr {π : Count} {P : Meaning} {F F' : Term → CallMeaning → Prop} (h : ∀ a, P a → ∀ R, F a R ↔ F' a R) :
    pi π P F = pi π P F' := by
  unfold pi
  congr 1
  funext s k c
  exact propext ⟨fun H a R ha hR => H a R ha ((h a ha R).mpr hR), fun H a R ha hR => H a R ha ((h a ha R).mp hR)⟩

end CallMeaning

namespace FieldMeaning

def nil : FieldMeaning := ⟨fun as => as = done, fun _ as parts => as = done ∧ parts = []⟩

/-- `F` relates each field to the meaning of the later ones, whose types can mention it. -/
def cons (π : Count) (P : Meaning) (F : Term → FieldMeaning → Prop) : FieldMeaning where
  mem as := ∃ a rest R, as = arg π a rest ∧ P a ∧ F a R ∧ R rest
  real s as parts := ∃ a rest R v more, as = arg π a rest ∧ P a ∧ F a R ∧ parts = v :: more ∧
    ((π = .erased ∧ v = .hole) ∨ (π ≠ .erased ∧ P.real s a v)) ∧ R.real s rest more

/-- A mutable field is its address, as a box is. The world has the type `A` for it. -/
def cell [Decls] (A : Term) (R : FieldMeaning) : FieldMeaning where
  mem as := ∃ a rest, as = arg .many a rest ∧ (∃ n, Steps a (address n)) ∧ R rest
  real s as parts := ∃ a rest n B more, as = arg .many a rest ∧ Steps a (address n) ∧ s.world[n]? = some (.box B) ∧ Same A B ∧
    parts = .cell n :: more ∧ R.real s rest more

theorem cell_congr [Decls] {A A' : Term} (R : FieldMeaning) (h : ∀ B, Same A B ↔ Same A' B) : cell A R = cell A' R := by simp only [cell, h]

theorem cons_congr {π : Count} {P : Meaning} {F F' : Term → FieldMeaning → Prop} (h : ∀ a, P a → ∀ R, F a R ↔ F' a R) :
    cons π P F = cons π P F' := by
  apply FieldMeaning.ext
  · funext as
    exact propext ⟨fun ⟨a, rest, R, e, ha, hF, hr⟩ => ⟨a, rest, R, e, ha, (h a ha R).mp hF, hr⟩,
      fun ⟨a, rest, R, e, ha, hF, hr⟩ => ⟨a, rest, R, e, ha, (h a ha R).mpr hF, hr⟩⟩
  · funext s as parts
    exact propext ⟨fun ⟨a, rest, R, v, more, e, ha, hF, hr⟩ => ⟨a, rest, R, v, more, e, ha, (h a ha R).mp hF, hr⟩,
      fun ⟨a, rest, R, v, more, e, ha, hF, hr⟩ => ⟨a, rest, R, v, more, e, ha, (h a ha R).mpr hF, hr⟩⟩

end FieldMeaning

variable [Decls]

/-- `Shown l A S`: at level `l`, the type `A` has the meaning `S` at run time. Data types are not taken apart here, since they can contain themselves. -/
inductive Shown (l : Nat) : Term → Sense → Prop where
  | step {A B S} : Par A B → Shown l B S → Shown l A S
  | base (b) : Shown l (base b) (.type (baseMeaning b))
  /-- Types, proofs and members of `False` do not exist at run time. -/
  | silent {A P} : Core.At l A (.type P) → HasKind A .silent → Shown l A (.type (.terms fun a => P a a))
  | nullable {A r P} : Shown l A (.type P) → Shown l (node .nullable A r) (.type P.nullable)
  | such {A test P} : Shown l A (.type P) → Shown l (such A test) (.type (P.such test))
  | boxOf (A r) : Shown l (node .boxOf A r) (.type (.box A))
  | effect (Q R) : Shown l (effect Q R) (.type (.effect Q R))
  | resumption (R B) : Shown l (resumption R B) (.type (.resumption R B))
  | function {T P R b n} : T.ending = some (b, n) → Core.At l T (.type P) → Shown l T (.call R) → Shown l T (.type (.function (fun a => P a a) n R))
  | retProg {B r P} : Shown l B (.type P) → Shown l (node (.ret .prog) B r) (.call (.retProg P))
  | retTotal {B r P} : Shown l B (.type P) → Shown l (node (.ret .total) B r) (.call (.retTotal P))
  | all {B r P} : Shown l B (.type P) → Shown l (node .all B r) (.call (.retTotal P))
  | pi {π A T P} {F : Term → CallMeaning → Prop} : Shown l A (.type P) → (∀ a, P a → ∃ R, F a R) →
      (∀ a R, P a → F a R → Shown l (T.inst a) (.call R)) → Shown l (pi π A T) (.call (.pi π P F))
  | data {d ps P} : Core.At l (dataType d ps) (.type P) → TwinAt l (.type (dataType d ps) (dataType d ps)) → IsArgs ps → Shown l (dataType d ps) (.type (.data d ps fun a => P a a))
  | fieldsEnd (ε B r) : Shown l (node (.ret ε) B r) (.fields .nil)
  | fieldsPi {π A T P} {F : Term → FieldMeaning → Prop} : Shown l A (.type P) → (∀ a, P a → ∃ R, F a R) →
      (∀ a R, P a → F a R → Shown l (T.inst a) (.fields R)) → Shown l (pi π A T) (.fields (.cons π P F))
  | fieldsCell {A T P R} : Shown l A (.type P) → (∀ a, Shown l (T.inst a) (.fields R)) → Shown l (bind .cell A T) (.fields (.cell A R))

theorem baseRel_mem {b : Base} {a : Term} : baseRel b a a ↔ baseMem b a := by
  by_cases hb : b = .any
  · subst hb
    exact ⟨fun ⟨v, _, s, h, _, hs, _⟩ => ⟨v, s, h, hs⟩, fun ⟨v, s, h, hs⟩ => ⟨v, v, s, h, h, hs, hs⟩⟩
  · rw [baseRel_iff hb, baseMem_iff hb]
    exact ⟨fun ⟨l, h, h1, _⟩ => ⟨l, h, h1⟩, fun ⟨l, h, h1⟩ => ⟨l, h, h1, h1⟩⟩

theorem addresses_mem {a : Term} : (flat Addresses) a a ↔ ∃ n, Steps a (address n) :=
  flat_iff.trans ⟨fun ⟨n, h, _⟩ => ⟨n, h⟩, fun ⟨n, h⟩ => ⟨n, h, h⟩⟩

theorem same_iff {A B : Term} (j : Join A B) (C : Term) : Same A C ↔ Same B C := ⟨fun h => h.join j (.refl _), fun h => h.join j.symm (.refl _)⟩

namespace Shown

variable {l : Nat}

theorem mono {m : Nat} (hlm : l ≤ m) {A : Term} {S : Sense} (h : Shown l A S) : Shown m A S := by
  induction h with
  | step s _ ih => exact .step s ih
  | base b => exact .base b
  | silent h k => exact .silent (h.mono hlm) k
  | nullable _ ih => exact .nullable ih
  | such _ ih => exact .such ih
  | boxOf => exact .boxOf _ _
  | effect => exact .effect _ _
  | resumption => exact .resumption _ _
  | function hb h _ ih => exact .function hb (h.mono hlm) ih
  | retProg _ ih => exact .retProg ih
  | retTotal _ ih => exact .retTotal ih
  | all _ ih => exact .all ih
  | pi _ hF _ ihA ihT => exact .pi ihA hF ihT
  | data h t hp => exact .data (h.mono hlm) (t.mono hlm) hp
  | fieldsEnd => exact .fieldsEnd _ _ _
  | fieldsPi _ hF _ ihA ihT => exact .fieldsPi ihA hF ihT
  | fieldsCell _ _ ihA ih => exact .fieldsCell ihA ih

theorem forward {A : Term} {S : Sense} (h : Shown l A S) : ∀ {A'}, Par A A' → Shown l A' S := by
  induction h with
  | step s _ ih =>
    intro A' s'
    obtain ⟨C, h1, h2⟩ := Par.diamond _ _ _ s s'
    exact .step h2 (ih h1)
  | base b => intro A' s; cases s; exact .base b
  | silent h k => intro A' s; exact .silent (h.join (univ_good _) (.one s)) (k.par s)
  | nullable _ ih => intro A' s; obtain ⟨_, _, rfl, hA, _⟩ := Par.node_inv rfl s; exact .nullable (ih hA)
  | such _ ih =>
    intro A' s
    obtain ⟨_, _, rfl, hA, ht⟩ := Par.bind_inv s
    rw [Meaning.such_congr fun a _ => ⟨(Join.one (ht.inst (.refl a))).symm.trans, (Join.one (ht.inst (.refl a))).trans⟩]
    exact .such (ih hA)
  | boxOf =>
    intro A' s
    obtain ⟨_, _, rfl, hA, _⟩ := Par.node_inv rfl s
    rw [Meaning.box_congr (same_iff (.one hA))]
    exact .boxOf _ _
  | effect =>
    intro A' s
    have j := Join.one s
    obtain ⟨_, _, rfl, _, _⟩ := Par.node_inv rfl s
    rw [Meaning.effect_congr (same_iff j)]
    exact .effect _ _
  | resumption =>
    intro A' s
    obtain ⟨_, _, rfl, hR, hB⟩ := Par.node_inv rfl s
    rw [Meaning.resumption_congr (same_iff (.one hR)) (same_iff (.one hB))]
    exact .resumption _ _
  | function hb h _ ih => intro A' s; exact .function (s.ending hb) (h.join (univ_good _) (.one s)) (ih s)
  | retProg _ ih => intro A' s; obtain ⟨_, _, rfl, hB, _⟩ := Par.node_inv rfl s; exact .retProg (ih hB)
  | retTotal _ ih => intro A' s; obtain ⟨_, _, rfl, hB, _⟩ := Par.node_inv rfl s; exact .retTotal (ih hB)
  | all _ ih => intro A' s; obtain ⟨_, _, rfl, hB, _⟩ := Par.node_inv rfl s; exact .all (ih hB)
  | pi _ hF _ ihA ihT =>
    intro A' s
    obtain ⟨_, _, rfl, hA, hT⟩ := Par.bind_inv s
    exact .pi (ihA hA) hF fun a R ha hR => ihT a R ha hR (hT.inst (.refl a))
  | @data d ps P h t hp =>
    intro A' s
    have j := Join.one s
    cases s with
    | node hf hs =>
      cases hf
      rw [Meaning.data_congr (same_iff j) (hs.argCount hp) fun _ => Iff.rfl]
      exact .data (h.join (univ_good _) j) (t.join j j) (Par.isArgs hp hs)
  | fieldsEnd => intro A' s; obtain ⟨_, _, rfl, _, _⟩ := Par.node_inv rfl s; exact .fieldsEnd _ _ _
  | fieldsPi _ hF _ ihA ihT =>
    intro A' s
    obtain ⟨_, _, rfl, hA, hT⟩ := Par.bind_inv s
    exact .fieldsPi (ihA hA) hF fun a R ha hR => ihT a R ha hR (hT.inst (.refl a))
  | fieldsCell _ _ ihA ihT =>
    intro A' s
    obtain ⟨_, _, rfl, hA, hT⟩ := Par.bind_inv s
    rw [FieldMeaning.cell_congr _ (same_iff (.one hA))]
    exact .fieldsCell (ihA hA) fun a => ihT a (hT.inst (.refl a))

theorem join {A B : Term} {S : Sense} (h : Shown l A S) : Join A B → Shown l B S := by
  have fwd : ∀ {A B : Term}, Steps A B → Shown l A S → Shown l B S := by
    intro A B s
    induction s with
    | refl => exact id
    | head step _ ih => exact fun h => ih (h.forward step)
  have bwd : ∀ {A B : Term}, Steps A B → Shown l B S → Shown l A S := by
    intro A B s
    induction s with
    | refl => exact id
    | head step _ ih => exact fun h => .step step (ih h)
  exact fun ⟨_, h1, h2⟩ => bwd h2 (fwd h1 h)

/-! ### The meaning of each form -/

theorem function_inv {T : Term} {b : Bool} {n : Nat} (hb : T.ending = some (b, n)) {P : Meaning} (h : Shown l T (.type P)) :
    ∃ P' R, Core.At l T (.type P') ∧ Shown l T (.call R) ∧ P = .function (fun a => P' a a) n R := by
  generalize hS : Sense.type P = S at h
  induction h with
  | step s _ ih =>
    cases hS
    obtain ⟨P', R, h, hR, hP⟩ := ih (s.ending hb) rfl
    exact ⟨P', R, .step s h, .step s hR, hP⟩
  | function h h' hR => cases hS; rw [hb] at h; cases h; exact ⟨_, _, h', hR, rfl⟩
  | silent _ k => cases k <;> cases hb
  | retProg | retTotal | all | pi | fieldsEnd | fieldsPi | fieldsCell => cases hS
  | _ => cases hb

theorem base_inv {b : Base} {P : Meaning} (h : Shown l (Term.base b) (.type P)) : P = baseMeaning b := by
  generalize hA : Term.base b = A at h
  generalize hS : Sense.type P = S at h
  induction h with
  | step s _ ih => subst hA; cases s; exact ih rfl hS
  | base => cases hA; cases hS; rfl
  | silent _ k => subst hA; cases k
  | function h => subst hA; cases h
  | _ => cases hA

theorem silent_inv {A : Term} (k : HasKind A .silent) {P : Meaning} (h : Shown l A (.type P)) : ∃ P', Core.At l A (.type P') ∧ P = .terms fun a => P' a a := by
  generalize hS : Sense.type P = S at h
  induction h with
  | step s _ ih => obtain ⟨P', h, hP⟩ := ih (k.par s) hS; exact ⟨P', .step s h, hP⟩
  | silent h _ => cases hS; exact ⟨_, h, rfl⟩
  | function h => cases k <;> cases h
  | retProg | retTotal | all | pi | fieldsEnd | fieldsPi | fieldsCell => cases hS
  | _ => cases k

theorem nullable_inv {A r : Term} {P : Meaning} (h : Shown l (node .nullable A r) (.type P)) : ∃ Q, Shown l A (.type Q) ∧ P = Q.nullable := by
  generalize hA : node .nullable A r = E at h
  generalize hS : Sense.type P = S at h
  induction h generalizing A r with
  | step s _ ih =>
    subst hA
    obtain ⟨_, _, rfl, hA, _⟩ := Par.node_inv rfl s
    obtain ⟨Q, hQ, hP⟩ := ih rfl hS
    exact ⟨Q, .step hA hQ, hP⟩
  | nullable h => cases hA; cases hS; exact ⟨_, h, rfl⟩
  | silent _ k => subst hA; cases k
  | function h => subst hA; cases h
  | _ => cases hA

theorem such_inv {A test : Term} {P : Meaning} (h : Shown l (Term.such A test) (.type P)) : ∃ Q, Shown l A (.type Q) ∧ P = Q.such test := by
  generalize hA : Term.such A test = E at h
  generalize hS : Sense.type P = S at h
  induction h generalizing A test with
  | step s _ ih =>
    subst hA
    obtain ⟨_, _, rfl, hA, ht⟩ := Par.bind_inv s
    obtain ⟨Q, hQ, hP⟩ := ih rfl hS
    refine ⟨Q, .step hA hQ, ?_⟩
    rw [hP, Meaning.such_congr fun a _ => ⟨(Join.one (ht.inst (.refl a))).trans, (Join.one (ht.inst (.refl a))).symm.trans⟩]
  | such h => cases hA; cases hS; exact ⟨_, h, rfl⟩
  | silent _ k => subst hA; cases k
  | function h => subst hA; cases h
  | _ => cases hA

theorem box_inv {A r : Term} {P : Meaning} (h : Shown l (node .boxOf A r) (.type P)) : P = .box A := by
  generalize hA : node .boxOf A r = E at h
  generalize hS : Sense.type P = S at h
  induction h generalizing A r with
  | step s _ ih =>
    subst hA
    obtain ⟨_, _, rfl, hA, _⟩ := Par.node_inv rfl s
    rw [ih rfl hS, Meaning.box_congr (same_iff (.one hA))]
  | boxOf => cases hA; cases hS; rfl
  | silent _ k => subst hA; cases k
  | function h => subst hA; cases h
  | _ => cases hA

theorem effect_inv {Q R : Term} {P : Meaning} (h : Shown l (Term.effect Q R) (.type P)) : P = .effect Q R := by
  generalize hA : Term.effect Q R = E at h
  generalize hS : Sense.type P = S at h
  induction h generalizing Q R with
  | step s _ ih =>
    subst hA
    have j := Join.one s
    obtain ⟨_, _, rfl, _, _⟩ := Par.node_inv rfl s
    rw [ih rfl hS, Meaning.effect_congr (same_iff j)]
  | effect => cases hA; cases hS; rfl
  | silent _ k => subst hA; cases k
  | function h => subst hA; cases h
  | _ => cases hA

theorem resumption_inv {R B : Term} {P : Meaning} (h : Shown l (Term.resumption R B) (.type P)) : P = .resumption R B := by
  generalize hA : Term.resumption R B = E at h
  generalize hS : Sense.type P = S at h
  induction h generalizing R B with
  | step s _ ih =>
    subst hA
    obtain ⟨_, _, rfl, hR, hB⟩ := Par.node_inv rfl s
    rw [ih rfl hS, Meaning.resumption_congr (same_iff (.one hR)) (same_iff (.one hB))]
  | resumption => cases hA; cases hS; rfl
  | silent _ k => subst hA; cases k
  | function h => subst hA; cases h
  | _ => cases hA

theorem data_inv {d : Nat} {ps : Term} (hp : IsArgs ps) {P : Meaning} (h : Shown l (dataType d ps) (.type P)) :
    ∃ P', Core.At l (dataType d ps) (.type P') ∧ TwinAt l (.type (dataType d ps) (dataType d ps)) ∧ P = .data d ps fun a => P' a a := by
  generalize hA : dataType d ps = E at h
  generalize hS : Sense.type P = S at h
  induction h generalizing ps with
  | step s _ ih =>
    subst hA
    have j := Join.one s
    cases s with
    | node hf hs =>
      cases hf
      obtain ⟨P', h, t, hP⟩ := ih (Par.isArgs hp hs) rfl hS
      exact ⟨P', h.join (univ_good _) j.symm, t.join j.symm j.symm, by rw [hP, Meaning.data_congr (same_iff j) (hs.argCount hp) fun _ => Iff.rfl]⟩
  | data h t => cases hA; cases hS; exact ⟨_, h, t, rfl⟩
  | silent _ k => subst hA; cases k
  | function h => subst hA; cases h
  | fieldsEnd | fieldsPi | fieldsCell => cases hS
  | _ => cases hA

theorem retProg_inv {B r : Term} {R : CallMeaning} (h : Shown l (node (.ret .prog) B r) (.call R)) : ∃ P, Shown l B (.type P) ∧ R = .retProg P := by
  generalize hA : node (.ret .prog) B r = E at h
  generalize hS : Sense.call R = S at h
  induction h generalizing B r with
  | step s _ ih =>
    subst hA
    obtain ⟨_, _, rfl, hB, _⟩ := Par.node_inv rfl s
    obtain ⟨P, hP, hR⟩ := ih rfl hS
    exact ⟨P, .step hB hP, hR⟩
  | retProg h => cases hA; cases hS; exact ⟨_, h, rfl⟩
  | retTotal | all | pi => cases hA
  | _ => cases hS

theorem retTotal_inv {B r : Term} {R : CallMeaning} (h : Shown l (node (.ret .total) B r) (.call R)) : ∃ P, Shown l B (.type P) ∧ R = .retTotal P := by
  generalize hA : node (.ret .total) B r = E at h
  generalize hS : Sense.call R = S at h
  induction h generalizing B r with
  | step s _ ih =>
    subst hA
    obtain ⟨_, _, rfl, hB, _⟩ := Par.node_inv rfl s
    obtain ⟨P, hP, hR⟩ := ih rfl hS
    exact ⟨P, .step hB hP, hR⟩
  | retTotal h => cases hA; cases hS; exact ⟨_, h, rfl⟩
  | retProg | all | pi => cases hA
  | _ => cases hS

theorem all_inv {B r : Term} {R : CallMeaning} (h : Shown l (node .all B r) (.call R)) : ∃ P, Shown l B (.type P) ∧ R = .retTotal P := by
  generalize hA : node .all B r = E at h
  generalize hS : Sense.call R = S at h
  induction h generalizing B r with
  | step s _ ih =>
    subst hA
    obtain ⟨_, _, rfl, hB, _⟩ := Par.node_inv rfl s
    obtain ⟨P, hP, hR⟩ := ih rfl hS
    exact ⟨P, .step hB hP, hR⟩
  | all h => cases hA; cases hS; exact ⟨_, h, rfl⟩
  | retProg | retTotal | pi => cases hA
  | _ => cases hS

theorem pi_inv {π : Count} {A T : Term} {R : CallMeaning} (h : Shown l (Term.pi π A T) (.call R)) :
    ∃ (P : Meaning) (F : Term → CallMeaning → Prop), Shown l A (.type P) ∧ (∀ a, P a → ∃ R, F a R) ∧
      (∀ a R, P a → F a R → Shown l (T.inst a) (.call R)) ∧ R = .pi π P F := by
  generalize hA : Term.pi π A T = E at h
  generalize hS : Sense.call R = S at h
  induction h generalizing A T with
  | step s _ ih =>
    subst hA
    obtain ⟨_, _, rfl, hA, hT⟩ := Par.bind_inv s
    obtain ⟨P, F, hP, hF, h, hR⟩ := ih rfl hS
    exact ⟨P, F, .step hA hP, hF, fun a R ha hR => .step (hT.inst (.refl a)) (h a R ha hR), hR⟩
  | pi h hF hT => cases hA; cases hS; exact ⟨_, _, h, hF, hT, rfl⟩
  | retProg | retTotal | all => cases hA
  | _ => cases hS

theorem fieldsEnd_inv {ε : Mode} {B r : Term} {R : FieldMeaning} (h : Shown l (node (.ret ε) B r) (.fields R)) : R = .nil := by
  generalize hA : node (.ret ε) B r = E at h
  generalize hS : Sense.fields R = S at h
  induction h generalizing B r with
  | step s _ ih => subst hA; obtain ⟨_, _, rfl, _, _⟩ := Par.node_inv rfl s; exact ih rfl hS
  | fieldsEnd => cases hS; rfl
  | fieldsPi | fieldsCell => cases hA
  | _ => cases hS

theorem fieldsPi_inv {π : Count} {A T : Term} {R : FieldMeaning} (h : Shown l (Term.pi π A T) (.fields R)) :
    ∃ (P : Meaning) (F : Term → FieldMeaning → Prop), Shown l A (.type P) ∧ (∀ a, P a → ∃ R, F a R) ∧
      (∀ a R, P a → F a R → Shown l (T.inst a) (.fields R)) ∧ R = .cons π P F := by
  generalize hA : Term.pi π A T = E at h
  generalize hS : Sense.fields R = S at h
  induction h generalizing A T with
  | step s _ ih =>
    subst hA
    obtain ⟨_, _, rfl, hA, hT⟩ := Par.bind_inv s
    obtain ⟨P, F, hP, hF, h, hR⟩ := ih rfl hS
    exact ⟨P, F, .step hA hP, hF, fun a R ha hR => .step (hT.inst (.refl a)) (h a R ha hR), hR⟩
  | fieldsPi h hF hT => cases hA; cases hS; exact ⟨_, _, h, hF, hT, rfl⟩
  | fieldsEnd | fieldsCell => cases hA
  | _ => cases hS

theorem fieldsCell_inv {A T : Term} {R : FieldMeaning} (h : Shown l (Term.bind .cell A T) (.fields R)) :
    ∃ P R', Shown l A (.type P) ∧ (∀ a, Shown l (T.inst a) (.fields R')) ∧ R = .cell A R' := by
  generalize hA : Term.bind .cell A T = E at h
  generalize hS : Sense.fields R = S at h
  induction h generalizing A T with
  | step s _ ih =>
    subst hA
    obtain ⟨_, _, rfl, hA, hT⟩ := Par.bind_inv s
    obtain ⟨P, R', hP, h, hR⟩ := ih rfl hS
    exact ⟨P, R', .step hA hP, fun a => .step (hT.inst (.refl a)) (h a), by rw [hR, FieldMeaning.cell_congr _ (same_iff (.one hA))]⟩
  | fieldsCell hP h => cases hA; cases hS; exact ⟨_, _, hP, h, rfl⟩
  | fieldsEnd | fieldsPi => cases hA
  | _ => cases hS

/-- **A type has only one meaning at run time.** -/
theorem unique {A : Term} {S : Sense} (h : Shown l A S) : ∀ {S' : Sense}, Shown l A S' → Sense.sameKind S S' → S = S' := by
  induction h with
  | step s _ ih => exact fun h' k => ih (h'.forward s) k
  | base => intro S' h' k; cases S' with | type P => rw [h'.base_inv] | _ => cases k
  | silent h hk =>
    intro S' h' k
    cases S' with
    | type P => obtain ⟨P', h2, rfl⟩ := h'.silent_inv hk; cases h.unique (univ_good _) h2 trivial; rfl
    | _ => cases k
  | nullable _ ih =>
    intro S' h' k
    cases S' with
    | type P => obtain ⟨Q, hQ, rfl⟩ := h'.nullable_inv; cases ih hQ trivial; rfl
    | _ => cases k
  | such _ ih =>
    intro S' h' k
    cases S' with
    | type P => obtain ⟨Q, hQ, rfl⟩ := h'.such_inv; cases ih hQ trivial; rfl
    | _ => cases k
  | boxOf => intro S' h' k; cases S' with | type P => rw [h'.box_inv] | _ => cases k
  | effect => intro S' h' k; cases S' with | type P => rw [h'.effect_inv] | _ => cases k
  | resumption => intro S' h' k; cases S' with | type P => rw [h'.resumption_inv] | _ => cases k
  | function hb h _ ih =>
    intro S' h' k
    cases S' with
    | type P => obtain ⟨P', R, h2, hR, rfl⟩ := h'.function_inv hb; cases ih hR trivial; cases h.unique (univ_good _) h2 trivial; rfl
    | _ => cases k
  | retProg _ ih =>
    intro S' h' k
    cases S' with
    | call R => obtain ⟨Q, hQ, rfl⟩ := h'.retProg_inv; cases ih hQ trivial; rfl
    | _ => cases k
  | retTotal _ ih =>
    intro S' h' k
    cases S' with
    | call R => obtain ⟨Q, hQ, rfl⟩ := h'.retTotal_inv; cases ih hQ trivial; rfl
    | _ => cases k
  | all _ ih =>
    intro S' h' k
    cases S' with
    | call R => obtain ⟨Q, hQ, rfl⟩ := h'.all_inv; cases ih hQ trivial; rfl
    | _ => cases k
  | pi _ hF _ ihA ihT =>
    intro S' h' k
    cases S' with
    | call R =>
      obtain ⟨P, F', hA', hF', hT', rfl⟩ := h'.pi_inv
      cases ihA hA' trivial
      rw [CallMeaning.pi_congr fun a ha R => ?_]
      constructor
      · intro hR
        obtain ⟨R0, hR0⟩ := hF' a ha
        cases ihT a R ha hR (hT' a R0 ha hR0) trivial
        exact hR0
      · intro hR
        obtain ⟨R0, hR0⟩ := hF a ha
        cases ihT a R0 ha hR0 (hT' a R ha hR) trivial
        exact hR0
    | _ => cases k
  | data h _ hp =>
    intro S' h' k
    cases S' with
    | type P => obtain ⟨P', h2, _, rfl⟩ := h'.data_inv hp; cases h.unique (univ_good _) h2 trivial; rfl
    | _ => cases k
  | fieldsEnd => intro S' h' k; cases S' with | fields R => rw [h'.fieldsEnd_inv] | _ => cases k
  | fieldsPi _ hF _ ihA ihT =>
    intro S' h' k
    cases S' with
    | fields R =>
      obtain ⟨P, F', hA', hF', hT', rfl⟩ := h'.fieldsPi_inv
      cases ihA hA' trivial
      rw [FieldMeaning.cons_congr fun a ha R => ?_]
      constructor
      · intro hR
        obtain ⟨R0, hR0⟩ := hF' a ha
        cases ihT a R ha hR (hT' a R0 ha hR0) trivial
        exact hR0
      · intro hR
        obtain ⟨R0, hR0⟩ := hF a ha
        cases ihT a R0 ha hR0 (hT' a R ha hR) trivial
        exact hR0
    | _ => cases k
  | fieldsCell _ _ _ ihT =>
    intro S' h' k
    cases S' with
    | fields R => obtain ⟨_, R', _, hT', rfl⟩ := h'.fieldsCell_inv; cases ihT hole (hT' hole) trivial; rfl
    | _ => cases k

/-! ### The terms of a type are the members of its relation -/

/-- What the relation of a type says about members. -/
def Agree : Sense → Core.Sense → Prop
  | .type P, .type P' => ∀ a, P a ↔ P' a a
  | .fields R, .fields R' => ∀ as, R as ↔ R' as as
  | _, _ => True

theorem agree {A : Term} {S : Sense} (h : Shown l A S) : ∀ {S'}, Core.At l A S' → Agree S S' := by
  induction h with
  | step s _ ih => exact fun h' => ih (h'.join (univ_good _) (.one s))
  | base b =>
    intro S' h'
    cases S' with
    | type P => cases h'.unique (univ_good _) (.base b) trivial; exact fun a => (flat_iff.trans baseRel_mem).symm
    | _ => trivial
  | silent h _ | data h _ _ | function _ h _ _ =>
    intro S' h'
    cases S' with
    | type P => cases h.unique (univ_good _) h' trivial; exact fun _ => Iff.rfl
    | _ => trivial
  | nullable _ ih =>
    intro S' h'
    cases S' with
    | type P =>
      obtain ⟨Q, hQ, rfl⟩ := Interp.nullable_inv h'
      exact fun a => ((or_congr ⟨fun h => ⟨h, h⟩, fun h => h.1⟩ (ih hQ a)).trans nullable_iff.symm)
    | _ => trivial
  | such _ ih =>
    intro S' h'
    cases S' with
    | type P =>
      obtain ⟨Q, hQ, rfl⟩ := Interp.such_inv h'
      exact fun a => (and_congr (ih hQ a) ⟨fun h => ⟨h, h⟩, fun h => h.1⟩).trans such_iff.symm
    | _ => trivial
  | boxOf =>
    intro S' h'
    cases S' with
    | type P => cases Interp.address_inv (.inl rfl) h'; exact fun _ => addresses_mem.symm
    | _ => trivial
  | effect =>
    intro S' h'
    cases S' with
    | type P => cases Interp.address_inv (.inr (.inl rfl)) h'; exact fun _ => addresses_mem.symm
    | _ => trivial
  | resumption =>
    intro S' h'
    cases S' with
    | type P => cases Interp.address_inv (.inr (.inr rfl)) h'; exact fun _ => addresses_mem.symm
    | _ => trivial
  | retProg | retTotal | all | pi => intro S' _; cases S' <;> trivial
  | fieldsEnd =>
    intro S' h'
    cases S' with
    | fields R => cases Interp.fieldsEnd_inv h'; exact fun as => ⟨fun h => flat_iff.mpr ⟨h, h⟩, fun h => (flat_iff.mp h).1⟩
    | _ => trivial
  | fieldsPi _ hF _ ihA ihT =>
    intro S' h'
    cases S' with
    | fields R =>
      obtain ⟨P', F', hA', hF', one, _, hT', rfl⟩ := Interp.fieldsPi_inv h'
      intro as
      refine Iff.trans ⟨?_, ?_⟩ consRel_iff.symm
      · rintro ⟨a, rest, R, rfl, ha, hR, hr⟩
        have ha' := (ihA hA' a).mp ha
        obtain ⟨R', hR'⟩ := hF' a ha'
        exact ⟨a, a, rest, rest, R', rfl, rfl, ha', hR', (ihT a R ha hR (hT' a R' ha' hR') rest).mp hr⟩
      · rintro ⟨a, b, rest, rest', R', rfl, e, ha', hR', hr⟩
        cases e
        have ha := (ihA hA' a).mpr ha'
        obtain ⟨R, hR⟩ := hF a ha
        exact ⟨a, rest, R, rfl, ha, hR, (ihT a R ha hR (hT' a R' ha' hR') rest).mpr hr⟩
    | _ => trivial
  | fieldsCell _ _ _ ihT =>
    intro S' h'
    cases S' with
    | fields R =>
      obtain ⟨_, R', _, hT', rfl⟩ := Interp.fieldsCell_inv h'
      intro as
      constructor
      · rintro ⟨a, rest, rfl, ⟨n, ha⟩, hr⟩
        obtain ⟨m, hr⟩ := (ihT hole (hT' hole) rest).mp hr
        exact ⟨m, a, a, rest, rest, n, rfl, rfl, ha, ha, hr⟩
      · rintro ⟨m, a, b, rest, rest', n, rfl, e, ha, _, hr⟩
        cases e
        exact ⟨a, rest, rfl, ⟨n, ha⟩, (ihT hole (hT' hole) rest).mpr ⟨m, hr⟩⟩
    | _ => trivial

/-- A type with a meaning at run time has a relation. -/
theorem known {A : Term} {P : Meaning} (h : Shown l A (.type P)) : ∃ P', Core.At l A (.type P') := by
  generalize hS : Sense.type P = S at h
  induction h generalizing P with
  | step s _ ih => obtain ⟨P', h⟩ := ih hS; exact ⟨P', .step s h⟩
  | base b => exact ⟨_, .base b⟩
  | silent h | data h | function _ h => exact ⟨_, h⟩
  | nullable _ ih => obtain ⟨P', h⟩ := ih rfl; exact ⟨_, .nullable h⟩
  | such _ ih => obtain ⟨P', h⟩ := ih rfl; exact ⟨_, .such h⟩
  | boxOf => exact ⟨_, .boxOf _ _⟩
  | effect => exact ⟨_, .effect _ _⟩
  | resumption => exact ⟨_, .resumption _ _⟩
  | _ => cases hS

/-! ### Types that are the same have the same values -/

/-- The pair of types to compare, for each kind of meaning. -/
def Pair (A A' : Term) : Sense → Covering
  | .type _ => .type A A'
  | .call _ => .calls A A'
  | .fields _ => .fields A A'

theorem same_twin {A A' : Term} (h : TwinAt l (.type A A')) (B : Term) : Same A B ↔ Same A' B :=
  ⟨fun h' => (Same.symm ⟨l, h⟩).trans h', fun h' => Same.trans ⟨l, h⟩ h'⟩

theorem twin {A : Term} {S : Sense} (h : Shown l A S) : ∀ {A'}, TwinAt l (Pair A A' S) → Shown l A' S := by
  induction h with
  | @step A B S s _ ih =>
    intro A' t
    refine ih ?_
    cases S with
    | type => exact t.join (.one s) (.refl _)
    | call => exact t.joinCalls (.one s) (.refl _)
    | fields => exact t.joinFields (.one s) (.refl _)
  | base b =>
    intro A' t
    obtain ⟨_, k, V, V', j, j', i⟩ := t.look
    cases (HasKind.base b).join (i.kinds (univ_good _)).1 j
    cases i
    exact Shown.join (.base b) j'.symm
  | silent h hk =>
    intro A' t
    obtain ⟨⟨P, h1, h2⟩, k, V, V', j, j', i⟩ := t.look
    cases h.unique (univ_good _) h1 trivial
    have hk' := (i.kinds (univ_good _)).2
    cases hk.join (i.kinds (univ_good _)).1 j
    exact Shown.join (.silent (h2.join (univ_good _) j') hk') j'.symm
  | nullable _ ih =>
    intro A' t
    obtain ⟨_, k, V, V', j, j', i⟩ := t.look
    cases (HasKind.nullable _ _).join (i.kinds (univ_good _)).1 j
    cases i with
    | nullable hA => exact Shown.join (.nullable (ih (hA.join (univ_good _) j.nullable_inv.symm (.refl _)))) j'.symm
  | @such A test Q hA0 ih =>
    intro A' t
    obtain ⟨⟨P, h1, h2⟩, k, V, V', j, j', i⟩ := t.look
    cases (HasKind.such _ _).join (i.kinds (univ_good _)).1 j
    cases i with
    | @such A1 A1' t1 t1' hA =>
      have hA := hA.join (univ_good _) j.bind_inv.2.1.symm (.refl _)
      have h := ih hA
      refine Shown.join ?_ j'.symm
      obtain ⟨Q1, q1, rfl⟩ := Interp.such_inv h1
      obtain ⟨Q2, q2, e⟩ := Interp.such_inv (h2.join (univ_good _) j')
      rw [Meaning.such_congr (test' := t1') fun a ha => ?_]
      · exact .such h
      have m1 : Q1 a a := (hA0.agree q1 a).mp ha
      have m2 : Q2 a a := (h.agree q2 a).mp ha
      have both : (Q1.such test) a a ↔ (Q2.such t1') a a := by rw [e]
      rw [such_iff, such_iff] at both
      exact ⟨fun j => (both.mp ⟨m1, j, j⟩).2.1, fun j => (both.mpr ⟨m2, j, j⟩).2.1⟩
  | boxOf =>
    intro A' t
    obtain ⟨_, k, V, V', j, j', i⟩ := t.look
    cases (HasKind.box _ _).join (i.kinds (univ_good _)).1 j
    cases i with
    | box hA =>
      rw [Meaning.box_congr (same_twin (hA.join (univ_good _) (j.node_inv rfl rfl).2.1.symm (.refl _)))]
      exact Shown.join (.boxOf _ _) j'.symm
  | effect =>
    intro A' t
    have whole := t
    obtain ⟨_, k, V, V', j, j', i⟩ := t.look
    cases (HasKind.effect _ _).join (i.kinds (univ_good _)).1 j
    cases i with
    | effect hA =>
      rw [Meaning.effect_congr (same_twin (whole.join (.refl _) j'))]
      exact Shown.join (.effect _ _) j'.symm
  | resumption =>
    intro A' t
    obtain ⟨_, k, V, V', j, j', i⟩ := t.look
    cases (HasKind.resumption _ _).join (i.kinds (univ_good _)).1 j
    cases i with
    | resumption hR hB =>
      obtain ⟨_, a, b⟩ := j.node_inv rfl rfl
      rw [Meaning.resumption_congr (same_twin (hR.join (univ_good _) a.symm (.refl _))) (same_twin (hB.join (univ_good _) b.symm (.refl _)))]
      exact Shown.join (.resumption _ _) j'.symm
  | function hb h _ ih =>
    intro A' t
    obtain ⟨⟨P, h1, h2⟩, k, V, V', j, j', i⟩ := t.look
    cases h.unique (univ_good _) h1 trivial
    cases (HasKind.function hb).join (i.kinds (univ_good _)).1 j
    cases i with
    | function he he' hT => exact Shown.join (.function he' (h2.join (univ_good _) j') (ih (hT.joinCalls j.symm (.refl _)))) j'.symm
  | @data d ps P h _ hp =>
    intro A' t
    have whole := t
    obtain ⟨⟨P, h1, h2⟩, k, V, V', j, j', i⟩ := t.look
    cases h.unique (univ_good _) h1 trivial
    cases (HasKind.data _ _).join (i.kinds (univ_good _)).1 j
    cases i with
    | data hD hq hq' count hf =>
      rw [Meaning.data_congr (same_twin (whole.join (.refl _) j')) (count.trans (j.data_inv.2.argCount hp hq)) fun _ => Iff.rfl]
      exact Shown.join (.data (h2.join (univ_good _) j') ((TwinAt.left (A := A') (A' := dataType d ps) (Twin.symm (univ_good _) whole)).join j' j') hq') j'.symm
  | retProg _ ih =>
    intro A' t
    obtain ⟨V, V', j, j', i⟩ := t.look
    cases i with
    | ret hB => obtain ⟨rfl, a⟩ := j.ret_inv; exact Shown.join (.retProg (ih (hB.join (univ_good _) a.symm (.refl _)))) j'.symm
    | all => cases (j.node_inv rfl rfl).1
    | pi => exact absurd j.symm Join.pi_ret
  | retTotal _ ih =>
    intro A' t
    obtain ⟨V, V', j, j', i⟩ := t.look
    cases i with
    | ret hB => obtain ⟨rfl, a⟩ := j.ret_inv; exact Shown.join (.retTotal (ih (hB.join (univ_good _) a.symm (.refl _)))) j'.symm
    | all => cases (j.node_inv rfl rfl).1
    | pi => exact absurd j.symm Join.pi_ret
  | all _ ih =>
    intro A' t
    obtain ⟨V, V', j, j', i⟩ := t.look
    cases i with
    | ret => cases (j.node_inv rfl rfl).1
    | all hB => exact Shown.join (.all (ih (hB.join (univ_good _) (j.node_inv rfl rfl).2.1.symm (.refl _)))) j'.symm
    | pi => exact absurd j.symm (Join.bind_node rfl)
  | pi hP hF _ ihA ihT =>
    intro A' t
    obtain ⟨V, V', j, j', i⟩ := t.look
    cases i with
    | ret => exact absurd j Join.pi_ret
    | all => exact absurd j (Join.bind_node rfl)
    | pi hA hT =>
      obtain ⟨rfl, a, u⟩ := j.pi_inv
      have hA := hA.join (univ_good _) a.symm (.refl _)
      obtain ⟨Q, hQ, _⟩ := hA.means
      refine Shown.join (.pi (ihA hA) hF fun x R hx hR => ihT x R hx hR ?_) j'.symm
      exact (hT Q x x (hQ.join (univ_good _) a) ((hP.agree hQ x).mp hx)).joinCalls (u.symm.inst x) (.refl _)
  | fieldsEnd =>
    intro A' t
    obtain ⟨V, V', j, j', i⟩ := t.look
    cases i with
    | ret => exact Shown.join (.fieldsEnd _ _ _) j'.symm
    | pi => exact absurd j.symm Join.pi_ret
    | cell => exact absurd j.symm Join.bind_ret
  | fieldsPi hP hF _ ihA ihT =>
    intro A' t
    obtain ⟨V, V', j, j', i⟩ := t.look
    cases i with
    | ret => exact absurd j Join.pi_ret
    | cell => cases j.bind_inv.1
    | pi hA hT =>
      obtain ⟨rfl, a, u⟩ := j.pi_inv
      have hA := hA.join (univ_good _) a.symm (.refl _)
      obtain ⟨Q, hQ, _⟩ := hA.means
      refine Shown.join (.fieldsPi (ihA hA) hF fun x R hx hR => ihT x R hx hR ?_) j'.symm
      exact (hT Q x x (hQ.join (univ_good _) a) ((hP.agree hQ x).mp hx)).joinFields (u.symm.inst x) (.refl _)
  | fieldsCell _ _ ihA ihT =>
    intro A' t
    obtain ⟨V, V', j, j', i⟩ := t.look
    cases i with
    | ret => exact absurd j Join.bind_ret
    | pi => cases j.bind_inv.1
    | cell hA hT =>
      obtain ⟨_, a, u⟩ := j.bind_inv
      rw [FieldMeaning.cell_congr _ (same_twin (hA.join (univ_good _) a.symm (.refl _)))]
      exact Shown.join (.fieldsCell (ihA (hA.join (univ_good _) a.symm (.refl _))) fun x => ihT x ((hT x x).joinFields (u.symm.inst x) (.refl _))) j'.symm

/-- What each type needs: it is the same as itself. -/
def Self (A : Term) : Core.Sense → Covering
  | .type _ => .type A A
  | .call _ => .calls A A
  | .fields _ => .fields A A

def HasMeaning (l : Nat) (A : Term) : Core.Sense → Prop
  | .type _ => ∃ P, Shown l A (.type P)
  | .call _ => ∃ R, Shown l A (.call R)
  | .fields _ => ∃ R, Shown l A (.fields R)

/-- **Each type that is the same as itself has a meaning at run time.** -/
theorem exist {A : Term} {S : Core.Sense} (h : Core.At l A S) : TwinAt l (Self A S) → HasMeaning l A S := by
  have back {A : Term} {P : Core.Meaning} (hP : Core.At l A (.type P)) {Q : Meaning} (hQ : Shown l A (.type Q)) {a : Term} (ha : Q a) : P a a := (hQ.agree hP a).mp ha
  induction h with
  | @step A B S s _ ih =>
    intro t
    cases S with
    | type => obtain ⟨P, h⟩ := ih (t.join (.one s) (.one s)); exact ⟨P, .step s h⟩
    | call => obtain ⟨P, h⟩ := ih (t.joinCalls (.one s) (.one s)); exact ⟨P, .step s h⟩
    | fields => obtain ⟨P, h⟩ := ih (t.joinFields (.one s) (.one s)); exact ⟨P, .step s h⟩
  | base b => exact fun _ => ⟨_, .base b⟩
  | falsum => exact fun _ => ⟨_, .silent .falsum .falsum⟩
  | eq a b h => exact fun _ => ⟨_, .silent (.eq a b h) (.eq _ _)⟩
  | part y x h h' => exact fun _ => ⟨_, .silent (.part y x h h') (.part _ _)⟩
  | sort h => exact fun _ => ⟨_, .silent (.sort h) (.sort _)⟩
  | nullable _ ih =>
    intro t
    obtain ⟨_, k, V, V', j, j', i⟩ := t.look
    cases (HasKind.nullable _ _).join (i.kinds (univ_good _)).1 j
    cases i with
    | nullable hA => obtain ⟨P, h⟩ := ih (hA.join (univ_good _) j.nullable_inv.symm j'.nullable_inv.symm); exact ⟨_, .nullable h⟩
  | such _ ih =>
    intro t
    obtain ⟨_, k, V, V', j, j', i⟩ := t.look
    cases (HasKind.such _ _).join (i.kinds (univ_good _)).1 j
    cases i with
    | such hA => obtain ⟨P, h⟩ := ih (hA.join (univ_good _) j.bind_inv.2.1.symm j'.bind_inv.2.1.symm); exact ⟨_, .such h⟩
  | boxOf => exact fun _ => ⟨_, .boxOf _ _⟩
  | effect => exact fun _ => ⟨_, .effect _ _⟩
  | resumption => exact fun _ => ⟨_, .resumption _ _⟩
  | function hb hR ih =>
    intro t
    obtain ⟨_, k, V, V', j, j', i⟩ := t.look
    cases (HasKind.function hb).join (i.kinds (univ_good _)).1 j
    cases i with
    | function _ _ hT => obtain ⟨R, h⟩ := ih (hT.joinCalls j.symm j'.symm); exact ⟨_, .function hb (.function hb hR) h⟩
  | retProg _ ih =>
    intro t
    obtain ⟨V, V', j, j', i⟩ := t.look
    cases i with
    | ret hB =>
      obtain ⟨rfl, a⟩ := j.ret_inv
      obtain ⟨P, h⟩ := ih (hB.join (univ_good _) a.symm j'.ret_inv.2.symm); exact ⟨_, .retProg h⟩
    | all => cases (j.node_inv rfl rfl).1
    | pi => exact absurd j.symm Join.pi_ret
  | retTotal _ ih =>
    intro t
    obtain ⟨V, V', j, j', i⟩ := t.look
    cases i with
    | ret hB =>
      obtain ⟨rfl, a⟩ := j.ret_inv
      obtain ⟨P, h⟩ := ih (hB.join (univ_good _) a.symm j'.ret_inv.2.symm); exact ⟨_, .retTotal h⟩
    | all => cases (j.node_inv rfl rfl).1
    | pi => exact absurd j.symm Join.pi_ret
  | all _ ih =>
    intro t
    obtain ⟨V, V', j, j', i⟩ := t.look
    cases i with
    | ret => cases (j.node_inv rfl rfl).1
    | all hB => obtain ⟨P, h⟩ := ih (hB.join (univ_good _) (j.node_inv rfl rfl).2.1.symm (j'.node_inv rfl rfl).2.1.symm); exact ⟨_, .all h⟩
    | pi => exact absurd j.symm (Join.bind_node rfl)
  | @pi π A T P F hP hF _ _ ihA ihT =>
    intro t
    obtain ⟨V, V', j, j', i⟩ := t.look
    cases i with
    | ret => exact absurd j Join.pi_ret
    | all => exact absurd j (Join.bind_node rfl)
    | pi hA hT =>
      obtain ⟨rfl, a, u⟩ := j.pi_inv
      obtain ⟨_, a', u'⟩ := j'.pi_inv
      obtain ⟨Q, hQ⟩ := ihA (hA.join (univ_good _) a.symm a'.symm)
      refine ⟨_, .pi (F := fun x R => Shown l (T.inst x) (.call R)) hQ (fun x hx => ?_) fun _ _ _ h => h⟩
      have hx := back hP hQ hx
      obtain ⟨R, hR⟩ := hF x hx
      exact ihT x R hx hR ((hT P x x (hP.join (univ_good _) a) hx).joinCalls (u.symm.inst x) (u'.symm.inst x))
  | data hD hp hn leaves hu hg closed hJ => exact fun t => ⟨_, .data (.data hD hp hn leaves hu hg closed hJ) t hp⟩
  | fieldsEnd => exact fun _ => ⟨_, .fieldsEnd _ _ _⟩
  | @fieldsPi π A T P F hP hF _ _ _ ihA ihT =>
    intro t
    obtain ⟨V, V', j, j', i⟩ := t.look
    cases i with
    | ret => exact absurd j Join.pi_ret
    | cell => cases j.bind_inv.1
    | pi hA hT =>
      obtain ⟨rfl, a, u⟩ := j.pi_inv
      obtain ⟨_, a', u'⟩ := j'.pi_inv
      obtain ⟨Q, hQ⟩ := ihA (hA.join (univ_good _) a.symm a'.symm)
      refine ⟨_, .fieldsPi (F := fun x R => Shown l (T.inst x) (.fields R)) hQ (fun x hx => ?_) fun _ _ _ h => h⟩
      have hx := back hP hQ hx
      obtain ⟨R, hR⟩ := hF x hx
      exact ihT x R hx hR ((hT P x x (hP.join (univ_good _) a) hx).joinFields (u.symm.inst x) (u'.symm.inst x))
  | @fieldsCell A T P R _ _ ihA ihT =>
    intro t
    obtain ⟨V, V', j, j', i⟩ := t.look
    cases i with
    | ret => exact absurd j Join.bind_ret
    | pi => cases j.bind_inv.1
    | cell hA hT =>
      obtain ⟨_, a, u⟩ := j.bind_inv
      obtain ⟨_, a', u'⟩ := j'.bind_inv
      have each (x y : Term) : TwinAt l (.fields (T.inst x) (T.inst y)) := (hT x y).joinFields (u.symm.inst x) (u'.symm.inst y)
      obtain ⟨R, hR⟩ := ihT hole (each hole hole)
      obtain ⟨Q, hQ⟩ := ihA (hA.join (univ_good _) a.symm a'.symm)
      exact ⟨_, .fieldsCell hQ fun x => hR.twin (each hole x)⟩

end Shown

end Typekernel.Core.Live
