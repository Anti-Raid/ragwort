import Typekernel.Explained
import Typekernel.TypedEquality

/-!
# Equality that knows types: the model

In `Model.lean`, a type means a set of terms. Here it means a relation: it says which terms are equal at the type. The members of a type are the
terms that are equal to themselves. Such a relation is a "partial equivalence relation", or PER.

Two functions are equal if they give equal results for equal arguments. So `f` and `(lambda (x) (f x))` are equal, although neither has to
evaluate to the other. Two values of a data type are equal if they have the same constructor and equal fields.
-/

namespace Typekernel.Core

set_option linter.unusedSectionVars false

variable [Decls]

open Term
open Typekernel.Interp (IsTele)

/-- The same for functions, seen as what they do with the rest of their arguments. -/
abbrev CallRel := (Term → Term) → (Term → Term) → Prop

/-- A meaning in which every size is 0. -/
def flat (R : Rel) : Meaning := ⟨fun n a b => n = 0 ∧ R a b⟩

theorem flat_rel (R : Rel) : (flat R).rel = R := by
  funext a b
  exact propext ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨0, rfl, h⟩⟩

theorem flat_iff {R : Rel} {a b : Term} : (flat R) a b ↔ R a b := by rw [flat_rel]

/-- Boxes, effects and continuations are addresses in types. -/
def Addresses : Rel := fun a b => ∃ n, Steps a (address n) ∧ Steps b (address n)

def Meaning.nullable (P : Meaning) : Meaning := ⟨fun n a b => (n = 0 ∧ Steps a (lit .nil) ∧ Steps b (lit .nil)) ∨ P.sized n a b⟩

/-- The values that pass a test. -/
def Meaning.such (P : Meaning) (test : Term) : Meaning := ⟨fun n a b => P.sized n a b ∧ Join (test.inst a) yes ∧ Join (test.inst b) yes⟩

theorem nullable_iff {P : Meaning} {a b : Term} : P.nullable a b ↔ (Steps a (lit .nil) ∧ Steps b (lit .nil)) ∨ P a b :=
  ⟨fun ⟨n, h⟩ => h.elim (fun h => .inl h.2) fun h => .inr ⟨n, h⟩, fun h => h.elim (fun h => ⟨0, .inl ⟨rfl, h⟩⟩) fun ⟨n, h⟩ => ⟨n, .inr h⟩⟩

theorem such_iff {P : Meaning} {test a b : Term} : P.such test a b ↔ P a b ∧ Join (test.inst a) yes ∧ Join (test.inst b) yes :=
  ⟨fun ⟨n, h, h'⟩ => ⟨⟨n, h⟩, h'⟩, fun ⟨⟨n, h⟩, h'⟩ => ⟨n, h, h'⟩⟩

theorem such_congr {P : Meaning} {test test' : Term} (h : Par test test') : P.such test = P.such test' := by
  have same (a : Term) : Join (test.inst a) yes = Join (test'.inst a) yes :=
    propext ⟨(Join.one (h.inst (.refl a))).symm.trans, (Join.one (h.inst (.refl a))).trans⟩
  simp only [Meaning.such, same]

/-- `fields R` relates lists of fields. -/
inductive Sense where
  | type (P : Meaning)
  | call (R : CallRel)
  | fields (R : Meaning)

/-- The terms evaluate to values that no test can tell apart. -/
def Alike (a b : Term) : Prop := ∃ v w s, Steps a v ∧ Steps b w ∧ v.shape = some s ∧ w.shape = some s

def baseRel : Base → Rel
  | .any, a, b => Alike a b
  | .never, _, _ => False
  | t, a, b => ∃ l, t.holds l = true ∧ Steps a (lit l) ∧ Steps b (lit l)

theorem baseRel_iff {t : Base} (ht : t ≠ .any) {a b : Term} : baseRel t a b ↔ ∃ l, t.holds l = true ∧ Steps a (lit l) ∧ Steps b (lit l) := by
  cases t with
  | any => exact absurd rfl ht
  | never => exact ⟨fun h => h.elim, fun ⟨l, h, _⟩ => by cases l <;> cases h⟩
  | _ => exact Iff.rfl

def funRel (isProof : Bool) (R : CallRel) : Rel :=
  fun f g => (isProof = false → IsFunction f ∧ IsFunction g) ∧ R (fun as => app f as) (fun as => app g as)

/-- Equal arguments give equal results. `F` relates each argument to the meaning of the rest of the type. -/
def piRel (π : Count) (P : Meaning) (F : Term → CallRel → Prop) : CallRel :=
  fun k k' => ∀ a b R, P a a → P a b → F a R → R (fun as => k (arg π a as)) (fun as => k' (arg π b as))

theorem piRel_congr {π : Count} {P : Meaning} {F F' : Term → CallRel → Prop} (h : ∀ a, P a a → ∀ R, F a R ↔ F' a R) :
    piRel π P F = piRel π P F' := by
  funext k k'
  exact propext ⟨fun H a b R ha hab hR => H a b R ha hab ((h a ha R).mpr hR), fun H a b R ha hab hR => H a b R ha hab ((h a ha R).mp hR)⟩

/-- The first fields are equal, and so are the others. `F` relates each first field to the meaning of the others. -/
def consRel (π : Count) (P : Meaning) (F : Term → Meaning → Prop) : Meaning :=
  ⟨fun n as bs => ∃ a b more more' i j R, as = arg π a more ∧ bs = arg π b more' ∧ n = max i j ∧ P.sized i a b ∧ F a R ∧ R.sized j more more'⟩

theorem consRel_congr {π : Count} {P : Meaning} {F F' : Term → Meaning → Prop} (h : ∀ a b, P a b → ∀ R, F a R ↔ F' a R) : consRel π P F = consRel π P F' := by
  refine Meaning.ext ?_
  funext n as bs
  exact propext ⟨fun ⟨a, b, m, m', i, j, R, e, e', en, hab, hR, hr⟩ => ⟨a, b, m, m', i, j, R, e, e', en, hab, (h a b ⟨_, hab⟩ R).mp hR, hr⟩,
    fun ⟨a, b, m, m', i, j, R, e, e', en, hab, hR, hr⟩ => ⟨a, b, m, m', i, j, R, e, e', en, hab, (h a b ⟨_, hab⟩ R).mpr hR, hr⟩⟩

theorem consRel_iff {π : Count} {P : Meaning} {F : Term → Meaning → Prop} {as bs : Term} : consRel π P F as bs ↔
    ∃ a b more more' R, as = arg π a more ∧ bs = arg π b more' ∧ P a b ∧ F a R ∧ R more more' :=
  ⟨fun ⟨_, a, b, m, m', _, _, R, e, e', _, hab, hR, hr⟩ => ⟨a, b, m, m', R, e, e', ⟨_, hab⟩, hR, ⟨_, hr⟩⟩,
    fun ⟨a, b, m, m', R, e, e', ⟨_, hab⟩, hR, ⟨_, hr⟩⟩ => ⟨_, a, b, m, m', _, _, R, e, e', rfl, hab, hR, hr⟩⟩

/-- No fields. -/
def endRel : Meaning := flat fun as bs => as = done ∧ bs = done

/-- A mutable field is an address in types. -/
def cellRel (R : Meaning) : Meaning :=
  ⟨fun n as bs => ∃ a b more more' x, as = arg .many a more ∧ bs = arg .many b more' ∧ Steps a (address x) ∧ Steps b (address x) ∧ R.sized n more more'⟩

/-- The members of a data type are what its constructors make. -/
def dataMeaning (K : Leaves) (A : Term) : Meaning := ⟨fun n a b => Within K (.term n A a b)⟩

/-- `y` is smaller than `x`. -/
def Smaller (P : Meaning) (y : Term) (Q : Meaning) (x : Term) : Prop := ∃ m n, P.sized m y y ∧ Q.sized n x x ∧ m < n

/-- `Interp U l A S`: at level `l`, the type `A` has the meaning `S`. `U` relates the types of the sorts below `l`. -/
inductive Interp (U : Level → Rel) (l : Nat) : Term → Sense → Prop where
  | step {A B S} : Par A B → Interp U l B S → Interp U l A S
  | base (b) : Interp U l (base b) (.type (flat (baseRel b)))
  | falsum : Interp U l (atom .false) (.type (flat fun _ _ => False))
  | eq {A P} (a b) : Interp U l A (.type P) → Interp U l (eq A a b) (.type (flat fun _ _ => P a b))
  | nullable {A r P} : Interp U l A (.type P) → Interp U l (Term.node .nullable A r) (.type P.nullable)
  | such {A test P} : Interp U l A (.type P) → Interp U l (such A test) (.type (P.such test))
  | boxOf (A r) : Interp U l (Term.node .boxOf A r) (.type (flat Addresses))
  | effect (Q R) : Interp U l (effect Q R) (.type (flat Addresses))
  | resumption (R B) : Interp U l (resumption R B) (.type (flat Addresses))
  /-- A part of a value is smaller than the value. -/
  | part {A B P Q} (y x) : Interp U l A (.type P) → Interp U l B (.type Q) → Interp U l (partOf A y B x) (.type (flat fun _ _ => Smaller P y Q x))
  | sort {s : Level} : s.number < l → Interp U l (sort s) (.type (flat (U s)))
  | function {T R b n} : T.ending = some (b, n) → Interp U l T (.call R) → Interp U l T (.type (flat (funRel b R)))
  | retProg {B r P} : Interp U l B (.type P) → Interp U l (node (.ret .prog) B r) (.call fun _ _ => True)
  | retTotal {B r P} : Interp U l B (.type P) → Interp U l (node (.ret .total) B r) (.call fun k k' => P (k done) (k' done))
  | all {B r P} : Interp U l B (.type P) → Interp U l (Term.node .all B r) (.call fun k k' => P (k done) (k' done))
  /-- Equal arguments give the same type of results. -/
  | pi {π A T P} {F : Term → CallRel → Prop} : Interp U l A (.type P) → (∀ a, P a a → ∃ R, F a R) →
      (∀ a b R, P a b → F a R → F b R) → (∀ a R, P a a → F a R → Interp U l (T.inst a) (.call R)) → Interp U l (pi π A T) (.call (piRel π P F))
  /-- A data type means what its constructors make. The leaves have to have a meaning already. -/
  | data {d D ps} {K : Leaves} {J : Rel} : Decls.data d = some D → IsArgs ps → D.ty.pis = ps.argCount → (∀ A P, K A P → Interp U l A (.type P)) →
      (∀ A P P', K A P → K A P' → P = P') → (∀ A P, K A P → Graded P) → Contained K J → J (dataType d ps) (dataType d ps) →
      Interp U l (dataType d ps) (.type (dataMeaning K (dataType d ps)))
  | fieldsEnd (ε B r) : Interp U l (node (.ret ε) B r) (.fields endRel)
  | fieldsPi {π A T P} {F : Term → Meaning → Prop} : Interp U l A (.type P) → (∀ a, P a a → ∃ R, F a R) → (∀ a R R', F a R → F a R' → R = R') →
      (∀ a b R, P a b → F a R → F b R) → (∀ a R, P a a → F a R → Interp U l (T.inst a) (.fields R)) →
      Interp U l (pi π A T) (.fields (consRel π P F))
  /-- The later types do not depend on an address. -/
  | fieldsCell {A T P R} : Interp U l A (.type P) → (∀ a, Interp U l (T.inst a) (.fields R)) → Interp U l (bind .cell A T) (.fields (cellRel R))

def Sense.sameKind : Sense → Sense → Prop
  | .type _, .type _ | .call _, .call _ | .fields _, .fields _ => True
  | _, _ => False

/-- What a meaning has to be: a PER that evaluation does not leave. -/
def Good : Sense → Prop
  | .type P => (∀ a b, P a b → P b a) ∧ (∀ a b c, P a b → P b c → P a c) ∧ ∀ a a' b, P a b → Join a a' → P a' b
  | .call R => (∀ k k', R k k' → R k' k) ∧ (∀ k k' k'', R k k' → R k' k'' → R k k'') ∧
      ∀ k k₁ k', R k k' → (∀ as, Join (k as) (k₁ as)) → R k₁ k'
  | .fields R => (∀ a b, R a b → R b a) ∧ (∀ a b c, R a b → R b c → R a c) ∧ ∀ a a' b, R a b → Steps a a' → R a' b

/-- The same with sizes. -/
def Exact : Sense → Prop
  | .type P => Graded P
  | .call R => Good (.call R)
  | .fields R => (∀ {n a b}, R.sized n a b → R.sized n b a) ∧ (∀ {n m a b c}, R.sized n a b → R.sized m b c → n = m ∧ R.sized n a c) ∧
      ∀ {n a a' b}, R.sized n a b → Steps a a' → R.sized n a' b

theorem Exact.good : ∀ {S : Sense}, Exact S → Good S
  | .type _, h => ⟨fun _ _ ⟨n, h1⟩ => ⟨n, h.symm h1⟩, fun _ _ _ ⟨n, h1⟩ ⟨_, h2⟩ => ⟨n, (h.trans h1 h2).2⟩, fun _ _ _ ⟨n, h1⟩ j => ⟨n, h.move h1 j⟩⟩
  | .call _, h => h
  | .fields _, h => ⟨fun _ _ ⟨n, h1⟩ => ⟨n, h.1 h1⟩, fun _ _ _ ⟨n, h1⟩ ⟨_, h2⟩ => ⟨n, (h.2.1 h1 h2).2⟩, fun _ _ _ ⟨n, h1⟩ s => ⟨n, h.2.2 h1 s⟩⟩

section
variable {P : Meaning}

theorem Good.left (h : Good (.type P)) {a b : Term} (hab : P a b) : P a a := h.2.1 _ _ _ hab (h.1 _ _ hab)
theorem Good.right (h : Good (.type P)) {a b : Term} (hab : P a b) : P b b := h.2.1 _ _ _ (h.1 _ _ hab) hab
theorem Good.join (h : Good (.type P)) {a a' b b' : Term} (hab : P a b) (ja : Join a a') (jb : Join b b') : P a' b' :=
  h.1 _ _ (h.2.2 _ _ _ (h.1 _ _ (h.2.2 _ _ _ hab ja)) jb)
end

theorem flat_graded {R : Rel} (h1 : ∀ a b, R a b → R b a) (h2 : ∀ a b c, R a b → R b c → R a c) (h3 : ∀ a a' b, R a b → Join a a' → R a' b) :
    Graded (flat R) :=
  ⟨fun ⟨e, h⟩ => ⟨e, h1 _ _ h⟩, fun ⟨e, h⟩ ⟨e', h'⟩ => ⟨e.trans e'.symm, e, h2 _ _ _ h h'⟩, fun ⟨e, h⟩ j => ⟨e, h3 _ _ _ h j⟩, fun ⟨e, _⟩ _ => e⟩

theorem shape_unique {a v w : Term} {s s' : Shape} (hv : Steps a v) (hw : Steps a w) (h : v.shape = some s) (h' : w.shape = some s') : s = s' := by
  obtain ⟨x, h1, h2⟩ := hv.meet hw
  have := (Par.shapeSteps h h1).symm.trans (Par.shapeSteps h' h2)
  cases this
  rfl

theorem Alike.good : Graded (flat Alike) := by
  refine flat_graded (fun a b ⟨v, w, s, h1, h2, h3, h4⟩ => ⟨w, v, s, h2, h1, h4, h3⟩) ?_ ?_
  · rintro a b c ⟨v, w, s, h1, h2, h3, h4⟩ ⟨v', w', s', h1', h2', h3', h4'⟩
    cases shape_unique h2 h1' h4 h3'
    exact ⟨v, w', s, h1, h2', h3, h4'⟩
  · rintro a a' b ⟨v, w, s, h1, h2, h3, h4⟩ j
    obtain ⟨x, hx, hs⟩ := j.shape h1 h3
    exact ⟨x, w, s, hx, h2, hs, h4⟩

theorem baseRel_good (t : Base) : Graded (flat (baseRel t)) := by
  by_cases ht : t = .any
  · subst ht; exact Alike.good
  have same : baseRel t = fun a b => ∃ l, t.holds l = true ∧ Steps a (lit l) ∧ Steps b (lit l) := by
    funext a b; exact propext (baseRel_iff ht)
  rw [same]
  refine flat_graded (fun a b ⟨l, h, h1, h2⟩ => ⟨l, h, h2, h1⟩) ?_ fun a a' b ⟨l, h, h1, h2⟩ j => ⟨l, h, j.atom h1, h2⟩
  rintro a b c ⟨l, h, h1, h2⟩ ⟨l', _, h1', h2'⟩
  obtain ⟨x, hx, hx'⟩ := h2.meet h1'
  rw [hx.atom_inv] at hx'
  cases hx'.atom_inv
  exact ⟨l, h, h1, h2'⟩

theorem funRel_good {b : Bool} {R : CallRel} (h : Good (.call R)) : Graded (flat (funRel b R)) := by
  refine flat_graded (fun f g ⟨h1, h2⟩ => ⟨fun e => ⟨(h1 e).2, (h1 e).1⟩, h.1 _ _ h2⟩)
    (fun f g k ⟨h1, h2⟩ ⟨h3, h4⟩ => ⟨fun e => ⟨(h1 e).1, (h3 e).2⟩, h.2.1 _ _ _ h2 h4⟩)
    fun f f' g ⟨h1, h2⟩ j => ⟨fun e => ⟨(h1 e).1.join j, (h1 e).2⟩, h.2.2 _ _ _ h2 fun _ => j.node (.refl _)⟩

theorem ret_good {P : Meaning} (h : Good (.type P)) : Good (.call fun k k' => P (k done) (k' done)) :=
  ⟨fun _ _ => h.1 _ _, fun _ _ _ => h.2.1 _ _ _, fun _ _ _ hk j => h.2.2 _ _ _ hk (j _)⟩

theorem piRel_good {π : Count} {P : Meaning} {F : Term → CallRel → Prop} (hP : Good (.type P)) (moves : ∀ a b R, P a b → F a R → F b R)
    (hF : ∀ a R, P a a → F a R → Good (.call R)) : Good (.call (piRel π P F)) := by
  refine ⟨fun k k' h a b R ha hab hR => ?_, fun k k' k'' h h' a b R ha hab hR => ?_, fun k k₁ k' h j a b R ha hab hR => ?_⟩
  · exact (hF a R ha hR).1 _ _ (h b a R (hP.right hab) (hP.1 _ _ hab) (moves _ _ _ hab hR))
  · have hb := hP.right hab
    exact (hF a R ha hR).2.1 _ _ _ (h a b R ha hab hR) (h' b b R hb hb (moves _ _ _ hab hR))
  · exact (hF a R ha hR).2.2 _ _ _ (h a b R ha hab hR) fun _ => j _

theorem consRel_exact {π : Count} {P : Meaning} {F : Term → Meaning → Prop} (hP : Graded P) (one : ∀ a R R', F a R → F a R' → R = R')
    (moves : ∀ a b R, P a b → F a R → F b R) (hF : ∀ a R, P a a → F a R → Exact (.fields R)) : Exact (.fields (consRel π P F)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro n _ _ ⟨a, b, m, m', i, j, R, rfl, rfl, rfl, hab, hR, hr⟩
    exact ⟨b, a, m', m, i, j, R, rfl, rfl, rfl, hP.symm hab, moves _ _ _ ⟨_, hab⟩ hR, (hF a R ⟨_, hP.left hab⟩ hR).1 hr⟩
  · rintro n k _ _ _ ⟨a, b, m, m', i, j, R, rfl, rfl, rfl, hab, hR, hr⟩ ⟨_, c, _, m'', i', j', R', e, rfl, rfl, hbc, hR', hr'⟩
    cases e
    obtain ⟨rfl, hac⟩ := hP.trans hab hbc
    cases one _ _ _ (moves _ _ _ ⟨_, hab⟩ hR) hR'
    obtain ⟨rfl, hr⟩ := (hF a R ⟨_, hP.left hab⟩ hR).2.1 hr hr'
    exact ⟨rfl, a, c, m, m'', i, j, R, rfl, rfl, rfl, hac, hR, hr⟩
  · rintro n _ as' _ ⟨a, b, m, m', i, j, R, rfl, rfl, rfl, hab, hR, hr⟩ s
    obtain ⟨a', n, rfl, hs, hn⟩ := Steps.node_inv rfl s
    have ja : Join a a' := ⟨_, hs, .refl _⟩
    exact ⟨a', b, n, m', i, j, R, rfl, rfl, rfl, hP.move hab ja, moves _ _ _ ⟨_, hP.move (hP.left hab) ja |> hP.symm⟩ hR,
      (hF a R ⟨_, hP.left hab⟩ hR).2.2 hr hn⟩

theorem cellRel_exact {R : Meaning} (h : Exact (.fields R)) : Exact (.fields (cellRel R)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro n _ _ ⟨a, b, m, m', x, rfl, rfl, ha, hb, hr⟩
    exact ⟨b, a, m', m, x, rfl, rfl, hb, ha, h.1 hr⟩
  · rintro n k _ _ _ ⟨a, b, m, m', x, rfl, rfl, ha, hb, hr⟩ ⟨_, c, _, m'', y, e, rfl, hb', hc, hr'⟩
    cases e
    obtain ⟨z, s, s'⟩ := hb.meet hb'
    rw [s.atom_inv] at s'
    cases s'.atom_inv
    obtain ⟨rfl, hr⟩ := h.2.1 hr hr'
    exact ⟨rfl, a, c, m, m'', x, rfl, rfl, ha, hc, hr⟩
  · rintro n _ as' _ ⟨a, b, m, m', x, rfl, rfl, ha, hb, hr⟩ s
    obtain ⟨a', n, rfl, hs, hn⟩ := Steps.node_inv rfl s
    exact ⟨a', b, n, m', x, rfl, rfl, Join.atom ⟨_, hs, .refl _⟩ ha, hb, h.2.2 hr hn⟩

theorem _root_.Typekernel.Steps.dropArgs {as as' : Term} (h : IsArgs as) (s : Steps as as') (n : Nat) : Steps (as.dropArgs n) (as'.dropArgs n) := by
  induction s with
  | refl => exact .refl _
  | head step _ ih => exact .head (step.dropArgs h n) (ih (Par.isArgs h step))

theorem dataMeaning_graded {K : Leaves} {J : Rel} (h : Contained K J) (hu : ∀ A P P', K A P → K A P' → P = P') (hg : ∀ A P, K A P → Graded P) {A : Term}
    (hA : J A A) : Graded (dataMeaning K A) :=
  ⟨fun hw => hw.swap h hu hg _ (.data hA), fun hw hw' => hw.trans h hu hg (.data hA) _ _ hw', fun hw j => hw.value hg _ _ j (.refl _), fun hw s => hw.lit_size hg _ s⟩

namespace Interp

variable {U : Level → Rel} {l : Nat}

theorem trivial_graded (p : Prop) : Graded (flat fun _ _ => p) := flat_graded (fun _ _ h => h) (fun _ _ _ h _ => h) fun _ _ _ h _ => h

theorem addresses_graded : Graded (flat Addresses) := by
  refine flat_graded (fun _ _ ⟨n, h, h'⟩ => ⟨n, h', h⟩) ?_ fun _ _ _ ⟨n, h, h'⟩ j => ⟨n, j.atom h, h'⟩
  rintro a b c ⟨n, h1, h2⟩ ⟨m, h3, h4⟩
  obtain ⟨x, hx, hx'⟩ := h2.meet h3
  rw [hx.atom_inv] at hx'
  cases hx'.atom_inv
  exact ⟨n, h1, h4⟩

theorem nullable_graded {P : Meaning} (h : Graded P) : Graded P.nullable := by
  have nil {a b : Term} (ha : Steps a (lit .nil)) (hb : Steps b (lit .nil)) : Join a b := ⟨_, ha, hb⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro n a b (⟨e, ha, hb⟩ | hab)
    · exact .inl ⟨e, hb, ha⟩
    · exact .inr (h.symm hab)
  · rintro n m a b c (⟨rfl, ha, hb⟩ | hab) (⟨rfl, hb', hc⟩ | hbc)
    · exact ⟨rfl, .inl ⟨rfl, ha, hc⟩⟩
    · cases h.lit hbc hb
      exact ⟨rfl, .inr (h.move hbc (nil hb ha))⟩
    · cases h.lit (h.symm hab) hb'
      exact ⟨rfl, .inr (h.join hab (.refl _) (nil hb' hc))⟩
    · obtain ⟨e, h⟩ := h.trans hab hbc
      exact ⟨e, .inr h⟩
  · rintro n a a' b (⟨e, ha, hb⟩ | hab) j
    · exact .inl ⟨e, j.atom ha, hb⟩
    · exact .inr (h.move hab j)
  · rintro n a b l (⟨e, _⟩ | hab) s
    · exact e
    · exact h.lit hab s

theorem such_graded {P : Meaning} (test : Term) (h : Graded P) : Graded (P.such test) :=
  ⟨fun ⟨h1, h2, h3⟩ => ⟨h.symm h1, h3, h2⟩, fun ⟨h1, h2, _⟩ ⟨h4, _, h6⟩ => ⟨(h.trans h1 h4).1, (h.trans h1 h4).2, h2, h6⟩,
    fun ⟨h1, h2, h3⟩ j => ⟨h.move h1 j, (join_inst test j).symm.trans h2, h3⟩, fun ⟨h1, _⟩ s => h.lit h1 s⟩

theorem exact (hU : ∀ s, s.number < l → Graded (flat (U s))) {A : Term} {S : Sense} (h : Interp U l A S) : Exact S := by
  induction h with
  | step _ _ ih => exact ih
  | base b => exact baseRel_good b
  | falsum | eq | part => exact trivial_graded _
  | nullable _ ih => exact nullable_graded ih
  | such _ ih => exact such_graded _ ih
  | boxOf | effect | resumption => exact addresses_graded
  | sort h => exact hU _ h
  | function _ _ ih => exact funRel_good ih
  | retProg => exact ⟨fun _ _ _ => trivial, fun _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩
  | retTotal _ ih | all _ ih => exact ret_good (Exact.good ih)
  | pi _ _ moves _ ihA ihT => exact piRel_good (Exact.good ihA) moves ihT
  | data _ _ _ _ hu hg closed hJ => exact dataMeaning_graded closed hu hg hJ
  | fieldsEnd =>
    refine ⟨fun ⟨e, h, h'⟩ => ⟨e, h', h⟩, fun ⟨e, h, _⟩ ⟨e', _, h'⟩ => ⟨e.trans e'.symm, e, h, h'⟩, ?_⟩
    rintro n _ _ _ ⟨e, rfl, h⟩ s
    exact ⟨e, s.atom_inv, h⟩
  | fieldsPi _ _ one moves _ ihA ihT => exact consRel_exact ihA one moves ihT
  | fieldsCell _ _ _ ihT => exact cellRel_exact (ihT hole)

theorem good (hU : ∀ s, s.number < l → Graded (flat (U s))) {A : Term} {S : Sense} (h : Interp U l A S) : Good S := Exact.good (h.exact hU)

variable (hU : ∀ s, s.number < l → Graded (flat (U s)))
include hU

theorem forward {A : Term} {S : Sense} (h : Interp U l A S) : ∀ {A'}, Par A A' → Interp U l A' S := by
  induction h with
  | step s _ ih =>
    intro A' s'
    obtain ⟨C, h1, h2⟩ := Par.diamond _ _ _ s s'
    exact .step h2 (ih h1)
  | base b => intro A' s; cases s; exact .base b
  | falsum => intro A' s; cases s; exact .falsum
  | @eq A P a b hA ih =>
    intro A' s
    obtain ⟨_, _, rfl, hA', s⟩ := Par.node_inv rfl s
    obtain ⟨a', b', rfl, ha, hb⟩ := Par.node_inv rfl s
    have good := hA.good hU
    have : (P a b) = (P a' b') :=
      propext ⟨fun h => good.join h (.one ha) (.one hb), fun h => good.join h (Join.one ha).symm (Join.one hb).symm⟩
    rw [this]
    exact .eq _ _ (ih hA')
  | @part A B P Q y x hA hB ihA ihB =>
    intro A' s
    obtain ⟨_, _, rfl, s, s'⟩ := Par.node_inv rfl s
    obtain ⟨A', y', rfl, sA, sy⟩ := Par.node_inv rfl s
    obtain ⟨B', x', rfl, sB, sx⟩ := Par.node_inv rfl s'
    have : Smaller P y Q x = Smaller P y' Q x' := by
      have gP : Graded P := hA.exact hU
      have gQ : Graded Q := hB.exact hU
      exact propext ⟨fun ⟨m, n, h1, h2, h3⟩ => ⟨m, n, gP.join h1 (.one sy) (.one sy), gQ.join h2 (.one sx) (.one sx), h3⟩,
        fun ⟨m, n, h1, h2, h3⟩ => ⟨m, n, gP.join h1 (Join.one sy).symm (Join.one sy).symm, gQ.join h2 (Join.one sx).symm (Join.one sx).symm, h3⟩⟩
    rw [this]
    exact .part _ _ (ihA sA) (ihB sB)
  | nullable _ ih => intro A' s; obtain ⟨_, _, rfl, hA, _⟩ := Par.node_inv rfl s; exact .nullable (ih hA)
  | such _ ih =>
    intro A' s
    obtain ⟨_, _, rfl, hA, ht⟩ := Par.bind_inv s
    rw [such_congr ht]
    exact .such (ih hA)
  | boxOf => intro A' s; obtain ⟨_, _, rfl, _, _⟩ := Par.node_inv rfl s; exact .boxOf _ _
  | effect => intro A' s; obtain ⟨_, _, rfl, _, _⟩ := Par.node_inv rfl s; exact .effect _ _
  | resumption => intro A' s; obtain ⟨_, _, rfl, _, _⟩ := Par.node_inv rfl s; exact .resumption _ _
  | sort h => intro A' s; cases s; exact .sort h
  | function h _ ih => intro A' s; exact .function (s.ending h) (ih s)
  | retProg _ ih => intro A' s; obtain ⟨_, _, rfl, hB, _⟩ := Par.node_inv rfl s; exact .retProg (ih hB)
  | retTotal _ ih => intro A' s; obtain ⟨_, _, rfl, hB, _⟩ := Par.node_inv rfl s; exact .retTotal (ih hB)
  | all _ ih => intro A' s; obtain ⟨_, _, rfl, hB, _⟩ := Par.node_inv rfl s; exact .all (ih hB)
  | pi _ hF moves _ ihA ihT =>
    intro A' s
    obtain ⟨_, _, rfl, hA, hT⟩ := Par.bind_inv s
    exact .pi (ihA hA) hF moves fun a R ha hR => ihT a R ha hR (hT.inst (.refl a))
  | @data d D ps K J hD hp hn leaves hu hg closed hJ _ =>
    intro A' s
    cases s with
    | @node _ _ _ _ qs hf hs =>
      cases hf
      have j : Join (dataType d ps) (dataType d qs) := (Join.refl _).node (.one hs)
      have e : dataMeaning K (dataType d ps) = dataMeaning K (dataType d qs) := by
        refine Meaning.ext ?_
        funext n a b
        exact propext ⟨fun h => h.join closed.toClosed j, fun h => h.join closed.toClosed j.symm⟩
      rw [e]
      exact .data hD (Par.isArgs hp hs) (hn.trans (hs.argCount hp).symm) leaves hu hg closed (closed.join hJ j j)
  | fieldsEnd => intro A' s; obtain ⟨_, _, rfl, _, _⟩ := Par.node_inv rfl s; exact .fieldsEnd _ _ _
  | fieldsPi _ hF one moves _ ihA ihT =>
    intro A' s
    obtain ⟨_, _, rfl, hA, hT⟩ := Par.bind_inv s
    exact .fieldsPi (ihA hA) hF one moves fun a R ha hR => ihT a R ha hR (hT.inst (.refl a))
  | fieldsCell _ _ ihA ihT =>
    intro A' s
    obtain ⟨_, _, rfl, hA, hT⟩ := Par.bind_inv s
    exact .fieldsCell (ihA hA) fun a => ihT a (hT.inst (.refl a))

omit hU

theorem function_inv {T : Term} {b : Bool} {n : Nat} (hb : T.ending = some (b, n)) {P : Meaning} (h : Interp U l T (.type P)) :
    ∃ R, Interp U l T (.call R) ∧ P = flat (funRel b R) := by
  generalize hS : Sense.type P = S at h
  induction h with
  | step s _ ih =>
    cases hS
    obtain ⟨R, hR, hP⟩ := ih (s.ending hb) rfl
    exact ⟨R, .step s hR, hP⟩
  | function h hR => cases hS; rw [hb] at h; cases h; exact ⟨_, hR, rfl⟩
  | retProg | retTotal | all | pi | fieldsEnd | fieldsPi | fieldsCell => cases hS
  | _ => cases hb

theorem atom_inv {a : Atom} {P : Meaning} (h : Interp U l (atom a) (.type P)) :
    (∃ b, a = .base b ∧ P = flat (baseRel b)) ∨ (a = .false ∧ P = flat fun _ _ => False) ∨ ∃ s, a = .sort s ∧ s.number < l ∧ P = flat (U s) := by
  generalize hA : atom a = A at h
  generalize hS : Sense.type P = S at h
  induction h with
  | step s _ ih => subst hA; cases s; exact ih rfl hS
  | base b => cases hA; cases hS; exact .inl ⟨b, rfl, rfl⟩
  | falsum => cases hA; cases hS; exact .inr (.inl ⟨rfl, rfl⟩)
  | sort h => cases hA; cases hS; exact .inr (.inr ⟨_, rfl, h, rfl⟩)
  | function h => subst hA; cases h
  | _ => cases hA

include hU in
theorem eq_inv {A a b : Term} {P : Meaning} (h : Interp U l (Term.eq A a b) (.type P)) : ∃ Q, Interp U l A (.type Q) ∧ P = flat fun _ _ => Q a b := by
  generalize hA : Term.eq A a b = E at h
  generalize hS : Sense.type P = S at h
  induction h generalizing A a b with
  | step s _ ih =>
    subst hA
    obtain ⟨_, _, rfl, hA, s⟩ := Par.node_inv rfl s
    obtain ⟨a', b', rfl, ha, hb⟩ := Par.node_inv rfl s
    obtain ⟨Q, hQ, rfl⟩ := ih rfl hS
    have good := hQ.good hU
    refine ⟨Q, .step hA hQ, congrArg flat ?_⟩
    funext _ _
    exact propext ⟨fun h => good.join h (Join.one ha).symm (Join.one hb).symm, fun h => good.join h (.one ha) (.one hb)⟩
  | eq a b h => cases hA; cases hS; exact ⟨_, h, rfl⟩
  | function h => subst hA; cases h
  | _ => cases hA

theorem nullable_inv {A r : Term} {P : Meaning} (h : Interp U l (node .nullable A r) (.type P)) : ∃ Q, Interp U l A (.type Q) ∧ P = Q.nullable := by
  generalize hA : node .nullable A r = E at h
  generalize hS : Sense.type P = S at h
  induction h generalizing A r with
  | step s _ ih =>
    subst hA
    obtain ⟨_, _, rfl, hA, _⟩ := Par.node_inv rfl s
    obtain ⟨Q, hQ, hP⟩ := ih rfl hS
    exact ⟨Q, .step hA hQ, hP⟩
  | nullable h => cases hA; cases hS; exact ⟨_, h, rfl⟩
  | function h => subst hA; cases h
  | _ => cases hA

theorem such_inv {A test : Term} {P : Meaning} (h : Interp U l (Term.such A test) (.type P)) : ∃ Q, Interp U l A (.type Q) ∧ P = Q.such test := by
  generalize hA : Term.such A test = E at h
  generalize hS : Sense.type P = S at h
  induction h generalizing A test with
  | step s _ ih =>
    subst hA
    obtain ⟨_, _, rfl, hA, ht⟩ := Par.bind_inv s
    obtain ⟨Q, hQ, hP⟩ := ih rfl hS
    exact ⟨Q, .step hA hQ, by rw [hP, such_congr ht]⟩
  | such h => cases hA; cases hS; exact ⟨_, h, rfl⟩
  | function h => subst hA; cases h
  | _ => cases hA

/-- The types whose values are addresses. -/
theorem address_inv {g : Tag} (hg : g = .boxOf ∨ g = .effect ∨ g = .resumption) {A r : Term} {P : Meaning} (h : Interp U l (node g A r) (.type P)) :
    P = flat Addresses := by
  generalize hA : node g A r = E at h
  generalize hS : Sense.type P = S at h
  induction h generalizing A r with
  | step s _ ih =>
    subst hA
    obtain ⟨_, _, rfl, _, _⟩ := Par.node_inv (by rcases hg with rfl | rfl | rfl <;> rfl) s
    exact ih rfl hS
  | boxOf | effect | resumption => cases hS; rfl
  | eq | part | nullable | data => cases hA; rcases hg with h | h | h <;> cases h
  | function h => subst hA; rcases hg with rfl | rfl | rfl <;> cases h
  | retProg | retTotal | all | fieldsEnd => cases hS
  | _ => cases hA

theorem retProg_inv {B r : Term} {R : CallRel} (h : Interp U l (node (.ret .prog) B r) (.call R)) : R = fun _ _ => True := by
  generalize hA : node (.ret .prog) B r = E at h
  generalize hS : Sense.call R = S at h
  induction h generalizing B r with
  | step s _ ih => subst hA; obtain ⟨_, _, rfl, _, _⟩ := Par.node_inv rfl s; exact ih rfl hS
  | retProg => cases hS; rfl
  | retTotal | all | pi => cases hA
  | _ => cases hS

theorem retTotal_inv {B r : Term} {R : CallRel} (h : Interp U l (node (.ret .total) B r) (.call R)) :
    ∃ P, Interp U l B (.type P) ∧ R = fun k k' => P (k done) (k' done) := by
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

theorem all_inv {B r : Term} {R : CallRel} (h : Interp U l (node .all B r) (.call R)) :
    ∃ P, Interp U l B (.type P) ∧ R = fun k k' => P (k done) (k' done) := by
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

theorem pi_inv {π : Count} {A T : Term} {R : CallRel} (h : Interp U l (Term.pi π A T) (.call R)) :
    ∃ (P : Meaning) (F : Term → CallRel → Prop), Interp U l A (.type P) ∧ (∀ a, P a a → ∃ R, F a R) ∧ (∀ a b R, P a b → F a R → F b R) ∧
      (∀ a R, P a a → F a R → Interp U l (T.inst a) (.call R)) ∧ R = piRel π P F := by
  generalize hA : Term.pi π A T = E at h
  generalize hS : Sense.call R = S at h
  induction h generalizing A T with
  | step s _ ih =>
    subst hA
    obtain ⟨_, _, rfl, hA, hT⟩ := Par.bind_inv s
    obtain ⟨P, F, hP, hF, moves, h, hR⟩ := ih rfl hS
    exact ⟨P, F, .step hA hP, hF, moves, fun a R ha hR => .step (hT.inst (.refl a)) (h a R ha hR), hR⟩
  | pi h hF moves hT => cases hA; cases hS; exact ⟨_, _, h, hF, moves, hT, rfl⟩
  | retProg | retTotal | all => cases hA
  | _ => cases hS

include hU in
theorem part_inv {A y B x : Term} {P : Meaning} (h : Interp U l (partOf A y B x) (.type P)) :
    ∃ Q Q', Interp U l A (.type Q) ∧ Interp U l B (.type Q') ∧ P = flat fun _ _ => Smaller Q y Q' x := by
  generalize hA : partOf A y B x = E at h
  generalize hS : Sense.type P = S at h
  induction h generalizing A y B x with
  | step s _ ih =>
    subst hA
    obtain ⟨_, _, rfl, s, s'⟩ := Par.node_inv rfl s
    obtain ⟨A', y', rfl, sA, sy⟩ := Par.node_inv rfl s
    obtain ⟨B', x', rfl, sB, sx⟩ := Par.node_inv rfl s'
    obtain ⟨Q, Q', hQ, hQ', rfl⟩ := ih rfl hS
    refine ⟨Q, Q', .step sA hQ, .step sB hQ', congrArg flat ?_⟩
    have gQ : Graded Q := hQ.exact hU
    have gQ' : Graded Q' := hQ'.exact hU
    funext _ _
    exact propext ⟨fun ⟨m, n, h1, h2, h3⟩ => ⟨m, n, gQ.join h1 (Join.one sy).symm (Join.one sy).symm, gQ'.join h2 (Join.one sx).symm (Join.one sx).symm, h3⟩,
      fun ⟨m, n, h1, h2, h3⟩ => ⟨m, n, gQ.join h1 (.one sy) (.one sy), gQ'.join h2 (.one sx) (.one sx), h3⟩⟩
  | part y x h h' => cases hA; cases hS; exact ⟨_, _, h, h', rfl⟩
  | function h => subst hA; cases h
  | _ => cases hA

theorem fieldsEnd_inv {ε : Mode} {B r : Term} {R : Meaning} (h : Interp U l (node (.ret ε) B r) (.fields R)) : R = endRel := by
  generalize hA : node (.ret ε) B r = E at h
  generalize hS : Sense.fields R = S at h
  induction h generalizing B r with
  | step s _ ih => subst hA; obtain ⟨_, _, rfl, _, _⟩ := Par.node_inv rfl s; exact ih rfl hS
  | fieldsEnd => cases hS; rfl
  | fieldsPi | fieldsCell => cases hA
  | _ => cases hS

theorem fieldsPi_inv {π : Count} {A T : Term} {R : Meaning} (h : Interp U l (Term.pi π A T) (.fields R)) :
    ∃ (P : Meaning) (F : Term → Meaning → Prop), Interp U l A (.type P) ∧ (∀ a, P a a → ∃ R, F a R) ∧ (∀ a R R', F a R → F a R' → R = R') ∧
      (∀ a b R, P a b → F a R → F b R) ∧ (∀ a R, P a a → F a R → Interp U l (T.inst a) (.fields R)) ∧ R = consRel π P F := by
  generalize hA : Term.pi π A T = E at h
  generalize hS : Sense.fields R = S at h
  induction h generalizing A T with
  | step s _ ih =>
    subst hA
    obtain ⟨_, _, rfl, hA, hT⟩ := Par.bind_inv s
    obtain ⟨P, F, hP, hF, one, moves, h, hR⟩ := ih rfl hS
    exact ⟨P, F, .step hA hP, hF, one, moves, fun a R ha hR => .step (hT.inst (.refl a)) (h a R ha hR), hR⟩
  | fieldsPi h hF one moves hT => cases hA; cases hS; exact ⟨_, _, h, hF, one, moves, hT, rfl⟩
  | fieldsEnd | fieldsCell => cases hA
  | _ => cases hS

theorem fieldsCell_inv {A T : Term} {R : Meaning} (h : Interp U l (Term.bind .cell A T) (.fields R)) :
    ∃ P R', Interp U l A (.type P) ∧ (∀ a, Interp U l (T.inst a) (.fields R')) ∧ R = cellRel R' := by
  generalize hA : Term.bind .cell A T = E at h
  generalize hS : Sense.fields R = S at h
  induction h generalizing A T with
  | step s _ ih =>
    subst hA
    obtain ⟨_, _, rfl, hA, hT⟩ := Par.bind_inv s
    obtain ⟨P, R', hP, h, hR⟩ := ih rfl hS
    exact ⟨P, R', .step hA hP, fun a => .step (hT.inst (.refl a)) (h a), hR⟩
  | fieldsCell hP h => cases hA; cases hS; exact ⟨_, _, hP, h, rfl⟩
  | fieldsEnd | fieldsPi => cases hA
  | _ => cases hS

theorem data_form {d : Nat} {ps : Term} (hp : IsArgs ps) {P : Meaning} (h : Interp U l (dataType d ps) (.type P)) :
    ∃ (D : Data) (K : Leaves) (J : Rel), Decls.data d = some D ∧ D.ty.pis = ps.argCount ∧ (∀ A P, K A P → Interp U l A (.type P)) ∧
      (∀ A P P', K A P → K A P' → P = P') ∧ (∀ A P, K A P → Graded P) ∧ Contained K J ∧ J (dataType d ps) (dataType d ps) ∧ P = dataMeaning K (dataType d ps) := by
  generalize hA : dataType d ps = E at h
  generalize hS : Sense.type P = S at h
  induction h generalizing ps with
  | step s _ ih =>
    subst hA
    cases s with
    | node hf hs =>
      cases hf
      obtain ⟨D, K, J, hD, hn, leaves, hu, hg, closed, hJ, hP⟩ := ih (Par.isArgs hp hs) rfl hS
      have j : Join (dataType d ps) (dataType d _) := (Join.refl _).node (.one hs)
      refine ⟨D, K, J, hD, hn.trans (hs.argCount hp), leaves, hu, hg, closed, closed.join hJ j.symm j.symm, ?_⟩
      rw [hP]
      refine Meaning.ext ?_
      funext n a b
      exact propext ⟨fun h => h.join closed.toClosed j.symm, fun h => h.join closed.toClosed j⟩
  | data hD _ hn leaves hu hg closed hJ => cases hA; cases hS; exact ⟨_, _, _, hD, hn, leaves, hu, hg, closed, hJ, rfl⟩
  | function h => subst hA; cases h
  | fieldsEnd | fieldsPi | fieldsCell => cases hS
  | _ => cases hA

/-! ### Members of data types

`Matches K J A S`: if everything inside of `A` is a leaf of `K` or in `J`, then `Within K` gives the relation that the meaning `S` has. -/

def Matches (K : Leaves) (J : Rel) (A : Term) : Sense → Prop
  | .type P => ∀ A', Covered K J (.type A A') → ∀ n a b, Within K (.term n A a b) ↔ P.sized n a b
  | .fields R => ∀ T', Covered K J (.fields A T') → ∀ n fs gs, Within K (.fields n A fs gs) ↔ R.sized n fs gs
  | .call R => FunType .total A → ∀ T', Covered K J (.total A T') → ∀ k k', Within K (.calls A k k') ↔ R k k'

open Typekernel.Interp (Plain)

/-- Programs are not compared. -/
theorem prog_all {T : Term} {R : CallRel} (h : Interp U l T (.call R)) (hp : FunType .prog T) : ∀ k k', R k k' := by
  generalize hS : Sense.call R = S at h
  induction h generalizing R with
  | step s _ ih => exact ih (hp.step s) hS
  | retProg => cases hS; exact fun _ _ => trivial
  | retTotal | all => cases hp
  | pi _ _ _ _ _ ihT =>
    cases hS
    cases hp with
    | pi hp => exact fun k k' a b R ha _ hR => ihT a R ha hR (hp.subst _) rfl _ _
  | _ => cases hS

section
variable {K : Leaves} {J : Rel}

theorem leaf_iff (closed : Contained K J) {A : Term} {P P' : Meaning} (u : ∀ P', K A P' → P' = P) (hK : K A P') {n : Nat} {a b : Term} :
    Within K (.term n A a b) ↔ P.sized n a b := by
  cases u _ hK
  exact ⟨closed.consistent hK, .leaf hK⟩

theorem matches_plain (closed : Contained K J) {A : Term} {P : Meaning} (u : ∀ P', K A P' → P' = P) (plain : Plain A) : Matches K J A (.type P) := by
  intro A' hc n a b
  cases hc with
  | leaf hK => exact leaf_iff closed u hK
  | data hJ => obtain ⟨d, D, ps, _, j, _⟩ := closed.data hJ; exact absurd j (plain.2.1 d ps)
  | nullable j => exact absurd j (plain.1 _ _)
  | function j _ hp | total j _ hp => exact absurd j (plain.2.2 _ _ hp)

theorem matches_function (closed : Contained K J) {T : Term} {e : Bool} {k : Nat} {R : CallRel} (hb : T.ending = some (e, k))
    (hR : Interp U l T (.call R)) (hm : Matches K J T (.call R)) (u : ∀ P', K T P' → P' = flat (funRel e R)) : Matches K J T (.type (flat (funRel e R))) := by
  intro A' hc n a b
  by_cases hl : ∃ P, K T P
  · obtain ⟨P, hP⟩ := hl; exact leaf_iff closed u hP
  have hn : K.None T := fun P hP => hl ⟨P, hP⟩
  have go {ε : Mode} (hT : FunType ε T) : Within K (.term n T a b) ↔ (flat (funRel e R)).sized n a b := by
    obtain ⟨_, _, _, hU⟩ := (hc.structural hn).of_function closed.toClosed (.refl _) hT
    obtain ⟨m, he⟩ := hT.ending
    rw [hb] at he
    cases he
    constructor
    · intro hw
      obtain ⟨rfl, ha, hb, calls⟩ := hw.of_function hn (.refl _) hT
      refine ⟨rfl, fun _ => ⟨ha, hb⟩, ?_⟩
      cases ε with
      | prog => exact prog_all hR hT _ _
      | total => exact (hm hT _ (hU rfl) _ _).mp (calls rfl)
    · rintro ⟨rfl, h, hr⟩
      cases ε with
      | prog => exact .function (.refl _) hT (h rfl).1 (h rfl).2
      | total => exact .total (.refl _) hT (h rfl).1 (h rfl).2 ((hm hT _ (hU rfl) _ _).mpr hr)
  cases hc with
  | leaf hK => exact absurd hK (hn _)
  | data hJ => obtain ⟨d, D, ps, _, j, _⟩ := closed.data hJ; exact absurd j (ending_not_data hb)
  | nullable j => exact absurd j (ending_not_nullable hb)
  | function j _ hp | total j _ hp => exact go (hp.join hb j)

theorem matches_step (closed : Contained K J) {A B : Term} (s : Par A B) {S : Sense} (h : Matches K J B S) : Matches K J A S := by
  cases S with
  | type P => exact fun A' hc n a b => ⟨fun hw => (h A' (hc.join closed.toClosed (.one s) (.refl _)) n a b).mp (hw.join closed.toClosed (.one s)),
      fun ha => ((h A' (hc.join closed.toClosed (.one s) (.refl _)) n a b).mpr ha).join closed.toClosed (Join.one s).symm⟩
  | call R =>
    exact fun ht T' hc k k' => ⟨fun hw => (h (ht.step s) T' (hc.joinTotal (.one s) (.refl _)) k k').mp (hw.joinCalls (.one s)),
      fun hk => ((h (ht.step s) T' (hc.joinTotal (.one s) (.refl _)) k k').mpr hk).joinCalls (Join.one s).symm⟩
  | fields R => exact fun T' hc n a b => ⟨fun hw => (h T' (hc.joinFields (.one s) (.refl _)) n a b).mp (hw.joinFields (.one s)),
      fun ha => ((h T' (hc.joinFields (.one s) (.refl _)) n a b).mpr ha).joinFields (Join.one s).symm⟩

theorem matches_nullable (closed : Contained K J) {A r : Term} {P : Meaning} (u : ∀ P', K (node .nullable A r) P' → P' = P.nullable)
    (h : Matches K J A (.type P)) : Matches K J (node .nullable A r) (.type P.nullable) := by
  intro A' hc n a b
  by_cases hl : ∃ P, K (node .nullable A r) P
  · obtain ⟨P', hP⟩ := hl
    exact leaf_iff closed u hP
  have hn : K.None (node .nullable A r) := fun P hP => hl ⟨P, hP⟩
  obtain ⟨_, _, _, hB⟩ := (hc.structural hn).of_nullable closed.toClosed (.refl _)
  have hA := h _ hB n a b
  constructor
  · intro hw
    exact (hw.of_nullable closed.toClosed hn (.refl _)).imp id hA.mp
  · rintro (⟨rfl, ha, hb⟩ | ha)
    · exact .nil (.refl _) ha hb
    · exact .some (.refl _) (hA.mpr ha)

theorem matches_ret (closed : Contained K J) {B r : Term} {P : Meaning} (h : Matches K J B (.type P)) :
    Matches K J (node (.ret .total) B r) (.call fun k k' => P (k done) (k' done)) := by
  intro _ T' hc k k'
  obtain ⟨_, _, _, hB⟩ := hc.of_totalEnd closed.toClosed (.refl _)
  constructor
  · intro hw
    obtain ⟨n, hk⟩ := hw.of_callsEnd closed.toClosed (.refl _)
    exact ⟨n, (h _ hB _ _ _).mp hk⟩
  · rintro ⟨n, hk⟩
    exact .callsEnd (.refl _) ((h _ hB _ _ _).mpr hk)

theorem matches_call (closed : Contained K J) (hu : ∀ A P P', K A P → K A P' → P = P') {π : Count} {A T : Term} {P : Meaning} {F : Term → CallRel → Prop}
    (u : ∀ P', K A P' → P' = P) (good : Good (.type P)) (hF : ∀ a, P a a → ∃ R, F a R) (hT : ∀ a R, P a a → F a R → Matches K J (T.inst a) (.call R)) :
    Matches K J (Term.pi π A T) (.call (piRel π P F)) := by
  intro ht T' hc k k'
  obtain ⟨_, _, U', hK, _, _, cT⟩ := hc.of_totalPi closed.toClosed (.refl _)
  cases u _ hK
  cases ht with | pi ht =>
  constructor
  · intro hw a b R ha hab hR
    exact (hT a R ha hR (ht.subst _) _ (cT a b hab) _ _).mp (hw.of_callsPi closed.toClosed hu (.refl _) hK a b hab)
  · intro hk
    refine .callsPi (.refl _) hK fun a b hab => ?_
    have ha := good.left hab
    obtain ⟨R, hR⟩ := hF a ha
    exact (hT a R ha hR (ht.subst _) _ (cT a b hab) _ _).mpr (hk a b R ha hab hR)

theorem matches_end (ε : Mode) (B r : Term) : Matches K J (node (.ret ε) B r) (.fields endRel) := by
  intro _ _ n fs gs
  constructor
  · exact fun hw => hw.of_end (.refl _)
  · rintro ⟨rfl, rfl, rfl⟩
    exact .fieldsEnd (.refl _)

theorem matches_pi (closed : Contained K J) {π : Count} {A T : Term} {P : Meaning} {F : Term → Meaning → Prop} (good : Good (.type P))
    (hF : ∀ a, P a a → ∃ R, F a R) (hA : Matches K J A (.type P)) (hT : ∀ a R, P a a → F a R → Matches K J (T.inst a) (.fields R)) :
    Matches K J (Term.pi π A T) (.fields (consRel π P F)) := by
  intro T' hc n fs gs
  obtain ⟨_, _, _, cA, cT⟩ := hc.of_pi closed.toClosed (.refl _)
  constructor
  · intro hw
    obtain ⟨i, m, a, b, rest, rest', rfl, rfl, rfl, ha, hr⟩ := hw.of_pi closed.toClosed (.refl _)
    have hP := (hA _ cA _ _ _).mp ha
    have haa := good.left ⟨_, hP⟩
    obtain ⟨R, hR⟩ := hF _ haa
    exact ⟨a, b, rest, rest', i, m, R, rfl, rfl, rfl, hP, hR, (hT _ R haa hR _ (cT _ _ _ (.inl ha)) _ _ _).mp hr⟩
  · rintro ⟨a, b, rest, rest', i, m, R, rfl, rfl, rfl, ha, hR, hr⟩
    have hw := (hA _ cA _ _ _).mpr ha
    exact .fieldsCons (.refl _) hw ((hT a R (good.left ⟨_, ha⟩) hR _ (cT _ _ _ (.inl hw)) _ _ _).mpr hr)

theorem matches_cell (closed : Contained K J) {A T : Term} {R : Meaning} (hT : ∀ a, Matches K J (T.inst a) (.fields R)) :
    Matches K J (Term.bind .cell A T) (.fields (cellRel R)) := by
  intro T' hc n fs gs
  obtain ⟨_, _, _, _, cT⟩ := hc.of_cell closed.toClosed (.refl _)
  constructor
  · intro hw
    obtain ⟨a, b, rest, rest', x, rfl, rfl, ha, hb, hr⟩ := hw.of_cell (.refl _)
    exact ⟨a, b, rest, rest', x, rfl, rfl, ha, hb, (hT _ _ (cT _ hole) _ _ _).mp hr⟩
  · rintro ⟨a, b, rest, rest', x, rfl, rfl, ha, hb, hr⟩
    exact .fieldsCell (.refl _) ha hb ((hT a _ (cT a hole) _ _ _).mpr hr)

include hU in
/-- The leaves that explain one data type give the same relation to every type inside, for each way to explain that type. -/
theorem matches_of (closed : Contained K J) (hu : ∀ A P P', K A P → K A P' → P = P') (u : ∀ A P, K A P → ∀ P', Interp U l A (.type P') → P' = P)
    (c : ∀ A P, K A P → ∀ K' J', Contained K' J' → (∀ A P P', K' A P → K' A P' → P = P') → (∀ A P, K' A P → Interp U l A (.type P)) → Matches K' J' A (.type P))
    {A : Term} {S : Sense} (h : Interp U l A S) : Matches K J A S := by
  induction h with
  | step s _ ih => exact matches_step closed s ih
  | base b => exact matches_plain closed (fun P' hK => (u _ _ hK _ (.base b)).symm) (.atom _)
  | falsum => exact matches_plain closed (fun P' hK => (u _ _ hK _ .falsum).symm) (.atom _)
  | sort h => exact matches_plain closed (fun P' hK => (u _ _ hK _ (.sort h)).symm) (.atom _)
  | eq a b h => exact matches_plain closed (fun P' hK => (u _ _ hK _ (.eq a b h)).symm) (.node rfl (by decide) (fun _ _ => rfl) _ _)
  | part y x h h' => exact matches_plain closed (fun P' hK => (u _ _ hK _ (.part y x h h')).symm) (.node rfl (by decide) (fun _ _ => rfl) _ _)
  | boxOf => exact matches_plain closed (fun P' hK => (u _ _ hK _ (.boxOf _ _)).symm) (.node rfl (by decide) (fun _ _ => rfl) _ _)
  | effect => exact matches_plain closed (fun P' hK => (u _ _ hK _ (.effect _ _)).symm) (.node rfl (by decide) (fun _ _ => rfl) _ _)
  | resumption => exact matches_plain closed (fun P' hK => (u _ _ hK _ (.resumption _ _)).symm) (.node rfl (by decide) (fun _ _ => rfl) _ _)
  | such h => exact matches_plain closed (fun P' hK => (u _ _ hK _ (.such h)).symm) (.such _ _)
  | nullable h ih => exact matches_nullable closed (fun P' hK => (u _ _ hK _ (.nullable h)).symm) ih
  | function hb h ih => exact matches_function closed hb h ih fun P' hK => (u _ _ hK _ (.function hb h)).symm
  | retProg | all => intro ht; cases ht
  | retTotal _ ih => exact matches_ret closed ih
  | pi hA hF _ _ _ ihT => exact matches_call closed hu (fun P' hK => (u _ _ hK _ hA).symm) (hA.good hU) hF ihT
  | fieldsEnd => exact matches_end _ _ _
  | fieldsPi hA hF _ _ _ ihA ihT => exact matches_pi closed (hA.good hU) hF ihA ihT
  | fieldsCell _ _ _ ihT => exact matches_cell closed ihT
  | @data d D ps K2 J2 hD hp hn leaves hu2 hg2 closed2 hJ ih =>
    intro A' hc n a b
    have hc2 : Covered K2 J2 (.type (dataType d ps) (dataType d ps)) := .data hJ
    refine ⟨fun hw => ?_, fun hw => ?_⟩
    · exact Within.transfer closed closed2 (fun A P P' hK hK' => (u A P hK P' (leaves A P' hK')).symm)
        (fun A P A' hK hc n a b ha => (c A P hK K2 J2 closed2 hu2 leaves A' hc n a b).mpr ha) (fun A P A' hK hc n a b ha => (ih A P hK A' hc n a b).mp ha) hw _ _ hc hc2
    · exact Within.transfer closed2 closed (fun A P P' hK hK' => u A P' hK' P (leaves A P hK))
        (fun A P A' hK hc n a b ha => (ih A P hK A' hc n a b).mpr ha) (fun A P A' hK hc n a b ha => (c A P hK K2 J2 closed2 hu2 leaves A' hc n a b).mp ha) hw _ _ hc2 hc
end

include hU

/-- A type has only one meaning, and `Within` agrees with it. -/
theorem settled {A : Term} {S : Sense} (h : Interp U l A S) : (∀ {S'}, Interp U l A S' → Sense.sameKind S S' → S = S') ∧
    ∀ K J, Contained K J → (∀ A P P', K A P → K A P' → P = P') → (∀ A P, K A P → Interp U l A (.type P)) → Matches K J A S := by
  have finish {A : Term} {P : Meaning} (u : ∀ {S'}, Interp U l A S' → Sense.sameKind (.type P) S' → .type P = S') (plain : Plain A) :
      (∀ {S'}, Interp U l A S' → Sense.sameKind (.type P) S' → .type P = S') ∧
        ∀ K J, Contained K J → (∀ A P P', K A P → K A P' → P = P') → (∀ A P, K A P → Interp U l A (.type P)) → Matches K J A (.type P) :=
    ⟨u, fun K J closed _ leaves => matches_plain closed (fun P' hK => by cases u (leaves _ _ hK) trivial; rfl) plain⟩
  induction h with
  | step s _ ih =>
    refine ⟨?_, fun K J closed hu leaves => matches_step closed s (ih.2 K J closed hu leaves)⟩
    intro S' h' k
    exact ih.1 (h'.forward hU s) k
  | base b =>
    refine finish ?_ (.atom _)
    intro S' h' k
    cases S' with
    | call | fields => cases k
    | type P => rcases h'.atom_inv with ⟨_, h, rfl⟩ | ⟨h, _⟩ | ⟨_, h, _⟩ <;> cases h; rfl
  | falsum =>
    refine finish ?_ (.atom _)
    intro S' h' k
    cases S' with
    | call | fields => cases k
    | type P =>
      rcases h'.atom_inv with ⟨_, h, _⟩ | ⟨_, rfl⟩ | ⟨_, h, _⟩
      · cases h
      · rfl
      · cases h
  | sort =>
    refine finish ?_ (.atom _)
    intro S' h' k
    cases S' with
    | call | fields => cases k
    | type P => rcases h'.atom_inv with ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨_, h, _, rfl⟩ <;> cases h; rfl
  | eq a b _ ih =>
    refine finish ?_ (.node rfl (by decide) (fun _ _ => rfl) _ _)
    intro S' h' k
    cases S' with
    | call | fields => cases k
    | type P => obtain ⟨Q, hQ, rfl⟩ := h'.eq_inv hU; cases ih.1 hQ trivial; rfl
  | part y x _ _ ih ih' =>
    refine finish ?_ (.node rfl (by decide) (fun _ _ => rfl) _ _)
    intro S' h' k
    cases S' with
    | call | fields => cases k
    | type P => obtain ⟨Q, Q', hQ, hQ', rfl⟩ := h'.part_inv hU; cases ih.1 hQ trivial; cases ih'.1 hQ' trivial; rfl
  | @nullable A r P _ ih =>
    have u : ∀ {S'}, Interp U l (node .nullable A r) S' → Sense.sameKind (.type P.nullable) S' → .type P.nullable = S' := by
      intro S' h' k
      cases S' with
      | call | fields => cases k
      | type P => obtain ⟨Q, hQ, rfl⟩ := h'.nullable_inv; cases ih.1 hQ trivial; rfl
    exact ⟨u, fun K J closed hu leaves => matches_nullable closed (fun P' hK => by cases u (leaves _ _ hK) trivial; rfl) (ih.2 K J closed hu leaves)⟩
  | such _ ih =>
    refine finish ?_ (.such _ _)
    intro S' h' k
    cases S' with
    | call | fields => cases k
    | type P => obtain ⟨Q, hQ, rfl⟩ := h'.such_inv; cases ih.1 hQ trivial; rfl
  | boxOf =>
    refine finish ?_ (.node rfl (by decide) (fun _ _ => rfl) _ _)
    intro S' h' k
    cases S' with
    | call | fields => cases k
    | type P => rw [h'.address_inv (.inl rfl)]
  | effect =>
    refine finish ?_ (.node rfl (by decide) (fun _ _ => rfl) _ _)
    intro S' h' k
    cases S' with
    | call | fields => cases k
    | type P => rw [h'.address_inv (.inr (.inl rfl))]
  | resumption =>
    refine finish ?_ (.node rfl (by decide) (fun _ _ => rfl) _ _)
    intro S' h' k
    cases S' with
    | call | fields => cases k
    | type P => rw [h'.address_inv (.inr (.inr rfl))]
  | @function T R b n hb hR ih =>
    have u : ∀ {S'}, Interp U l T S' → Sense.sameKind (.type (flat (funRel b R))) S' → .type (flat (funRel b R)) = S' := by
      intro S' h' k
      cases S' with
      | call | fields => cases k
      | type P => obtain ⟨R, hR, rfl⟩ := h'.function_inv hb; cases ih.1 hR trivial; rfl
    exact ⟨u, fun K J closed hu leaves => matches_function closed hb hR (ih.2 K J closed hu leaves) fun P' hK => by cases u (leaves _ _ hK) trivial; rfl⟩
  | retProg =>
    refine ⟨?_, fun _ _ _ _ _ ht => by cases ht⟩
    intro S' h' k
    cases S' with
    | type | fields => cases k
    | call R => rw [h'.retProg_inv]
  | retTotal _ ih =>
    refine ⟨?_, fun K J closed hu leaves => matches_ret closed (ih.2 K J closed hu leaves)⟩
    intro S' h' k
    cases S' with
    | type | fields => cases k
    | call R => obtain ⟨P, hP, rfl⟩ := h'.retTotal_inv; cases ih.1 hP trivial; rfl
  | all _ ih =>
    refine ⟨?_, fun _ _ _ _ _ ht => by cases ht⟩
    intro S' h' k
    cases S' with
    | type | fields => cases k
    | call R => obtain ⟨P, hP, rfl⟩ := h'.all_inv; cases ih.1 hP trivial; rfl
  | pi hA hF _ _ ihA ihT =>
    refine ⟨?_, fun K J closed hu leaves => matches_call closed hu (fun P' hK => by cases ihA.1 (leaves _ _ hK) trivial; rfl) (hA.good hU) hF
      fun a R ha hR => (ihT a R ha hR).2 K J closed hu leaves⟩
    intro S' h' k
    cases S' with
    | type | fields => cases k
    | call R =>
      obtain ⟨P, F', hA', hF', _, hT', rfl⟩ := h'.pi_inv
      cases ihA.1 hA' trivial
      rw [piRel_congr fun a ha R => ?_]
      constructor
      · intro hR
        obtain ⟨R0, hR0⟩ := hF' a ha
        cases (ihT a R ha hR).1 (hT' a R0 ha hR0) trivial
        exact hR0
      · intro hR
        obtain ⟨R0, hR0⟩ := hF a ha
        cases (ihT a R0 ha hR0).1 (hT' a R ha hR) trivial
        exact hR0
  | @data d D ps K1 J1 hD hp hn leaves1 hu1 hg1 closed1 hJ ih =>
    have known {A : Term} {S : Sense} (h : Interp U l A S) : Matches K1 J1 A S :=
      matches_of hU closed1 hu1 (fun A P hK P' h' => by cases (ih A P hK).1 h' trivial; rfl) (fun A P hK => (ih A P hK).2) h
    refine ⟨?_, fun K J closed hu leaves A' hc n a b => ?_⟩
    · intro S' h' k
      cases S' with
      | call | fields => cases k
      | type P =>
        have same := known h' _ (.data hJ)
        obtain ⟨_, K2, J2, _, _, _, _, _, _, _, rfl⟩ := data_form hp h'
        refine congrArg _ (Meaning.ext ?_)
        funext n a b
        exact propext (same n a b)
    · have hc1 : Covered K1 J1 (.type (dataType d ps) (dataType d ps)) := .data hJ
      refine ⟨fun hw => ?_, fun hw => ?_⟩
      · exact Within.transfer closed closed1 (fun A P P' hK hK' => by cases (ih A P' hK').1 (leaves A P hK) trivial; rfl)
          (fun A P A' hK hc n a b ha => (known (leaves A P hK) A' hc n a b).mpr ha)
          (fun A P A' hK hc n a b ha => ((ih A P hK).2 K J closed hu leaves A' hc n a b).mp ha) hw _ _ hc hc1
      · exact Within.transfer closed1 closed (fun A P P' hK hK' => by cases (ih A P hK).1 (leaves A P' hK') trivial; rfl)
          (fun A P A' hK hc n a b ha => ((ih A P hK).2 K J closed hu leaves A' hc n a b).mpr ha)
          (fun A P A' hK hc n a b ha => (known (leaves A P hK) A' hc n a b).mp ha) hw _ _ hc1 hc
  | fieldsEnd =>
    refine ⟨?_, fun _ _ _ _ _ => matches_end _ _ _⟩
    intro S' h' k
    cases S' with
    | type | call => cases k
    | fields R => rw [h'.fieldsEnd_inv]
  | fieldsPi hA hF _ _ _ ihA ihT =>
    have good := hA.good hU
    refine ⟨?_, fun K J closed hu leaves => matches_pi closed good hF (ihA.2 K J closed hu leaves) fun a R ha hR => (ihT a R ha hR).2 K J closed hu leaves⟩
    intro S' h' k
    cases S' with
    | type | call => cases k
    | fields R =>
      obtain ⟨P, F', hA', hF', _, _, hT', rfl⟩ := h'.fieldsPi_inv
      cases ihA.1 hA' trivial
      rw [consRel_congr fun a b hab R => ?_]
      have ha := good.left hab
      constructor
      · intro hR
        obtain ⟨R0, hR0⟩ := hF' a ha
        cases (ihT a R ha hR).1 (hT' a R0 ha hR0) trivial
        exact hR0
      · intro hR
        obtain ⟨R0, hR0⟩ := hF a ha
        cases (ihT a R0 ha hR0).1 (hT' a R ha hR) trivial
        exact hR0
  | fieldsCell _ _ _ ihT =>
    refine ⟨?_, fun K J closed hu leaves => matches_cell closed fun a => (ihT a).2 K J closed hu leaves⟩
    intro S' h' k
    cases S' with
    | type | call => cases k
    | fields R =>
      obtain ⟨_, R', _, hT', rfl⟩ := h'.fieldsCell_inv
      cases (ihT hole).1 (hT' hole) trivial
      rfl

/-- **A type has only one meaning.** -/
theorem unique {A : Term} {S : Sense} (h : Interp U l A S) {S' : Sense} (h' : Interp U l A S') (k : Sense.sameKind S S') : S = S' := (h.settled hU).1 h' k

theorem join {A B : Term} {S : Sense} (h : Interp U l A S) : Join A B → Interp U l B S := by
  have fwd : ∀ {A B : Term}, Steps A B → Interp U l A S → Interp U l B S := by
    intro A B s
    induction s with
    | refl => exact id
    | head step _ ih => exact fun h => ih (h.forward hU step)
  have bwd : ∀ {A B : Term}, Steps A B → Interp U l B S → Interp U l A S := by
    intro A B s
    induction s with
    | refl => exact id
    | head step _ ih => exact fun h => .step step (ih h)
  exact fun ⟨_, h1, h2⟩ => bwd h2 (fwd h1 h)

/-- A family of function types for the results, from types that are equal for equal arguments. -/
theorem family_of {P : Meaning} (good : Good (.type P)) {T T' : Term} (both : ∀ a b, P a b → ∃ R, Interp U l (T.inst a) (.call R) ∧ Interp U l (T'.inst b) (.call R)) :
    ∃ F : Term → CallRel → Prop, (∀ a, P a a → ∃ R, F a R) ∧ (∀ a b R, P a b → F a R → F b R) ∧ (∀ a R, P a a → F a R → Interp U l (T.inst a) (.call R)) ∧
      ∀ a R, P a a → F a R → Interp U l (T'.inst a) (.call R) := by
  refine ⟨fun a R => Interp U l (T.inst a) (.call R) ∧ Interp U l (T'.inst a) (.call R), fun a ha => both a a ha, ?_, fun _ _ _ h => h.1, fun _ _ _ h => h.2⟩
  rintro a b R hab ⟨h1, _⟩
  obtain ⟨R1, h3, h4⟩ := both a b hab
  cases h1.unique hU h3 trivial
  obtain ⟨R2, h5, h6⟩ := both b b (good.right hab)
  cases h4.unique hU h6 trivial
  exact ⟨h5, h6⟩

theorem field_family {P : Meaning} (good : Good (.type P)) {T T' : Term} (both : ∀ a b, P a b → ∃ R, Interp U l (T.inst a) (.fields R) ∧ Interp U l (T'.inst b) (.fields R)) :
    ∃ F : Term → Meaning → Prop, (∀ a, P a a → ∃ R, F a R) ∧ (∀ a R R', F a R → F a R' → R = R') ∧ (∀ a b R, P a b → F a R → F b R) ∧
      (∀ a R, P a a → F a R → Interp U l (T.inst a) (.fields R)) ∧ ∀ a R, P a a → F a R → Interp U l (T'.inst a) (.fields R) := by
  refine ⟨fun a R => Interp U l (T.inst a) (.fields R) ∧ Interp U l (T'.inst a) (.fields R), fun a ha => both a a ha,
    fun a R R' h h' => by cases h.1.unique hU h'.1 trivial; rfl, ?_, fun _ _ _ h => h.1, fun _ _ _ h => h.2⟩
  rintro a b R hab ⟨h1, _⟩
  obtain ⟨R1, h3, h4⟩ := both a b hab
  cases h1.unique hU h3 trivial
  obtain ⟨R2, h5, h6⟩ := both b b (good.right hab)
  cases h4.unique hU h6 trivial
  exact ⟨h5, h6⟩

/-- If everything inside of two types is explained and equal, the types have the same meaning. -/
theorem of_covered {K : Leaves} {J : Rel} (closed : Contained K J) (hu : ∀ A P P', K A P → K A P' → P = P') (hg : ∀ A P, K A P → Graded P)
    (leaves : ∀ A P, K A P → Interp U l A (.type P)) {g : Covering} (h : Covered K J g) :
    match g with
    | .type A A' => ∃ P, Interp U l A (.type P) ∧ Interp U l A' (.type P)
    | .fields T T' => ∃ R, Interp U l T (.fields R) ∧ Interp U l T' (.fields R)
    | .calls T T' | .total T T' => ∃ R, Interp U l T (.call R) ∧ Interp U l T' (.call R) := by
  induction h with
  | leaf hK hK' => exact ⟨_, leaves _ _ hK, leaves _ _ hK'⟩
  | data hJ =>
    obtain ⟨d, D, ps, ps', j, j', hp, hp', hD, hn, hn', _⟩ := closed.data hJ
    have h1 := closed.join hJ j j'
    have h2 := closed.symm h1
    have left := closed.left h1
    have right := closed.left h2
    have same : dataMeaning K (dataType d ps) = dataMeaning K (dataType d ps') := by
      refine Meaning.ext ?_
      funext n a b
      exact propext ⟨fun h => (h.swap closed hu hg _ (.data h1)).swap closed hu hg _ (.data right), fun h => (h.swap closed hu hg _ (.data h2)).swap closed hu hg _ (.data left)⟩
    refine ⟨_, (Interp.data hD hp hn leaves hu hg closed left).join hU j.symm, ?_⟩
    rw [same]
    exact (Interp.data hD hp' hn' leaves hu hg closed right).join hU j'.symm
  | nullable j j' _ ih => obtain ⟨P, hP, hP'⟩ := ih; exact ⟨_, (Interp.nullable hP).join hU j.symm, (Interp.nullable hP').join hU j'.symm⟩
  | function j j' hp hp' _ ih | total j j' hp hp' _ ih =>
    obtain ⟨R, hR, hR'⟩ := ih
    obtain ⟨n, he⟩ := hp.ending
    obtain ⟨n', he'⟩ := hp'.ending
    exact ⟨_, (Interp.function he hR).join hU j.symm, (Interp.function he' hR').join hU j'.symm⟩
  | callsEnd j j' _ ih => obtain ⟨P, hP, hP'⟩ := ih; exact ⟨_, (Interp.retProg hP).join hU j.symm, (Interp.retProg hP').join hU j'.symm⟩
  | totalEnd j j' _ ih => obtain ⟨P, hP, hP'⟩ := ih; exact ⟨_, (Interp.retTotal hP).join hU j.symm, (Interp.retTotal hP').join hU j'.symm⟩
  | @callsPi T T' π A A' V V' j j' hA _ ihA ihU =>
    obtain ⟨P, hP, hP'⟩ := ihA
    have both (a b : Term) : P a b → ∃ R, Interp U l (V.inst a) (.call R) ∧ Interp U l (V'.inst b) (.call R) := fun ⟨n, hab⟩ =>
      ihU n a b (.inl (((hP.settled hU).2 K J closed hu leaves _ hA n a b).mpr hab))
    obtain ⟨F, h1, h2, h3, h4⟩ := family_of hU (hP.good hU) both
    exact ⟨_, (Interp.pi hP h1 h2 h3).join hU j.symm, (Interp.pi hP' h1 h2 h4).join hU j'.symm⟩
  | @totalPi T T' π A A' V V' P j j' hK hK' _ ihU =>
    have hP := leaves _ _ hK
    obtain ⟨F, h1, h2, h3, h4⟩ := family_of hU (hP.good hU) ihU
    exact ⟨_, (Interp.pi hP h1 h2 h3).join hU j.symm, (Interp.pi (leaves _ _ hK') h1 h2 h4).join hU j'.symm⟩
  | fieldsEnd j j' => exact ⟨_, (Interp.fieldsEnd _ _ _).join hU j.symm, (Interp.fieldsEnd _ _ _).join hU j'.symm⟩
  | @fieldsPi T T' π A A' V V' j j' hA _ ihA ihU =>
    obtain ⟨P, hP, hP'⟩ := ihA
    have both (a b : Term) : P a b → ∃ R, Interp U l (V.inst a) (.fields R) ∧ Interp U l (V'.inst b) (.fields R) := fun ⟨n, hab⟩ =>
      ihU n a b (.inl (((hP.settled hU).2 K J closed hu leaves _ hA n a b).mpr hab))
    obtain ⟨F, h1, one, h2, h3, h4⟩ := field_family hU (hP.good hU) both
    exact ⟨_, (Interp.fieldsPi hP h1 one h2 h3).join hU j.symm, (Interp.fieldsPi hP' h1 one h2 h4).join hU j'.symm⟩
  | fieldsCell j j' hV hV' _ _ ihA ih =>
    obtain ⟨P, hP, hP'⟩ := ihA
    obtain ⟨R, hR, hR'⟩ := ih
    exact ⟨_, (Interp.fieldsCell hP fun a => hR.join hU (hV a).symm).join hU j.symm, (Interp.fieldsCell hP' fun a => hR'.join hU (hV' a).symm).join hU j'.symm⟩

/-- Two values of a data type are equal if they have the same constructor and equal fields. -/
theorem data_inv {d : Nat} {ps : Term} (hp : IsArgs ps) {P : Meaning} (h : Interp U l (dataType d ps) (.type P)) :
    ∃ (D : Data) (R : Nat → Meaning), Decls.data d = some D ∧ D.ty.pis = ps.argCount ∧
      (∀ c C, D.ctors[c]? = some C → Interp U l (C.fieldsFor ps) (.fields (R c))) ∧
      ∀ n a b, P.sized n a b ↔ ∃ (c : Nat) (C : Ctor) (qs qs' fs gs : Term) (m : Nat), n = m + 1 ∧ D.ctors[c]? = some C ∧ IsArgs qs ∧ IsArgs qs' ∧
        qs.argCount = ps.argCount ∧ qs'.argCount = ps.argCount ∧ Join a (app (atom (.ctor d c C.cells)) (append qs fs)) ∧
        Join b (app (atom (.ctor d c C.cells)) (append qs' gs)) ∧ (R c).sized m fs gs := by
  generalize hA : dataType d ps = E at h
  generalize hS : Sense.type P = S at h
  induction h generalizing ps P with
  | step s _ ih =>
    subst hA
    cases s with
    | @node _ _ _ _ qs hf hs =>
      cases hf
      have hq := Par.isArgs hp hs
      have count := hs.argCount hp
      obtain ⟨D, R, hD, hn, hR, mem⟩ := ih hq rfl hS
      have j : Join ps qs := .one hs
      refine ⟨D, R, hD, hn.trans count, fun c C hC => (hR c C hC).join hU (j.symm.fieldsFor hq hp C), ?_⟩
      rwa [count] at mem
  | @data d' D ps' K J hD _ hn leaves hu hg closed hJ ih =>
    cases hS
    obtain ⟨rfl, rfl⟩ : d' = d ∧ ps' = ps := by cases hA; exact ⟨rfl, rfl⟩
    rcases K.known (dataType d' ps') with ⟨Q, hQ⟩ | none
    · -- A leaf is explained somewhere else.
      obtain ⟨D', R, hD', hn', hR, mem⟩ := ih _ Q hQ hp rfl rfl
      exact ⟨D', R, hD', hn', hR, fun n a b => (leaf_iff closed (fun Q' h => hu _ _ _ h hQ) hQ).trans (mem n a b)⟩
    obtain ⟨_, _, _, _, _, inside⟩ := closed.toClosed.fields hJ (.refl _) hp hD
    have all : ∀ c : Nat, ∃ R : Meaning, ∀ C : Ctor, D.ctors[c]? = some C → Interp U l (C.fieldsFor ps') (.fields R) := by
      intro c
      cases hC : D.ctors[c]? with
      | none => exact ⟨endRel, fun C h => by cases h⟩
      | some C => obtain ⟨R, hR, _⟩ := of_covered hU closed hu hg leaves (inside c C hC); exact ⟨R, fun C' h => by cases h; exact hR⟩
    obtain ⟨R, hR⟩ := Classical.axiomOfChoice all
    refine ⟨D, R, hD, hn, hR, fun n a b => ⟨fun hw => ?_, ?_⟩⟩
    · obtain ⟨c, C, qs, qs', fs, gs, m, e, hC, h1, h2, h3, h4, ha, hb, hf⟩ := Within.of_data hw none (.refl _) hp hD
      exact ⟨c, C, qs, qs', fs, gs, m, e, hC, h1, h2, h3, h4, ha, hb, (((hR c C hC).settled hU).2 K J closed hu leaves _ (inside c C hC) m fs gs).mp hf⟩
    · rintro ⟨c, C, qs, qs', fs, gs, m, rfl, hC, h1, h2, h3, h4, ha, hb, hf⟩
      exact .data (.refl _) hp hD hC h1 h2 h3 h4 ha hb ((((hR c C hC).settled hU).2 K J closed hu leaves _ (inside c C hC) m fs gs).mpr hf)
  | function h => subst hA; cases h
  | fieldsEnd | fieldsPi | fieldsCell => cases hS
  | _ => cases hA

/-! ### Both ways to explain a type agree

These two theorems are what `Contained` needs for leaves that are types with a meaning. -/

/-- If a type has a meaning, then what its parts explain agrees with it. -/
theorem consistent {K : Leaves} (leaves : ∀ A P, K A P → Interp U l A (.type P)) {g : Claimed} (hw : Within K g) :
    match g with
    | .term n A a b => ∀ P, Interp U l A (.type P) → P.sized n a b
    | .fields n T fs gs => ∀ R, Interp U l T (.fields R) → R.sized n fs gs
    | .calls T k k' => ∀ R, Interp U l T (.call R) → R k k' := by
  induction hw with
  | leaf hK ha => intro P hP; cases (leaves _ _ hK).unique hU hP trivial; exact ha
  | nil j ha hb => intro P hP; obtain ⟨Q, _, rfl⟩ := (hP.join hU j).nullable_inv; exact .inl ⟨rfl, ha, hb⟩
  | some j _ ih => intro P hP; obtain ⟨Q, hQ, rfl⟩ := (hP.join hU j).nullable_inv; exact .inr (ih Q hQ)
  | data j hp hD hC h1 h2 h3 h4 ha hb _ ih =>
    intro P hP
    obtain ⟨D', R, hD', _, hR, mem⟩ := (hP.join hU j).data_inv hU hp
    rw [hD] at hD'
    cases hD'
    exact (mem _ _ _).mpr ⟨_, _, _, _, _, _, _, rfl, hC, h1, h2, h3, h4, ha, hb, ih _ (hR _ _ hC)⟩
  | function j hp ha hb =>
    intro P hP
    obtain ⟨n, he⟩ := hp.ending
    obtain ⟨R, hR, rfl⟩ := (hP.join hU j).function_inv he
    exact ⟨rfl, fun _ => ⟨ha, hb⟩, prog_all hR hp _ _⟩
  | total j hp ha hb _ ih =>
    intro P hP
    obtain ⟨n, he⟩ := hp.ending
    obtain ⟨R, hR, rfl⟩ := (hP.join hU j).function_inv he
    exact ⟨rfl, fun _ => ⟨ha, hb⟩, ih R hR⟩
  | callsEnd j _ ih => intro R hR; obtain ⟨P, hP, rfl⟩ := (hR.join hU j).retTotal_inv; exact ⟨_, ih P hP⟩
  | callsPi j hK _ ih =>
    intro R hR
    obtain ⟨P, F, hP, _, _, hT, rfl⟩ := (hR.join hU j).pi_inv
    cases (leaves _ _ hK).unique hU hP trivial
    exact fun a b R ha hab hR => ih a b hab R (hT a R ha hR)
  | fieldsEnd j => intro R hR; cases (hR.join hU j).fieldsEnd_inv; exact ⟨rfl, rfl, rfl⟩
  | @fieldsCons T π A V n m a b rest rest' j _ _ iha ihr =>
    intro R hR
    obtain ⟨P, F, hP, hF, _, _, hT, rfl⟩ := (hR.join hU j).fieldsPi_inv
    have ha := iha P hP
    have haa := (hP.good hU).left ⟨_, ha⟩
    obtain ⟨R, hR⟩ := hF a haa
    exact ⟨a, b, rest, rest', n, m, R, rfl, rfl, rfl, ha, hR, ihr R (hT a R haa hR)⟩
  | @fieldsCell T A V a b m rest rest' x j ha hb _ ih =>
    intro R hR
    obtain ⟨P, R', _, hT, rfl⟩ := (hR.join hU j).fieldsCell_inv
    exact ⟨a, b, rest, rest', x, rfl, rfl, ha, hb, ih R' (hT a)⟩

/-- `Moves K J A S`: what `S` relates is explained at every type that is equal to `A` by structure. -/
def Moves (K : Leaves) (J : Rel) (A : Term) : Sense → Prop
  | .type P => ∀ A', Covered K J (.type A A') → ∀ n a b, P.sized n a b → Within K (.term n A' b a)
  | .fields R => ∀ T', Covered K J (.fields A T') → ∀ n fs gs, R.sized n fs gs → Within K (.fields n T' gs fs)
  | .call R => FunType .total A → ∀ T', Covered K J (.total A T') → ∀ k k', R k k' → Within K (.calls T' k' k)

theorem moves {J : Rel} (c : Closed (fun A P => Interp U l A (.type P)) J) {A : Term} {S : Sense} (h : Interp U l A S) :
    Moves (fun A P => Interp U l A (.type P)) J A S := by
  let K : Leaves := fun A P => Interp U l A (.type P)
  have fromLeaf {A A' : Term} {P Q : Meaning} (hP : Interp U l A (.type P)) (hQ : Interp U l A (.type Q)) (hQ' : Interp U l A' (.type Q)) {n : Nat} {a b : Term}
      (hab : P.sized n a b) : Within K (.term n A' b a) := by
    cases hP.unique hU hQ trivial
    exact .leaf hQ' ((hP.exact hU).symm hab)
  have plain {A : Term} {P : Meaning} (hP : Interp U l A (.type P)) (p : Plain A) : Moves K J A (.type P) := by
    intro A' hc n a b hab
    cases hc with
    | leaf hK hK' => exact fromLeaf hP hK hK' hab
    | data hJ => obtain ⟨d, D, ps, _, j, _⟩ := c.data hJ; exact absurd j (p.2.1 d ps)
    | nullable j => exact absurd j (p.1 _ _)
    | function j _ hp | total j _ hp => exact absurd j (p.2.2 _ _ hp)
  induction h with
  | @step A B S s h ih =>
    cases S with
    | type P => exact fun A' hc => ih A' (hc.join c (.one s) (.refl _))
    | call R => exact fun ht T' hc => ih (ht.step s) T' (hc.joinTotal (.one s) (.refl _))
    | fields R => exact fun T' hc => ih T' (hc.joinFields (.one s) (.refl _))
  | base b => exact plain (.base b) (.atom _)
  | falsum => exact plain .falsum (.atom _)
  | sort h => exact plain (.sort h) (.atom _)
  | eq a b h => exact plain (.eq a b h) (.node rfl (by decide) (fun _ _ => rfl) _ _)
  | part y x h h' => exact plain (.part y x h h') (.node rfl (by decide) (fun _ _ => rfl) _ _)
  | boxOf => exact plain (.boxOf _ _) (.node rfl (by decide) (fun _ _ => rfl) _ _)
  | effect => exact plain (.effect _ _) (.node rfl (by decide) (fun _ _ => rfl) _ _)
  | resumption => exact plain (.resumption _ _) (.node rfl (by decide) (fun _ _ => rfl) _ _)
  | such h => exact plain (.such h) (.such _ _)
  | @nullable A r P h ih =>
    intro A' hc n a b hab
    rcases hc.leaf_or with ⟨Q, hQ, hQ'⟩ | hc
    · exact fromLeaf (.nullable h) hQ hQ' hab
    obtain ⟨_, _, j', hB⟩ := hc.of_nullable c (.refl _)
    rcases hab with ⟨rfl, ha, hb⟩ | hab
    · exact .nil j' hb ha
    · exact .some j' (ih _ hB _ _ _ hab)
  | @function T R b m he hR ih =>
    intro A' hc n x y hab
    rcases hc.leaf_or with ⟨Q, hQ, hQ'⟩ | hc
    · exact fromLeaf (.function he hR) hQ hQ' hab
    have go {ε : Mode} (hT : FunType ε T) : Within K (.term n A' y x) := by
      obtain ⟨_, j', hp', hU⟩ := hc.of_function c (.refl _) hT
      obtain ⟨m, he'⟩ := hT.ending
      rw [he] at he'
      cases he'
      obtain ⟨rfl, hf, hr⟩ := hab
      cases ε with
      | prog => exact .function j' hp' (hf rfl).2 (hf rfl).1
      | total => exact .total j' hp' (hf rfl).2 (hf rfl).1 (ih hT _ (hU rfl) _ _ hr)
    cases hc with
    | data hJ => obtain ⟨d, D, ps, _, j, _⟩ := c.data hJ; exact absurd j (ending_not_data he)
    | nullable j => exact absurd j (ending_not_nullable he)
    | function j _ hp | total j _ hp => exact go (hp.join he j)
  | retProg | all => intro ht; cases ht
  | retTotal _ ih =>
    intro _ T' hc k k' ⟨n, hk⟩
    obtain ⟨_, _, j', hB⟩ := hc.of_totalEnd c (.refl _)
    exact .callsEnd j' (ih _ hB _ _ _ hk)
  | @pi π A T P F hA hF moves _ _ ihT =>
    intro ht T' hc k k' hk
    cases ht with | pi ht =>
    obtain ⟨Q, _, _, hQ, hQ', j', hU'⟩ := hc.of_totalPi c (.refl _)
    cases hA.unique hU hQ trivial
    have good := hA.good hU
    refine .callsPi j' hQ' fun a b hab => ?_
    have hba := good.1 _ _ hab
    have hbb := good.left hba
    obtain ⟨R, hR⟩ := hF b hbb
    exact ihT b R hbb hR (ht.subst _) _ (hU' b a hba) _ _ (hk b a R hbb hba hR)
  | fieldsEnd => intro T' hc n fs gs ⟨e, e1, e2⟩; subst e e1 e2; obtain ⟨_, _, j'⟩ := hc.of_end (.refl _); exact .fieldsEnd j'
  | @fieldsPi π A T P F hA hF _ _ _ ihA ihT =>
    rintro T' hc n _ _ ⟨a, b, m, m', i, j, R, rfl, rfl, rfl, hab, hR, hr⟩
    obtain ⟨_, _, j', hA', hT'⟩ := hc.of_pi c (.refl _)
    exact .fieldsCons j' (ihA _ hA' _ _ _ hab) (ihT a R ((hA.good hU).left ⟨_, hab⟩) hR _ (hT' _ _ _ (.inl (.leaf hA hab))) _ _ _ hr)
  | @fieldsCell A T P R _ _ _ ihT =>
    rintro T' hc n _ _ ⟨a, b, m, m', x, rfl, rfl, ha, hb, hr⟩
    obtain ⟨_, _, j', _, hT'⟩ := hc.of_cell c (.refl _)
    exact .fieldsCell j' hb ha (ihT a _ (hT' _ _) _ _ _ hr)
  | @data d D ps K2 J2 hD hp hn leaves hu2 hg2 closed2 hJ2 ih =>
    -- What `K2` explains is explained here, in the other order and at the other type.
    have go {g : Claimed} (hw : Within K2 g) :
        match g with
        | .term n A a b => ∀ A', Covered K J (.type A A') → Within K (.term n A' b a)
        | .fields n T fs gs => ∀ T', Covered K J (.fields T T') → Within K (.fields n T' gs fs)
        | .calls T k k' => ∀ T', Covered K J (.total T T') → Within K (.calls T' k' k) := by
      have known {n : Nat} {A A' a b : Term} (hw : Within K2 (.term n A a b)) (hc : Covered K J (.type A A'))
          (go : Structural K J A A' → Within K (.term n A' b a)) : Within K (.term n A' b a) := by
        rcases hc.leaf_or with ⟨Q, hQ, hQ'⟩ | hc
        · exact .leaf hQ' ((hQ.exact hU).symm (consistent hU leaves hw Q hQ))
        · exact go hc
      induction hw with
      | leaf hK ha => exact fun A' hc => ih _ _ hK A' hc _ _ _ ha
      | nil j ha hb =>
        exact fun A' hc => known (.nil j ha hb) hc fun hc => by obtain ⟨_, _, j', _⟩ := hc.of_nullable c j; exact .nil j' hb ha
      | some j hw ih =>
        exact fun A' hc => known (.some j hw) hc fun hc => by obtain ⟨_, _, j', hB⟩ := hc.of_nullable c j; exact .some j' (ih _ hB)
      | data j hp hD hC h1 h2 h3 h4 ha hb hf ih =>
        refine fun A' hc => known (.data j hp hD hC h1 h2 h3 h4 ha hb hf) hc fun hc => ?_
        obtain ⟨ps', j', hp', count, fields⟩ := hc.of_data c j hp hD
        exact .data j' hp' hD hC h2 h1 (h4.trans count.symm) (h3.trans count.symm) hb ha (ih _ (fields _ _ hC))
      | function j hp ha hb =>
        exact fun A' hc => known (.function j hp ha hb) hc fun hc => by obtain ⟨_, j', hp', _⟩ := hc.of_function c j hp; exact .function j' hp' hb ha
      | total j hp ha hb hf ih =>
        exact fun A' hc => known (.total j hp ha hb hf) hc fun hc => by
          obtain ⟨_, j', hp', hU⟩ := hc.of_function c j hp; exact .total j' hp' hb ha (ih _ (hU rfl))
      | callsEnd j _ ih => intro T' hc; obtain ⟨_, _, j', hB⟩ := hc.of_totalEnd c j; exact .callsEnd j' (ih _ hB)
      | callsPi j hK _ ih =>
        intro T' hc
        obtain ⟨P, _, _, hP, hP', j', hU'⟩ := hc.of_totalPi c j
        cases (leaves _ _ hK).unique hU hP trivial
        have good := hP.good hU
        exact .callsPi j' hP' fun a b hab => ih b a (good.1 _ _ hab) _ (hU' b a (good.1 _ _ hab))
      | fieldsEnd j => intro T' hc; obtain ⟨_, _, j'⟩ := hc.of_end j; exact .fieldsEnd j'
      | fieldsCons j ha _ iha ihr =>
        intro T' hc
        obtain ⟨_, _, j', hA, hU⟩ := hc.of_pi c j
        have hb := iha _ hA
        exact .fieldsCons j' hb (ihr _ (hU _ _ _ (.inr hb)))
      | fieldsCell j ha hb _ ihr =>
        intro T' hc
        obtain ⟨_, _, j', _, hU⟩ := hc.of_cell c j
        exact .fieldsCell j' hb ha (ihr _ (hU _ _))
    exact fun A' hc n a b hab => go hab A' hc

end Interp

end Typekernel.Core
