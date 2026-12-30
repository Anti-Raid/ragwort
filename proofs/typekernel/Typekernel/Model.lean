import Typekernel.Real

/-!
# What types mean

A type means a set of terms. For example, `Int` means the terms that evaluate to an integer, and `(a = b)` means all terms if `a` and `b`
have a common result, and no terms otherwise. `False` means no terms. A meaning also says which values of the machine stand for a term.

`Interp U l A S` gives the type `A` the meaning `S`, for types of level `l`. `U` holds the meanings of the sorts below `l`, so the
definition goes up level by level.

The main facts are that a type has only one meaning (`Interp.unique`), and that evaluation does not change it (`Interp.forward`).

A data type can contain itself, so its meaning is built from finished pieces (`Within`). `Interp.data_inv` gives back the simple view: a
value is a constructor with right fields.
`Consistent.lean` then shows that each rule respects the meanings.
-/

namespace Typekernel

open Term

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
  mem : (Term → Term) → Prop
  real : Stage → (Term → Term) → Comp → Prop

instance : CoeFun CallMeaning fun _ => (Term → Term) → Prop := ⟨CallMeaning.mem⟩

/-- The meaning of the fields of a constructor is about lists of arguments, and about the parts of a value. -/
@[ext] structure FieldMeaning where
  mem : Term → Prop
  real : Stage → Term → List Value → Prop

instance : CoeFun FieldMeaning fun _ => Term → Prop := ⟨FieldMeaning.mem⟩

inductive Sense where
  | type (P : Meaning)
  | call (R : CallMeaning)
  | fields (R : FieldMeaning)

/-! ## Arguments of data types -/

/-- Adds the value of the innermost variable. -/
def cons (a : Term) (σ : Nat → Term) : Nat → Term
  | 0 => a
  | i + 1 => σ i

/-- Replaces the parameters of a data type with these arguments. -/
def argsSubst : Term → (Nat → Term) → Nat → Term
  | node (.arg _) a rest, σ => argsSubst rest (cons a σ)
  | _, σ => σ

/-- A function type without its first `n` parameters. -/
def peel : Nat → Term → Term
  | n + 1, Term.bind _ _ T => peel n T
  | _, T => T

/-- The type `T` of a constructor in which the mutable parameters are marked. -/
def markCells : List Bool → Term → Term
  | true :: cells, Term.bind (.pi _) A T => .bind .cell A (markCells cells T)
  | false :: cells, Term.bind (.pi π) A T => Term.pi π A (markCells cells T)
  | _, T => T

/-- The types of the fields of a constructor, for a data type with the parameters `ps`. -/
def Ctor.fieldsFor (C : Ctor) (ps : Term) : Term := (peel ps.argCount (markCells C.cells C.ty)).subst (argsSubst ps var)

/-- `Splits ps as fs`: `as` is the parameters `ps`, up to evaluation, and then the fields `fs`. -/
inductive Splits : Term → Term → Term → Prop where
  | done (fs) : Splits done fs fs
  | arg {p q ps as fs π} : Join p q → Splits ps as fs → Splits (arg π p ps) (arg π q as) fs

theorem Par.args_inv {ps ps' : Term} (h : IsArgs ps) (s : Par ps ps') :
    (ps = done ∧ ps' = done) ∨ ∃ π a rest a' rest', ps = arg π a rest ∧ ps' = arg π a' rest' ∧ IsArgs rest ∧ Par a a' ∧ Par rest rest' := by
  cases h with
  | done => cases s; exact .inl ⟨rfl, rfl⟩
  | arg h =>
    obtain ⟨_, _, rfl, ha, hr⟩ := Par.node_inv rfl s
    exact .inr ⟨_, _, _, _, _, rfl, rfl, h, ha, hr⟩

theorem Par.argsSubst {ps : Term} (h : IsArgs ps) : ∀ {ps'} {σ τ : Nat → Term}, Par ps ps' → (∀ i, Par (σ i) (τ i)) →
    ∀ i, Par (argsSubst ps σ i) (argsSubst ps' τ i) := by
  induction h with
  | done => intro ps' σ τ s hs; cases s; exact hs
  | arg _ ih =>
    intro ps' σ τ s hs
    obtain ⟨a', rest', rfl, ha, hr⟩ := Par.node_inv rfl s
    refine ih (σ := cons _ σ) (τ := cons a' τ) hr fun i => ?_
    cases i with
    | zero => exact ha
    | succ i => exact hs i

theorem Par.argCount {ps ps' : Term} (h : IsArgs ps) (s : Par ps ps') : ps'.argCount = ps.argCount := by
  induction h generalizing ps' with
  | done => cases s; rfl
  | arg _ ih =>
    obtain ⟨_, _, rfl, _, hr⟩ := Par.node_inv rfl s
    exact congrArg (· + 1) (ih hr)

theorem Par.fieldsFor {ps ps' : Term} (h : IsArgs ps) (s : Par ps ps') (C : Ctor) : Par (C.fieldsFor ps) (C.fieldsFor ps') := by
  unfold Ctor.fieldsFor
  rw [s.argCount h]
  exact (Par.refl _).subst (Par.argsSubst h s fun _ => .refl _)

theorem Splits.par {ps ps' as fs : Term} (hp : IsArgs ps) (s : Par ps ps') : Splits ps as fs ↔ Splits ps' as fs := by
  induction hp generalizing ps' as with
  | done => cases s; exact Iff.rfl
  | arg _ ih =>
    obtain ⟨_, _, rfl, ha, hr⟩ := Par.node_inv rfl s
    constructor <;> intro h <;> cases h with
    | arg j h => first | exact .arg ((Join.one ha).symm.trans j) ((ih hr).mp h) | exact .arg ((Join.one ha).trans j) ((ih hr).mpr h)

theorem Splits.steps {ps as as' fs : Term} (h : Splits ps as fs) (s : Steps as as') : ∃ fs', Splits ps as' fs' ∧ Steps fs fs' := by
  induction h generalizing as' with
  | done fs => exact ⟨as', .done _, s⟩
  | arg j _ ih =>
    obtain ⟨_, _, rfl, ha, hr⟩ := Steps.node_inv rfl s
    obtain ⟨fs', h, hs⟩ := ih hr
    exact ⟨fs', .arg (j.trans ⟨_, ha, .refl _⟩) h, hs⟩

theorem Splits.join {ps as fs : Term} (h : Splits ps as fs) : Join (append ps fs) as := by
  induction h with
  | done => exact .refl _
  | arg j _ ih => exact j.node ih

theorem Splits.of_append {ps : Term} (h : IsArgs ps) (fs : Term) : Splits ps (Typekernel.append ps fs) fs := by
  induction h with
  | done => exact .done _
  | arg _ ih => exact .arg (.refl _) ih

theorem data_steps {d : Nat} {ps T : Term} (h : Steps (dataType d ps) T) : ∃ ps', T = dataType d ps' ∧ Steps ps ps' := by
  generalize hA : dataType d ps = A at h
  induction h generalizing ps with
  | refl => exact ⟨ps, hA.symm, .refl _⟩
  | head s _ ih =>
    subst hA
    cases s with
    | node hf hp =>
      cases hf
      obtain ⟨ps', h1, h2⟩ := ih rfl
      exact ⟨ps', h1, .head hp h2⟩

theorem Steps.isArgs {as as' : Term} (h : IsArgs as) (s : Steps as as') : IsArgs as' := by
  induction s with
  | refl => exact h
  | head step _ ih => exact ih (Par.isArgs h step)

theorem Steps.argCount {as as' : Term} (h : IsArgs as) (s : Steps as as') : as'.argCount = as.argCount := by
  induction s with
  | refl => rfl
  | head step _ ih => exact (ih (Par.isArgs h step)).trans (step.argCount h)

theorem Steps.fieldsFor {ps ps' : Term} (h : IsArgs ps) (s : Steps ps ps') (C : Ctor) : Steps (C.fieldsFor ps) (C.fieldsFor ps') := by
  induction s with
  | refl => exact .refl _
  | head step _ ih => exact .head (step.fieldsFor h C) (ih (Par.isArgs h step))

theorem Join.argCount {ps qs : Term} (hp : IsArgs ps) (hq : IsArgs qs) : Join ps qs → qs.argCount = ps.argCount :=
  fun ⟨_, h1, h2⟩ => (h2.argCount hq).symm.trans (h1.argCount hp)

theorem Join.fieldsFor {ps qs : Term} (hp : IsArgs ps) (hq : IsArgs qs) (C : Ctor) : Join ps qs → Join (C.fieldsFor ps) (C.fieldsFor qs) :=
  fun ⟨_, h1, h2⟩ => ⟨_, h1.fieldsFor hp C, h2.fieldsFor hq C⟩

theorem Join.data_inv {d e : Nat} {ps qs : Term} : Join (dataType d ps) (dataType e qs) → d = e ∧ Join ps qs := by
  rintro ⟨x, h1, h2⟩
  obtain ⟨ps', rfl, hp⟩ := data_steps h1
  obtain ⟨qs', e, hq⟩ := data_steps h2
  cases e
  exact ⟨rfl, _, hp, hq⟩

theorem Join.nullable_inv {A B r r' : Term} : Join (Term.node .nullable A r) (Term.node .nullable B r') → Join A B := by
  rintro ⟨x, h1, h2⟩
  obtain ⟨_, _, rfl, hA, _⟩ := Steps.node_inv rfl h1
  obtain ⟨_, _, e, hB, _⟩ := Steps.node_inv rfl h2
  cases e
  exact ⟨_, hA, hB⟩

theorem Join.nullable_data {A r ps : Term} {d : Nat} : ¬ Join (Term.node .nullable A r) (dataType d ps) := by
  rintro ⟨x, h1, h2⟩
  obtain ⟨_, _, rfl, _, _⟩ := Steps.node_inv rfl h1
  obtain ⟨_, e, _⟩ := data_steps h2
  cases e

theorem Join.pi_inv {π ρ : Count} {A B T U : Term} : Join (Term.pi π A T) (Term.pi ρ B U) → π = ρ ∧ Join A B ∧ Join T U := by
  rintro ⟨x, h1, h2⟩
  obtain ⟨_, _, rfl, hA, hT⟩ := Steps.bind_inv h1
  obtain ⟨_, _, e, hB, hU⟩ := Steps.bind_inv h2
  cases e
  exact ⟨rfl, ⟨_, hA, hB⟩, ⟨_, hT, hU⟩⟩

theorem Join.bind_inv {g g' : Binder} {A B T U : Term} : Join (Term.bind g A T) (Term.bind g' B U) → g = g' ∧ Join A B ∧ Join T U := by
  rintro ⟨x, h1, h2⟩
  obtain ⟨_, _, rfl, hA, hT⟩ := Steps.bind_inv h1
  obtain ⟨_, _, e, hB, hU⟩ := Steps.bind_inv h2
  cases e
  exact ⟨rfl, ⟨_, hA, hB⟩, ⟨_, hT, hU⟩⟩

theorem Join.bind_ret {g : Binder} {ε : Mode} {A T B r : Term} : ¬ Join (Term.bind g A T) (Term.node (.ret ε) B r) := by
  rintro ⟨x, h1, h2⟩
  obtain ⟨_, _, rfl, _, _⟩ := Steps.bind_inv h1
  obtain ⟨_, _, e, _, _⟩ := Steps.node_inv rfl h2
  cases e

theorem Join.ret_inv {δ ε : Mode} {A B r r' : Term} : Join (Term.node (.ret δ) A r) (Term.node (.ret ε) B r') → δ = ε ∧ Join A B := by
  rintro ⟨x, h1, h2⟩
  obtain ⟨_, _, rfl, hA, _⟩ := Steps.node_inv rfl h1
  obtain ⟨_, _, e, hB, _⟩ := Steps.node_inv rfl h2
  cases e
  exact ⟨rfl, _, hA, hB⟩

theorem Join.pi_ret {π : Count} {ε : Mode} {A T B r : Term} : ¬ Join (Term.pi π A T) (Term.node (.ret ε) B r) := by
  rintro ⟨x, h1, h2⟩
  obtain ⟨_, _, rfl, _, _⟩ := Steps.bind_inv h1
  obtain ⟨_, _, e, _, _⟩ := Steps.node_inv rfl h2
  cases e

theorem Join.inst {T U : Term} (a : Term) : Join T U → Join (T.inst a) (U.inst a) := by
  have go {T T' : Term} (h : Steps T T') : Steps (T.inst a) (T'.inst a) := by
    induction h with
    | refl => exact .refl _
    | head step _ ih => exact .head (step.inst (.refl a)) ih
  exact fun ⟨_, h1, h2⟩ => ⟨_, go h1, go h2⟩

theorem Par.append {ps qs : Term} (h : IsArgs ps) (s : Par ps qs) (fs : Term) : Par (Typekernel.append ps fs) (Typekernel.append qs fs) := by
  induction h generalizing qs with
  | done => cases s; exact .refl _
  | arg _ ih =>
    obtain ⟨_, _, rfl, ha, hr⟩ := Par.node_inv rfl s
    exact .node ha (ih hr)

theorem Join.append {ps qs : Term} (hp : IsArgs ps) (hq : IsArgs qs) (fs : Term) :
    Join ps qs → Join (Typekernel.append ps fs) (Typekernel.append qs fs) := by
  have go {ps qs : Term} (h : IsArgs ps) (s : Steps ps qs) : Steps (Typekernel.append ps fs) (Typekernel.append qs fs) := by
    induction s with
    | refl => exact .refl _
    | head step _ ih => exact .head (step.append h fs) (ih (Par.isArgs h step))
  exact fun ⟨_, h1, h2⟩ => ⟨_, go hp h1, go hq h2⟩

theorem Steps.ctor_inv {d c : Nat} {cells : List Bool} {as t : Term} (h : Steps (app (atom (.ctor d c cells)) as) t) :
    ∃ as', t = app (atom (.ctor d c cells)) as' ∧ Steps as as' := by
  generalize hs : app (atom (.ctor d c cells)) as = s at h
  induction h generalizing as with
  | refl => exact ⟨as, hs.symm, .refl _⟩
  | head step _ ih =>
    subst hs
    obtain ⟨as1, rfl, h1⟩ := Par.ctor_inv step
    obtain ⟨as2, rfl, h2⟩ := ih rfl
    exact ⟨as2, rfl, .head h1 h2⟩

def IsFunction (v : Term) : Prop := ∃ w, Steps v w ∧ w.shape = some .function

theorem IsFunction.join {a b : Term} (h : IsFunction a) (j : Join a b) : IsFunction b := by
  obtain ⟨c, h1, h2⟩ := j
  obtain ⟨w, hw, shape⟩ := h
  obtain ⟨d, h3, h4⟩ := h1.meet hw
  refine ⟨d, h2.trans h3, ?_⟩
  clear h3 hw
  induction h4 with
  | refl => exact shape
  | head step _ ih => exact ih (Par.shape shape step)

def baseMem : Base → Term → Prop
  | .any, v => Canon v
  | .never, _ => False
  | .int, v => ∃ n, Steps v (lit (.int n))
  | .string, v => ∃ t, Steps v (lit (.string t))
  | .bool, v => ∃ b, Steps v (lit (.bool b))
  | .void, v => Steps v (lit .void)
  | .nil, v => Steps v (lit .nil)
  | .none, v => Steps v (lit .none)
  | b, v => ∃ l, b.holds l = true ∧ Steps v (lit l)

theorem baseMem_iff {b : Base} (hb : b ≠ .any) {v : Term} : baseMem b v ↔ ∃ l, b.holds l = true ∧ Steps v (lit l) := by
  constructor
  · intro h
    cases b with
    | any => exact absurd rfl hb
    | never => exact h.elim
    | int | string | bool => obtain ⟨n, h⟩ := h; exact ⟨_, rfl, h⟩
    | void | nil | none => exact ⟨_, rfl, h⟩
    | _ => exact h
  · rintro ⟨l, hl, h⟩
    cases b with
    | any => exact absurd rfl hb
    | number | bigInt | float | other => exact ⟨l, hl, h⟩
    | _ => cases l <;> first | exact ⟨_, h⟩ | exact h | cases hl

def baseReal : Base → Stage → Term → Value → Prop
  | .any, s, a, v => AnyReal s a v
  | b, _, a, v => baseMem b a ∧ ∃ l, Steps a (lit l) ∧ v = .lit l

def baseMeaning (b : Base) : Meaning := ⟨baseMem b, baseReal b⟩

namespace Meaning

def empty : Meaning := ⟨fun _ => False, fun _ _ _ => False⟩

/-- Proofs and types do not exist at run time. -/
def terms (P : Term → Prop) : Meaning := ⟨P, fun _ _ _ => False⟩

/-- A box is its address, so total code can tell boxes apart. It cannot read them. -/
def box (A : Term) : Meaning where
  mem a := ∃ n, Steps a (address n)
  real s a v := ∃ n A', Steps a (address n) ∧ v = .box n ∧ s.world[n]? = some (.box A') ∧ Join A A'

/-- An effect is its address, as a box is. The world has the types of its requests and answers. -/
def effect (Q R : Term) : Meaning where
  mem a := ∃ n, Steps a (address n)
  real s a v := ∃ n Q' R', Steps a (address n) ∧ v = .effect n ∧ s.world[n]? = some (.effect Q' R') ∧ Join Q Q' ∧ Join R R'

/-- Continuations with the pending work `inner` take an `R` and give a `B`, whatever address tells that they were used. So a copy, which
gets an address of its own, does the same. -/
def Continues (s : Stage) (R B : Term) (inner : List Frame) : Prop :=
  ∀ t, t ≤ s → ∀ used : Nat, t.world[used]? = some .mark → ∀ x, t.right t.steps t.world (.value R x) → ∀ frames, Accepts t frames (t.Answers B) →
    ∀ c heap checked, t.Fine heap → OutSafe t.steps (State.call ⟨c, frames, heap⟩ checked (.resume inner used) [x])

/-- A continuation of a handler. In terms, it is an address, as an effect is. -/
def resumption (R B : Term) : Meaning where
  mem a := ∃ n, Steps a (address n)
  real s a v := ∃ inner used R' B', Steps a (address used) ∧ v = .resume inner used ∧ s.world[used]? = some .mark ∧ Join R R' ∧ Join B B' ∧
    Continues s R' B' inner

/-- The values that constructors with the parameters `ps` make of right fields. `R` says for each constructor which fields are right.
At run time, a parameter is a hole. -/
def parts (d : Nat) (D : Data) (ps : Term) (R : Nat → FieldMeaning) : Meaning where
  mem a := ∃ c C as fs, D.ctors[c]? = some C ∧ Steps a (app (atom (.ctor d c C.cells)) as) ∧ Splits ps as fs ∧ R c fs
  real s a v := ∃ c C as fs parts, D.ctors[c]? = some C ∧ Steps a (app (atom (.ctor d c C.cells)) as) ∧ Splits ps as fs ∧ R c fs ∧
    v = .data d c (List.replicate ps.argCount .hole ++ parts) ∧ s.Later fun u => (R c).real u fs parts

def nullable (P : Meaning) : Meaning :=
  ⟨fun a => Steps a (lit .nil) ∨ P a, fun s a v => (Steps a (lit .nil) ∧ v = .lit .nil) ∨ (P a ∧ P.real s a v)⟩

/-- The values that pass a test. -/
def such (P : Meaning) (test : Term) : Meaning :=
  ⟨fun a => P a ∧ Join (test.inst a) yes, fun s a v => P.real s a v ∧ Join (test.inst a) yes⟩

/-- A call of the value `v`, whether or not it is untyped. -/
def callOf (v : Value) : Comp :=
  fun vs s frames => ∀ c heap checked, s.Fine heap → OutSafe s.steps (State.call ⟨c, frames, heap⟩ checked v vs)

/-- `isProof` tells whether the function returns a proof, and `params` how many parameters it has. -/
def function (isProof : Bool) (params : Nat) (R : CallMeaning) : Meaning where
  mem f := (isProof = false → IsFunction f) ∧ R fun as => app f as
  real s f v := Agrees f v ∧ v.arity = some params ∧ R.real s (fun as => app f as) (callOf v)

/-- What a total computation of the term `a` gives. -/
def Total (P : Meaning) (a : Term) (s : Stage) (v : Value) : Prop := P.real s a v

/-- What a program of this type gives: a value that stands for some term. -/
def Prog (P : Meaning) (s : Stage) (v : Value) : Prop := ∃ a, P a ∧ P.real s a v

/-- What arrives for a parameter with count `π`. -/
def Passed (P : Meaning) (π : Count) (s : Stage) (a : Term) (v : Value) : Prop :=
  (π = .erased ∧ v = .hole) ∨ (π ≠ .erased ∧ s.Later fun u => P.real u a v)

theorem such_congr {P : Meaning} {test test' : Term} (h : Par test test') : P.such test = P.such test' := by
  have same (a : Term) : Join (test.inst a) yes = Join (test'.inst a) yes :=
    propext ⟨(Join.one (h.inst (.refl a))).symm.trans, (Join.one (h.inst (.refl a))).trans⟩
  simp only [such, same]

theorem effect_congr {Q Q' R R' : Term} (hQ : Join Q Q') (hR : Join R R') : effect Q R = effect Q' R' := by
  have first (A : Term) : Join Q A = Join Q' A := propext ⟨hQ.symm.trans, hQ.trans⟩
  have second (A : Term) : Join R A = Join R' A := propext ⟨hR.symm.trans, hR.trans⟩
  simp only [effect, first, second]

theorem resumption_congr {R R' B B' : Term} (hR : Join R R') (hB : Join B B') : resumption R B = resumption R' B' := by
  have first (A : Term) : Join R A = Join R' A := propext ⟨hR.symm.trans, hR.trans⟩
  have second (A : Term) : Join B A = Join B' A := propext ⟨hB.symm.trans, hB.trans⟩
  simp only [resumption, first, second]

end Meaning

namespace CallMeaning

def retTotal (P : Meaning) : CallMeaning :=
  ⟨fun k => P (k done), fun s k c => ∀ t, t ≤ s → ∀ frames, Accepts t frames (P.Total (k done)) → c [] t frames⟩

/-- Total code cannot call a program, so nothing is said about the terms. -/
def retProg (P : Meaning) : CallMeaning :=
  ⟨fun _ => True, fun s _ c => ∀ t, t ≤ s → ∀ frames, Accepts t frames P.Prog → c [] t frames⟩

/-- `F` relates each argument to the meaning of the rest of the function type. -/
def pi (π : Count) (P : Meaning) (F : Term → CallMeaning → Prop) : CallMeaning where
  mem k := ∀ a R, P a → F a R → R fun as => k (arg π a as)
  real s k c := ∀ a R, P a → F a R → ∀ t, t ≤ s → ∀ v, P.Passed π t a v → R.real t (fun as => k (arg π a as)) fun vs => c (v :: vs)

theorem pi_congr {π : Count} {P : Meaning} {F F' : Term → CallMeaning → Prop} (h : ∀ a, P a → ∀ R, F a R ↔ F' a R) :
    pi π P F = pi π P F' := by
  unfold pi
  congr 1
  · funext k
    exact propext ⟨fun H a R ha hR => H a R ha ((h a ha R).mpr hR), fun H a R ha hR => H a R ha ((h a ha R).mp hR)⟩
  · funext s k c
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
def cell (A : Term) (R : FieldMeaning) : FieldMeaning where
  mem as := ∃ a rest, as = arg .many a rest ∧ (∃ n, Steps a (address n)) ∧ R rest
  real s as parts := ∃ a rest n B more, as = arg .many a rest ∧ Steps a (address n) ∧ s.world[n]? = some (.box B) ∧ Join A B ∧
    parts = .cell n :: more ∧ R.real s rest more

theorem cell_congr {A A' : Term} (R : FieldMeaning) (j : Join A A') : cell A R = cell A' R := by
  have same (B : Term) : Join A B = Join A' B := propext ⟨j.symm.trans, j.trans⟩
  simp only [cell, same]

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

namespace Term

/-- For a function type: whether it returns a proof, and the number of its parameters. -/
def ending : Term → Option (Bool × Nat)
  | bind (.pi _) _ T => (ending T).map fun (isProof, n) => (isProof, n + 1)
  | node (.ret _) _ _ => some (Bool.false, 0)
  | node .all _ _ => some (Bool.true, 0)
  | _ => Option.none

theorem ending_pi {π : Count} {A T : Term} {b : Bool} {n : Nat} (h : T.ending = some (b, n)) :
    (Term.pi π A T).ending = some (b, n + 1) := by simp [ending, h]

theorem ending_pi_inv {π : Count} {A T : Term} {e : Bool × Nat} (h : (Term.pi π A T).ending = some e) :
    ∃ b n, T.ending = some (b, n) ∧ e = (b, n + 1) := by
  simp only [ending, Option.map_eq_some_iff] at h
  obtain ⟨⟨b, n⟩, h, rfl⟩ := h
  exact ⟨b, n, h, rfl⟩

theorem ending_subst {T : Term} : ∀ {e : Bool × Nat} {σ : Nat → Term}, T.ending = some e → (T.subst σ).ending = some e := by
  induction T with
  | var | atom => intro e σ h; cases h
  | node g _ _ => intro e σ h; cases g <;> first | exact h | cases h
  | bind g _ T _ ih =>
    intro e σ h
    cases g with
    | pi π =>
      obtain ⟨b, n, h', rfl⟩ := ending_pi_inv h
      exact ending_pi (ih (σ := liftSubst σ) h')
    | _ => cases h

end Term

theorem Par.ending {T : Term} : ∀ {e : Bool × Nat} {T'}, Par T T' → T.ending = some e → T'.ending = some e := by
  induction T with
  | var | atom => intro e T' _ h; cases h
  | node g _ _ =>
    intro e T' step h
    cases g <;> first | (obtain ⟨_, _, rfl, _, _⟩ := node_inv rfl step; exact h) | cases h
  | bind g _ T _ ih =>
    intro e T' step h
    obtain ⟨_, _, rfl, _, hT⟩ := bind_inv step
    cases g with
    | pi π =>
      obtain ⟨b, n, h', rfl⟩ := ending_pi_inv h
      exact ending_pi (ih hT h')
    | _ => cases h

-- A theorem that does not mention data types is still about the same module.
set_option linter.unusedSectionVars false

/-- The data types that exist. -/
class Decls where
  data : Nat → Option Data

variable [Decls]

/-! ## Data types

A data type can contain itself, directly or inside of another type, as in a tree with a list of trees. Its meaning is the least one: a term
belongs to it if a finite number of constructors makes it. `Within` says so for all data types at the same time. -/

/-- The meaning of a data type, whose total terms are `members`. A stage says which fields are right, and it says less about fields than
about the value, so this does not go in circles. -/
def Meaning.data (d : Nat) (ps : Term) (members : Term → Prop) : Meaning where
  mem := members
  real s a v := ∃ qs D c C fs parts, Join ps qs ∧ IsArgs qs ∧ Decls.data d = some D ∧ D.ctors[c]? = some C ∧
    Join a (app (atom (.ctor d c C.cells)) (append qs fs)) ∧ v = .data d c (List.replicate ps.argCount .hole ++ parts) ∧
    ∀ t, t ≤ s → t.right t.steps t.world (.fields d c qs fs parts)

theorem Meaning.data_congr {d : Nat} {ps ps' : Term} {I I' : Term → Prop} (j : Join ps ps') (count : ps'.argCount = ps.argCount)
    (h : ∀ a, I a ↔ I' a) : Meaning.data d ps I = Meaning.data d ps' I' := by
  have same (qs : Term) : Join ps qs = Join ps' qs := propext ⟨j.symm.trans, j.trans⟩
  have : I = I' := funext fun a => propext (h a)
  subst this
  unfold Meaning.data
  simp only [same, count]

/-- The type of a function whose body has the mode `ε`. -/
inductive FunType (ε : Mode) : Term → Prop where
  | ret (B r) : FunType ε (node (.ret ε) B r)
  | pi {π A T} : FunType ε T → FunType ε (pi π A T)

theorem FunType.same {δ ε : Mode} {T : Term} (h : FunType δ T) (h' : FunType ε T) : δ = ε := by
  induction h with
  | ret => cases h'; rfl
  | pi _ ih => cases h' with | pi h' => exact ih h'

theorem FunType.ending {ε : Mode} {T : Term} (h : FunType ε T) : ∃ n, T.ending = some (false, n) := by
  induction h with
  | ret => exact ⟨0, rfl⟩
  | pi _ ih => obtain ⟨n, ih⟩ := ih; exact ⟨_, ending_pi ih⟩

theorem FunType.subst {ε : Mode} {T : Term} (h : FunType ε T) : ∀ σ, FunType ε (T.subst σ) := by
  induction h with
  | ret => exact fun _ => .ret _ _
  | pi _ ih => exact fun _ => .pi (ih _)

theorem FunType.step {ε : Mode} {T : Term} (h : FunType ε T) : ∀ {T'}, Par T T' → FunType ε T' := by
  induction h with
  | ret => intro T' s; obtain ⟨_, _, rfl, _, _⟩ := Par.node_inv rfl s; exact .ret _ _
  | pi _ ih => intro T' s; obtain ⟨_, _, rfl, _, hT⟩ := Par.bind_inv s; exact .pi (ih hT)

theorem FunType.back {ε : Mode} {T : Term} : ∀ {e : Bool × Nat} {T'}, Par T T' → T.ending = some e → FunType ε T' → FunType ε T := by
  induction T with
  | var | atom => intro e T' _ h; cases h
  | node g a b _ _ =>
    intro e T' s h hp
    cases g with
    | ret => obtain ⟨_, _, rfl, _, _⟩ := Par.node_inv rfl s; cases hp; exact .ret _ _
    | all => obtain ⟨_, _, rfl, _, _⟩ := Par.node_inv rfl s; cases hp
    | _ => cases h
  | bind g A T _ ih =>
    intro e T' s h hp
    cases g with
    | pi π =>
      obtain ⟨_, _, rfl, _, hT⟩ := Par.bind_inv s
      obtain ⟨b, n, h', _⟩ := ending_pi_inv h
      cases hp with
      | pi hp => exact .pi (ih hT h' hp)
    | _ => cases h

theorem ending_steps {T T' : Term} {e : Bool × Nat} (s : Steps T T') (h : T.ending = some e) : T'.ending = some e := by
  induction s with
  | refl => exact h
  | head step _ ih => exact ih (step.ending h)

theorem FunType.join {ε : Mode} {T U : Term} {e : Bool × Nat} (hU : FunType ε U) (h : T.ending = some e) (j : Join T U) : FunType ε T := by
  obtain ⟨x, h1, h2⟩ := j
  have hx : FunType ε x := by
    clear h h1
    induction h2 with
    | refl => exact hU
    | head step _ ih => exact ih (hU.step step)
  clear h2
  induction h1 with
  | refl => exact hx
  | head step _ ih => exact .back step h (ih (step.ending h) hx)

/-- A function type is not nullable and not a data type. -/
theorem ending_not_nullable {T B r : Term} {e : Bool × Nat} (h : T.ending = some e) : ¬ Join T (node .nullable B r) := by
  rintro ⟨x, h1, h2⟩
  obtain ⟨_, _, rfl, _, _⟩ := Steps.node_inv rfl h2
  cases ending_steps h1 h

theorem ending_not_data {T ps : Term} {d : Nat} {e : Bool × Nat} (h : T.ending = some e) : ¬ Join T (dataType d ps) := by
  rintro ⟨x, h1, h2⟩
  obtain ⟨_, rfl, _⟩ := data_steps h2
  cases ending_steps h1 h

/-! ## Parts of values

A total function may call itself on a part of its argument. A part is what a constructor got for a field, if the type of the field is a data
type. An `Any` is left out, since its type does not say that it was built in finitely many steps. -/

/-- `FieldAt T fs A a`: for the field types `T`, one of the fields `fs` is `a`, and its type is `A`. -/
inductive FieldAt : Term → Term → Term → Term → Prop where
  | here {T π A U a rest} : Join T (Term.pi π A U) → FieldAt T (arg π a rest) A a
  | later {T π A U a rest B b} : Join T (Term.pi π A U) → FieldAt (U.inst a) rest B b → FieldAt T (arg π a rest) B b
  | laterCell {T A U a rest B b} : Join T (Term.bind .cell A U) → FieldAt (U.inst a) rest B b → FieldAt T (arg .many a rest) B b

/-- The type `A` is a data type, or `B?` for such a type. -/
inductive HoldsData : Term → Prop where
  | data {A d ps} : Join A (dataType d ps) → IsArgs ps → HoldsData A
  | nullable {A B r} : Join A (Term.node .nullable B r) → HoldsData B → HoldsData A

/-- `y` is a field of `x`. -/
def FieldOf (y x : Term) : Prop := ∃ d D c C ps fs A a, Decls.data d = some D ∧ D.ctors[c]? = some C ∧ IsArgs ps ∧
  D.ty.pis = ps.argCount ∧ Join x (app (atom (.ctor d c C.cells)) (append ps fs)) ∧ FieldAt (C.fieldsFor ps) fs A a ∧ HoldsData A ∧ Join a y

/-- `y` is a field of `x`, or a field of a field, and so on. -/
def PartOf : Term → Term → Prop := Relation.TransGen FieldOf

theorem FieldOf.join {y y' x x' : Term} (h : FieldOf y x) (jy : Join y y') (jx : Join x x') : FieldOf y' x' := by
  obtain ⟨d, D, c, C, ps, fs, A, a, hD, hC, hp, hn, j, hf, hA, ja⟩ := h
  exact ⟨d, D, c, C, ps, fs, A, a, hD, hC, hp, hn, jx.symm.trans j, hf, hA, ja.trans jy⟩

theorem PartOf.join {y y' x x' : Term} (h : PartOf y x) (jy : Join y y') (jx : Join x x') : PartOf y' x' := by
  have right {y x x' : Term} (h : PartOf y x) (jx : Join x x') : PartOf y x' := by
    cases h with
    | single h => exact .single (h.join (.refl _) jx)
    | tail h h' => exact .tail h (h'.join (.refl _) jx)
  have left {y y' x : Term} (h : PartOf y x) (jy : Join y y') : PartOf y' x := by
    induction h with
    | single h => exact .single (h.join jy (.refl _))
    | tail _ h' ih => exact .tail ih h'
  exact left (right h jx) jy

/-- Types whose meaning is known without the data types that are being explained. -/
abbrev Leaves := Term → Meaning → Prop

def Leaves.None (K : Leaves) (A : Term) : Prop := ∀ P, ¬ K A P

inductive Claimed where
  | term (A a : Term)
  | fields (T fs : Term)
  /-- `k` gives the result of a total function of the type `T` for each list of arguments. -/
  | calls (T : Term) (k : Term → Term)

/-- `Within K (.term A a)`: a finite number of steps shows that the total term `a` belongs to `A`. -/
inductive Within (K : Leaves) : Claimed → Prop where
  | leaf {A P a} : K A P → P a → Within K (.term A a)
  | nil {A B r a} : K.None A → Join A (Term.node .nullable B r) → Steps a (lit .nil) → Within K (.term A a)
  | some {A B r a} : K.None A → Join A (Term.node .nullable B r) → Within K (.term B a) → Within K (.term A a)
  | data {A d D ps c C fs a} : K.None A → Join A (dataType d ps) → IsArgs ps → Decls.data d = some D → D.ctors[c]? = some C →
      Join a (app (atom (.ctor d c C.cells)) (append ps fs)) → Within K (.fields (C.fieldsFor ps) fs) → Within K (.term A a)
  /-- Total code cannot call a program, so any function will do. -/
  | function {A U a} : K.None A → Join A U → FunType .prog U → IsFunction a → Within K (.term A a)
  /-- A total function belongs to its type if all its results do. -/
  | total {A U a} : K.None A → Join A U → FunType .total U → IsFunction a → Within K (.calls U fun as => app a as) → Within K (.term A a)
  | callsEnd {T B r k} : Join T (node (.ret .total) B r) → Within K (.term B (k done)) → Within K (.calls T k)
  /-- What the function takes has to be a leaf: a type that is explained here must not stand to the left of a total arrow. -/
  | callsPi {T π A U P k} : Join T (Term.pi π A U) → K A P → (∀ a, P a → Within K (.calls (U.inst a) fun as => k (arg π a as))) →
      Within K (.calls T k)
  | fieldsEnd {T ε B r} : Join T (node (.ret ε) B r) → Within K (.fields T done)
  | fieldsCons {T π A U a rest} : Join T (Term.pi π A U) → Within K (.term A a) → Within K (.fields (U.inst a) rest) →
      Within K (.fields T (arg π a rest))
  | fieldsCell {T A U a rest n} : Join T (Term.bind .cell A U) → Steps a (address n) → Within K (.fields (U.inst a) rest) →
      Within K (.fields T (arg .many a rest))

inductive Covering where
  | type (A : Term)
  | fields (T : Term)
  /-- What a program of the type `T` takes and returns. -/
  | calls (T : Term)
  /-- What a total function of the type `T` returns. -/
  | total (T : Term)

/-- Everything inside of a type is a leaf or one of the data types `J`. -/
inductive Covered (K : Leaves) (J : Term → Prop) : Covering → Prop where
  | leaf {A P} : K A P → Covered K J (.type A)
  | data {A} : J A → Covered K J (.type A)
  | nullable {A B r} : K.None A → Join A (Term.node .nullable B r) → Covered K J (.type B) → Covered K J (.type A)
  | function {A U} : K.None A → Join A U → FunType .prog U → Covered K J (.calls U) → Covered K J (.type A)
  | callsEnd {T B r} : Join T (Term.node (.ret .prog) B r) → Covered K J (.type B) → Covered K J (.calls T)
  | callsPi {T π A U} : Join T (Term.pi π A U) → Covered K J (.type A) → (∀ a, Within K (.term A a) → Covered K J (.calls (U.inst a))) →
      Covered K J (.calls T)
  | total {A U} : K.None A → Join A U → FunType .total U → Covered K J (.total U) → Covered K J (.type A)
  | totalEnd {T B r} : Join T (Term.node (.ret .total) B r) → Covered K J (.type B) → Covered K J (.total T)
  | totalPi {T π A U P} : Join T (Term.pi π A U) → K A P → (∀ a, P a → Covered K J (.total (U.inst a))) → Covered K J (.total T)
  | fieldsEnd {T ε B r} : Join T (node (.ret ε) B r) → Covered K J (.fields T)
  | fieldsPi {T π A U} : Join T (Term.pi π A U) → Covered K J (.type A) → (∀ a, Within K (.term A a) → Covered K J (.fields (U.inst a))) →
      Covered K J (.fields T)
  /-- The later types do not depend on the address of a mutable field. -/
  | fieldsCell {T A U V} : Join T (Term.bind .cell A U) → (∀ a, Join (U.inst a) V) → Covered K J (.type A) → Covered K J (.fields V) →
      Covered K J (.fields T)

/-- `J` holds data types, and with each of them everything inside. -/
structure Contained (K : Leaves) (J : Term → Prop) : Prop where
  leaf {A B P} : K A P → Join A B → K B P
  join {A B} : J A → Join A B → J B
  data {A} : J A → K.None A ∧ ∃ d D ps, Join A (dataType d ps) ∧ IsArgs ps ∧ Decls.data d = some D ∧ D.ty.pis = ps.argCount ∧
    ∀ (c : Nat) (C : Ctor), D.ctors[c]? = some C → Covered K J (.fields (C.fieldsFor ps))

/-- `Interp U l A S`: at level `l`, the type `A` has the meaning `S`. A function type also has a meaning for calls. -/
inductive Interp (U : Level → Term → Prop) (l : Nat) : Term → Sense → Prop where
  | step {A B S} : Par A B → Interp U l B S → Interp U l A S
  | base (b) : Interp U l (base b) (.type (baseMeaning b))
  | falsum : Interp U l (atom .false) (.type .empty)
  | eq (A a b) : Interp U l (eq A a b) (.type (.terms fun _ => Join a b))
  | part (y x) : Interp U l (Term.part y x) (.type (.terms fun _ => PartOf y x))
  | nullable {A r P} : Interp U l A (.type P) → Interp U l (Term.node .nullable A r) (.type P.nullable)
  | such {A test P} : Interp U l A (.type P) → Interp U l (such A test) (.type (P.such test))
  | boxOf (A r) : Interp U l (Term.node .boxOf A r) (.type (.box A))
  | effect (Q R) : Interp U l (effect Q R) (.type (.effect Q R))
  | resumption (R B) : Interp U l (resumption R B) (.type (.resumption R B))
  | sort {s : Level} : s.number < l → Interp U l (sort s) (.type (.terms (U s)))
  | function {T R b n} : T.ending = some (b, n) → Interp U l T (.call R) → Interp U l T (.type (.function b n R))
  | retProg {B r P} : Interp U l B (.type P) → Interp U l (node (.ret .prog) B r) (.call (.retProg P))
  | retTotal {B r P} : Interp U l B (.type P) → Interp U l (node (.ret .total) B r) (.call (.retTotal P))
  | all {B r P} : Interp U l B (.type P) → Interp U l (Term.node .all B r) (.call (.retTotal P))
  | pi {π A T P} {F : Term → CallMeaning → Prop} : Interp U l A (.type P) → (∀ a, P a → ∃ R, F a R) →
      (∀ a R, P a → F a R → Interp U l (T.inst a) (.call R)) → Interp U l (pi π A T) (.call (.pi π P F))
  /-- A data type means what its constructors make. The leaves have to have a meaning already. -/
  | data {d D ps} {K : Leaves} {J : Term → Prop} : Decls.data d = some D → IsArgs ps → D.ty.pis = ps.argCount →
      (∀ A P, K A P → Interp U l A (.type P)) → Contained K J → J (dataType d ps) →
      Interp U l (dataType d ps) (.type (.data d ps fun a => Within K (.term (dataType d ps) a)))
  | fieldsEnd (ε B r) : Interp U l (node (.ret ε) B r) (.fields .nil)
  | fieldsPi {π A T P} {F : Term → FieldMeaning → Prop} : Interp U l A (.type P) → (∀ a, P a → ∃ R, F a R) →
      (∀ a R, P a → F a R → Interp U l (T.inst a) (.fields R)) → Interp U l (pi π A T) (.fields (.cons π P F))
  | fieldsCell {A T P R} : Interp U l A (.type P) → (∀ a, Interp U l (T.inst a) (.fields R)) → Interp U l (bind .cell A T) (.fields (.cell A R))

section
variable {K K' : Leaves} {J J' : Term → Prop}

theorem Contained.none (h : Contained K J) {A B : Term} (hA : K.None A) (j : Join A B) : K.None B := fun P hP => hA P (h.leaf hP j.symm)

theorem Within.join (h : Contained K J) {A B a : Term} (hw : Within K (.term A a)) (j : Join A B) : Within K (.term B a) := by
  cases hw with
  | leaf hK ha => exact .leaf (h.leaf hK j) ha
  | nil hn j' ha => exact .nil (h.none hn j) (j.symm.trans j') ha
  | some hn j' ha => exact .some (h.none hn j) (j.symm.trans j') ha
  | data hn j' hp hD hC ha hf => exact .data (h.none hn j) (j.symm.trans j') hp hD hC ha hf
  | function hn j' hp ha => exact .function (h.none hn j) (j.symm.trans j') hp ha
  | total hn j' hp ha hc => exact .total (h.none hn j) (j.symm.trans j') hp ha hc

theorem Within.joinCalls {T U : Term} {k : Term → Term} (hw : Within K (.calls T k)) (j : Join T U) : Within K (.calls U k) := by
  cases hw with
  | callsEnd j' hB => exact .callsEnd (j.symm.trans j') hB
  | callsPi j' hK hU => exact .callsPi (j.symm.trans j') hK hU

theorem Within.joinFields {T U fs : Term} (hw : Within K (.fields T fs)) (j : Join T U) : Within K (.fields U fs) := by
  cases hw with
  | fieldsEnd j' => exact .fieldsEnd (j.symm.trans j')
  | fieldsCons j' ha hr => exact .fieldsCons (j.symm.trans j') ha hr
  | fieldsCell j' ha hr => exact .fieldsCell (j.symm.trans j') ha hr

/-- Terms with a common result belong to the same types. -/
theorem Within.value {g : Claimed} (hK : ∀ A P, K A P → ∀ a b, P a → Join a b → P b) (hw : Within K g) :
    match g with
    | .term A a => ∀ b, Join a b → Within K (.term A b)
    | .calls T k => ∀ k', (∀ as, Join (k as) (k' as)) → Within K (.calls T k')
    | .fields _ _ => True := by
  induction hw with
  | leaf h ha => exact fun b j => .leaf h (hK _ _ h _ _ ha j)
  | nil hn j' ha =>
    intro b ⟨c, h1, h2⟩
    obtain ⟨d, h3, h4⟩ := h1.meet ha
    rw [h4.atom_inv] at h3
    exact .nil hn j' (h2.trans h3)
  | some hn j' _ ih => exact fun b j => .some hn j' (ih b j)
  | data hn j' hp hD hC ha hf => exact fun b j => .data hn j' hp hD hC (j.symm.trans ha) hf
  | function hn j' hp ha => exact fun b j => .function hn j' hp (ha.join j)
  | total hn j' hp ha _ ih => exact fun b j => .total hn j' hp (ha.join j) (ih _ fun _ => j.node (.refl _))
  | callsEnd j' _ ih => exact fun k' j => .callsEnd j' (ih _ (j _))
  | callsPi j' hA _ ih => exact fun k' j => .callsPi j' hA fun a ha => ih a ha _ fun _ => j _
  | fieldsEnd | fieldsCons | fieldsCell => trivial

theorem Covered.join (h : Contained K J) {A B : Term} (hc : Covered K J (.type A)) (j : Join A B) : Covered K J (.type B) := by
  cases hc with
  | leaf hK => exact .leaf (h.leaf hK j)
  | data hJ => exact .data (h.join hJ j)
  | nullable hn j' hB => exact .nullable (h.none hn j) (j.symm.trans j') hB
  | function hn j' hp hU => exact .function (h.none hn j) (j.symm.trans j') hp hU
  | total hn j' hp hU => exact .total (h.none hn j) (j.symm.trans j') hp hU

theorem Covered.joinTotal {T U : Term} (hc : Covered K J (.total T)) (j : Join T U) : Covered K J (.total U) := by
  cases hc with
  | totalEnd j' hB => exact .totalEnd (j.symm.trans j') hB
  | totalPi j' hK hU => exact .totalPi (j.symm.trans j') hK hU

theorem Covered.joinFields {T U : Term} (hc : Covered K J (.fields T)) (j : Join T U) : Covered K J (.fields U) := by
  cases hc with
  | fieldsEnd j' => exact .fieldsEnd (j.symm.trans j')
  | fieldsPi j' hA hU => exact .fieldsPi (j.symm.trans j') hA hU
  | fieldsCell j' hV hA hc => exact .fieldsCell (j.symm.trans j') hV hA hc

theorem Covered.of_nullable (h : Contained K J) {A B r : Term} (hc : Covered K J (.type A)) (hn : K.None A) (j : Join A (Term.node .nullable B r)) :
    Covered K J (.type B) := by
  cases hc with
  | leaf hK => exact absurd hK (hn _)
  | data hJ =>
    obtain ⟨_, d, D, ps, j', _⟩ := h.data hJ
    exact absurd (j.symm.trans j') Join.nullable_data
  | nullable _ j' hB => exact hB.join h (j'.symm.trans j).nullable_inv
  | function _ j' hp _ | total _ j' hp _ => obtain ⟨_, he⟩ := hp.ending; exact absurd (j'.symm.trans j) (ending_not_nullable he)

theorem Covered.of_data (h : Contained K J) {A ps : Term} {d : Nat} {D : Data} (hc : Covered K J (.type A)) (hn : K.None A)
    (j : Join A (dataType d ps)) (hp : IsArgs ps) (hD : Decls.data d = some D) {c : Nat} {C : Ctor} (hC : D.ctors[c]? = some C) :
    Covered K J (.fields (C.fieldsFor ps)) := by
  cases hc with
  | leaf hK => exact absurd hK (hn _)
  | data hJ =>
    obtain ⟨_, d', D', qs, j', hq, hD', _, fields⟩ := h.data hJ
    obtain ⟨rfl, jp⟩ := (j'.symm.trans j).data_inv
    rw [hD] at hD'
    cases hD'
    exact (fields c C hC).joinFields (jp.fieldsFor hq hp C)
  | nullable _ j' _ => exact absurd (j'.symm.trans j) Join.nullable_data
  | function _ j' hp _ | total _ j' hp _ => obtain ⟨_, he⟩ := hp.ending; exact absurd (j'.symm.trans j) (ending_not_data he)

theorem Covered.of_total (h : Contained K J) {A U : Term} (hc : Covered K J (.type A)) (hn : K.None A) (j : Join A U) (hU : FunType .total U) :
    Covered K J (.total U) := by
  obtain ⟨n, he⟩ := hU.ending
  cases hc with
  | leaf hK => exact absurd hK (hn _)
  | data hJ => obtain ⟨_, d, D, ps, j', _⟩ := h.data hJ; exact absurd (j.symm.trans j') (ending_not_data he)
  | nullable _ j' _ => exact absurd (j.symm.trans j') (ending_not_nullable he)
  | function _ j' hp _ => cases hU.same (hp.join he (j.symm.trans j'))
  | total _ j' _ hc => exact hc.joinTotal (j'.symm.trans j)

theorem Covered.of_totalEnd (h : Contained K J) {T B r : Term} (hc : Covered K J (.total T)) (j : Join T (node (.ret .total) B r)) :
    Covered K J (.type B) := by
  cases hc with
  | totalEnd j' hB => exact hB.join h (j'.symm.trans j).ret_inv.2
  | totalPi j' _ _ => exact absurd (j'.symm.trans j) Join.pi_ret

theorem Covered.of_totalPi (h : Contained K J) {π : Count} {T A U : Term} (hc : Covered K J (.total T)) (j : Join T (Term.pi π A U)) :
    ∃ P, K A P ∧ ∀ a, P a → Covered K J (.total (U.inst a)) := by
  cases hc with
  | totalEnd j' _ => exact absurd (j.symm.trans j') Join.pi_ret
  | totalPi j' hK hU =>
    obtain ⟨rfl, jA, jU⟩ := (j'.symm.trans j).pi_inv
    exact ⟨_, h.leaf hK jA, fun a ha => (hU a ha).joinTotal (jU.inst a)⟩

theorem Covered.of_pi (h : Contained K J) {π : Count} {T A U : Term} (hc : Covered K J (.fields T)) (j : Join T (Term.pi π A U)) :
    Covered K J (.type A) ∧ ∀ a, Within K (.term A a) → Covered K J (.fields (U.inst a)) := by
  cases hc with
  | fieldsEnd j' => exact absurd (j.symm.trans j') Join.pi_ret
  | fieldsPi j' hA hU =>
    obtain ⟨rfl, jA, jU⟩ := (j'.symm.trans j).pi_inv
    exact ⟨hA.join h jA, fun a ha => (hU a (ha.join h jA.symm)).joinFields (jU.inst a)⟩
  | fieldsCell j' _ _ _ => cases (j'.symm.trans j).bind_inv.1

theorem Covered.of_cell (h : Contained K J) {T A U : Term} (hc : Covered K J (.fields T)) (j : Join T (Term.bind .cell A U)) :
    Covered K J (.type A) ∧ ∀ a, Covered K J (.fields (U.inst a)) := by
  cases hc with
  | fieldsEnd j' => exact absurd (j.symm.trans j') Join.bind_ret
  | fieldsPi j' _ _ => cases (j'.symm.trans j).bind_inv.1
  | fieldsCell j' hV hA hc =>
    obtain ⟨_, jA, jU⟩ := (j'.symm.trans j).bind_inv
    exact ⟨hA.join h jA, fun a => hc.joinFields ((hV a).symm.trans (jU.inst a))⟩

/-- What belongs to a type for some leaves belongs to it for others, if both agree about the types that are a leaf for one of them. -/
theorem Within.transfer (h : Contained K J) (h' : Contained K' J') (same : ∀ A P P', K A P → K' A P' → P = P')
    (to : ∀ A P, K A P → Covered K' J' (.type A) → ∀ a, P a → Within K' (.term A a))
    (of : ∀ A P, K' A P → Covered K J (.type A) → ∀ a, Within K (.term A a) → P a) {g : Claimed} (hw : Within K g) :
    match g with
    | .term A a => Covered K J (.type A) → Covered K' J' (.type A) → Within K' (.term A a)
    | .fields T fs => Covered K J (.fields T) → Covered K' J' (.fields T) → Within K' (.fields T fs)
    | .calls T k => Covered K J (.total T) → Covered K' J' (.total T) → Within K' (.calls T k) := by
  induction hw with
  | leaf hK ha => exact fun _ hc => to _ _ hK hc _ ha
  | @nil A B r a hn j ha =>
    intro hc _
    by_cases hl : ∃ P, K' A P
    · obtain ⟨P, hP⟩ := hl
      exact .leaf hP (of _ _ hP hc _ (.nil hn j ha))
    · exact .nil (fun P hP => hl ⟨P, hP⟩) j ha
  | @some A B r a hn j ha ih =>
    intro hc hc'
    by_cases hl : ∃ P, K' A P
    · obtain ⟨P, hP⟩ := hl
      exact .leaf hP (of _ _ hP hc _ (.some hn j ha))
    · have hn' : K'.None A := fun P hP => hl ⟨P, hP⟩
      exact .some hn' j (ih (hc.of_nullable h hn j) (hc'.of_nullable h' hn' j))
  | @data A d D ps c C fs a hn j hp hD hC ha hf ih =>
    intro hc hc'
    by_cases hl : ∃ P, K' A P
    · obtain ⟨P, hP⟩ := hl
      exact .leaf hP (of _ _ hP hc _ (.data hn j hp hD hC ha hf))
    · have hn' : K'.None A := fun P hP => hl ⟨P, hP⟩
      exact .data hn' j hp hD hC ha (ih (hc.of_data h hn j hp hD hC) (hc'.of_data h' hn' j hp hD hC))
  | @function A U a hn j hp ha =>
    intro hc _
    by_cases hl : ∃ P, K' A P
    · obtain ⟨P, hP⟩ := hl
      exact .leaf hP (of _ _ hP hc _ (.function hn j hp ha))
    · exact .function (fun P hP => hl ⟨P, hP⟩) j hp ha
  | @total A U a hn j hp ha hf ih =>
    intro hc hc'
    by_cases hl : ∃ P, K' A P
    · obtain ⟨P, hP⟩ := hl
      exact .leaf hP (of _ _ hP hc _ (.total hn j hp ha hf))
    · have hn' : K'.None A := fun P hP => hl ⟨P, hP⟩
      exact .total hn' j hp ha (ih (hc.of_total h hn j hp) (hc'.of_total h' hn' j hp))
  | callsEnd j _ ih => exact fun hc hc' => .callsEnd j (ih (hc.of_totalEnd h j) (hc'.of_totalEnd h' j))
  | callsPi j hK _ ih =>
    intro hc hc'
    obtain ⟨Q, hQ, hU⟩ := hc.of_totalPi h j
    obtain ⟨Q', hQ', hU'⟩ := hc'.of_totalPi h' j
    cases same _ _ _ hK hQ'
    cases same _ _ _ hQ hQ'
    exact .callsPi j hQ' fun a ha => ih a ha (hU a ha) (hU' a ha)
  | fieldsEnd j => exact fun _ _ => .fieldsEnd j
  | fieldsCons j ha _ iha ihr =>
    intro hc hc'
    obtain ⟨hA, hU⟩ := hc.of_pi h j
    obtain ⟨hA', hU'⟩ := hc'.of_pi h' j
    have ha' := iha hA hA'
    exact .fieldsCons j ha' (ihr (hU _ ha) (hU' _ ha'))
  | fieldsCell j ha _ ih => exact fun hc hc' => .fieldsCell j ha (ih ((hc.of_cell h j).2 _) ((hc'.of_cell h' j).2 _))
end

namespace Interp

variable {U : Level → Term → Prop} {l : Nat}

theorem forward {A : Term} {S : Sense} (h : Interp U l A S) : ∀ {A'}, Par A A' → Interp U l A' S := by
  induction h with
  | step s _ ih =>
    intro A' s'
    obtain ⟨C, h1, h2⟩ := Par.diamond _ _ _ s s'
    exact .step h2 (ih h1)
  | base b => intro A' s; cases s; exact .base b
  | falsum => intro A' s; cases s; exact .falsum
  | eq A a b =>
    intro A' s
    obtain ⟨_, _, rfl, _, s⟩ := Par.node_inv rfl s
    obtain ⟨a', b', rfl, ha, hb⟩ := Par.node_inv rfl s
    have : Join a b = Join a' b' := by
      exact propext ⟨fun h => ((Join.one ha).symm.trans h).trans (.one hb), fun h => ((Join.one ha).trans h).trans (Join.one hb).symm⟩
    rw [this]
    exact .eq _ _ _
  | part y x =>
    intro A' s
    obtain ⟨y', x', rfl, hy, hx⟩ := Par.node_inv rfl s
    have : PartOf y x = PartOf y' x' :=
      propext ⟨fun h => h.join (.one hy) (.one hx), fun h => h.join (Join.one hy).symm (Join.one hx).symm⟩
    rw [this]
    exact .part _ _
  | nullable _ ih => intro A' s; obtain ⟨_, _, rfl, hA, _⟩ := Par.node_inv rfl s; exact .nullable (ih hA)
  | such _ ih =>
    intro A' s
    obtain ⟨_, _, rfl, hA, ht⟩ := Par.bind_inv s
    rw [Meaning.such_congr ht]
    exact .such (ih hA)
  | boxOf A r =>
    intro A' s
    obtain ⟨B, _, rfl, hA, _⟩ := Par.node_inv rfl s
    have same (A' : Term) : Join A A' = Join B A' := propext ⟨(Join.one hA).symm.trans, (Join.one hA).trans⟩
    have : Meaning.box A = Meaning.box B := by simp only [Meaning.box, same]
    rw [this]
    exact .boxOf _ _
  | effect Q R =>
    intro A' s
    obtain ⟨Q', R', rfl, hQ, hR⟩ := Par.node_inv rfl s
    rw [Meaning.effect_congr (.one hQ) (.one hR)]
    exact .effect _ _
  | resumption R B =>
    intro A' s
    obtain ⟨R', B', rfl, hR, hB⟩ := Par.node_inv rfl s
    rw [Meaning.resumption_congr (.one hR) (.one hB)]
    exact .resumption _ _
  | sort h => intro A' s; cases s; exact .sort h
  | function h _ ih => intro A' s; exact .function (s.ending h) (ih s)
  | retProg _ ih => intro A' s; obtain ⟨_, _, rfl, hB, _⟩ := Par.node_inv rfl s; exact .retProg (ih hB)
  | retTotal _ ih => intro A' s; obtain ⟨_, _, rfl, hB, _⟩ := Par.node_inv rfl s; exact .retTotal (ih hB)
  | all _ ih => intro A' s; obtain ⟨_, _, rfl, hB, _⟩ := Par.node_inv rfl s; exact .all (ih hB)
  | pi _ hF _ ihA ihT =>
    intro A' s
    obtain ⟨_, _, rfl, hA, hT⟩ := Par.bind_inv s
    exact .pi (ihA hA) hF fun a R ha hR => ihT a R ha hR (hT.inst (.refl a))
  | @data d D ps K J hD hp hn leaves closed hJ _ =>
    intro A' s
    cases s with
    | node hf hs =>
      cases hf
      have j : Join (dataType d _) (dataType d _) := (Join.refl _).node (.one hs)
      rw [Meaning.data_congr (.one hs) (hs.argCount hp) fun a => ⟨fun h => h.join closed j, fun h => h.join closed j.symm⟩]
      exact .data hD (Par.isArgs hp hs) (hn.trans (hs.argCount hp).symm) leaves closed (closed.join hJ j)
  | fieldsEnd => intro A' s; obtain ⟨_, _, rfl, _, _⟩ := Par.node_inv rfl s; exact .fieldsEnd _ _ _
  | fieldsPi _ hF _ ihA ihT =>
    intro A' s
    obtain ⟨_, _, rfl, hA, hT⟩ := Par.bind_inv s
    exact .fieldsPi (ihA hA) hF fun a R ha hR => ihT a R ha hR (hT.inst (.refl a))
  | fieldsCell _ _ ihA ihT =>
    intro A' s
    obtain ⟨_, _, rfl, hA, hT⟩ := Par.bind_inv s
    rw [FieldMeaning.cell_congr _ (.one hA)]
    exact .fieldsCell (ihA hA) fun a => ihT a (hT.inst (.refl a))

/-! ### The meaning of each form -/

/-- For a function type, the meaning comes from the meaning of its calls. -/
theorem function_inv {T : Term} {b : Bool} {n : Nat} (hb : T.ending = some (b, n)) {P : Meaning} (h : Interp U l T (.type P)) :
    ∃ R, Interp U l T (.call R) ∧ P = .function b n R := by
  generalize hS : Sense.type P = S at h
  induction h with
  | step s _ ih =>
    cases hS
    obtain ⟨R, hR, hP⟩ := ih (s.ending hb) rfl
    exact ⟨R, .step s hR, hP⟩
  | function h hR => cases hS; rw [hb] at h; cases h; exact ⟨_, hR, rfl⟩
  | retProg | retTotal | all | pi | fieldsEnd | fieldsPi | fieldsCell => cases hS
  | _ => cases hb

/-- A form that only steps to itself has the meaning that its own rule gives. -/
theorem atom_inv {a : Atom} {P : Meaning} (h : Interp U l (atom a) (.type P)) :
    (∃ b, a = .base b ∧ P = baseMeaning b) ∨ (a = .false ∧ P = .empty) ∨ ∃ s, a = .sort s ∧ s.number < l ∧ P = .terms (U s) := by
  generalize hA : atom a = A at h
  generalize hS : Sense.type P = S at h
  induction h with
  | step s _ ih => subst hA; cases s; exact ih rfl hS
  | base b => cases hA; cases hS; exact .inl ⟨b, rfl, rfl⟩
  | falsum => cases hA; cases hS; exact .inr (.inl ⟨rfl, rfl⟩)
  | sort h => cases hA; cases hS; exact .inr (.inr ⟨_, rfl, h, rfl⟩)
  | function h => subst hA; cases h
  | _ => cases hA

theorem eq_inv {A s : Term} {P : Meaning} (h : Interp U l (node .eq A s) (.type P)) :
    ∀ {a b}, s = node .sides a b → P = .terms fun _ => Join a b := by
  generalize hA : node .eq A s = E at h
  generalize hS : Sense.type P = S at h
  induction h generalizing A s with
  | step s' _ ih =>
    subst hA
    intro a b hs
    subst hs
    obtain ⟨_, _, rfl, _, h⟩ := Par.node_inv rfl s'
    obtain ⟨a', b', rfl, ha, hb⟩ := Par.node_inv rfl h
    rw [ih rfl hS rfl]
    congr 1
    funext _
    exact propext ⟨fun h => ((Join.one ha).trans h).trans (Join.one hb).symm, fun h => ((Join.one ha).symm.trans h).trans (.one hb)⟩
  | eq => cases hA; cases hS; intro a b h; cases h; rfl
  | function h => subst hA; cases h
  | _ => cases hA

theorem nullable_inv {A r : Term} {P : Meaning} (h : Interp U l (node .nullable A r) (.type P)) :
    ∃ Q, Interp U l A (.type Q) ∧ P = Q.nullable := by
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
    exact ⟨Q, .step hA hQ, by rw [hP, Meaning.such_congr ht]⟩
  | such h => cases hA; cases hS; exact ⟨_, h, rfl⟩
  | function h => subst hA; cases h
  | _ => cases hA

theorem part_inv {y x : Term} {P : Meaning} (h : Interp U l (Term.part y x) (.type P)) : P = .terms fun _ => PartOf y x := by
  generalize hA : Term.part y x = E at h
  generalize hS : Sense.type P = S at h
  induction h generalizing y x with
  | step s _ ih =>
    subst hA
    obtain ⟨_, _, rfl, hy, hx⟩ := Par.node_inv rfl s
    rw [ih rfl hS]
    congr
    funext _
    exact propext ⟨fun h => h.join (Join.one hy).symm (Join.one hx).symm, fun h => h.join (.one hy) (.one hx)⟩
  | part => cases hA; cases hS; rfl
  | function h => subst hA; cases h
  | _ => cases hA

theorem box_inv {A r : Term} {P : Meaning} (h : Interp U l (node .boxOf A r) (.type P)) : P = .box A := by
  generalize hA : node .boxOf A r = E at h
  generalize hS : Sense.type P = S at h
  induction h generalizing A r with
  | step s _ ih =>
    subst hA
    obtain ⟨B, _, rfl, hA, _⟩ := Par.node_inv rfl s
    rw [ih rfl hS]
    have same (A' : Term) : Join B A' = Join A A' := propext ⟨(Join.one hA).trans, (Join.one hA).symm.trans⟩
    simp only [Meaning.box, same]
  | boxOf => cases hA; cases hS; rfl
  | function h => subst hA; cases h
  | _ => cases hA

theorem effect_inv {A r : Term} {P : Meaning} (h : Interp U l (node .effect A r) (.type P)) : P = .effect A r := by
  generalize hA : node .effect A r = E at h
  generalize hS : Sense.type P = S at h
  induction h generalizing A r with
  | step s _ ih =>
    subst hA
    obtain ⟨_, _, rfl, hQ, hR⟩ := Par.node_inv rfl s
    rw [ih rfl hS, Meaning.effect_congr (.one hQ) (.one hR)]
  | effect => cases hA; cases hS; rfl
  | function h => subst hA; cases h
  | _ => cases hA

theorem resumption_inv {A r : Term} {P : Meaning} (h : Interp U l (node .resumption A r) (.type P)) : P = .resumption A r := by
  generalize hA : node .resumption A r = E at h
  generalize hS : Sense.type P = S at h
  induction h generalizing A r with
  | step s _ ih =>
    subst hA
    obtain ⟨_, _, rfl, hQ, hR⟩ := Par.node_inv rfl s
    rw [ih rfl hS, Meaning.resumption_congr (.one hQ) (.one hR)]
  | resumption => cases hA; cases hS; rfl
  | function h => subst hA; cases h
  | _ => cases hA

/-- The three forms of a function type. -/
def IsTele : Term → Prop
  | Term.bind (.pi _) _ _ | node (.ret _) _ _ | node .all _ _ => True
  | _ => False

theorem IsTele.par {A B : Term} (h : IsTele A) (s : Par A B) : IsTele B := by
  unfold IsTele at h
  split at h
  · obtain ⟨_, _, rfl, _, _⟩ := Par.bind_inv s; trivial
  · obtain ⟨_, _, rfl, _, _⟩ := Par.node_inv rfl s; trivial
  · obtain ⟨_, _, rfl, _, _⟩ := Par.node_inv rfl s; trivial
  · exact h.elim

/-- A function type has a meaning for calls, also if its end must still be evaluated. -/
theorem function_head {T : Term} {P : Meaning} (h : Interp U l T (.type P)) : IsTele T →
    ∃ R b n T', Interp U l T (.call R) ∧ P = .function b n R ∧ Steps T T' ∧ T'.ending = some (b, n) := by
  generalize hS : Sense.type P = S at h
  induction h with
  | @step A B _ s _ ih =>
    intro ht
    obtain ⟨R, b, n, T', hR, hP, steps, hb⟩ := ih hS (ht.par s)
    exact ⟨R, b, n, T', .step s hR, hP, .head s steps, hb⟩
  | function hb h => cases hS; intro _; exact ⟨_, _, _, _, h, rfl, .refl _, hb⟩
  | retProg | retTotal | all | pi | fieldsEnd | fieldsPi | fieldsCell => cases hS
  | _ => intro ht; exact ht.elim

theorem retProg_inv {B r : Term} {R : CallMeaning} (h : Interp U l (node (.ret .prog) B r) (.call R)) :
    ∃ P, Interp U l B (.type P) ∧ R = .retProg P := by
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

theorem retTotal_inv {B r : Term} {R : CallMeaning} (h : Interp U l (node (.ret .total) B r) (.call R)) :
    ∃ P, Interp U l B (.type P) ∧ R = .retTotal P := by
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

theorem all_inv {B r : Term} {R : CallMeaning} (h : Interp U l (node .all B r) (.call R)) :
    ∃ P, Interp U l B (.type P) ∧ R = .retTotal P := by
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

theorem pi_inv {π : Count} {A T : Term} {R : CallMeaning} (h : Interp U l (Term.pi π A T) (.call R)) :
    ∃ (P : Meaning) (F : Term → CallMeaning → Prop), Interp U l A (.type P) ∧ (∀ a, P a → ∃ R, F a R) ∧
      (∀ a R, P a → F a R → Interp U l (T.inst a) (.call R)) ∧ R = .pi π P F := by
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

theorem fieldsPi_inv {π : Count} {A T : Term} {R : FieldMeaning} (h : Interp U l (Term.pi π A T) (.fields R)) :
    ∃ (P : Meaning) (F : Term → FieldMeaning → Prop), Interp U l A (.type P) ∧ (∀ a, P a → ∃ R, F a R) ∧
      (∀ a R, P a → F a R → Interp U l (T.inst a) (.fields R)) ∧ R = .cons π P F := by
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

theorem fieldsEnd_inv {ε : Mode} {B r : Term} {R : FieldMeaning} (h : Interp U l (node (.ret ε) B r) (.fields R)) : R = .nil := by
  generalize hA : node (.ret ε) B r = E at h
  generalize hS : Sense.fields R = S at h
  induction h generalizing B r with
  | step s _ ih => subst hA; obtain ⟨_, _, rfl, _, _⟩ := Par.node_inv rfl s; exact ih rfl hS
  | fieldsEnd => cases hS; rfl
  | fieldsPi | fieldsCell => cases hA
  | _ => cases hS

theorem fieldsCell_inv {A T : Term} {R : FieldMeaning} (h : Interp U l (Term.bind .cell A T) (.fields R)) :
    ∃ P R', Interp U l A (.type P) ∧ (∀ a, Interp U l (T.inst a) (.fields R')) ∧ R = .cell A R' := by
  generalize hA : Term.bind .cell A T = E at h
  generalize hS : Sense.fields R = S at h
  induction h generalizing A T with
  | step s _ ih =>
    subst hA
    obtain ⟨_, _, rfl, hA, hT⟩ := Par.bind_inv s
    obtain ⟨P, R', hP, h, hR⟩ := ih rfl hS
    exact ⟨P, R', .step hA hP, fun a => .step (hT.inst (.refl a)) (h a), hR.trans (FieldMeaning.cell_congr _ (.one hA)).symm⟩
  | fieldsCell hP h => cases hA; cases hS; exact ⟨_, _, hP, h, rfl⟩
  | fieldsEnd | fieldsPi => cases hA
  | _ => cases hS

theorem data_form {d : Nat} {ps : Term} (hp : IsArgs ps) {P : Meaning} (h : Interp U l (dataType d ps) (.type P)) :
    ∃ (D : Data) (K : Leaves) (J : Term → Prop), Decls.data d = some D ∧ D.ty.pis = ps.argCount ∧ (∀ A P, K A P → Interp U l A (.type P)) ∧
      Contained K J ∧ J (dataType d ps) ∧ P = .data d ps fun a => Within K (.term (dataType d ps) a) := by
  generalize hA : dataType d ps = E at h
  generalize hS : Sense.type P = S at h
  induction h generalizing ps with
  | step s _ ih =>
    subst hA
    cases s with
    | node hf hs =>
      cases hf
      obtain ⟨D, K, J, hD, hn, leaves, closed, hJ, hP⟩ := ih (Par.isArgs hp hs) rfl hS
      have j : Join (dataType d ps) (dataType d _) := (Join.refl _).node (.one hs)
      refine ⟨D, K, J, hD, hn.trans (hs.argCount hp), leaves, closed, closed.join hJ j.symm, ?_⟩
      rw [hP]
      exact (Meaning.data_congr (.one hs) (hs.argCount hp) fun a => ⟨fun h => h.join closed j, fun h => h.join closed j.symm⟩).symm
  | data hD _ hn leaves closed hJ => cases hA; cases hS; exact ⟨_, _, _, hD, hn, leaves, closed, hJ, rfl⟩
  | function h => subst hA; cases h
  | fieldsEnd | fieldsPi | fieldsCell => cases hS
  | _ => cases hA

def Sense.sameKind : Sense → Sense → Prop
  | .type _, .type _ | .call _, .call _ | .fields _, .fields _ => True
  | _, _ => False

/-! ### Members of data types

`Matches K J A S`: if everything inside of `A` is a leaf of `K` or in `J`, then `Within K` gives the members that the meaning `S` has. -/

def Matches (K : Leaves) (J : Term → Prop) (A : Term) : Sense → Prop
  | .type P => Covered K J (.type A) → ∀ a, Within K (.term A a) ↔ P a
  | .fields R => Covered K J (.fields A) → ∀ fs, Within K (.fields A fs) ↔ R fs
  | .call R => FunType .total A → Covered K J (.total A) → ∀ k, Within K (.calls A k) ↔ R k

/-- A type that is neither nullable, nor a data type, nor a function type. -/
def Plain (A : Term) : Prop := (∀ B r, ¬ Join A (node .nullable B r)) ∧ (∀ d ps, ¬ Join A (dataType d ps)) ∧ ∀ ε U, FunType ε U → ¬ Join A U

theorem not_function {A : Term} (h : ∀ x, Steps A x → x.ending = none) : ∀ ε U, FunType ε U → ¬ Join A U := by
  rintro ε U hU ⟨x, h1, h2⟩
  obtain ⟨_, he⟩ := hU.ending
  have := ending_steps h2 he
  rw [h x h1] at this
  cases this

theorem Plain.atom (a : Atom) : Plain (atom a) := by
  refine ⟨?_, ?_, not_function fun x h => by rw [h.atom_inv]; rfl⟩
  · rintro B r ⟨x, h1, h2⟩
    cases h1.atom_inv
    obtain ⟨_, _, e, _, _⟩ := Steps.node_inv rfl h2
    cases e
  · rintro d ps ⟨x, h1, h2⟩
    cases h1.atom_inv
    obtain ⟨_, e, _⟩ := data_steps h2
    cases e

theorem Plain.node {g : Tag} (hg : Par.Fixed g = true) (hn : g ≠ .nullable) (he : ∀ a b, (node g a b).ending = none) (a b : Term) :
    Plain (node g a b) := by
  refine ⟨?_, ?_, not_function fun x h => by obtain ⟨_, _, rfl, _, _⟩ := Steps.node_inv hg h; exact he _ _⟩
  · rintro B r ⟨x, h1, h2⟩
    obtain ⟨_, _, rfl, _, _⟩ := Steps.node_inv hg h1
    obtain ⟨_, _, e, _, _⟩ := Steps.node_inv rfl h2
    cases e
    exact hn rfl
  · rintro d ps ⟨x, h1, h2⟩
    obtain ⟨_, _, rfl, _, _⟩ := Steps.node_inv hg h1
    obtain ⟨_, e, _⟩ := data_steps h2
    cases e
    cases hg

theorem Plain.such (A test : Term) : Plain (Term.such A test) := by
  refine ⟨?_, ?_, not_function fun x h => by obtain ⟨_, _, rfl, _, _⟩ := Steps.bind_inv h; rfl⟩
  · rintro B r ⟨x, h1, h2⟩
    obtain ⟨_, _, rfl, _, _⟩ := Steps.bind_inv h1
    obtain ⟨_, _, e, _, _⟩ := Steps.node_inv rfl h2
    cases e
  · rintro d ps ⟨x, h1, h2⟩
    obtain ⟨_, _, rfl, _, _⟩ := Steps.bind_inv h1
    obtain ⟨_, e, _⟩ := data_steps h2
    cases e

/-- All functions belong to the type of a program. -/
theorem prog_all {T : Term} {R : CallMeaning} (h : Interp U l T (.call R)) (hp : FunType .prog T) : ∀ k, R k := by
  generalize hS : Sense.call R = S at h
  induction h generalizing R with
  | step s _ ih => exact ih (hp.step s) hS
  | retProg => cases hS; exact fun _ => trivial
  | retTotal | all => cases hp
  | pi _ _ _ _ ihT =>
    cases hS
    cases hp with
    | pi hp => exact fun k a R ha hR => ihT a R ha hR (hp.subst _) rfl _
  | _ => cases hS

section
variable {K : Leaves} {J : Term → Prop}

theorem leaf_iff {A a : Term} {P P' : Meaning} (u : ∀ P', K A P' → P' = P) (hK : K A P') : Within K (.term A a) ↔ P a := by
  cases u _ hK
  refine ⟨fun hw => ?_, .leaf hK⟩
  cases hw with
  | leaf hK' ha => cases u _ hK'; exact ha
  | nil hn | some hn | data hn | function hn | total hn => exact absurd hK (hn _)

theorem matches_plain (closed : Contained K J) {A : Term} {P : Meaning} (u : ∀ P', K A P' → P' = P) (plain : Plain A) : Matches K J A (.type P) := by
  intro hc a
  cases hc with
  | leaf hK => exact leaf_iff u hK
  | data hJ => obtain ⟨_, d, D, ps, j, _⟩ := closed.data hJ; exact absurd j (plain.2.1 d ps)
  | nullable _ j _ => exact absurd j (plain.1 _ _)
  | function _ j hp _ | total _ j hp _ => exact absurd j (plain.2.2 _ _ hp)

theorem matches_function (closed : Contained K J) {T : Term} {b : Bool} {n : Nat} {R : CallMeaning} (hb : T.ending = some (b, n))
    (hR : Interp U l T (.call R)) (hm : Matches K J T (.call R)) (u : ∀ P', K T P' → P' = .function b n R) : Matches K J T (.type (.function b n R)) := by
  intro hc a
  cases hc with
  | leaf hK => exact leaf_iff u hK
  | data hJ => obtain ⟨_, d, D, ps, j, _⟩ := closed.data hJ; exact absurd j (ending_not_data hb)
  | nullable _ j _ => exact absurd j (ending_not_nullable hb)
  | function hn j hp _ =>
    have hT := hp.join hb j
    obtain ⟨m, he⟩ := hT.ending
    rw [hb] at he
    cases he
    refine ⟨fun hw => ?_, fun h => .function hn j hp (h.1 rfl)⟩
    cases hw with
    | leaf hK => exact absurd hK (hn _)
    | nil _ j | some _ j => exact absurd j (ending_not_nullable hb)
    | data _ j => exact absurd j (ending_not_data hb)
    | function _ _ _ ha => exact ⟨fun _ => ha, prog_all hR hT _⟩
    | total _ j hp _ => cases hT.same (hp.join hb j)
  | total hn j hp hU =>
    have hT := hp.join hb j
    obtain ⟨m, he⟩ := hT.ending
    rw [hb] at he
    cases he
    have calls := hm hT (hU.joinTotal j.symm)
    refine ⟨fun hw => ?_, fun h => .total hn (.refl _) hT (h.1 rfl) ((calls _).mpr h.2)⟩
    cases hw with
    | leaf hK => exact absurd hK (hn _)
    | nil _ j | some _ j => exact absurd j (ending_not_nullable hb)
    | data _ j => exact absurd j (ending_not_data hb)
    | function _ j hp _ => cases hT.same (hp.join hb j)
    | total _ j _ ha hc => exact ⟨fun _ => ha, (calls _).mp (hc.joinCalls j.symm)⟩

theorem matches_step (closed : Contained K J) {A B : Term} (s : Par A B) {S : Sense} (h : Matches K J B S) : Matches K J A S := by
  cases S with
  | type P => exact fun hc a => ⟨fun hw => (h (hc.join closed (.one s)) a).mp (hw.join closed (.one s)),
      fun ha => ((h (hc.join closed (.one s)) a).mpr ha).join closed (Join.one s).symm⟩
  | call R =>
    exact fun ht hc k => ⟨fun hw => (h (ht.step s) (hc.joinTotal (.one s)) k).mp (hw.joinCalls (.one s)),
      fun hk => ((h (ht.step s) (hc.joinTotal (.one s)) k).mpr hk).joinCalls (Join.one s).symm⟩
  | fields R => exact fun hc a => ⟨fun hw => (h (hc.joinFields (.one s)) a).mp (hw.joinFields (.one s)),
      fun ha => ((h (hc.joinFields (.one s)) a).mpr ha).joinFields (Join.one s).symm⟩

theorem matches_nullable (closed : Contained K J) {A r : Term} {P : Meaning} (u : ∀ P', K (node .nullable A r) P' → P' = P.nullable)
    (h : Matches K J A (.type P)) : Matches K J (node .nullable A r) (.type P.nullable) := by
  intro hc a
  by_cases hl : ∃ P, K (node .nullable A r) P
  · obtain ⟨P', hP⟩ := hl
    exact leaf_iff u hP
  have hn : K.None (node .nullable A r) := fun P hP => hl ⟨P, hP⟩
  have hA := h (hc.of_nullable closed hn (.refl _)) a
  constructor
  · intro hw
    cases hw with
    | leaf hK => exact absurd hK (hn _)
    | nil _ _ ha => exact .inl ha
    | some _ j ha => exact .inr (hA.mp (ha.join closed j.nullable_inv.symm))
    | data _ j => exact absurd j Join.nullable_data
    | function _ j hp | total _ j hp => obtain ⟨_, he⟩ := hp.ending; exact absurd j.symm (ending_not_nullable he)
  · rintro (ha | ha)
    · exact .nil hn (.refl _) ha
    · exact .some hn (.refl _) (hA.mpr ha)

theorem matches_ret (closed : Contained K J) {B r : Term} {P : Meaning} (h : Matches K J B (.type P)) :
    Matches K J (node (.ret .total) B r) (.call (.retTotal P)) := by
  intro _ hc k
  have hB := h (hc.of_totalEnd closed (.refl _)) (k done)
  refine ⟨fun hw => ?_, fun hk => .callsEnd (.refl _) (hB.mpr hk)⟩
  cases hw with
  | callsEnd j hk => exact hB.mp (hk.join closed j.ret_inv.2.symm)
  | callsPi j => exact absurd j.symm Join.pi_ret

theorem matches_call (closed : Contained K J) {π : Count} {A T : Term} {P : Meaning} {F : Term → CallMeaning → Prop}
    (u : ∀ P', K A P' → P' = P) (hF : ∀ a, P a → ∃ R, F a R) (hT : ∀ a R, P a → F a R → Matches K J (T.inst a) (.call R)) :
    Matches K J (Term.pi π A T) (.call (.pi π P F)) := by
  intro ht hc k
  obtain ⟨_, hK, cT⟩ := hc.of_totalPi closed (.refl _)
  cases u _ hK
  cases ht with | pi ht =>
  constructor
  · intro hw a R ha hR
    cases hw with
    | callsEnd j => exact absurd j Join.pi_ret
    | callsPi j hK' hU =>
      obtain ⟨rfl, jA, jT⟩ := j.pi_inv
      cases u _ (closed.leaf hK' jA.symm)
      exact (hT a R ha hR (ht.subst _) (cT a ha) _).mp ((hU a ha).joinCalls (jT.symm.inst a))
  · intro hk
    refine .callsPi (.refl _) hK fun a ha => ?_
    obtain ⟨R, hR⟩ := hF a ha
    exact (hT a R ha hR (ht.subst _) (cT a ha) _).mpr (hk a R ha hR)

theorem matches_end (ε : Mode) (B r : Term) : Matches K J (node (.ret ε) B r) (.fields .nil) := by
  intro _ fs
  constructor
  · intro hw
    cases hw with
    | fieldsEnd => rfl
    | fieldsCons j => exact absurd j.symm Join.pi_ret
    | fieldsCell j => exact absurd j.symm Join.bind_ret
  · rintro rfl
    exact .fieldsEnd (.refl _)

theorem matches_pi (closed : Contained K J) {π : Count} {A T : Term} {P : Meaning} {F : Term → FieldMeaning → Prop} (hF : ∀ a, P a → ∃ R, F a R)
    (hA : Matches K J A (.type P)) (hT : ∀ a R, P a → F a R → Matches K J (T.inst a) (.fields R)) :
    Matches K J (Term.pi π A T) (.fields (.cons π P F)) := by
  intro hc fs
  obtain ⟨cA, cT⟩ := hc.of_pi closed (.refl _)
  constructor
  · intro hw
    cases hw with
    | fieldsEnd j => exact absurd j Join.pi_ret
    | fieldsCell j => cases j.bind_inv.1
    | fieldsCons j ha hr =>
      obtain ⟨rfl, jA, jT⟩ := j.pi_inv
      have ha := ha.join closed jA.symm
      have hP := (hA cA _).mp ha
      obtain ⟨R, hR⟩ := hF _ hP
      exact ⟨_, _, R, rfl, hP, hR, (hT _ R hP hR (cT _ ha) _).mp (hr.joinFields (jT.symm.inst _))⟩
  · rintro ⟨a, rest, R, rfl, ha, hR, hr⟩
    have hw := (hA cA a).mpr ha
    exact .fieldsCons (.refl _) hw ((hT a R ha hR (cT a hw) rest).mpr hr)

theorem matches_cell (closed : Contained K J) {A T : Term} {R : FieldMeaning} (hT : ∀ a, Matches K J (T.inst a) (.fields R)) :
    Matches K J (Term.bind .cell A T) (.fields (.cell A R)) := by
  intro hc fs
  obtain ⟨_, cT⟩ := hc.of_cell closed (.refl _)
  constructor
  · intro hw
    cases hw with
    | fieldsEnd j => exact absurd j Join.bind_ret
    | fieldsCons j => cases j.bind_inv.1
    | fieldsCell j ha hr => exact ⟨_, _, rfl, ⟨_, ha⟩, (hT _ (cT _) _).mp (hr.joinFields (j.bind_inv.2.2.symm.inst _))⟩
  · rintro ⟨a, rest, rfl, ⟨n, ha⟩, hr⟩
    exact .fieldsCell (.refl _) ha ((hT a (cT a) rest).mpr hr)

/-- The leaves that explain one data type give the same members to every type inside, for each way to explain that type. -/
theorem matches_of (closed : Contained K J) (u : ∀ A P, K A P → ∀ P', Interp U l A (.type P') → P' = P)
    (c : ∀ A P, K A P → ∀ K' J', Contained K' J' → (∀ A P, K' A P → Interp U l A (.type P)) → Matches K' J' A (.type P)) {A : Term} {S : Sense}
    (h : Interp U l A S) : Matches K J A S := by
  induction h with
  | step s _ ih => exact matches_step closed s ih
  | base b => exact matches_plain closed (fun P' hK => (u _ _ hK _ (.base b)).symm) (.atom _)
  | falsum => exact matches_plain closed (fun P' hK => (u _ _ hK _ .falsum).symm) (.atom _)
  | sort h => exact matches_plain closed (fun P' hK => (u _ _ hK _ (.sort h)).symm) (.atom _)
  | eq A a b => exact matches_plain closed (fun P' hK => (u _ _ hK _ (.eq _ _ _)).symm) (.node rfl (by decide) (fun _ _ => rfl) _ _)
  | part => exact matches_plain closed (fun P' hK => (u _ _ hK _ (.part _ _)).symm) (.node rfl (by decide) (fun _ _ => rfl) _ _)
  | boxOf => exact matches_plain closed (fun P' hK => (u _ _ hK _ (.boxOf _ _)).symm) (.node rfl (by decide) (fun _ _ => rfl) _ _)
  | effect => exact matches_plain closed (fun P' hK => (u _ _ hK _ (.effect _ _)).symm) (.node rfl (by decide) (fun _ _ => rfl) _ _)
  | resumption => exact matches_plain closed (fun P' hK => (u _ _ hK _ (.resumption _ _)).symm) (.node rfl (by decide) (fun _ _ => rfl) _ _)
  | such h => exact matches_plain closed (fun P' hK => (u _ _ hK _ (.such h)).symm) (.such _ _)
  | nullable h ih => exact matches_nullable closed (fun P' hK => (u _ _ hK _ (.nullable h)).symm) ih
  | function hb h ih => exact matches_function closed hb h ih fun P' hK => (u _ _ hK _ (.function hb h)).symm
  | retProg | all => intro ht; cases ht
  | retTotal _ ih => exact matches_ret closed ih
  | pi hA hF _ _ ihT => exact matches_call closed (fun P' hK => (u _ _ hK _ hA).symm) hF ihT
  | fieldsEnd => exact matches_end _ _ _
  | fieldsPi _ hF _ ihA ihT => exact matches_pi closed hF ihA ihT
  | fieldsCell _ _ _ ihT => exact matches_cell closed ihT
  | @data d D ps K2 J2 hD hp hn leaves closed2 hJ ih =>
    intro hc a
    have hc2 : Covered K2 J2 (.type (dataType d ps)) := .data hJ
    refine ⟨fun hw => ?_, fun hw => ?_⟩
    · exact Within.transfer closed closed2 (fun A P P' hK hK' => (u A P hK P' (leaves A P' hK')).symm) (fun A P hK hc a ha => (c A P hK K2 J2 closed2 leaves hc a).mpr ha)
        (fun A P hK hc a ha => (ih A P hK hc a).mp ha) hw hc hc2
    · exact Within.transfer closed2 closed (fun A P P' hK hK' => u A P' hK' P (leaves A P hK)) (fun A P hK hc a ha => (ih A P hK hc a).mpr ha)
        (fun A P hK hc a ha => (c A P hK K2 J2 closed2 leaves hc a).mp ha) hw hc2 hc
end

/-- A type has only one meaning, and `Within` agrees with it. -/
theorem settled {A : Term} {S : Sense} (h : Interp U l A S) : (∀ {S'}, Interp U l A S' → Sense.sameKind S S' → S = S') ∧
    ∀ K J, Contained K J → (∀ A P, K A P → Interp U l A (.type P)) → Matches K J A S := by
  have finish {A : Term} {P : Meaning} (u : ∀ {S'}, Interp U l A S' → Sense.sameKind (.type P) S' → .type P = S') (plain : Plain A) :
      (∀ {S'}, Interp U l A S' → Sense.sameKind (.type P) S' → .type P = S') ∧
        ∀ K J, Contained K J → (∀ A P, K A P → Interp U l A (.type P)) → Matches K J A (.type P) :=
    ⟨u, fun K J closed leaves => matches_plain closed (fun P' hK => by cases u (leaves _ _ hK) trivial; rfl) plain⟩
  induction h with
  | step s _ ih =>
    refine ⟨?_, fun K J closed leaves => matches_step closed s (ih.2 K J closed leaves)⟩
    intro S' h' k
    exact ih.1 (h'.forward s) k
  | base b =>
    refine finish ?_ (.atom _)
    intro S' h' k
    cases S' with
    | call | fields => cases k
    | type P =>
      rcases atom_inv h' with ⟨_, h, rfl⟩ | ⟨h, _⟩ | ⟨_, h, _⟩ <;> cases h
      rfl
  | falsum =>
    refine finish ?_ (.atom _)
    intro S' h' k
    cases S' with
    | call | fields => cases k
    | type P =>
      rcases atom_inv h' with ⟨_, h, _⟩ | ⟨_, rfl⟩ | ⟨_, h, _⟩
      · cases h
      · rfl
      · cases h
  | sort =>
    refine finish ?_ (.atom _)
    intro S' h' k
    cases S' with
    | call | fields => cases k
    | type P =>
      rcases atom_inv h' with ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨_, h, _, rfl⟩ <;> cases h
      rfl
  | eq =>
    refine finish ?_ (.node rfl (by decide) (fun _ _ => rfl) _ _)
    intro S' h' k
    cases S' with
    | call | fields => cases k
    | type P => rw [eq_inv h' rfl]
  | part =>
    refine finish ?_ (.node rfl (by decide) (fun _ _ => rfl) _ _)
    intro S' h' k
    cases S' with
    | call | fields => cases k
    | type P => rw [part_inv h']
  | @nullable A r P _ ih =>
    have u : ∀ {S'}, Interp U l (node .nullable A r) S' → Sense.sameKind (.type P.nullable) S' → .type P.nullable = S' := by
      intro S' h' k
      cases S' with
      | call | fields => cases k
      | type P =>
        obtain ⟨Q, hQ, rfl⟩ := nullable_inv h'
        cases ih.1 hQ trivial
        rfl
    exact ⟨u, fun K J closed leaves => matches_nullable closed (fun P' hK => by cases u (leaves _ _ hK) trivial; rfl) (ih.2 K J closed leaves)⟩
  | such _ ih =>
    refine finish ?_ (.such _ _)
    intro S' h' k
    cases S' with
    | call | fields => cases k
    | type P =>
      obtain ⟨Q, hQ, rfl⟩ := such_inv h'
      cases ih.1 hQ trivial
      rfl
  | boxOf =>
    refine finish ?_ (.node rfl (by decide) (fun _ _ => rfl) _ _)
    intro S' h' k
    cases S' with
    | call | fields => cases k
    | type P => rw [box_inv h']
  | effect =>
    refine finish ?_ (.node rfl (by decide) (fun _ _ => rfl) _ _)
    intro S' h' k
    cases S' with
    | call | fields => cases k
    | type P => rw [effect_inv h']
  | resumption =>
    refine finish ?_ (.node rfl (by decide) (fun _ _ => rfl) _ _)
    intro S' h' k
    cases S' with
    | call | fields => cases k
    | type P => rw [resumption_inv h']
  | @function T R b n hb hR ih =>
    have u : ∀ {S'}, Interp U l T S' → Sense.sameKind (.type (.function b n R)) S' → .type (.function b n R) = S' := by
      intro S' h' k
      cases S' with
      | call | fields => cases k
      | type P =>
        obtain ⟨R, hR, rfl⟩ := function_inv hb h'
        cases ih.1 hR trivial
        rfl
    exact ⟨u, fun K J closed leaves => matches_function closed hb hR (ih.2 K J closed leaves) fun P' hK => by cases u (leaves _ _ hK) trivial; rfl⟩
  | retProg _ ih =>
    refine ⟨?_, fun _ _ _ _ ht => by cases ht⟩
    intro S' h' k
    cases S' with
    | type | fields => cases k
    | call R =>
      obtain ⟨P, hP, rfl⟩ := retProg_inv h'
      cases ih.1 hP trivial
      rfl
  | retTotal _ ih =>
    refine ⟨?_, fun K J closed leaves => matches_ret closed (ih.2 K J closed leaves)⟩
    intro S' h' k
    cases S' with
    | type | fields => cases k
    | call R =>
      obtain ⟨P, hP, rfl⟩ := retTotal_inv h'
      cases ih.1 hP trivial
      rfl
  | all _ ih =>
    refine ⟨?_, fun _ _ _ _ ht => by cases ht⟩
    intro S' h' k
    cases S' with
    | type | fields => cases k
    | call R =>
      obtain ⟨P, hP, rfl⟩ := all_inv h'
      cases ih.1 hP trivial
      rfl
  | pi _ hF _ ihA ihT =>
    refine ⟨?_, fun K J closed leaves => matches_call closed (fun P' hK => by cases ihA.1 (leaves _ _ hK) trivial; rfl) hF
      fun a R ha hR => (ihT a R ha hR).2 K J closed leaves⟩
    intro S' h' k
    cases S' with
    | type | fields => cases k
    | call R =>
      obtain ⟨P, F', hA', hF', hT', rfl⟩ := pi_inv h'
      cases ihA.1 hA' trivial
      rw [CallMeaning.pi_congr fun a ha R => ?_]
      constructor
      · intro hR
        obtain ⟨R0, hR0⟩ := hF' a ha
        cases (ihT a R ha hR).1 (hT' a R0 ha hR0) trivial
        exact hR0
      · intro hR
        obtain ⟨R0, hR0⟩ := hF a ha
        cases (ihT a R0 ha hR0).1 (hT' a R ha hR) trivial
        exact hR0
  | @data d D ps K1 J1 hD hp hn leaves1 closed1 hJ ih =>
    have known {A : Term} {S : Sense} (h : Interp U l A S) : Matches K1 J1 A S :=
      matches_of closed1 (fun A P hK P' h' => by cases (ih A P hK).1 h' trivial; rfl) (fun A P hK => (ih A P hK).2) h
    refine ⟨?_, fun K J closed leaves hc a => ?_⟩
    · intro S' h' k
      cases S' with
      | call | fields => cases k
      | type P =>
        have same := known h' (.data hJ)
        obtain ⟨_, K2, J2, _, _, _, _, _, rfl⟩ := data_form hp h'
        exact congrArg _ (Meaning.data_congr (.refl _) rfl same)
    · have hc1 : Covered K1 J1 (.type (dataType d ps)) := .data hJ
      refine ⟨fun hw => ?_, fun hw => ?_⟩
      · exact Within.transfer closed closed1 (fun A P P' hK hK' => by cases (ih A P' hK').1 (leaves A P hK) trivial; rfl)
          (fun A P hK hc a ha => (known (leaves A P hK) hc a).mpr ha)
          (fun A P hK hc a ha => ((ih A P hK).2 K J closed leaves hc a).mp ha) hw hc hc1
      · exact Within.transfer closed1 closed (fun A P P' hK hK' => by cases (ih A P hK).1 (leaves A P' hK') trivial; rfl)
          (fun A P hK hc a ha => ((ih A P hK).2 K J closed leaves hc a).mpr ha)
          (fun A P hK hc a ha => (known (leaves A P hK) hc a).mp ha) hw hc1 hc
  | fieldsEnd =>
    refine ⟨?_, fun _ _ _ _ => matches_end _ _ _⟩
    intro S' h' k
    cases S' with
    | type | call => cases k
    | fields R => rw [fieldsEnd_inv h']
  | fieldsPi _ hF _ ihA ihT =>
    refine ⟨?_, fun K J closed leaves => matches_pi closed hF (ihA.2 K J closed leaves) fun a R ha hR => (ihT a R ha hR).2 K J closed leaves⟩
    intro S' h' k
    cases S' with
    | type | call => cases k
    | fields R =>
      obtain ⟨P, F', hA', hF', hT', rfl⟩ := fieldsPi_inv h'
      cases ihA.1 hA' trivial
      rw [FieldMeaning.cons_congr fun a ha R => ?_]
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
    refine ⟨?_, fun K J closed leaves => matches_cell closed fun a => (ihT a).2 K J closed leaves⟩
    intro S' h' k
    cases S' with
    | type | call => cases k
    | fields R =>
      obtain ⟨_, R', _, hT', rfl⟩ := fieldsCell_inv h'
      cases (ihT hole).1 (hT' hole) trivial
      rfl

/-- **A type has only one meaning.** -/
theorem unique {A : Term} {S : Sense} (h : Interp U l A S) {S' : Sense} (h' : Interp U l A S') (k : Sense.sameKind S S') : S = S' :=
  h.settled.1 h' k

/-- Types with a common result have the same meaning. -/
theorem join {A B : Term} {S : Sense} (h : Interp U l A S) : Join A B → Interp U l B S := by
  have fwd : ∀ {A B : Term}, Steps A B → Interp U l A S → Interp U l B S := by
    intro A B s
    induction s with
    | refl => exact id
    | head step _ ih => exact fun h => ih (h.forward step)
  have bwd : ∀ {A B : Term}, Steps A B → Interp U l B S → Interp U l A S := by
    intro A B s
    induction s with
    | refl => exact id
    | head step _ ih => exact fun h => .step step (ih h)
  exact fun ⟨_, h1, h2⟩ => bwd h2 (fwd h1 h)

/-- If everything inside of a type is explained, the type has a meaning. -/
theorem of_covered {K : Leaves} {J : Term → Prop} (closed : Contained K J) (leaves : ∀ A P, K A P → Interp U l A (.type P)) {g : Covering}
    (h : Covered K J g) :
    match g with
    | .type A => ∃ P, Interp U l A (.type P)
    | .fields T => ∃ R, Interp U l T (.fields R)
    | .calls T | .total T => ∃ R, Interp U l T (.call R) := by
  induction h with
  | leaf hK => exact ⟨_, leaves _ _ hK⟩
  | data hJ =>
    obtain ⟨_, d, D, ps, j, hp, hD, hn, _⟩ := closed.data hJ
    exact ⟨_, (Interp.data hD hp hn leaves closed (closed.join hJ j)).join j.symm⟩
  | nullable _ j _ ih => obtain ⟨P, hP⟩ := ih; exact ⟨_, (Interp.nullable hP).join j.symm⟩
  | function _ j hp _ ih | total _ j hp _ ih =>
    obtain ⟨R, hR⟩ := ih
    obtain ⟨n, he⟩ := hp.ending
    exact ⟨_, (Interp.function he hR).join j.symm⟩
  | callsEnd j _ ih => obtain ⟨P, hP⟩ := ih; exact ⟨_, (Interp.retProg hP).join j.symm⟩
  | @callsPi T π A V j hA _ ihA ihU =>
    obtain ⟨P, hP⟩ := ihA
    refine ⟨_, (Interp.pi (F := fun a R => Interp U l (V.inst a) (.call R)) hP (fun a ha => ?_) fun _ _ _ h => h).join j.symm⟩
    exact ihU a ((hP.settled.2 K J closed leaves hA a).mpr ha)
  | totalEnd j _ ih => obtain ⟨P, hP⟩ := ih; exact ⟨_, (Interp.retTotal hP).join j.symm⟩
  | @totalPi T π A V P j hK _ ihU =>
    exact ⟨_, (Interp.pi (F := fun a R => Interp U l (V.inst a) (.call R)) (leaves _ _ hK) ihU fun _ _ _ h => h).join j.symm⟩
  | fieldsEnd j => exact ⟨_, (Interp.fieldsEnd _ _ _).join j.symm⟩
  | @fieldsPi T π A V j hA _ ihA ihU =>
    obtain ⟨P, hP⟩ := ihA
    refine ⟨_, (Interp.fieldsPi (F := fun a R => Interp U l (V.inst a) (.fields R)) hP (fun a ha => ?_) fun _ _ _ h => h).join j.symm⟩
    exact ihU a ((hP.settled.2 K J closed leaves hA a).mpr ha)
  | fieldsCell j hV _ _ ihA ih =>
    obtain ⟨P, hP⟩ := ihA
    obtain ⟨R, hR⟩ := ih
    exact ⟨_, (Interp.fieldsCell hP fun a => hR.join (hV a).symm).join j.symm⟩

/-- A value of a data type is a constructor with right fields. -/
theorem data_inv {d : Nat} {ps : Term} (hp : IsArgs ps) {P : Meaning} (h : Interp U l (dataType d ps) (.type P)) :
    ∃ (D : Data) (R : Nat → FieldMeaning), Decls.data d = some D ∧ D.ty.pis = ps.argCount ∧
      (∀ c C, D.ctors[c]? = some C → Interp U l (C.fieldsFor ps) (.fields (R c))) ∧ P = .data d ps P.mem ∧
      ∀ a, P a ↔ ∃ (c : Nat) (C : Ctor) (fs : Term), D.ctors[c]? = some C ∧ Join a (app (atom (.ctor d c C.cells)) (append ps fs)) ∧ R c fs := by
  obtain ⟨D, K, J, hD, hn, leaves, closed, hJ, rfl⟩ := data_form hp h
  have none := (closed.data hJ).1
  have inside {c : Nat} {C : Ctor} (hC : D.ctors[c]? = some C) : Covered K J (.fields (C.fieldsFor ps)) :=
    Covered.of_data closed (.data hJ) none (.refl _) hp hD hC
  have all : ∀ c : Nat, ∃ R : FieldMeaning, ∀ C : Ctor, D.ctors[c]? = some C → Interp U l (C.fieldsFor ps) (.fields R) := by
    intro c
    cases hC : D.ctors[c]? with
    | none => exact ⟨.nil, fun C h => by cases h⟩
    | some C => obtain ⟨R, hR⟩ := of_covered closed leaves (inside hC); exact ⟨R, fun C' h => by cases h; exact hR⟩
  obtain ⟨R, hR⟩ := Classical.axiomOfChoice all
  refine ⟨D, R, hD, hn, hR, rfl, fun a => ⟨fun hw => ?_, ?_⟩⟩
  · cases (show Within K (.term (dataType d ps) a) from hw) with
    | leaf hK => exact absurd hK (none _)
    | nil _ j | some _ j => exact absurd j.symm Join.nullable_data
    | function _ j hp | total _ j hp => obtain ⟨_, he⟩ := hp.ending; exact absurd j.symm (ending_not_data he)
    | @data _ _ _ qs c C fs _ _ j hq hD' hC ha hf =>
      obtain ⟨rfl, jp⟩ := j.data_inv
      rw [hD] at hD'
      cases hD'
      refine ⟨c, C, fs, hC, ha.trans ((Join.refl _).node (jp.symm.append hq hp fs)), ?_⟩
      exact ((hR c C hC).settled.2 K J closed leaves (inside hC) fs).mp (hf.joinFields (jp.symm.fieldsFor hq hp C))
  · rintro ⟨c, C, fs, hC, ha, hf⟩
    exact .data none (.refl _) hp hD hC ha (((hR c C hC).settled.2 K J closed leaves (inside hC) fs).mpr hf)

end Interp

/-! ## Levels -/

/-- What else holds for the types of a sort. Values of small types can be tested, and all proofs of a statement are alike. -/
def Extra : Level → Meaning → Prop
  | .type 0, P => ∀ v, P v → Canon v
  | .type _, _ => True
  | .prop _, P => ∀ v w, P v → P w

/-- The meanings of the sorts below a level: a sort means the types that have a meaning at its own level. -/
def Univ : Nat → Level → Term → Prop
  | 0, _, _ => False
  | n + 1, s, A => (s.number < n ∧ Univ n s A) ∨ (s.number = n ∧ ∃ P, Interp (Univ n) n A (.type P) ∧ Extra s P)

/-- `At l A S`: at level `l`, the type `A` has the meaning `S`. -/
abbrev At (l : Nat) : Term → Sense → Prop := Interp (Univ l) l

theorem univ_iff {n : Nat} {s : Level} (h : s.number < n) {A : Term} :
    Univ n s A ↔ ∃ P, At s.number A (.type P) ∧ Extra s P := by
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

theorem univ_same {m n : Nat} {s : Level} (hm : s.number < m) (hn : s.number < n) : Univ m s = Univ n s := by
  funext A
  exact propext ((univ_iff hm).trans (univ_iff hn).symm)

/-- A type keeps its meaning at higher levels. -/
theorem At.mono {l m : Nat} (hlm : l ≤ m) {A : Term} {S : Sense} (h : At l A S) : At m A S := by
  induction h with
  | step s _ ih => exact .step s ih
  | base b => exact .base b
  | falsum => exact .falsum
  | eq => exact .eq _ _ _
  | part => exact .part _ _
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
  | pi _ hF _ ihA ihT => exact .pi ihA hF ihT
  | data hD hp hn _ closed hJ ih => exact .data hD hp hn ih closed hJ
  | fieldsEnd => exact .fieldsEnd _ _ _
  | fieldsPi _ hF _ ihA ihT => exact .fieldsPi ihA hF ihT
  | fieldsCell _ _ ihA ihT => exact .fieldsCell ihA ihT

/-- The type `A` has the meaning `P`, at some level. -/
def Means (A : Term) (P : Meaning) : Prop := ∃ l, At l A (.type P)

/-- Calls of functions of type `T` have the meaning `R`, at some level. -/
def Calls (T : Term) (R : CallMeaning) : Prop := ∃ l, At l T (.call R)

theorem Means.unique {A : Term} {P Q : Meaning} : Means A P → Means A Q → P = Q := by
  rintro ⟨l, h⟩ ⟨m, h'⟩
  cases (h.mono (Nat.le_max_left l m)).unique (h'.mono (Nat.le_max_right l m)) trivial
  rfl

theorem Calls.unique {T : Term} {R R' : CallMeaning} : Calls T R → Calls T R' → R = R' := by
  rintro ⟨l, h⟩ ⟨m, h'⟩
  cases (h.mono (Nat.le_max_left l m)).unique (h'.mono (Nat.le_max_right l m)) trivial
  rfl

theorem Means.forward {A B : Term} {P : Meaning} (h : Means A P) (s : Steps A B) : Means B P := by
  induction s with
  | refl => exact h
  | head step _ ih => obtain ⟨l, h⟩ := h; exact ih ⟨l, h.forward step⟩

theorem Means.backward {A B : Term} {P : Meaning} (h : Means B P) (s : Steps A B) : Means A P := by
  induction s with
  | refl => exact h
  | head step _ ih => obtain ⟨l, h⟩ := ih h; exact ⟨l, .step step h⟩

/-- Types with a common result have the same meaning. -/
theorem Means.join {A B : Term} {P : Meaning} (h : Means A P) : Join A B → Means B P :=
  fun ⟨_, h1, h2⟩ => (h.forward h1).backward h2

theorem Means.function {T : Term} {R : CallMeaning} {b : Bool} {n : Nat} (hb : T.ending = some (b, n)) (h : Calls T R) :
    Means T (.function b n R) := by
  obtain ⟨l, h⟩ := h
  exact ⟨l, .function hb h⟩

theorem Means.function_inv {T : Term} {P : Meaning} {b : Bool} {n : Nat} (hb : T.ending = some (b, n)) (h : Means T P) :
    ∃ R, Calls T R ∧ P = .function b n R := by
  obtain ⟨l, h⟩ := h
  obtain ⟨R, hR, hP⟩ := h.function_inv hb
  exact ⟨R, ⟨l, hR⟩, hP⟩

/-! ## Terms with a common result belong to the same types -/

theorem Par.shapeSteps {v w : Term} {s : Shape} (h : v.shape = some s) (steps : Steps v w) : w.shape = some s := by
  induction steps with
  | refl => exact h
  | head step _ ih => exact ih (Par.shape h step)

theorem Join.shape {v w u : Term} {s : Shape} (j : Join v w) (h : Steps v u) (hu : u.shape = some s) :
    ∃ x, Steps w x ∧ x.shape = some s := by
  obtain ⟨c, h1, h2⟩ := j
  obtain ⟨d, h3, h4⟩ := h1.meet h
  exact ⟨d, h2.trans h3, Par.shapeSteps hu h4⟩

theorem Join.atom {v w : Term} {a : Atom} (j : Join v w) (h : Steps v (atom a)) : Steps w (atom a) := by
  obtain ⟨c, h1, h2⟩ := j
  obtain ⟨d, h3, h4⟩ := h1.meet h
  rw [h4.atom_inv] at h3
  exact h2.trans h3

theorem Canon.join {v w : Term} : Canon v → Join v w → Canon w := by
  rintro ⟨u, s, h, hu⟩ j
  obtain ⟨x, hx, hs⟩ := j.shape h hu
  exact ⟨x, s, hx, hs⟩

theorem baseMeaning_join {b : Base} {v w : Term} (h : baseMem b v) (j : Join v w) : baseMem b w := by
  cases b with
  | any => exact Canon.join h j
  | never => exact h
  | int | string | bool => obtain ⟨n, h⟩ := h; exact ⟨n, j.atom h⟩
  | void | nil | none => exact j.atom h
  | number | bigInt | float | other => obtain ⟨l, hl, h⟩ := h; exact ⟨l, hl, j.atom h⟩

theorem Agrees.join {a b : Term} {v : Value} : Agrees a v → Join a b → Agrees b v := by
  rintro ⟨w, s, h, hw, hv⟩ j
  obtain ⟨x, hx, hs⟩ := j.shape h hw
  exact ⟨x, s, hx, hs, hv⟩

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
  | .call R => (∀ k k', (∀ as, Join (k as) (k' as)) → R k → R k') ∧
      (∀ s k k' c, (∀ as, Join (k as) (k' as)) → R.real s k c → R.real s k' c) ∧ ∀ k c, Lasting fun s => R.real s k c
  | .fields R => (∀ as as', R as → Steps as as' → R as') ∧ (∀ s as as' parts, R.real s as parts → Steps as as' → R.real s as' parts) ∧
      ∀ as parts, Lasting fun s => R.real s as parts

theorem Respects.empty : Respects (.type .empty) := ⟨fun _ _ h _ => h, fun _ _ _ _ h _ => h, fun _ _ _ _ h _ => h⟩

theorem At.respects {l : Nat} {A : Term} {S : Sense} (h : At l A S) : Respects S := by
  induction h with
  | step _ _ ih => exact ih
  | base b =>
    refine ⟨fun v w => baseMeaning_join, fun s a b v => baseReal_join, fun a v => ?_⟩
    cases b with
    | any => exact AnyReal.lasting a v
    | _ => exact fun _ _ h _ => h
  | falsum => exact .empty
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
  | eq | part => exact ⟨fun _ _ h _ => h, fun _ _ _ _ h _ => h, fun _ _ _ _ h _ => h⟩
  | @such A test P _ ih =>
    have move {a b : Term} (j : Join a b) : Join (test.inst b) (test.inst a) := by
      obtain ⟨c, h1, h2⟩ := j
      have go {x y : Term} (h : Steps x y) : Steps (test.inst x) (test.inst y) := by
        induction h with
        | refl => exact .refl _
        | head step _ ih => exact .head ((Par.refl test).inst step) ih
      exact ⟨_, go h2, go h1⟩
    exact ⟨fun v w ⟨h, t⟩ j => ⟨ih.1 v w h j, (move j).trans t⟩, fun s a b v ⟨h, t⟩ j => ⟨ih.2.1 _ _ _ _ h j, (move j).trans t⟩,
      fun a v s t ⟨h, test⟩ ht => ⟨ih.2.2 _ _ _ _ h ht, test⟩⟩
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
  | @sort s h =>
    refine ⟨?_, fun _ _ _ _ h _ => h, fun _ _ _ _ h _ => h⟩
    intro v w hv j
    obtain ⟨P, hP, extra⟩ := (univ_iff h).mp hv
    obtain ⟨c, h1, h2⟩ := j
    refine (univ_iff h).mpr ⟨P, ?_, extra⟩
    have fwd : ∀ {A B}, Steps A B → At s.number A (.type P) → At s.number B (.type P) := by
      intro A B s
      induction s with
      | refl => exact id
      | head step _ ih => exact fun h => ih (h.forward step)
    have bwd : ∀ {A B}, Steps A B → At s.number B (.type P) → At s.number A (.type P) := by
      intro A B s
      induction s with
      | refl => exact id
      | head step _ ih => exact fun h => .step step (ih h)
    exact bwd h2 (fwd h1 hP)
  | function _ _ ih =>
    refine ⟨?_, ?_, ?_⟩
    · rintro v w ⟨hf, hR⟩ j
      refine ⟨fun hb => ?_, ih.1 _ _ (fun as => j.node (.refl as)) hR⟩
      obtain ⟨u, h, hu⟩ := hf hb
      exact j.shape h hu
    · rintro n a b v ⟨ha, hk, hR⟩ j
      exact ⟨ha.join j, hk, ih.2.1 _ _ _ _ (fun as => j.node (.refl as)) hR⟩
    · rintro a v s t ⟨ha, hk, hR⟩ ht
      exact ⟨ha, hk, ih.2.2 _ _ _ _ hR ht⟩
  | retProg _ _ => exact ⟨fun _ _ _ h => h, fun _ _ _ _ _ h => h, fun _ _ _ _ h ht u hu => h u (Stage.le_trans hu ht)⟩
  | retTotal _ ih | all _ ih =>
    refine ⟨fun k k' j h => ih.1 _ _ h (j done), fun s k k' c j h t ht frames hf => ?_, fun _ _ _ _ h ht u hu => h u (Stage.le_trans hu ht)⟩
    exact h t ht frames (hf.weaken fun u v hv => ih.2.1 _ _ _ _ hv (j done))
  | pi _ _ _ _ ihT =>
    refine ⟨?_, ?_, fun _ _ _ _ h ht a R ha hR u hu => h a R ha hR u (Stage.le_trans hu ht)⟩
    · exact fun k k' j h a R ha hR => (ihT a R ha hR).1 _ _ (fun as => j (arg _ a as)) (h a R ha hR)
    · exact fun s k k' c j h a R ha hR t ht v hv => (ihT a R ha hR).2.1 _ _ _ _ (fun as => j (arg _ a as)) (h a R ha hR t ht v hv)
  | @data d D ps K J hD hp _ _ _ _ ih =>
    refine ⟨fun v w hv j => hv.value (fun A P hK => (ih A P hK).1) w j, ?_, ?_⟩
    · rintro s a b v ⟨qs, D, c, C, fs, parts, hq, hargs, hD, hC, ha, hv, right⟩ j
      exact ⟨qs, D, c, C, fs, parts, hq, hargs, hD, hC, j.symm.trans ha, hv, right⟩
    · rintro a v s t ⟨qs, D, c, C, fs, parts, hq, hargs, hD, hC, ha, hv, right⟩ ht
      exact ⟨qs, D, c, C, fs, parts, hq, hargs, hD, hC, ha, hv, fun u hu => right u (Stage.le_trans hu ht)⟩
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
      have fwd : ∀ {b b' : Term}, Steps b b' → At l (T.inst b) (.fields R) → At l (T.inst b') (.fields R) := by
        intro b b' s
        induction s with
        | refl => exact id
        | head step _ ih => exact fun h => ih (h.forward ((Par.refl T).inst step))
      cases (fwd h (hT a R ha hR)).unique (hT a' R' ha' hR') trivial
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

theorem Means.good {A : Term} {P : Meaning} (h : Means A P) : Respects (.type P) := by
  obtain ⟨l, h⟩ := h
  exact h.respects

theorem Calls.good {T : Term} {R : CallMeaning} (h : Calls T R) : Respects (.call R) := by
  obtain ⟨l, h⟩ := h
  exact h.respects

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
  | such _ ih => cases hS; exact ih hv.1 rfl
  | function => cases hS; exact hv.1
  | boxOf => cases hS; obtain ⟨_, _, h, rfl, _⟩ := hv; exact ⟨_, _, h, rfl, rfl⟩
  | effect => cases hS; obtain ⟨_, _, _, h, rfl, _⟩ := hv; exact ⟨_, _, h, rfl, rfl⟩
  | resumption => cases hS; obtain ⟨_, _, _, _, h, rfl, _⟩ := hv; exact ⟨_, _, h, rfl, rfl⟩
  | falsum | eq | part | sort => cases hS; exact hv.elim
  | retProg | retTotal | all | pi | fieldsEnd | fieldsPi | fieldsCell => cases hS
  | data =>
    cases hS
    obtain ⟨_, _, _, _, _, _, _, _, _, _, ⟨_, h1, h2⟩, rfl, _⟩ := hv
    obtain ⟨_, rfl, _⟩ := h2.ctor_inv
    exact ⟨_, _, h1, rfl, rfl⟩

theorem Means.respects {A v w : Term} {P : Meaning} (h : Means A P) (hv : P v) (j : Join v w) : P w := by
  exact h.good.1 v w hv j

theorem Calls.respects {T : Term} {R : CallMeaning} (h : Calls T R) {k k' : Term → Term} (hk : R k) (j : ∀ as, Join (k as) (k' as)) :
    R k' := by
  exact h.good.1 k k' j hk

/-! ## Sorts -/

theorem Means.sort (s : Level) : Means (sort s) (.terms (Univ (s.number + 1) s)) := ⟨s.number + 1, .sort (Nat.lt_succ_self _)⟩

/-- A member of a sort is a type with a meaning at the level of the sort. -/
theorem Means.sort_member {s : Level} {P : Meaning} (h : Means (Term.sort s) P) {A : Term} (hA : P A) :
    ∃ Q, At s.number A (.type Q) ∧ Extra s Q := by
  rw [h.unique (Means.sort s)] at hA
  exact (univ_iff (Nat.lt_succ_self _)).mp hA

theorem Univ.intro {s : Level} {A : Term} {Q : Meaning} (h : At s.number A (.type Q)) (extra : Extra s Q) :
    Univ (s.number + 1) s A := (univ_iff (Nat.lt_succ_self _)).mpr ⟨Q, h, extra⟩

end Typekernel
