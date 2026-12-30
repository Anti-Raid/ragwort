import Typekernel.Real

/-!
# What types mean

A type means a set of terms. For example, `Int` means the terms that evaluate to an integer, and `(a = b)` means all terms if `a` and `b`
have a common result, and no terms otherwise. `False` means no terms. A meaning also says which values of the machine stand for a term.

`Interp U l A S` gives the type `A` the meaning `S`, for types of level `l`. `U` holds the meanings of the sorts below `l`, so the
definition goes up level by level.

The main facts are that a type has only one meaning (`Interp.unique`), and that evaluation does not change it (`Interp.forward`).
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

/-- The types of the fields of a constructor, for a data type with the parameters `ps`. -/
def Ctor.fieldsFor (C : Ctor) (ps : Term) : Term := (peel ps.argCount C.ty).subst (argsSubst ps var)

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

def baseMem : Base → Term → Prop
  | .any, v => Canon v
  | .never, _ => False
  | .int, v | .number, v => ∃ n, Steps v (lit (.int n))
  | .string, v => ∃ t, Steps v (lit (.string t))
  | .bool, v => ∃ b, Steps v (lit (.bool b))
  | .void, v => Steps v (lit .void)
  | .nil, v => Steps v (lit .nil)
  | .none, v => Steps v (lit .none)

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

/-- A value of a data type is a constructor with the parameters `ps` and right fields. `R` says for each constructor which fields are right.
At run time, a parameter is a hole. -/
def data (d : Nat) (D : Data) (ps : Term) (R : Nat → FieldMeaning) : Meaning where
  mem a := ∃ c C as fs, D.ctors[c]? = some C ∧ Steps a (app (atom (.ctor d c C.cells)) as) ∧ Splits ps as fs ∧ R c fs
  real s a v := ∃ c C as fs parts, D.ctors[c]? = some C ∧ Steps a (app (atom (.ctor d c C.cells)) as) ∧ Splits ps as fs ∧ R c fs ∧
    v = .data d c (List.replicate ps.argCount .hole ++ parts) ∧ s.Later fun u => (R c).real u fs parts

theorem data_congr {d : Nat} {D : Data} {ps ps' : Term} {R R' : Nat → FieldMeaning} (hp : ∀ as fs, Splits ps as fs ↔ Splits ps' as fs)
    (hc : ps'.argCount = ps.argCount) (hR : ∀ c C, D.ctors[c]? = some C → R c = R' c) : data d D ps R = data d D ps' R' := by
  have go {ps ps' : Term} {R R' : Nat → FieldMeaning} (hp : ∀ as fs, Splits ps as fs ↔ Splits ps' as fs) (hc : ps'.argCount = ps.argCount)
      (hR : ∀ c C, D.ctors[c]? = some C → R c = R' c) :
      (∀ a, (data d D ps R).mem a → (data d D ps' R').mem a) ∧ ∀ s a v, (data d D ps R).real s a v → (data d D ps' R').real s a v := by
    refine ⟨?_, ?_⟩
    · rintro a ⟨c, C, as, fs, h, hs, hf, hr⟩
      exact ⟨c, C, as, fs, h, hs, (hp _ _).mp hf, hR c C h ▸ hr⟩
    · rintro s a v ⟨c, C, as, fs, parts, h, hs, hf, hr, hv, later⟩
      exact ⟨c, C, as, fs, parts, h, hs, (hp _ _).mp hf, hR c C h ▸ hr, hc ▸ hv, hR c C h ▸ later⟩
  have h1 := go hp hc hR
  have h2 := go (fun as fs => (hp as fs).symm) hc.symm fun c C h => (hR c C h).symm
  have hm : (data d D ps R).mem = (data d D ps' R').mem := funext fun a => propext ⟨h1.1 a, h2.1 a⟩
  have hv : (data d D ps R).real = (data d D ps' R').real :=
    funext fun s => funext fun a => funext fun v => propext ⟨h1.2 s a v, h2.2 s a v⟩
  exact Meaning.ext hm hv

def nullable (P : Meaning) : Meaning :=
  ⟨fun a => Steps a (lit .nil) ∨ P a, fun s a v => (Steps a (lit .nil) ∧ v = .lit .nil) ∨ (P a ∧ P.real s a v)⟩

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

/-- `Interp U l A S`: at level `l`, the type `A` has the meaning `S`. A function type also has a meaning for calls. -/
inductive Interp (U : Level → Term → Prop) (l : Nat) : Term → Sense → Prop where
  | step {A B S} : Par A B → Interp U l B S → Interp U l A S
  | base (b) : Interp U l (base b) (.type (baseMeaning b))
  | falsum : Interp U l (atom .false) (.type .empty)
  | eq (A a b) : Interp U l (eq A a b) (.type (.terms fun _ => Join a b))
  | nullable {A r P} : Interp U l A (.type P) → Interp U l (node .nullable A r) (.type P.nullable)
  | boxOf (A r) : Interp U l (node .boxOf A r) (.type (.box A))
  /-- No total term makes an effect. -/
  | effect (Q R) : Interp U l (effect Q R) (.type .empty)
  | sort {s : Level} : s.number < l → Interp U l (sort s) (.type (.terms (U s)))
  | function {T R b n} : T.ending = some (b, n) → Interp U l T (.call R) → Interp U l T (.type (.function b n R))
  | retProg {B r P} : Interp U l B (.type P) → Interp U l (node (.ret .prog) B r) (.call (.retProg P))
  | retTotal {B r P} : Interp U l B (.type P) → Interp U l (node (.ret .total) B r) (.call (.retTotal P))
  | all {B r P} : Interp U l B (.type P) → Interp U l (node .all B r) (.call (.retTotal P))
  | pi {π A T P} {F : Term → CallMeaning → Prop} : Interp U l A (.type P) → (∀ a, P a → ∃ R, F a R) →
      (∀ a R, P a → F a R → Interp U l (T.inst a) (.call R)) → Interp U l (pi π A T) (.call (.pi π P F))
  /-- A data type means its constructors. This gives no meaning to a type that contains itself. -/
  | data {d D ps} {R : Nat → FieldMeaning} : Decls.data d = some D → IsArgs ps → D.ty.pis = ps.argCount →
      (∀ c C, D.ctors[c]? = some C → Interp U l (C.fieldsFor ps) (.fields (R c))) → Interp U l (dataType d ps) (.type (.data d D ps R))
  | fieldsEnd (ε B r) : Interp U l (node (.ret ε) B r) (.fields .nil)
  | fieldsPi {π A T P} {F : Term → FieldMeaning → Prop} : Interp U l A (.type P) → (∀ a, P a → ∃ R, F a R) →
      (∀ a R, P a → F a R → Interp U l (T.inst a) (.fields R)) → Interp U l (pi π A T) (.fields (.cons π P F))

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
  | nullable _ ih => intro A' s; obtain ⟨_, _, rfl, hA, _⟩ := Par.node_inv rfl s; exact .nullable (ih hA)
  | boxOf A r =>
    intro A' s
    obtain ⟨B, _, rfl, hA, _⟩ := Par.node_inv rfl s
    have same (A' : Term) : Join A A' = Join B A' := propext ⟨(Join.one hA).symm.trans, (Join.one hA).trans⟩
    have : Meaning.box A = Meaning.box B := by simp only [Meaning.box, same]
    rw [this]
    exact .boxOf _ _
  | effect => intro A' s; obtain ⟨_, _, rfl, _, _⟩ := Par.node_inv rfl s; exact .effect _ _
  | sort h => intro A' s; cases s; exact .sort h
  | function h _ ih => intro A' s; exact .function (s.ending h) (ih s)
  | retProg _ ih => intro A' s; obtain ⟨_, _, rfl, hB, _⟩ := Par.node_inv rfl s; exact .retProg (ih hB)
  | retTotal _ ih => intro A' s; obtain ⟨_, _, rfl, hB, _⟩ := Par.node_inv rfl s; exact .retTotal (ih hB)
  | all _ ih => intro A' s; obtain ⟨_, _, rfl, hB, _⟩ := Par.node_inv rfl s; exact .all (ih hB)
  | pi _ hF _ ihA ihT =>
    intro A' s
    obtain ⟨_, _, rfl, hA, hT⟩ := Par.bind_inv s
    exact .pi (ihA hA) hF fun a R ha hR => ihT a R ha hR (hT.inst (.refl a))
  | data hD hp hn _ ih =>
    intro A' s
    cases s with
    | node hf hs =>
      cases hf
      rw [Meaning.data_congr (fun _ _ => Splits.par hp hs) (hs.argCount hp) fun _ _ _ => rfl]
      exact .data hD (Par.isArgs hp hs) (hn.trans (hs.argCount hp).symm) fun c C hC => ih c C hC (hs.fieldsFor hp C)
  | fieldsEnd => intro A' s; obtain ⟨_, _, rfl, _, _⟩ := Par.node_inv rfl s; exact .fieldsEnd _ _ _
  | fieldsPi _ hF _ ihA ihT =>
    intro A' s
    obtain ⟨_, _, rfl, hA, hT⟩ := Par.bind_inv s
    exact .fieldsPi (ihA hA) hF fun a R ha hR => ihT a R ha hR (hT.inst (.refl a))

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
  | retProg | retTotal | all | pi | fieldsEnd | fieldsPi => cases hS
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

theorem effect_inv {A r : Term} {P : Meaning} (h : Interp U l (node .effect A r) (.type P)) : P = .empty := by
  generalize hA : node .effect A r = E at h
  generalize hS : Sense.type P = S at h
  induction h generalizing A r with
  | step s _ ih =>
    subst hA
    obtain ⟨_, _, rfl, _, _⟩ := Par.node_inv rfl s
    exact ih rfl hS
  | effect => cases hS; rfl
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
  | retProg | retTotal | all | pi | fieldsEnd | fieldsPi => cases hS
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
  | fieldsEnd => cases hA
  | _ => cases hS

theorem fieldsEnd_inv {ε : Mode} {B r : Term} {R : FieldMeaning} (h : Interp U l (node (.ret ε) B r) (.fields R)) : R = .nil := by
  generalize hA : node (.ret ε) B r = E at h
  generalize hS : Sense.fields R = S at h
  induction h generalizing B r with
  | step s _ ih => subst hA; obtain ⟨_, _, rfl, _, _⟩ := Par.node_inv rfl s; exact ih rfl hS
  | fieldsEnd => cases hS; rfl
  | fieldsPi => cases hA
  | _ => cases hS

theorem data_inv {d : Nat} {ps : Term} (hp : IsArgs ps) {P : Meaning} (h : Interp U l (dataType d ps) (.type P)) :
    ∃ (D : Data) (R : Nat → FieldMeaning), Decls.data d = some D ∧ D.ty.pis = ps.argCount ∧
      (∀ c C, D.ctors[c]? = some C → Interp U l (C.fieldsFor ps) (.fields (R c))) ∧ P = .data d D ps R := by
  generalize hA : dataType d ps = E at h
  generalize hS : Sense.type P = S at h
  induction h generalizing ps with
  | step s _ ih =>
    subst hA
    cases s with
    | node hf hs =>
      cases hf
      obtain ⟨D, R, hD, hn, hR, hP⟩ := ih (Par.isArgs hp hs) rfl hS
      refine ⟨D, R, hD, hn.trans (hs.argCount hp), fun c C hC => .step (hs.fieldsFor hp C) (hR c C hC), ?_⟩
      rw [hP]
      exact (Meaning.data_congr (fun _ _ => Splits.par hp hs) (hs.argCount hp) fun _ _ _ => rfl).symm
  | data hD _ hn h => cases hA; cases hS; exact ⟨_, _, hD, hn, h, rfl⟩
  | function h => subst hA; cases h
  | fieldsEnd | fieldsPi => cases hS
  | _ => cases hA

def Sense.sameKind : Sense → Sense → Prop
  | .type _, .type _ | .call _, .call _ | .fields _, .fields _ => True
  | _, _ => False

/-- **A type has only one meaning.** -/
theorem unique {A : Term} {S : Sense} (h : Interp U l A S) : ∀ {S'}, Interp U l A S' → Sense.sameKind S S' → S = S' := by
  induction h with
  | step s _ ih =>
    intro S' h' k
    exact ih (h'.forward s) k
  | base b =>
    intro S' h' k
    cases S' with
    | call | fields => cases k
    | type P =>
      rcases atom_inv h' with ⟨_, h, rfl⟩ | ⟨h, _⟩ | ⟨_, h, _⟩ <;> cases h
      rfl
  | falsum =>
    intro S' h' k
    cases S' with
    | call | fields => cases k
    | type P =>
      rcases atom_inv h' with ⟨_, h, _⟩ | ⟨_, rfl⟩ | ⟨_, h, _⟩
      · cases h
      · rfl
      · cases h
  | sort =>
    intro S' h' k
    cases S' with
    | call | fields => cases k
    | type P =>
      rcases atom_inv h' with ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨_, h, _, rfl⟩ <;> cases h
      rfl
  | eq =>
    intro S' h' k
    cases S' with
    | call | fields => cases k
    | type P => rw [eq_inv h' rfl]
  | nullable _ ih =>
    intro S' h' k
    cases S' with
    | call | fields => cases k
    | type P =>
      obtain ⟨Q, hQ, rfl⟩ := nullable_inv h'
      cases ih hQ trivial
      rfl
  | boxOf =>
    intro S' h' k
    cases S' with
    | call | fields => cases k
    | type P => rw [box_inv h']
  | effect =>
    intro S' h' k
    cases S' with
    | call | fields => cases k
    | type P => rw [effect_inv h']
  | function hb _ ih =>
    intro S' h' k
    cases S' with
    | call | fields => cases k
    | type P =>
      obtain ⟨R, hR, rfl⟩ := function_inv hb h'
      cases ih hR trivial
      rfl
  | retProg _ ih =>
    intro S' h' k
    cases S' with
    | type | fields => cases k
    | call R =>
      obtain ⟨P, hP, rfl⟩ := retProg_inv h'
      cases ih hP trivial
      rfl
  | retTotal _ ih =>
    intro S' h' k
    cases S' with
    | type | fields => cases k
    | call R =>
      obtain ⟨P, hP, rfl⟩ := retTotal_inv h'
      cases ih hP trivial
      rfl
  | all _ ih =>
    intro S' h' k
    cases S' with
    | type | fields => cases k
    | call R =>
      obtain ⟨P, hP, rfl⟩ := all_inv h'
      cases ih hP trivial
      rfl
  | pi _ hF _ ihA ihT =>
    intro S' h' k
    cases S' with
    | type | fields => cases k
    | call R =>
      obtain ⟨P, F', hA', hF', hT', rfl⟩ := pi_inv h'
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
  | @data d D ps R hD hp _ _ ih =>
    intro S' h' k
    cases S' with
    | call | fields => cases k
    | type P =>
      obtain ⟨D', R', hD', _, hR', rfl⟩ := data_inv hp h'
      rw [hD] at hD'
      cases hD'
      rw [Meaning.data_congr (fun _ _ => Iff.rfl) rfl fun c C hC => ?_]
      have same := ih c C hC (hR' c C hC) trivial
      injection same
  | fieldsEnd =>
    intro S' h' k
    cases S' with
    | type | call => cases k
    | fields R => rw [fieldsEnd_inv h']
  | fieldsPi _ hF _ ihA ihT =>
    intro S' h' k
    cases S' with
    | type | call => cases k
    | fields R =>
      obtain ⟨P, F', hA', hF', hT', rfl⟩ := fieldsPi_inv h'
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
  | nullable _ ih => exact .nullable ih
  | boxOf => exact .boxOf _ _
  | effect => exact .effect _ _
  | sort h => rw [univ_same h (Nat.lt_of_lt_of_le h hlm)]; exact .sort (Nat.lt_of_lt_of_le h hlm)
  | function h _ ih => exact .function h ih
  | retProg _ ih => exact .retProg ih
  | retTotal _ ih => exact .retTotal ih
  | all _ ih => exact .all ih
  | pi _ hF _ ihA ihT => exact .pi ihA hF ihT
  | data hD hp hn _ ih => exact .data hD hp hn ih
  | fieldsEnd => exact .fieldsEnd _ _ _
  | fieldsPi _ hF _ ihA ihT => exact .fieldsPi ihA hF ihT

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
  | int | number | string | bool => obtain ⟨n, h⟩ := h; exact ⟨n, j.atom h⟩
  | void | nil | none => exact j.atom h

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
  | falsum | effect => exact .empty
  | boxOf =>
    refine ⟨fun v w ⟨n, h⟩ j => ⟨n, j.atom h⟩, fun s a b v ⟨n, A', h, hv⟩ j => ⟨n, A', j.atom h, hv⟩, ?_⟩
    rintro a v s t ⟨n, A', h, hv, hw, j⟩ ht
    exact ⟨n, A', h, hv, Stage.lookup ht hw, j⟩
  | eq => exact ⟨fun _ _ h _ => h, fun _ _ _ _ h _ => h, fun _ _ _ _ h _ => h⟩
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
  | @data d D ps R hD hp _ hR ih =>
    -- Evaluation of a value only changes the fields.
    have move {v w as : Term} {c : Nat} {C : Ctor} {fs : Term} (h : Steps v (app (atom (.ctor d c C.cells)) as)) (hf : Splits ps as fs)
        (j : Join v w) : ∃ as' fs', Steps w (app (atom (.ctor d c C.cells)) as') ∧ Splits ps as' fs' ∧ Steps fs fs' := by
      obtain ⟨x, h1, h2⟩ := j
      obtain ⟨y, h3, h4⟩ := h1.meet h
      obtain ⟨as', rfl, hs⟩ := h4.ctor_inv
      obtain ⟨fs', hf', hs'⟩ := hf.steps hs
      exact ⟨as', fs', h2.trans h3, hf', hs'⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro v w ⟨c, C, as, fs, hC, h, hf, hr⟩ j
      obtain ⟨as', fs', h', hf', hs⟩ := move h hf j
      exact ⟨c, C, as', fs', hC, h', hf', (ih c C hC).1 _ _ hr hs⟩
    · rintro s a b v ⟨c, C, as, fs, parts, hC, h, hf, hr, hv, later⟩ j
      obtain ⟨as', fs', h', hf', hs⟩ := move h hf j
      exact ⟨c, C, as', fs', parts, hC, h', hf', (ih c C hC).1 _ _ hr hs, hv, fun k hk => (ih c C hC).2.1 _ _ _ _ (later k hk) hs⟩
    · rintro a v s t ⟨c, C, as, fs, parts, hC, h, hf, hr, hv, later⟩ ht
      exact ⟨c, C, as, fs, parts, hC, h, hf, hr, hv, later.mono ((ih c C hC).2.2 fs parts) ht⟩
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
  | function => cases hS; exact hv.1
  | boxOf => cases hS; obtain ⟨_, _, h, rfl, _⟩ := hv; exact ⟨_, _, h, rfl, rfl⟩
  | falsum | eq | effect | sort => cases hS; exact hv.elim
  | retProg | retTotal | all | pi | fieldsEnd | fieldsPi => cases hS
  | data => cases hS; obtain ⟨_, _, _, _, _, _, h, _, _, rfl, _⟩ := hv; exact ⟨_, _, h, rfl, rfl⟩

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
