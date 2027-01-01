import Typekernel.Values

/-!
# Facts about terms

What the proofs use about evaluation, arguments, function types, data types and substitution. Nothing here is about the meaning of a type.
-/

namespace Typekernel

-- A theorem that does not mention data types is still about the same module.
set_option linter.unusedSectionVars false

open Term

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

/-- The data types that exist. -/
class Decls where
  data : Nat → Option Data

variable [Decls]

/-! ## Function types and data types -/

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

namespace Interp

variable {U : Level → Term → Prop} {l : Nat}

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

end Interp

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

section
open Term
open Interp (IsTele)

/-! ## Values for the variables -/

theorem subst_cons (t a : Term) (σ : Nat → Term) : (t.subst (liftSubst σ)).inst a = t.subst (cons a σ) := by
  simp only [inst, subst_subst]
  congr
  funext i
  cases i with
  | zero => rfl
  | succ i => simp only [liftSubst, subst_rename, cons]; exact subst_var (σ i)

theorem inst_cons (t a : Term) (σ : Nat → Term) : (t.inst a).subst σ = t.subst (cons (a.subst σ) σ) := by
  rw [inst_subst, subst_cons]

theorem shift_cons (t a : Term) (i : Nat) (σ : Nat → Term) : (t.shift (i + 1)).subst (cons a σ) = (t.shift i).subst σ := by
  simp only [shift, subst_rename]
  rfl

theorem shift_zero (t : Term) : t.shift 0 = t := rename_id t

/-! ## Types of a sort -/

/-- Whether the members of the types of this sort are proofs. -/
def Level.proofs : Level → Bool
  | .type _ => false
  | .prop _ => true

theorem above_proofs (s : Level) (l : Nat) : (s.above l).proofs = s.proofs := by cases s <;> rfl
theorem above_number (s : Level) (l : Nat) : (s.above l).number = max l s.number := by cases s <;> rfl

/-! ## Primitives -/

theorem steps_args {π : Count} {a a' as as' : Term} (h : Steps a a') (h' : Steps as as') : Steps (arg π a as) (arg π a' as') := h.node h'

/-- A call of a test ends with a boolean. -/
theorem test_result {f : Prim} {v w : Term} {s : Shape} {b : Bool} (hv : Steps v w) (hw : w.shape = some s) (h : s.test f = some b) :
    Steps (app (prim f) (arg .many v done)) (lit (.bool b)) :=
  (Steps.node (.refl _) (steps_args hv (.refl _))).trans (.one (.test hw h))

theorem typedTest_result {f : Prim} {A v w : Term} {s : Shape} {b : Bool} (hv : Steps v w) (hw : w.shape = some s)
    (h : s.typedTest f = some b) : Steps (app (prim f) (arg .erased A (arg .many v done))) (lit (.bool b)) :=
  (Steps.node (.refl _) (steps_args (.refl _) (steps_args hv (.refl _)))).trans (.one (.typedTest hw h))

theorem hostType_subst (takes : List Base) (gives : Base) : ∀ σ, (hostType takes gives).subst σ = hostType takes gives := by
  induction takes with
  | nil => exact fun _ => rfl
  | cons b takes ih => exact fun σ => congrArg (pi .many (base b)) (ih _)

theorem prim_subst (f : Prim) (σ : Nat → Term) : f.ty.subst σ = f.ty := by
  cases f with
  | host => exact hostType_subst _ _ _
  | _ => rfl

/-! ## Narrowing -/

/-- A test that gives `v` and `b` gives the same twice. -/
theorem bool_eq {t : Term} {b b' : Bool} (h : Steps t (lit (.bool b))) (j : Join t (lit (.bool b'))) : b = b' := by
  obtain ⟨c, h1, h2⟩ := j
  rw [h2.atom_inv] at h1
  obtain ⟨d, h3, h4⟩ := h.meet h1
  have := h3.atom_inv.symm.trans h4.atom_inv
  simpa using this

theorem lit_of_shape {w : Term} {l : Lit} (h : w.shape = some (.lit l)) : w = lit l := by
  unfold Term.shape at h
  split at h <;> simp_all

theorem AlwaysTrue.subst {A : Term} (h : AlwaysTrue A) (σ : Nat → Term) : AlwaysTrue (A.subst σ) := by
  cases h with
  | base h => exact .base h
  | function h => exact .function (h.subst σ)
  | data h => exact .data (h.subst σ)

theorem Narrows.subst {A B x test v : Term} (h : Narrows A B x test v) (σ : Nat → Term) :
    Narrows (A.subst σ) (B.subst σ) (x.subst σ) (test.subst σ) (v.subst σ) := by
  cases h with
  | anyBase _ hb => exact .anyBase _ hb
  | base _ ha hb => exact .base _ ha hb
  | notNil => exact .notNil _ _
  | notFalse => exact .notFalse _ _
  | notTrue _ h => exact .notTrue _ (h.subst σ)
  | such => rw [inst_subst]; exact .such _ _ _

/-- A value that stands for a literal is that literal. -/
theorem lit_of_agrees {a : Term} {v : Value} {l : Lit} (h : Agrees a v) (ha : Steps a (lit l)) : v = .lit l := by
  obtain ⟨w, s, hw, hs, hv⟩ := h
  obtain ⟨d, h1, h2⟩ := hw.meet ha
  cases h2.atom_inv
  have := Par.shapeSteps hs h1
  cases this
  exact lit_of_value_shape hv

/-! ## Evaluation of function types -/

theorem Steps.inst {T T' : Term} (h : Steps T T') (a : Term) : Steps (T.inst a) (T'.inst a) := by
  induction h with
  | refl => exact .refl _
  | head step _ ih => exact .head (step.inst (.refl a)) ih

theorem Steps.ending {T T' : Term} (h : Steps T T') {e : Bool × Nat} (hb : T.ending = some e) : T'.ending = some e := by
  induction h with
  | refl => exact hb
  | head step _ ih => exact ih (step.ending hb)

/-- `T` is not the type of a function that returns a proof. -/
def NotProof (T : Term) : Prop := ∀ T' k, Steps T T' → T'.ending ≠ some (true, k)

theorem NotProof.none {T : Term} (h : ∀ T', Steps T T' → T'.ending = none) : NotProof T := fun T' k s e => by rw [h T' s] at e; cases e

theorem NotProof.join {T T' : Term} (h : NotProof T') (j : Join T T') : NotProof T := by
  intro S k s e
  obtain ⟨c, h1, h2⟩ := j
  obtain ⟨d, h3, h4⟩ := h1.meet s
  exact h d k (h2.trans h3) (h4.ending e)

end

section
open Term

/-! ## Closed terms -/

theorem subst_free (t : Term) : ∀ σ τ : Nat → Term, (∀ i, Free i t → σ i = τ i) → t.subst σ = t.subst τ := by
  induction t with
  | var i => exact fun _ _ h => h i rfl
  | atom => intros; rfl
  | node g a b iha ihb => intro σ τ h; simp only [subst]; rw [iha σ τ fun i h' => h i (.inl h'), ihb σ τ fun i h' => h i (.inr h')]
  | bind g a b iha ihb =>
    intro σ τ h
    simp only [subst]
    rw [iha σ τ fun i h' => h i (.inl h'), ihb (liftSubst σ) (liftSubst τ) fun i h' => ?_]
    cases i with
    | zero => rfl
    | succ i => exact congrArg _ (h i (.inr h'))

theorem Term.Closed.subst_eq {t : Term} (h : t.Closed) (σ : Nat → Term) : t.subst σ = t :=
  (subst_free t σ var fun i h' => absurd h' (h i)).trans (subst_var t)

theorem Term.Closed.shift_eq {t : Term} (h : t.Closed) (n : Nat) : t.shift n = t := by
  unfold shift
  rw [rename_eq_subst]
  exact h.subst_eq _

/-! ## Parameters -/

/-- `ps` fits the first parameters of the function type `T`. -/
inductive Applies : Term → Term → Prop where
  | done {T} : Applies done T
  | arg {a rest π A T} : Applies rest T → Applies (arg .erased a rest) (pi π A T)

theorem Applies.isArgs {ps T : Term} (h : Applies ps T) : IsArgs ps := by
  induction h with
  | done => exact .done
  | arg _ ih => exact .arg ih

theorem Applies.subst {ps T : Term} (h : Applies ps T) (σ : Nat → Term) : Applies (ps.subst σ) T := by
  induction h with
  | done => exact .done
  | arg _ ih => exact .arg ih

/-- The type of a constructor: parameters and fields, and then a result. -/
inductive Telescope : Term → Prop where
  | ret (ε B r) : Telescope (node (.ret ε) B r)
  | pi {π A T} : Telescope T → Telescope (pi π A T)

theorem Telescope.subst {T : Term} (h : Telescope T) : ∀ σ, Telescope (T.subst σ) := by
  induction h with
  | ret => exact fun _ => .ret _ _ _
  | pi _ ih => exact fun σ => .pi (ih _)

theorem Telescope.peel {T : Term} (h : Telescope T) : ∀ n, Telescope (peel n T) := by
  induction h with
  | ret => intro n; cases n <;> exact .ret _ _ _
  | pi h ih => intro n; cases n with | zero => exact .pi h | succ n => exact ih n

theorem applyType_eq {ps : Term} : ∀ {T0 T : Term} {τ : Nat → Term}, Telescope T0 → ps.applyType (T0.subst τ) = some T →
    Applies ps T0 ∧ T = (peel ps.argCount T0).subst (argsSubst ps τ) := by
  induction ps with
  | var => intro T0 T τ _ h; simp [applyType] at h
  | bind => intro T0 T τ _ h; simp [applyType] at h
  | atom a =>
    intro T0 T τ _ h
    cases a <;> simp [applyType] at h
    exact ⟨.done, h.symm⟩
  | node g a rest _ ih =>
    intro T0 T τ ht h
    cases ht with
    | ret => cases g with | arg π => cases π <;> cases h | _ => cases h
    | @pi π A T' ht =>
      cases g with
      | arg ρ =>
        cases ρ with
        | erased =>
          cases π with
          | erased =>
            simp only [Term.subst, applyType] at h
            rw [subst_cons] at h
            obtain ⟨h1, h2⟩ := ih ht h
            exact ⟨.arg h1, h2⟩
          | _ => cases h
        | _ => cases h
      | _ => cases h

theorem argsSubst_subst {ps : Term} (h : IsArgs ps) (σ : Nat → Term) : ∀ τ : Nat → Term,
    argsSubst (ps.subst σ) (fun i => (τ i).subst σ) = fun i => (argsSubst ps τ i).subst σ := by
  induction h with
  | done => intro τ; rfl
  | @arg π a rest _ ih =>
    intro τ
    show argsSubst (rest.subst σ) (cons (a.subst σ) fun i => (τ i).subst σ) = _
    have : cons (a.subst σ) (fun i => (τ i).subst σ) = fun i => (cons a τ i).subst σ := by funext i; cases i <;> rfl
    rw [this, ih]
    rfl

/-- The rest of a closed type depends only on the parameters. -/
theorem peel_subst {ps T : Term} (h : Applies ps T) : ∀ {σ τ : Nat → Term}, T.subst σ = T.subst τ →
    (peel ps.argCount T).subst (argsSubst ps σ) = (peel ps.argCount T).subst (argsSubst ps τ) := by
  induction h with
  | done => exact id
  | @arg a rest π A T _ ih =>
    intro σ τ e
    refine ih (σ := cons a σ) (τ := cons a τ) ?_
    rw [← subst_cons, ← subst_cons]
    exact congrArg (·.inst a) (Term.bind.inj e).2.2

theorem argCount_subst {ps : Term} (h : IsArgs ps) (σ : Nat → Term) : (ps.subst σ).argCount = ps.argCount := by
  induction h with
  | done => rfl
  | arg _ ih => exact congrArg (· + 1) ih

/-! ### Mutable fields

`markCells` turns the declared types into the ones that the proofs use, in which a mutable field is an address. -/

def Frozen (cells : List Bool) : Prop := ∀ (i : Nat) (b : Bool), cells[i]? = some b → b = false

theorem Frozen.tail {b : Bool} {cells : List Bool} (h : Frozen (b :: cells)) : Frozen cells := fun i c hc => h (i + 1) c hc

theorem Frozen.drop {cells : List Bool} (h : Frozen cells) (n : Nat) : Frozen (cells.drop n) :=
  fun i b hb => h (n + i) b (by rwa [List.getElem?_drop] at hb)

theorem mark_nil (T : Term) : markCells [] T = T := by unfold markCells; rfl

theorem mark_ret (cells : List Bool) (ε : Mode) (B r : Term) : markCells cells (node (.ret ε) B r) = node (.ret ε) B r := by
  unfold markCells
  split <;> first | rfl | contradiction

theorem mark_subst {T : Term} (h : Telescope T) : ∀ (cells : List Bool) (σ : Nat → Term),
    (markCells cells T).subst σ = markCells cells (T.subst σ) := by
  induction h with
  | ret => intro cells σ; rw [mark_ret]; exact (mark_ret _ _ _ _).symm
  | pi _ ih =>
    intro cells σ
    cases cells with
    | nil => rw [mark_nil, mark_nil]
    | cons b cells => cases b <;> exact congrArg _ (ih _ _)

theorem mark_frozen {T : Term} (h : Telescope T) : ∀ {cells : List Bool}, Frozen cells → markCells cells T = T := by
  induction h with
  | ret => intro cells _; exact mark_ret _ _ _ _
  | pi _ ih =>
    intro cells hc
    cases cells with
    | nil => exact mark_nil _
    | cons b cells => cases hc 0 b rfl; exact congrArg _ (ih hc.tail)

theorem peel_mark {T : Term} (h : Telescope T) : ∀ (n : Nat) (cells : List Bool), peel n (markCells cells T) = markCells (cells.drop n) (peel n T) := by
  induction h with
  | ret ε B r =>
    intro n cells
    rw [mark_ret]
    cases n <;> exact (mark_ret _ _ _ _).symm
  | pi _ ih =>
    intro n cells
    cases n with
    | zero => rfl
    | succ n =>
      cases cells with
      | nil => rw [mark_nil, List.drop_nil, mark_nil]
      | cons b cells => cases b <;> exact ih n cells

theorem mark_inst {T : Term} (h : Telescope T) (cells : List Bool) (σ : Nat → Term) (a : Term) :
    (markCells cells (T.subst (liftSubst σ))).inst a = markCells cells (T.subst (cons a σ)) := by
  rw [← subst_cons]
  exact mark_subst (h.subst _) cells _

theorem fieldsFor_mark {C : Ctor} (h : Telescope C.ty) (ps : Term) :
    C.fieldsFor ps = markCells (C.cells.drop ps.argCount) ((peel ps.argCount C.ty).subst (argsSubst ps var)) := by
  unfold Ctor.fieldsFor
  rw [peel_mark h, mark_subst (h.peel _)]

/-- A mutable field exists at run time. -/
inductive CellsExist : Term → List Bool → Prop where
  | done {T} : CellsExist T []
  | plain {π A T cells} : CellsExist T cells → CellsExist (pi π A T) (false :: cells)
  | cell {A T cells} : CellsExist T cells → CellsExist (pi .many A T) (true :: cells)

theorem CellsExist.subst {T : Term} {cells : List Bool} (h : CellsExist T cells) : ∀ σ, CellsExist (T.subst σ) cells := by
  induction h with
  | done => exact fun _ => .done
  | plain _ ih => exact fun _ => .plain (ih _)
  | cell _ ih => exact fun _ => .cell (ih _)

theorem CellsExist.peel {T : Term} {cells : List Bool} (h : CellsExist T cells) : ∀ n, CellsExist (peel n T) (cells.drop n) := by
  induction h with
  | done => intro n; rw [List.drop_nil]; exact .done
  | plain h ih => intro n; cases n with | zero => exact .plain h | succ n => exact ih n
  | cell h ih => intro n; cases n with | zero => exact .cell h | succ n => exact ih n

/-- What `applyType` gives for a constructor is the type of its fields. -/
theorem fields_of_apply {C : Ctor} {ps T : Term} {n : Nat} (hc : C.ty.Closed) (ht : Telescope C.ty) (h : ps.applyType (C.ty.shift n) = some T) :
    IsArgs ps ∧ Telescope T ∧ (∀ σ, markCells (C.cells.drop ps.argCount) (T.subst σ) = C.fieldsFor (ps.subst σ)) ∧
      (CellsExist C.ty C.cells → CellsExist T (C.cells.drop ps.argCount)) := by
  rw [hc.shift_eq, ← hc.subst_eq var] at h
  obtain ⟨h1, rfl⟩ := applyType_eq ht h
  refine ⟨h1.isArgs, (ht.peel _).subst _, fun σ => ?_, fun hc => (hc.peel _).subst _⟩
  rw [fieldsFor_mark ht, argCount_subst h1.isArgs, subst_subst, ← argsSubst_subst h1.isArgs]
  have := peel_subst (h1.subst σ) ((hc.subst_eq fun i => (var i).subst σ).trans (hc.subst_eq var).symm)
  rw [argCount_subst h1.isArgs] at this
  rw [this]

/-! ## Lists of arguments -/

theorem Term.IsArgs.snoc {as : Term} (h : IsArgs as) (π : Count) (a : Term) : IsArgs (snoc π a as) := by
  induction h with
  | done => exact .arg .done
  | arg _ ih => exact .arg ih

theorem snoc_subst {as : Term} (h : IsArgs as) (π : Count) (a : Term) (σ : Nat → Term) :
    (snoc π a as).subst σ = snoc π (a.subst σ) (as.subst σ) := by
  induction h with
  | done => rfl
  | arg _ ih => exact congrArg _ ih

theorem isArgs_shift {as : Term} (h : IsArgs as) : IsArgs (as.shift 1) := by unfold shift; rw [rename_eq_subst]; exact h.subst _

theorem append_done {as : Term} (h : IsArgs as) : append as done = as := by
  induction h with
  | done => rfl
  | arg _ ih => exact congrArg _ ih

theorem append_snoc {as : Term} (h : IsArgs as) (π : Count) (a rest : Term) : append (snoc π a as) rest = append as (arg π a rest) := by
  induction h with
  | done => rfl
  | arg _ ih => exact congrArg _ ih

/-! ## Arms -/

theorem shift_subst (t : Term) (σ : Nat → Term) : (t.shift 1).subst (liftSubst σ) = (t.subst σ).shift 1 := by
  simp only [shift, subst_rename, rename_subst]
  rfl

theorem armType_subst {T : Term} (h : Telescope T) (ε : Mode) : ∀ (w : Option Term) (B as : Term) (k : Atom) (σ : Nat → Term), IsArgs as →
    (armType ε T w B (app (atom k) as)).subst σ =
      armType ε (T.subst σ) (w.map (·.subst σ)) (B.subst σ) (app (atom k) (as.subst σ)) := by
  induction h with
  | ret =>
    intro w B as k σ _
    cases w <;> simp only [armType, Term.subst, Option.map, shift_subst]
  | @pi π A T _ ih =>
    intro w B as k σ hs
    show Term.pi π (A.subst σ) ((armType ε T (w.map (·.shift 1)) (B.shift 1) (app (atom k) (snoc π (var 0) (as.shift 1)))).subst (liftSubst σ)) = _
    rw [ih _ _ _ _ _ ((isArgs_shift hs).snoc _ _), snoc_subst (isArgs_shift hs), shift_subst, shift_subst]
    cases w with
    | none => rfl
    | some w => simp only [Option.map, shift_subst]; rfl

theorem armType_inst {T : Term} (h : Telescope T) (ε : Mode) (w : Option Term) (B as : Term) (k : Atom) (π : Count) (σ : Nat → Term) (a : Term)
    (hs : IsArgs as) :
    (armType ε (T.subst (liftSubst σ)) (w.map (·.shift 1)) (B.shift 1) (addField π (app (atom k) as))).inst a =
      armType ε (T.subst (cons a σ)) w B (app (atom k) (snoc π a as)) := by
  have one (t : Term) : (t.shift 1).inst a = t := by
    simp only [inst, shift, subst_rename]
    exact subst_var t
  show (armType ε (T.subst (liftSubst σ)) (w.map (·.shift 1)) (B.shift 1) (app (atom k) (snoc π (var 0) (as.shift 1)))).inst a = _
  unfold inst
  rw [armType_subst (h.subst _) ε _ _ _ _ _ ((isArgs_shift hs).snoc _ _), snoc_subst (isArgs_shift hs)]
  have e1 : (T.subst (liftSubst σ)).subst (single a) = T.subst (cons a σ) := subst_cons T a σ
  have e2 : (B.shift 1).subst (single a) = B := one B
  have e3 : (as.shift 1).subst (single a) = as := one as
  rw [e1, e2, e3]
  cases w with
  | none => rfl
  | some w => rw [show (Option.map (·.subst (single a)) (Option.map (·.shift 1) (some w))) = some w from congrArg some (one w)]; rfl

/-! ## Fields -/

theorem Steps.inst_arg (T : Term) {a b : Term} (h : Steps a b) : Steps (T.inst a) (T.inst b) := by
  induction h with
  | refl => exact .refl _
  | head step _ ih => exact .head ((Par.refl T).inst step) ih

/-! ## Declarations -/

/-- The declarations say the truth about which parameters may get wider. -/
def CovariantDecls : Prop := ∀ d D, Decls.data d = some D → D.covariant.any id = true → ∀ C ∈ D.ctors,
  CovariantCtor Decls.data [] D.ty D.covariant C.ty C.cells

end

section
open Term

/-! ## Declarations -/

theorem join_env (A : Term) : ∀ {σ τ : Nat → Term}, (∀ i, Free i A → Join (σ i) (τ i)) → Join (A.subst σ) (A.subst τ) := by
  induction A with
  | var i => exact fun h => h i rfl
  | atom => exact fun _ => .refl _
  | node g a b iha ihb => exact fun h => (iha fun i hi => h i (.inl hi)).node (ihb fun i hi => h i (.inr hi))
  | bind g a b iha ihb =>
    intro σ τ h
    refine (iha fun i hi => h i (.inl hi)).bind (ihb fun i hi => ?_)
    cases i with
    | zero => exact .refl _
    | succ i => exact (h i (.inr hi)).rename _

theorem join_inst (T : Term) {a b : Term} (j : Join a b) : Join (T.inst a) (T.inst b) := by
  refine join_env T fun i _ => ?_
  cases i with
  | zero => exact j
  | succ i => exact .refl _

section
variable {n : Nat} {uses : List Bool} {σ τ : Nat → Term}

theorem Telescope.shift {T : Term} (h : Telescope T) : Telescope (T.shift 1) := by
  unfold Term.shift
  rw [rename_eq_subst]
  exact h.subst _

theorem CovariantFields.telescope {look : Nat → Option Data} {T : Term} {cells : List Bool} (h : CovariantFields look uses T cells) :
    Telescope T := by
  induction h with
  | done => exact .ret _ _ _
  | field _ _ ih | cell _ _ ih => exact .pi ih.shift

theorem CovariantCtor.telescope {look : Nat → Option Data} {K T : Term} {covariant cells : List Bool}
    (h : CovariantCtor look uses K covariant T cells) : Telescope T := by
  induction h with
  | fields h => exact h.telescope
  | param _ ih => exact .pi ih

end

end

section
open Term

theorem Join.arg_inv {π ρ : Count} {a b as bs : Term} : Join (arg π a as) (arg ρ b bs) → π = ρ ∧ Join a b ∧ Join as bs := by
  rintro ⟨x, h1, h2⟩
  obtain ⟨_, _, rfl, ha, has⟩ := Steps.node_inv rfl h1
  obtain ⟨_, _, e, hb, hbs⟩ := Steps.node_inv rfl h2
  cases e
  exact ⟨rfl, ⟨_, ha, hb⟩, ⟨_, has, hbs⟩⟩

theorem Join.done_arg {π : Count} {a as : Term} : ¬ Join done (arg π a as) := by
  rintro ⟨x, h1, h2⟩
  cases h1.atom_inv
  obtain ⟨_, _, e, _, _⟩ := Steps.node_inv rfl h2
  cases e

theorem append_join {ps : Term} (hp : IsArgs ps) : ∀ {qs fs gs : Term}, IsArgs qs → ps.argCount = qs.argCount → Join (append ps fs) (append qs gs) →
    Join ps qs ∧ Join fs gs := by
  induction hp with
  | done =>
    intro qs fs gs hq count j
    cases hq with
    | done => exact ⟨.refl _, j⟩
    | arg => cases count
  | arg _ ih =>
    intro qs fs gs hq count j
    cases hq with
    | done => cases count
    | arg hq =>
      obtain ⟨rfl, ja, j⟩ := j.arg_inv
      obtain ⟨h1, h2⟩ := ih hq (Nat.succ.inj count) j
      exact ⟨ja.node h1, h2⟩

theorem ctor_join {d c d' c' : Nat} {cells cells' : List Bool} {as as' : Term}
    (j : Join (app (atom (.ctor d c cells)) as) (app (atom (.ctor d' c' cells')) as')) : d = d' ∧ c = c' ∧ Join as as' := by
  obtain ⟨x, h1, h2⟩ := j
  obtain ⟨_, rfl, s1⟩ := h1.ctor_inv
  obtain ⟨_, e, s2⟩ := h2.ctor_inv
  cases e
  exact ⟨rfl, rfl, _, s1, s2⟩

end

section
open Term

/-! ## Lists of arguments for a function type -/

/-- The variables outside of the parameters keep their values. -/
theorem argsSubst_outer {as : Term} (h : IsArgs as) : ∀ (σ : Nat → Term) (i : Nat), argsSubst as σ (i + as.argCount) = σ i := by
  induction h with
  | done => exact fun _ _ => rfl
  | @arg _ a rest _ ih =>
    intro σ i
    show argsSubst rest (cons a σ) (i + (rest.argCount + 1)) = σ i
    rw [show i + (rest.argCount + 1) = (i + 1) + rest.argCount by omega, ih]
    rfl

theorem argsSubst_inner {as : Term} (h : IsArgs as) : ∀ (σ σ' : Nat → Term) (i : Nat), i < as.argCount → argsSubst as σ i = argsSubst as σ' i := by
  induction h with
  | done => intro _ _ i hi; cases hi
  | @arg _ a rest hrest ih =>
    intro σ σ' i hi
    show argsSubst rest (cons a σ) i = argsSubst rest (cons a σ') i
    by_cases h : i < rest.argCount
    · exact ih _ _ i h
    · have hi : i < rest.argCount + 1 := hi
      obtain rfl : i = 0 + rest.argCount := by omega
      rw [argsSubst_outer hrest, argsSubst_outer hrest]
      rfl

theorem TotalType.ending {T : Term} (h : TotalType T) : ∃ b, T.ending = some (b, T.pis) := by
  induction h with
  | ret | all => exact ⟨_, rfl⟩
  | pi _ ih => obtain ⟨b, h⟩ := ih; exact ⟨b, ending_pi h⟩

theorem TotalType.rename {T : Term} (h : TotalType T) : ∀ ξ, TotalType (T.rename ξ) := by
  induction h with
  | ret => exact fun _ => .ret
  | all => exact fun _ => .all
  | pi _ ih => exact fun _ => .pi (ih _)

theorem TotalType.addLast {T : Term} (h : TotalType T) (π : Count) (S : Term) : TotalType (addLast π S T) := by
  induction h with
  | ret => exact .pi .ret
  | all => exact .pi .all
  | pi _ ih => exact .pi ih

theorem pis_rename (T : Term) : ∀ ξ, (T.rename ξ).pis = T.pis := by
  induction T with
  | var | atom | node => exact fun _ => rfl
  | bind g A T _ ih => intro ξ; cases g <;> first | rfl | exact congrArg (· + 1) (ih _)

theorem TotalType.pis_addLast {T : Term} (h : TotalType T) (π : Count) (S : Term) : (Typekernel.addLast π S T).pis = T.pis + 1 := by
  induction h with
  | ret | all => rfl
  | pi _ ih => exact congrArg (· + 1) ih

/-! ## Results -/

theorem takeArgs_snoc {as : Term} (h : IsArgs as) (π : Count) (a : Term) : (snoc π a as).takeArgs as.argCount = as := by
  induction h with
  | done => rfl
  | arg _ ih => exact congrArg _ ih

end

section
open Term
open Interp (IsTele)

theorem isTele_subst {T : Term} (h : IsTele T) (σ : Nat → Term) : IsTele (T.subst σ) := by
  unfold IsTele at h
  split at h <;> first | trivial | exact h.elim

theorem fills_next {Γ : Ctx} {σ : Nat → Term} {e : Entry} (f : Fills Γ σ) (a : Term) (he : ∀ v, e.val = some v → Join a (v.subst σ)) :
    Fills (e :: Γ) (cons a σ) := by
  intro i e' v hi hv
  rw [shift_cons]
  cases i with
  | zero => cases hi; rw [shift_zero]; exact he v hv
  | succ i => exact f i e' v hi hv

end

section
open Term

/-! ## Lists of parameters -/

/-- The parameters `as` and then `rest`. -/
def argsOf : List Term → Term → Term
  | [], rest => rest
  | a :: as, rest => arg .erased a (argsOf as rest)

/-- The values of the variables after the parameters `as`. -/
def envOf : List Term → (Nat → Term) → Nat → Term
  | [], σ => σ
  | a :: as, σ => envOf as (cons a σ)

theorem argsOf_add (as : List Term) (a rest : Term) : argsOf (as ++ [a]) rest = argsOf as (arg .erased a rest) := by
  induction as with
  | nil => rfl
  | cons _ _ ih => exact congrArg _ ih

theorem envOf_add (as : List Term) (a : Term) : ∀ σ, envOf (as ++ [a]) σ = cons a (envOf as σ) := by
  induction as with
  | nil => exact fun _ => rfl
  | cons _ _ ih => exact fun _ => ih _

theorem argsOf_isArgs (as : List Term) : IsArgs (argsOf as done) := by
  induction as with
  | nil => exact .done
  | cons _ _ ih => exact .arg ih

theorem argsOf_count (as : List Term) : (argsOf as done).argCount = as.length := by
  induction as with
  | nil => rfl
  | cons _ _ ih => exact congrArg (· + 1) ih

theorem argsOf_subst (as : List Term) : ∀ σ, argsSubst (argsOf as done) σ = envOf as σ := by
  induction as with
  | nil => exact fun _ => rfl
  | cons _ _ ih => exact fun _ => ih _

theorem envOf_skip (as : List Term) : ∀ σ i, envOf as σ (as.length + i) = σ i := by
  induction as with
  | nil => intro σ i; exact congrArg σ (Nat.zero_add i)
  | cons a as ih =>
    intro σ i
    show envOf as (cons a σ) (as.length + 1 + i) = _
    rw [show as.length + 1 + i = as.length + (i + 1) by omega, ih]
    rfl

theorem ownParams_env (as : List Term) : ∀ σ, (ownParams as.length 0).subst (envOf as σ) = argsOf as done := by
  induction as with
  | nil => exact fun _ => rfl
  | cons a as ih =>
    intro σ
    show arg .erased (envOf as (cons a σ) (0 + as.length)) ((ownParams as.length 0).subst (envOf as (cons a σ))) = _
    rw [ih, Nat.zero_add, show envOf as (cons a σ) as.length = a from envOf_skip as (cons a σ) 0]
    rfl

theorem ownParams_shift (n k : Nat) (a : Term) (σ : Nat → Term) :
    (ownParams n (k + 1)).subst (cons a σ) = (ownParams n k).subst σ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show arg .erased (cons a σ (k + 1 + n)) _ = arg .erased (σ (k + n)) _
    rw [ih, show k + 1 + n = k + n + 1 by omega]
    rfl

theorem peel_next {π : Count} {A T' : Term} : ∀ {n : Nat} {T : Term}, peel n T = pi π A T' → peel (n + 1) T = T' := by
  intro n
  induction n with
  | zero => intro T h; subst h; rfl
  | succ n ih =>
    intro T h
    cases T with
    | bind _ _ T => exact ih (T := T) h
    | _ => cases h

/-! ## Types inside of a declaration -/

/-- `Opened K positive as Γ uses K' positive'`: after the arguments `as` for the type `K`, its parameters are the context `Γ`, and `K'` is
left. -/
inductive Opened (K : Term) (positive : List Bool) : List Term → Ctx → List Bool → Term → List Bool → Prop where
  | start : Opened K positive [] [] [] K positive
  | fixed {as a Γ uses P K' rest} : Opened K positive as Γ uses (pi .erased P K') rest → rest.headD false = false →
      Opened K positive (as ++ [a]) (.plain .erased P :: Γ) (false :: uses) K' rest.tail
  | positive {as a Γ uses m K' rest} : Opened K positive as Γ uses (pi .erased (sort (.type m)) K') rest → rest.headD false = true →
      Opened K positive (as ++ [a]) (.hidden :: Γ) (true :: uses) K' rest.tail

theorem Opened.pis {K K' : Term} {positive rest uses : List Bool} {as : List Term} {Γ : Ctx} (h : Opened K positive as Γ uses K' rest) :
    K.pis = as.length + K'.pis := by
  induction h with
  | start => exact (Nat.zero_add _).symm
  | fixed _ _ ih | positive _ _ ih =>
    rw [ih, List.length_append]
    simp only [Term.pis, List.length_singleton]
    omega

theorem before_data {N : Module} {g e : Nat} {E : Data} (h : (N.before g).data e = some E) : E.group < g ∧ N.data e = some E := by
  simpa [Module.before, Option.filter_eq_some_iff, and_comm] using h

theorem group_data {N : Module} {g e : Nat} {E : Data} (h : N.group g e = some E) : E.group = g ∧ N.data e = some E := by
  simpa [Module.group, Option.filter_eq_some_iff, and_comm] using h

/-- Without mutable fields, a constructor takes no space in the heap. -/
theorem allocate_frozen (heap : List Value) : ∀ (vs : List Value) (cells : List Bool), vs.length = cells.length →
    (∀ (i : Nat) (b : Bool), cells[i]? = some b → b = false) → State.allocate heap vs cells = (vs, heap) := by
  intro vs
  induction vs with
  | nil => intro cells _ _; simp [State.allocate]
  | cons v vs ih =>
    intro cells len frozen
    cases cells with
    | nil => cases len
    | cons b cells =>
      cases frozen 0 b rfl
      simp only [State.allocate]
      rw [ih cells (Nat.succ.inj len) fun i b h => frozen (i + 1) b h]

theorem allocate_params (n : Nat) (heap vs : List Value) (cells : List Bool) :
    State.allocate heap (List.replicate n .hole ++ vs) (List.replicate n false ++ cells) =
      (List.replicate n .hole ++ (State.allocate heap vs cells).1, (State.allocate heap vs cells).2) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, List.cons_append, State.allocate, ih]

/-! ## Modules -/

theorem Module.before_before (M : Module) {e f : Nat} (h : e ≤ f) : (M.before f).before e = M.before e := by
  simp only [Module.before, Option.filter_filter]
  congr 1
  funext g
  congr 1
  funext E
  by_cases hg : E.group < e
  · simp [hg, Nat.lt_of_lt_of_le hg h]
  · simp [hg]

theorem Module.group_before (M : Module) {e f : Nat} (h : e < f) : (M.before f).group e = M.group e := by
  funext g
  simp only [Module.before, Module.group, Option.filter_filter]
  congr 1
  funext E
  by_cases hg : E.group = e
  · simp [hg, h]
  · simp [hg]

theorem Covariant.mono {look look' : Nat → Option Data} (known : ∀ e E, look e = some E → look' e = some E) {uses : List Bool} {c : Covariance}
    (h : Covariant look uses c) : Covariant look' uses c := by
  induction h with
  | plain h => exact .plain h
  | var h => exact .var h
  | nullable _ ih => exact .nullable ih
  | data hE wide _ ih => exact .data (known _ _ hE) wide ih
  | done => exact .done
  | same h _ ih => exact .same h ih
  | wide h _ _ ih1 ih2 => exact .wide h ih1 ih2

theorem CovariantCtor.mono {look look' : Nat → Option Data} (known : ∀ e E, look e = some E → look' e = some E) {uses covariant cells : List Bool}
    {K T : Term} (h : CovariantCtor look uses K covariant T cells) : CovariantCtor look' uses K covariant T cells := by
  induction h with
  | fields h =>
    refine .fields ?_
    induction h with
    | done => exact .done
    | field hA _ ih => exact .field (hA.mono known) ih
    | cell hA _ ih => exact .cell hA ih
  | param _ ih => exact .param ih

end

end Typekernel
