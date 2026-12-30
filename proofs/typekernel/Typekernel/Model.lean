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

structure Meaning where
  /-- The terms of the type. -/
  mem : Term → Prop
  /-- `real n a v`: for `n` steps of the machine, `v` stands for the term `a`. -/
  real : Nat → Term → Value → Prop

instance : CoeFun Meaning fun _ => Term → Prop := ⟨Meaning.mem⟩

/-- What a call with these arguments does with the pending work, for some number of steps. -/
abbrev Comp := List Value → Nat → List Frame → Prop

/-- The meaning of a function type is about calls. For terms, a call is built from the rest of its arguments. -/
structure CallMeaning where
  mem : (Term → Term) → Prop
  real : Nat → (Term → Term) → Comp → Prop

instance : CoeFun CallMeaning fun _ => (Term → Term) → Prop := ⟨CallMeaning.mem⟩

inductive Sense where
  | type (P : Meaning)
  | call (R : CallMeaning)

/-- The term evaluates to a value. -/
def Canon (v : Term) : Prop := ∃ w s, Steps v w ∧ w.shape = some s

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

def baseReal : Base → Nat → Term → Value → Prop
  | .any, n, a, v => AnyReal n a v
  | b, _, a, v => baseMem b a ∧ ∃ l, Steps a (lit l) ∧ v = .lit l

def baseMeaning (b : Base) : Meaning := ⟨baseMem b, baseReal b⟩

namespace Meaning

def empty : Meaning := ⟨fun _ => False, fun _ _ _ => False⟩

/-- Proofs and types do not exist at run time. -/
def terms (P : Term → Prop) : Meaning := ⟨P, fun _ _ _ => False⟩

def nullable (P : Meaning) : Meaning :=
  ⟨fun a => Steps a (lit .nil) ∨ P a, fun n a v => (Steps a (lit .nil) ∧ v = .lit .nil) ∨ (P a ∧ P.real n a v)⟩

/-- A call of the value `v`, whether or not it is untyped. -/
def callOf (v : Value) : Comp := fun vs j frames => ∀ c heap checked, OutSafe j (State.call ⟨c, frames, heap⟩ checked v vs)

/-- `isProof` tells whether the function returns a proof, and `params` how many parameters it has. -/
def function (isProof : Bool) (params : Nat) (R : CallMeaning) : Meaning where
  mem f := (isProof = false → IsFunction f) ∧ R fun as => app f as
  real n f v := Agrees f v ∧ v.arity = some params ∧ R.real n (fun as => app f as) (callOf v)

/-- What a total computation of the term `a` gives. -/
def Total (P : Meaning) (a : Term) (n : Nat) (v : Value) : Prop := P.real n a v

/-- What a program of this type gives: a value that stands for some term. -/
def Prog (P : Meaning) (n : Nat) (v : Value) : Prop := ∃ a, P a ∧ P.real n a v

/-- What arrives for a parameter with count `π`. -/
def Passed (P : Meaning) (π : Count) (n : Nat) (a : Term) (v : Value) : Prop :=
  (π = .erased ∧ v = .hole) ∨ (π ≠ .erased ∧ P.real n a v)

end Meaning

namespace CallMeaning

def retTotal (P : Meaning) : CallMeaning :=
  ⟨fun k => P (k done), fun n k c => ∀ j, j ≤ n → ∀ frames, Accepts j frames (P.Total (k done)) → c [] j frames⟩

/-- Total code cannot call a program, so nothing is said about the terms. -/
def retProg (P : Meaning) : CallMeaning :=
  ⟨fun _ => True, fun n _ c => ∀ j, j ≤ n → ∀ frames, Accepts j frames P.Prog → c [] j frames⟩

/-- `F` relates each argument to the meaning of the rest of the function type. -/
def pi (π : Count) (P : Meaning) (F : Term → CallMeaning → Prop) : CallMeaning where
  mem k := ∀ a R, P a → F a R → R fun as => k (arg π a as)
  real n k c := ∀ a R, P a → F a R → ∀ m, m ≤ n → ∀ v, P.Passed π m a v → R.real m (fun as => k (arg π a as)) fun vs => c (v :: vs)

theorem pi_congr {π : Count} {P : Meaning} {F F' : Term → CallMeaning → Prop} (h : ∀ a, P a → ∀ R, F a R ↔ F' a R) :
    pi π P F = pi π P F' := by
  unfold pi
  congr 1
  · funext k
    exact propext ⟨fun H a R ha hR => H a R ha ((h a ha R).mpr hR), fun H a R ha hR => H a R ha ((h a ha R).mp hR)⟩
  · funext n k c
    exact propext ⟨fun H a R ha hR => H a R ha ((h a ha R).mpr hR), fun H a R ha hR => H a R ha ((h a ha R).mp hR)⟩

end CallMeaning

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

/-- `Interp U l A S`: at level `l`, the type `A` has the meaning `S`. A function type also has a meaning for calls. -/
inductive Interp (U : Level → Term → Prop) (l : Nat) : Term → Sense → Prop where
  | step {A B S} : Par A B → Interp U l B S → Interp U l A S
  | base (b) : Interp U l (base b) (.type (baseMeaning b))
  | falsum : Interp U l (atom .false) (.type .empty)
  | eq (A a b) : Interp U l (eq A a b) (.type (.terms fun _ => Join a b))
  | nullable {A r P} : Interp U l A (.type P) → Interp U l (node .nullable A r) (.type P.nullable)
  /-- No total term makes a box or an effect. -/
  | boxOf (A r) : Interp U l (node .boxOf A r) (.type .empty)
  | effect (Q R) : Interp U l (effect Q R) (.type .empty)
  | sort {s : Level} : s.number < l → Interp U l (sort s) (.type (.terms (U s)))
  | function {T R b n} : T.ending = some (b, n) → Interp U l T (.call R) → Interp U l T (.type (.function b n R))
  | retProg {B r P} : Interp U l B (.type P) → Interp U l (node (.ret .prog) B r) (.call (.retProg P))
  | retTotal {B r P} : Interp U l B (.type P) → Interp U l (node (.ret .total) B r) (.call (.retTotal P))
  | all {B r P} : Interp U l B (.type P) → Interp U l (node .all B r) (.call (.retTotal P))
  | pi {π A T P} {F : Term → CallMeaning → Prop} : Interp U l A (.type P) → (∀ a, P a → ∃ R, F a R) →
      (∀ a R, P a → F a R → Interp U l (T.inst a) (.call R)) → Interp U l (pi π A T) (.call (.pi π P F))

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
  | boxOf => intro A' s; obtain ⟨_, _, rfl, _, _⟩ := Par.node_inv rfl s; exact .boxOf _ _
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
  | retProg | retTotal | all | pi => cases hS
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

theorem empty_inv {g : Tag} (hg : g = .boxOf ∨ g = .effect) {A r : Term} {P : Meaning} (h : Interp U l (node g A r) (.type P)) :
    P = .empty := by
  generalize hA : node g A r = E at h
  generalize hS : Sense.type P = S at h
  induction h generalizing A r with
  | step s _ ih =>
    subst hA
    obtain ⟨_, _, rfl, _, _⟩ := Par.node_inv (by rcases hg with rfl | rfl <;> rfl) s
    exact ih rfl hS
  | boxOf => cases hS; rfl
  | effect => cases hS; rfl
  | function h => subst hA; rcases hg with rfl | rfl <;> cases h
  | eq | nullable => cases hA; rcases hg with h | h <;> cases h
  | retProg | retTotal | all | pi => cases hS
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
  | retProg | retTotal | all | pi => cases hS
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

def Sense.sameKind : Sense → Sense → Prop
  | .type _, .type _ | .call _, .call _ => True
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
    | call => cases k
    | type P =>
      rcases atom_inv h' with ⟨_, h, rfl⟩ | ⟨h, _⟩ | ⟨_, h, _⟩ <;> cases h
      rfl
  | falsum =>
    intro S' h' k
    cases S' with
    | call => cases k
    | type P =>
      rcases atom_inv h' with ⟨_, h, _⟩ | ⟨_, rfl⟩ | ⟨_, h, _⟩
      · cases h
      · rfl
      · cases h
  | sort =>
    intro S' h' k
    cases S' with
    | call => cases k
    | type P =>
      rcases atom_inv h' with ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨_, h, _, rfl⟩ <;> cases h
      rfl
  | eq =>
    intro S' h' k
    cases S' with
    | call => cases k
    | type P => rw [eq_inv h' rfl]
  | nullable _ ih =>
    intro S' h' k
    cases S' with
    | call => cases k
    | type P =>
      obtain ⟨Q, hQ, rfl⟩ := nullable_inv h'
      cases ih hQ trivial
      rfl
  | boxOf =>
    intro S' h' k
    cases S' with
    | call => cases k
    | type P => rw [empty_inv (.inl rfl) h']
  | effect =>
    intro S' h' k
    cases S' with
    | call => cases k
    | type P => rw [empty_inv (.inr rfl) h']
  | function hb _ ih =>
    intro S' h' k
    cases S' with
    | call => cases k
    | type P =>
      obtain ⟨R, hR, rfl⟩ := function_inv hb h'
      cases ih hR trivial
      rfl
  | retProg _ ih =>
    intro S' h' k
    cases S' with
    | type => cases k
    | call R =>
      obtain ⟨P, hP, rfl⟩ := retProg_inv h'
      cases ih hP trivial
      rfl
  | retTotal _ ih =>
    intro S' h' k
    cases S' with
    | type => cases k
    | call R =>
      obtain ⟨P, hP, rfl⟩ := retTotal_inv h'
      cases ih hP trivial
      rfl
  | all _ ih =>
    intro S' h' k
    cases S' with
    | type => cases k
    | call R =>
      obtain ⟨P, hP, rfl⟩ := all_inv h'
      cases ih hP trivial
      rfl
  | pi _ hF _ ihA ihT =>
    intro S' h' k
    cases S' with
    | type => cases k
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

theorem AnyReal.join {n : Nat} {a b : Term} {v : Value} (h : AnyReal n a v) (j : Join a b) : AnyReal n b v :=
  anyReal_iff.mpr ⟨h.agrees.join j, (anyReal_iff.mp h).2⟩

theorem baseReal_join {b : Base} {n : Nat} {a a' : Term} {v : Value} (h : baseReal b n a v) (j : Join a a') : baseReal b n a' v := by
  cases b with
  | any => exact AnyReal.join h j
  | _ => obtain ⟨hm, l, hl, hv⟩ := h; exact ⟨baseMeaning_join hm j, l, j.atom hl, hv⟩

/-- A meaning respects evaluation, and what holds for many steps holds for fewer. -/
def Respects : Sense → Prop
  | .type P => (∀ v w, P v → Join v w → P w) ∧ (∀ n a b v, P.real n a v → Join a b → P.real n b v) ∧
      ∀ n m a v, P.real n a v → m ≤ n → P.real m a v
  | .call R => (∀ k k', (∀ as, Join (k as) (k' as)) → R k → R k') ∧
      (∀ n k k' c, (∀ as, Join (k as) (k' as)) → R.real n k c → R.real n k' c) ∧ ∀ n m k c, R.real n k c → m ≤ n → R.real m k c

theorem Respects.empty : Respects (.type .empty) := ⟨fun _ _ h _ => h, fun _ _ _ _ h _ => h, fun _ _ _ _ h _ => h⟩

theorem At.respects {l : Nat} {A : Term} {S : Sense} (h : At l A S) : Respects S := by
  induction h with
  | step _ _ ih => exact ih
  | base b =>
    refine ⟨fun v w => baseMeaning_join, fun n a b v => baseReal_join, fun n m a v h hm => ?_⟩
    cases b with
    | any => exact AnyReal.mono h hm
    | _ => exact h
  | falsum | boxOf | effect => exact .empty
  | eq => exact ⟨fun _ _ h _ => h, fun _ _ _ _ h _ => h, fun _ _ _ _ h _ => h⟩
  | nullable _ ih =>
    refine ⟨?_, ?_, ?_⟩
    · rintro v w (h | h) j
      · exact .inl (j.atom h)
      · exact .inr (ih.1 v w h j)
    · rintro n a b v (⟨h, hv⟩ | ⟨h, hv⟩) j
      · exact .inl ⟨j.atom h, hv⟩
      · exact .inr ⟨ih.1 _ _ h j, ih.2.1 _ _ _ _ hv j⟩
    · rintro n m a v (h | ⟨h, hv⟩) hm
      · exact .inl h
      · exact .inr ⟨h, ih.2.2 _ _ _ _ hv hm⟩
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
    · rintro n m a v ⟨ha, hk, hR⟩ hm
      exact ⟨ha, hk, ih.2.2 _ _ _ _ hR hm⟩
  | retProg _ _ => exact ⟨fun _ _ _ h => h, fun _ _ _ _ _ h => h, fun _ _ _ _ h hm j hj => h j (Nat.le_trans hj hm)⟩
  | retTotal _ ih | all _ ih =>
    refine ⟨fun k k' j h => ih.1 _ _ h (j done), fun n k k' c j h i hi frames hf => ?_, fun _ _ _ _ h hm j hj => h j (Nat.le_trans hj hm)⟩
    exact h i hi frames (hf.weaken fun i v hv => ih.2.1 _ _ _ _ hv (j done))
  | pi _ _ _ _ ihT =>
    refine ⟨?_, ?_, fun _ _ _ _ h hm a R ha hR i hi => h a R ha hR i (Nat.le_trans hi hm)⟩
    · exact fun k k' j h a R ha hR => (ihT a R ha hR).1 _ _ (fun as => j (arg _ a as)) (h a R ha hR)
    · exact fun n k k' c j h a R ha hR m hm v hv => (ihT a R ha hR).2.1 _ _ _ _ (fun as => j (arg _ a as)) (h a R ha hR m hm v hv)

theorem Means.good {A : Term} {P : Meaning} (h : Means A P) : Respects (.type P) := by
  obtain ⟨l, h⟩ := h
  exact h.respects

theorem Calls.good {T : Term} {R : CallMeaning} (h : Calls T R) : Respects (.call R) := by
  obtain ⟨l, h⟩ := h
  exact h.respects

/-- Values look like the terms that they stand for. -/
theorem Means.agrees {A : Term} {P : Meaning} (h : Means A P) {n : Nat} {a : Term} {v : Value} (hv : P.real n a v) : Agrees a v := by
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
  | falsum | eq | boxOf | effect | sort => cases hS; exact hv.elim
  | retProg | retTotal | all | pi => cases hS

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
