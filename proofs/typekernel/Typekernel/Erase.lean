import Typekernel.Rules

/-!
# Erasure

Erasure replaces types, proofs and erased arguments with `hole`. The binders stay, so that variables keep their numbers.
A later step can remove the holes and the parameters that only receive holes.
-/

namespace Typekernel

open Term

namespace Term

def erase : Term → Term
  | var i => var i
  | atom a =>
    match a with
    | .lit _ | .prim _ | .ctor .. | .isData _ | .done => atom a
    | _ => hole
  | node g a b =>
    match g with
    | .app _ | .appAny | .mat _ | .case | .setField _ | .ite | .branches | .recIn | .assign | .perform | .handle | .arms | .arm | .guard => node g a.erase b.erase
    | .arg .erased | .letIn .erased _ => node g hole b.erase
    | .arg _ | .letIn _ _ => node g a.erase b.erase
    | .body _ | .assert _ | .field _ | .declare | .fix _ | .again _ => node g a.erase done
    | .up | .down => b.erase
    | .evidence => a.erase
    | .ret _ | .all | .boxOf | .nullable | .effect | .resumption | .eq | .sides | .part | .proof | .absurd => hole
  | bind g _ b =>
    match g with
    | .pi _ | .such => hole
    | _ => bind g hole b.erase

theorem erase_arg {π : Count} (h : π ≠ .erased) (a rest : Term) : (arg π a rest).erase = arg π a.erase rest.erase := by
  cases π <;> first | exact absurd rfl h | rfl

theorem erase_letIn {π : Count} (h : π ≠ .erased) (ε : Mode) (t u : Term) :
    (node (.letIn π ε) t u).erase = node (.letIn π ε) t.erase u.erase := by
  cases π <;> first | exact absurd rfl h | rfl

theorem erase_letVar (π : Count) (assigned : Bool) (A u : Term) :
    (Term.bind (.letVar π assigned) A u).erase = Term.bind (.letVar π assigned) hole u.erase := rfl

end Term

/-- How often an erased term uses variable `i`, read off the term alone. -/
def uses : Nat → Term → Count
  | i, var j => if i = j then .once else .erased
  | _, atom _ => .erased
  | i, node g a b =>
    match g with
    | .arg π | .letIn π _ => (π.times (uses i a)).plus (uses i b)
    | .setField _ => (uses i a).plus (Count.many.times (uses i b))
    | .branches | .case => (uses i a).larger (uses i b)
    | .recIn => (Count.many.times (uses i a)).plus (uses i b)
    | .fix _ => Count.many.times (uses i a)
    | .handle => Count.many.times ((uses i a).plus (uses i b))
    | _ => (uses i a).plus (uses i b)
  | i, .bind _ a b => (uses i a).plus (uses (i + 1) b)

/-- What a judgment says about the erased term. -/
def Counted : Judg → Prop
  | .term p _ t _ _ U | .lams p _ t _ U | .args p _ t _ _ _ U | .arms p _ t _ U | .cases p _ _ _ _ _ _ t _ _ U => p = .runtime → ∀ i, U i = uses i t.erase
  | _ => True

/-- **The use counts of the rules are exactly those of the erased program.** -/
theorem counted_of_ok {M : Module} {j : Judg} (h : Ok M j) : Counted j := by
  induction h with
  | var | late =>
    intro hp i
    subst hp
    simp [Place.use, Uses.one, erase, uses]
  | argsTotal hπ | argsProg hπ | letTotal hπ | letProg hπ =>
    intro hp i
    simp_all [Counted, erase_arg hπ, erase_letIn hπ, erase_letVar, uses, Uses.plus, Uses.times, Uses.outside, Count.erased_plus]
  | _ =>
    first
    | trivial
    | (intro hp i
       simp_all [Counted, erase, uses, Place.use, Uses.none, Uses.one, Uses.plus, Uses.times, Uses.larger, Uses.outside,
         Count.erased_plus, Count.plus_none, Count.times_none, Count.plus_assoc]
       done)

/-- A variable that the judgment does not use at run time does not occur in the erased term. -/
def Unused : Judg → Prop
  | .term p _ t _ _ U | .lams p _ t _ U | .args p _ t _ _ _ U | .arms p _ t _ U | .cases p _ _ _ _ _ _ t _ _ U =>
    p = .runtime → ∀ i, U i = .erased → ¬ Free i t.erase
  | _ => True

/-- **A variable that is not used at run time does not occur in the erased program.** In particular, nothing at run time reads a type,
a proof or an erased argument. -/
theorem unused_of_ok {M : Module} {j : Judg} (h : Ok M j) : Unused j := by
  induction h with
  | var | late =>
    intro hp i hi hf
    subst hp
    simp only [erase, Free] at hf
    simp [Place.use, Uses.one, hf] at hi
  | assign _ _ _ ih =>
    intro hp i hi hf
    subst hp
    simp only [Uses.plus, Count.plus_erased, Place.use, Uses.one] at hi
    simp only [erase, Free] at hf
    rcases hf with hf | hf
    · simp [hf] at hi
    · exact ih rfl i hi.2 hf
  | argsTotal hπ _ _ iha ihs | argsProg hπ _ _ iha ihs =>
    intro hp i hi hf
    simp only [Uses.plus, Uses.times, Count.plus_erased, Count.times_erased, hπ, false_or] at hi
    simp only [erase_arg hπ, Free] at hf
    exact hf.elim (iha hp i hi.1) (ihs hp i hi.2)
  | letTotal hπ _ _ _ _ _ iht ihu | letProg hπ _ _ _ _ _ _ iht ihu _ =>
    intro hp i hi hf
    simp only [Uses.plus, Uses.times, Uses.outside, Count.plus_erased, Count.times_erased, hπ, false_or] at hi
    simp only [erase_letIn hπ, erase_letVar, Free, false_or] at hf
    exact hf.elim (iht hp i hi.1) (ihu hp (i + 1) hi.2)
  | _ =>
    first
    | trivial
    | (intro hp i hi hf
       simp_all [Unused, erase, Free, Uses.plus, Uses.times, Uses.larger, Uses.outside, Count.plus_erased, Count.times_erased,
         Count.larger_erased]
       done)

end Typekernel
