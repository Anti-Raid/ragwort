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
    | .up | .the | .down => b.erase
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

end Typekernel
