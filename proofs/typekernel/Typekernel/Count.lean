/-!
# Use counts

How often a variable may be used at run time, and how often a term uses each variable.
-/

namespace Typekernel

inductive Count where
  /-- Never at run time. -/
  | erased
  /-- At most once. -/
  | once
  | many
  deriving DecidableEq, Repr

namespace Count

/-- The count of a variable that is used in two places, both of which run. -/
def plus : Count → Count → Count
  | erased, b => b
  | a, erased => a
  | _, _ => many

/-- The count of a variable that a value uses `b` times, when the value itself is used `a` times. -/
def times : Count → Count → Count
  | erased, _ => erased
  | _, erased => erased
  | once, b => b
  | a, once => a
  | many, many => many

/-- The larger count. It is the count of a variable that two branches use, of which one runs. -/
def larger : Count → Count → Count
  | erased, b => b
  | a, erased => a
  | once, once => once
  | _, _ => many

/-- `a.allows b`: a variable that is declared with `a` may be used `b` times. -/
def allows : Count → Count → Bool
  | many, _ => true
  | once, many => false
  | once, _ => true
  | erased, erased => true
  | erased, _ => false

theorem plus_comm (a b : Count) : a.plus b = b.plus a := by cases a <;> cases b <;> rfl
theorem plus_assoc (a b c : Count) : (a.plus b).plus c = a.plus (b.plus c) := by cases a <;> cases b <;> cases c <;> rfl
theorem times_comm (a b : Count) : a.times b = b.times a := by cases a <;> cases b <;> rfl
theorem times_assoc (a b c : Count) : (a.times b).times c = a.times (b.times c) := by cases a <;> cases b <;> cases c <;> rfl
theorem times_plus (a b c : Count) : a.times (b.plus c) = (a.times b).plus (a.times c) := by
  cases a <;> cases b <;> cases c <;> rfl
theorem once_times (a : Count) : once.times a = a := by cases a <;> rfl

/-- A sum is erased only if both parts are. Erasure relies on it. -/
theorem plus_erased {a b : Count} : a.plus b = erased ↔ a = erased ∧ b = erased := by cases a <;> cases b <;> decide
/-- A product is erased only if one part is. Erasure relies on it. -/
theorem times_erased {a b : Count} : a.times b = erased ↔ a = erased ∨ b = erased := by cases a <;> cases b <;> decide
theorem larger_erased {a b : Count} : a.larger b = erased ↔ a = erased ∧ b = erased := by cases a <;> cases b <;> decide

theorem erased_plus (a : Count) : erased.plus a = a := by cases a <;> rfl
theorem plus_none (a : Count) : a.plus erased = a := by cases a <;> rfl
theorem erased_times (a : Count) : erased.times a = erased := by cases a <;> rfl
theorem times_none (a : Count) : a.times erased = erased := by cases a <;> rfl

theorem allows_refl (a : Count) : a.allows a = true := by cases a <;> rfl
theorem allows_trans {a b c : Count} : a.allows b = true → b.allows c = true → a.allows c = true := by
  cases a <;> cases b <;> cases c <;> decide
theorem allows_erased (a : Count) : a.allows erased = true := by cases a <;> rfl
theorem erased_allows {a : Count} : erased.allows a = true ↔ a = erased := by cases a <;> decide

end Count

/-- How often a term uses each variable. The innermost variable is 0. -/
abbrev Uses := Nat → Count

namespace Uses

def none : Uses := fun _ => .erased
def one (i : Nat) : Uses := fun j => if j = i then .once else .erased
def plus (U V : Uses) : Uses := fun i => (U i).plus (V i)
def times (π : Count) (U : Uses) : Uses := fun i => π.times (U i)
def larger (U V : Uses) : Uses := fun i => (U i).larger (V i)
/-- The uses of the variables outside the innermost binder. -/
def outside (U : Uses) : Uses := fun i => U (i + 1)

end Uses

end Typekernel
