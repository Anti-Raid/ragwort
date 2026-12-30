import Typekernel.SameTerms
import Typekernel.Containers

/-!
# How the kernel compares: examples

What `equalAt` finds, what it refuses because the terms differ, and what it does not find although the terms are equal.
-/

namespace Typekernel.Core

open Term

abbrev oneFn : Ctx := [param intToInt]
abbrev useFn : Ctx := [param intToInt, param (pi .many intToInt (ret .total (base .int)))]
abbrev typeOfFn : Ctx := [param intToInt, param (pi .many intToInt (ret .total type0))]
abbrev intToIntProg : Term := pi .many (base .int) (ret .prog (base .int))
abbrev withPair : Ctx := [param intToInt, param (CoupleType (pi .many intToInt (ret .total (base .int))) (base .int))]

/-! ## Found -/

-- `f` and `(lambda (x) (f x))`, also below a binder, as an argument, and inside a type.
#guard equalAt {} 20 oneFn (var 0) (wrapped (var 0)) intToInt
#guard equalAt {} 20 [] (lam .many intToInt (body .total (wrapped (var 0)))) (lam .many intToInt (body .total (var 0))) onFunctions
#guard equalAt {} 20 useFn (call1 (var 1) (var 0)) (call1 (var 1) (wrapped (var 0))) (base .int)
#guard equalAt {} 20 typeOfFn (pi .many (call1 (var 1) (var 0)) (ret .total (base .int))) (pi .many (call1 (var 1) (wrapped (var 0))) (ret .total (base .int))) type0
-- The same for a function that may have effects.
#guard equalAt {} 20 [param intToIntProg] (var 0) (lam .many (base .int) (body .prog (node (.app .prog) (var 1) (arg .many (var 0) done)))) intToIntProg
-- `p` and `(Vec2 (Vec2-x p) (Vec2-y p))`, and a function that is read from a struct.
#guard equalAt structs 20 [param Vec2Type] (var 0) (vec2 (field 0 (var 0)) (field 1 (var 0))) Vec2Type
#guard equalAt structs 30 withPair (call1 (field 2 (var 1)) (var 0)) (call1 (field 2 (var 1)) (wrapped (var 0))) (base .int)
-- Recursive functions.
#guard equalAt containers 30 [] (lengthOf (base .int) three) (int 3) (base .int)
#guard equalAt containers 30 [param (listOf (base .int))] (lengthOf (base .int) (consOf (base .int) (int 1) (var 0)))
  (call2 (prim .add) (int 1) (lengthOf (base .int) (var 0))) (base .int)
#guard equalAt {} 40 [] (call1 sumTo (int 4)) (int 10) (base .int)

/-! ## Refused, as the terms differ -/

#guard !equalAt {} 20 [] (lam .many (base .int) (body .total (var 0))) (lam .many (base .int) (body .total (int 0))) intToInt
#guard !equalAt structs 20 [param Vec2Type, param Vec2Type] (var 0) (var 1) Vec2Type
#guard !equalAt structs 20 [param Vec2Type] (var 0) (vec2 (field 1 (var 0)) (field 0 (var 0))) Vec2Type
#guard !equalAt containers 30 [] (listOf intToInt) (listOf (base .int)) type0

/-! ## Not found, although the terms are equal -/

-- An `if` or a function that calls itself, which waits for a variable: only the first stage looks inside.
#guard !equalAt {} 40 oneFn (choose (var 0)) (choose (wrapped (var 0))) (base .int)
#guard !equalAt containers 40 [param (pi .many intToInt (ret .total (listOf intToInt))), param intToInt] (lengthOf intToInt (call1 (var 0) (var 1)))
  (lengthOf intToInt (call1 (var 0) (wrapped (var 1)))) (base .int)
-- The limit is too low.
#guard !equalAt {} 5 [] (call1 sumTo (int 4)) (int 10) (base .int)

/-! ## In a proof -/

section
variable {M : Module}

theorem empty_context : Ok M (.context []) := .contextNil

/-- One run of `equalAt` replaces the whole derivation in `below_binder`. -/
theorem below_binder_compared : Ok {} (.same [] (lam .many intToInt (body .total (wrapped (var 0)))) (lam .many intToInt (body .total (var 0))) onFunctions) := by
  have type : Ok {} (typed [] onFunctions type0) := by types
  exact .compared (n := 20) empty_context type (by types) (by types) (by decide +kernel)

/-- **No limit makes the kernel mix up** `(lambda (x) x)` and `(lambda (x) 0)`. -/
theorem never_mixed_up (hM : Accepted M) (n : Nat) :
    equalAt M n [] (lam .many (base .int) (body .total (var 0))) (lam .many (base .int) (body .total (int 0))) intToInt = false := by
  cases h : equalAt M n [] (lam .many (base .int) (body .total (var 0))) (lam .many (base .int) (body .total (int 0))) intToInt with
  | false => rfl
  | true => exact absurd (.compared empty_context intToInt_type (by types) (by types) h) (different hM)
end

end Typekernel.Core
