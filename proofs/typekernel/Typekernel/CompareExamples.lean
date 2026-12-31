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

abbrev someList : Ctx := [param (pi .many intToInt (ret .total (listOf intToInt))), param intToInt]

/-- `(if b (g f) (f 1))` for the variables `b` and `g` -/
abbrev either (f : Term) : Term :=
  ite (var 0) (eq (base .bool) (var 0) yes) (call1 (var 3) (f.shift 1)) (eq (base .bool) (var 0) no) (call1 (f.shift 1) (int 1))
abbrev withTest : Ctx := param (base .bool) :: useFn

/-- `(match xs [(Nil) 0] [(Cons first rest) (f (first 1))])` for a list `xs` of functions. -/
abbrev useFirst (xs f : Term) : Term :=
  let I := listOf intToInt
  mat 1 xs (case (lam .erased (eq I xs (nil intToInt)) (body .total (int 0)))
    (case (lam .many intToInt (lam .many I (lam .erased (eq I (xs.shift 2) (consOf intToInt (var 1) (var 0))) (body .total (call1 (f.shift 3) (call1 (var 2) (int 1))))))) done))

/-- `(lambda (x) (print (g f)))`, a function with an effect. `print` and `g` are variables. -/
abbrev prints (f : Term) : Term :=
  lam .many (base .int) (body .prog (node (.app .prog) (var 1) (arg .many (node (.app .prog) (var 2) (arg .many (f.shift 1) done)) done)))
abbrev withPrint : Ctx := [param intToIntProg, param (pi .many intToInt (ret .prog (base .int))), param intToInt, param intToInt]

/-! ## Found -/

-- `f` and `(lambda (x) (f x))`, also below a binder, as an argument, and inside a type.
#guard equalAt {} 20 oneFn (var 0) (wrapped (var 0)) intToInt
#guard equalAt {} 20 [] (lam .many intToInt (body .total (wrapped (var 0)))) (lam .many intToInt (body .total (var 0))) onFunctions
#guard equalAt {} 20 useFn (call1 (var 1) (var 0)) (call1 (var 1) (wrapped (var 0))) (base .int)
#guard equalAt {} 20 typeOfFn (pi .many (call1 (var 1) (var 0)) (ret .total (base .int))) (pi .many (call1 (var 1) (wrapped (var 0))) (ret .total (base .int))) type0
-- `p` and `(Vec2 (Vec2-x p) (Vec2-y p))`, and a function that is read from a struct.
#guard equalAt structs 20 [param Vec2Type] (var 0) (vec2 (field 0 (var 0)) (field 1 (var 0))) Vec2Type
#guard equalAt structs 30 withPair (call1 (field 2 (var 1)) (var 0)) (call1 (field 2 (var 1)) (wrapped (var 0))) (base .int)
-- Recursive functions.
#guard equalAt containers 30 [] (lengthOf (base .int) three) (int 3) (base .int)
#guard equalAt containers 30 [param (listOf (base .int))] (lengthOf (base .int) (consOf (base .int) (int 1) (var 0)))
  (call2 (prim .add) (int 1) (lengthOf (base .int) (var 0))) (base .int)
#guard equalAt {} 40 [] (call1 sumTo (int 4)) (int 10) (base .int)
-- An `if`, a `match` or a recursive function that waits for a variable, with `f` written in two ways inside.
#guard equalAt {} 30 oneFn (choose (var 0)) (choose (wrapped (var 0))) (base .int)
#guard equalAt {} 30 withTest (either (var 1)) (either (wrapped (var 1))) (base .int)
#guard equalAt containers 30 someList (useFirst (call1 (var 0) (var 1)) (var 1)) (useFirst (call1 (var 0) (wrapped (var 1))) (wrapped (var 1))) (base .int)
#guard equalAt containers 40 someList (lengthOf intToInt (call1 (var 0) (var 1))) (lengthOf intToInt (call1 (var 0) (wrapped (var 1)))) (base .int)
-- Functions with effects.
#guard equalAt {} 20 [param intToIntProg] (var 0) (lam .many (base .int) (body .prog (node (.app .prog) (var 1) (arg .many (var 0) done)))) intToIntProg
#guard equalAt {} 30 withPrint (prints (var 2)) (prints (wrapped (var 2))) intToIntProg
-- A chain `a = b = c`, where the first step needs evaluation and the second one needs types.
#guard equalAt {} 30 useFn (call1 (var 1) (ite yes hole (var 1) hole (var 0))) (call1 (var 1) (var 0)) (base .int)
#guard equalAt {} 30 useFn (call1 (var 1) (var 0)) (call1 (var 1) (wrapped (var 0))) (base .int)
#guard equalAt {} 30 useFn (call1 (var 1) (ite yes hole (var 1) hole (var 0))) (call1 (var 1) (wrapped (var 0))) (base .int)

/-! ## Refused, as the terms differ -/

#guard !equalAt {} 20 [] (lam .many (base .int) (body .total (var 0))) (lam .many (base .int) (body .total (int 0))) intToInt
#guard !equalAt structs 20 [param Vec2Type, param Vec2Type] (var 0) (var 1) Vec2Type
#guard !equalAt structs 20 [param Vec2Type] (var 0) (vec2 (field 1 (var 0)) (field 0 (var 0))) Vec2Type
#guard !equalAt containers 30 [] (listOf intToInt) (listOf (base .int)) type0
#guard !equalAt {} 40 [param intToInt, param intToInt] (choose (var 0)) (ite (var 0) (tested intToInt (var 0) yes) (int 3) (tested intToInt (var 0) no) (int 2)) (base .int)
#guard !equalAt {} 40 withTest (either (var 1)) (either (lam .many (base .int) (body .total (int 5)))) (base .int)
#guard !equalAt containers 40 someList (useFirst (call1 (var 0) (var 1)) (var 1)) (useFirst (call1 (var 0) (var 1)) (lam .many (base .int) (body .total (int 5)))) (base .int)
#guard !equalAt {} 40 withPrint (prints (var 2)) (prints (var 3)) intToIntProg

/-! ## Steps that keep types

The two sides are equal only after a `match`, a field or a recursive function took a step, and then `f` is written in two ways. -/

/-- `f`, `g : (Int → Int) → Int`, a list of functions, and another function -/
abbrev steps : Ctx := [param intToInt, param (pi .many intToInt (ret .total (base .int))), param (listOf intToInt), param intToInt]

/-- `(match xs [(Nil) 0] [(Cons first rest) (g first)])` -/
abbrev applyFirst (xs : Term) : Term :=
  let I := listOf intToInt
  mat 1 xs (case (lam .erased (eq I xs (nil intToInt)) (body .total (int 0)))
    (case (lam .many intToInt (lam .many I (lam .erased (eq I (xs.shift 2) (consOf intToInt (var 1) (var 0))) (body .total (call1 (var 4) (var 2)))))) done))

/-- `(total: (sum-with xs) (match xs [(Nil) 0] [(Cons first rest) (+ (g first) (sum-with rest))]))` -/
abbrev sumWith : Term :=
  let I := listOf intToInt
  fix 1 (lam .many I (lam .many (selfType .parts (listOf intToInt) (var 0) (pi .many I (ret .total (base .int)))) (body .total
    (mat 1 (var 1) (case (lam .erased (eq I (var 1) (nil intToInt)) (body .total (int 0)))
      (case (lam .many intToInt (lam .many I (lam .erased (eq I (var 3) (consOf intToInt (var 1) (var 0)))
        (body .total (call2 (prim .add) (call1 (var 6) (var 2)) (app (var 3) (arg .many (var 1) (arg .erased (proof (var 0)) done)))))))) done))))))

#guard equalAt containers 40 steps (applyFirst (consOf intToInt (var 0) (var 2))) (call1 (var 1) (wrapped (var 0))) (base .int)
#guard equalAt containers 40 steps (call1 sumWith (consOf intToInt (var 0) (var 2))) (call2 (prim .add) (call1 (var 1) (wrapped (var 0))) (call1 sumWith (var 2))) (base .int)
#guard equalAt structs 40 steps (field 3 (pair intToInt (base .int) (var 0) (call1 (var 1) (var 0)))) (call1 (var 1) (wrapped (var 0))) (base .int)
#guard !equalAt containers 40 steps (applyFirst (consOf intToInt (var 0) (var 2))) (call1 (var 1) (wrapped (var 3))) (base .int)
#guard !equalAt containers 40 steps (call1 sumWith (consOf intToInt (var 0) (var 2))) (call2 (prim .add) (call1 (var 1) (wrapped (var 3))) (call1 sumWith (var 2))) (base .int)
#guard !equalAt structs 40 steps (field 3 (pair intToInt (base .int) (var 0) (call1 (var 1) (var 0)))) (call1 (var 1) (wrapped (var 3))) (base .int)

/-! ## Sums

The order and the grouping of the parts do not matter. -/

abbrev mn : Ctx := [param (base .int), param (base .int)]
abbrev plus2 (a b : Term) : Term := call2 (prim .add) a b
abbrev minus2 (a b : Term) : Term := call2 (prim (.arith .sub .fixed)) a b
abbrev times2 (a b : Term) : Term := call2 (prim (.arith .mul .fixed)) a b

#guard equalAt {} 40 mn (plus2 (var 0) (var 1)) (plus2 (var 1) (var 0)) (base .int)
#guard equalAt {} 40 mn (plus2 (plus2 (int 1) (var 0)) (var 1)) (plus2 (int 1) (plus2 (var 0) (var 1))) (base .int)
#guard equalAt {} 40 mn (minus2 (plus2 (var 0) (var 1)) (var 1)) (var 0) (base .int)
#guard equalAt {} 40 mn (plus2 (var 0) (var 0)) (times2 (int 2) (var 0)) (base .int)
#guard equalAt {} 40 mn (minus2 (times2 (int 3) (plus2 (var 0) (int 2))) (var 0)) (plus2 (int 6) (times2 (var 0) (int 2))) (base .int)
-- Also inside of a call
#guard equalAt {} 40 [param (base .int), param intToInt] (call1 (var 1) (plus2 (var 0) (int 1))) (call1 (var 1) (plus2 (int 1) (var 0))) (base .int)
-- Products are multiplied out.
#guard equalAt {} 40 mn (times2 (var 0) (plus2 (var 1) (int 1))) (plus2 (times2 (var 0) (var 1)) (var 0)) (base .int)
#guard equalAt {} 40 mn (times2 (var 0) (var 1)) (times2 (var 1) (var 0)) (base .int)
#guard equalAt {} 40 mn (times2 (plus2 (var 0) (var 1)) (plus2 (var 0) (var 1)))
  (plus2 (times2 (var 0) (var 0)) (plus2 (times2 (times2 (int 2) (var 0)) (var 1)) (times2 (var 1) (var 1)))) (base .int)
#guard equalAt {} 40 mn (times2 (plus2 (var 0) (var 1)) (minus2 (var 0) (var 1))) (minus2 (times2 (var 0) (var 0)) (times2 (var 1) (var 1))) (base .int)
#guard !equalAt {} 40 mn (times2 (var 0) (plus2 (var 1) (int 1))) (plus2 (times2 (var 0) (var 1)) (var 1)) (base .int)
#guard !equalAt {} 40 mn (times2 (var 0) (var 0)) (times2 (var 0) (var 1)) (base .int)
#guard !equalAt {} 40 mn (times2 (var 0) (var 0)) (times2 (int 2) (var 0)) (base .int)
#guard !equalAt {} 40 mn (plus2 (var 0) (var 1)) (plus2 (var 0) (var 0)) (base .int)

/-! The parts are evaluated first, and those that are written differently are compared like any two terms. -/

/-- `x`, `f`, a function `h` that takes a function, and `g` -/
abbrev calls : Ctx := [param (base .int), param intToInt, param (pi .many intToInt (ret .total (base .int))), param intToInt]
abbrev listAndNumber : Ctx := [param (listOf (base .int)), param (base .int)]
abbrev longer : Term := consOf (base .int) (int 5) (var 0)

#guard equalAt {} 40 calls (plus2 (call1 (var 1) (var 0)) (int 1)) (plus2 (int 1) (call1 (lam .many (base .int) (body .total (call1 (var 2) (var 0)))) (var 0))) (base .int)
#guard equalAt {} 40 calls (plus2 (call1 (var 1) (plus2 (var 0) (int 1))) (int 1)) (plus2 (int 1) (call1 (var 1) (plus2 (int 1) (var 0)))) (base .int)
#guard equalAt {} 40 calls (plus2 (call1 (var 2) (var 1)) (int 1)) (plus2 (int 1) (call1 (var 2) (wrapped (var 1)))) (base .int)
#guard !equalAt {} 40 calls (plus2 (call1 (var 2) (var 1)) (int 1)) (plus2 (int 1) (call1 (var 2) (wrapped (var 3)))) (base .int)
#guard !equalAt {} 40 calls (plus2 (call1 (var 2) (var 1)) (int 1)) (plus2 (int 2) (call1 (var 2) (wrapped (var 1)))) (base .int)
#guard equalAt {} 40 calls (plus2 (int 0) (call1 (var 2) (var 1))) (call1 (var 2) (wrapped (var 1))) (base .int)
#guard !equalAt {} 40 calls (plus2 (int 0) (call1 (var 2) (var 1))) (call1 (var 2) (wrapped (var 3))) (base .int)
-- `f(x + 1) * (x + 1)` and `x * f(1 + x) + f(1 + x)`
#guard equalAt {} 40 calls (times2 (call1 (var 1) (plus2 (var 0) (int 1))) (plus2 (var 0) (int 1)))
  (plus2 (times2 (var 0) (call1 (var 1) (plus2 (int 1) (var 0)))) (call1 (var 1) (plus2 (int 1) (var 0)))) (base .int)
#guard equalAt {} 40 calls (times2 (call1 (var 2) (var 1)) (var 0)) (times2 (var 0) (call1 (var 2) (wrapped (var 1)))) (base .int)
#guard !equalAt {} 40 calls (times2 (call1 (var 2) (var 1)) (var 0)) (times2 (var 0) (call1 (var 2) (wrapped (var 3)))) (base .int)
#guard equalAt {} 40 [⟨.many, base .int, some (plus2 (var 0) (int 1)), false, false⟩, param (base .int)] (plus2 (var 0) (var 1)) (plus2 (int 1) (plus2 (var 1) (var 1))) (base .int)
#guard equalAt containers 60 listAndNumber (lengthOf (base .int) longer) (plus2 (lengthOf (base .int) (var 0)) (int 1)) (base .int)
#guard equalAt containers 60 listAndNumber (plus2 (var 1) (lengthOf (base .int) longer)) (plus2 (plus2 (var 1) (int 1)) (lengthOf (base .int) (var 0))) (base .int)
#guard !equalAt containers 60 listAndNumber (lengthOf (base .int) longer) (lengthOf (base .int) (var 0)) (base .int)
-- `BigInt`
#guard equalAt {} 40 [param (base .bigInt), param (pi .many (base .bigInt) (ret .total (base .bigInt)))]
  (call2 (prim (.arith .add .exact)) (call1 (var 1) (call2 (prim (.arith .add .exact)) (var 0) (var 0))) (var 0))
  (call2 (prim (.arith .add .exact)) (var 0) (call1 (var 1) (call2 (prim (.arith .mul .exact)) (up (base .bigInt) (int 2)) (var 0)))) (base .bigInt)

#guard !equalAt {} 40 mn (plus2 (var 0) (int 1)) (var 0) (base .int)
#guard !equalAt {} 40 mn (minus2 (var 0) (var 1)) (minus2 (var 1) (var 0)) (base .int)

/-! ## An `if` that chooses the function of a call

The type that the elaborator writes on it says which types the arguments have. -/

/-- `(if b g g')` for the variable `b` -/
abbrev chosen (g g' : Term) : Term := ite (var 0) (eq (base .bool) (var 0) yes) (g.shift 1) (eq (base .bool) (var 0) no) (g'.shift 1)
abbrev useType : Term := pi .many intToInt (ret .total (base .int))
abbrev choosing : Ctx := [param (base .bool), param intToInt, param useType, param useType, param intToInt]

#guard equalAt {} 40 choosing (call1 (the useType (chosen (var 2) (var 3))) (var 1)) (call1 (the useType (chosen (var 2) (var 3))) (wrapped (var 1))) (base .int)
#guard equalAt {} 60 choosing (call1 (the useType (chosen (lam .many intToInt (body .total (call1 (var 3) (var 0)))) (var 3))) (var 1))
  (call1 (the useType (chosen (var 2) (var 3))) (wrapped (var 1))) (base .int)
#guard !equalAt {} 40 choosing (call1 (the useType (chosen (var 2) (var 3))) (var 1)) (call1 (the useType (chosen (var 3) (var 2))) (wrapped (var 1))) (base .int)
#guard !equalAt {} 40 choosing (call1 (the useType (chosen (var 2) (var 3))) (var 1)) (call1 (the useType (chosen (var 2) (var 3))) (wrapped (var 4))) (base .int)

/-! ## Not found, although the terms are equal -/

-- The same `if` without its type. The elaborator always writes one.
#guard !equalAt {} 40 choosing (call1 (chosen (var 2) (var 3)) (var 1)) (call1 (chosen (var 2) (var 3)) (wrapped (var 1))) (base .int)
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

/-- A call `((if b g g') f)`, and the same call with `(lambda (x) (f x))`. -/
theorem chosen_compared : Ok {} (.same choosing (call1 (the useType (chosen (var 2) (var 3))) (var 1)) (call1 (the useType (chosen (var 2) (var 3))) (wrapped (var 1))) (base .int)) := by
  have fn {Γ : Ctx} : Ok {} (typed Γ intToInt type0) := intToInt_type
  have use {Γ : Ctx} : Ok {} (typed Γ useType type0) := .tele (.telePi (l := 0) fn (.teleRet (l := 0) .base))
  have context : Ok {} (.context choosing) := .contextNew (.contextNew (.contextNew (.contextNew (.contextNew .contextNil fn rfl) use rfl) use rfl) fn rfl) .base rfl
  have head : Ok {} (typed choosing (the useType (chosen (var 2) (var 3))) useType) :=
    .the (ite_checked (var_checked (e := param (base .bool)) rfl rfl rfl) (var_checked (i := 3) (e := param useType) rfl rfl rfl)
      (var_checked (i := 4) (e := param useType) rfl rfl rfl) use) use
  have f : Ok {} (typed choosing (var 1) intToInt) := var_checked (i := 1) (e := param intToInt) rfl rfl rfl
  have wrap : Ok {} (typed choosing (wrapped (var 1)) intToInt) := by types
  exact .compared (n := 40) context (s := .type 0) .base (call head (.next f .argsDone) .base) (call head (.next wrap .argsDone) .base) (by decide +kernel)

/-- **No limit makes the kernel mix up** `(lambda (x) x)` and `(lambda (x) 0)`. -/
theorem never_mixed_up (hM : Accepted M) (n : Nat) :
    equalAt M n [] (lam .many (base .int) (body .total (var 0))) (lam .many (base .int) (body .total (int 0))) intToInt = false := by
  cases h : equalAt M n [] (lam .many (base .int) (body .total (var 0))) (lam .many (base .int) (body .total (int 0))) intToInt with
  | false => rfl
  | true => exact absurd (.compared empty_context intToInt_type (by types) (by types) h) (different hM)
end

/-! ### Programs with a test -/

/-- `(lambda ([n Int]) (if (f k) 1 2))` for a program `f`, which is variable 0. The branches learn nothing. -/
abbrev testing (f k : Term) : Term :=
  let nothing := eq (base .bool) yes yes
  lam .many (base .int) (body .prog (ite (node (.app .prog) (f.shift 1) (arg .many k done)) nothing (int 1) nothing (int 2)))

#guard equalAt {} 20 [param intToIntProg] (testing (var 0) (int 3)) (testing (var 0) (call2 (prim .add) (int 1) (int 2))) intToIntProg
#guard !equalAt {} 20 [param intToIntProg] (testing (var 0) (int 3)) (testing (var 0) (int 4)) intToIntProg

end Typekernel.Core
