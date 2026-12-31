import Typekernel.CheckedConstructors
import Typekernel.CompareExamples

/-!
# Examples with numbers

The two kinds of `+`, numbers of different kinds, and what floats do not promise.
-/

namespace Typekernel.Core

open Term

abbrev calc2 (op : NumOp) (row : NumRow) (a b : Term) : Term := app (prim (.arith op row)) (arg .many a (arg .many b done))
abbrev asBig (t : Term) : Term := up (base .bigInt) t
abbrev maxInt : Int := 2 ^ 62 - 1

/-! ## `Int + Int`

`Int` is expected: an error if the sum does not fit. `BigInt` is expected: always the sum. -/

#guard (calc2 .add .fixed (int 2) (int 3)).shown = .value (.int 5)
#guard (calc2 .add .fixed (int maxInt) (int 1)).shown = .error "overflow"
#guard (calc2 .mul .fixed (int maxInt) (int (-2))).shown = .error "overflow"
#guard (calc2 .sub .fixed (int (-maxInt)) (int 2)).shown = .error "overflow"
#guard (calc2 .add .exact (asBig (int 2)) (asBig (int 3))).shown = .value (.int 5)
#guard (calc2 .add .exact (asBig (int maxInt)) (asBig (int 1))).shown = .value (.big (2 ^ 62))
#guard (calc2 .mul .exact (asBig (int maxInt)) (asBig (int maxInt))).shown = .value (.big (maxInt * maxInt))
-- A result that fits is an `Int` again, so `int?` finds it.
#guard (calc2 .sub .exact (lit (.big (2 ^ 62))) (asBig (int 1))).shown = .value (.int maxInt)

/-- `(total: (add-big [x Int] [y Int]) BigInt (+ x y))` -/
def addBig : Term := lam .many (base .int) (lam .many (base .int) (body .total (calc2 .add .exact (asBig (var 1)) (asBig (var 0)))))

theorem addBig_accepted : ∃ U, Ok {} (.term .runtime [] addBig (pi .many (base .int) (pi .many (base .int) (ret .total (base .bigInt)))) .total U) := by
  let n : Entry := ⟨.many, base .int, none, false, false⟩
  have big {Γ : Ctx} {i : Nat} (h : Γ[i]? = some n) : Ok {} (.term .runtime Γ (asBig (var i)) (base .bigInt) .total (Uses.one i)) :=
    .up (.var (p := .runtime) h rfl) (.subBase rfl) (s := .type 0) .base
  have sum := Ok.app (M := {}) (p := .runtime) (Γ := [n, n]) (T := Prim.ty (.arith .add .exact)) (B := base .bigInt) .prim
    (.argsTotal (π := .many) (by decide) (big (i := 1) rfl) (.argsTotal (π := .many) (by decide) (big (i := 0) rfl) .argsDone)) (.runsTotal (s := .type 0) .base)
  exact ⟨_, .lam (s := .type 0) (.telePi (l := 0) .base (.telePi (l := 0) .base (.teleRet .base))) (.lamsLam (.lamsLam (.lamsBody sum rfl) rfl) rfl)⟩

/-- **`add-big` gives the sum of any two `Int`s, and never an error.** -/
theorem addBig_right (m n : Int) : (Prim.arith .add .exact).ty = pi .many (base .bigInt) (pi .many (base .bigInt) (ret .total (base .bigInt))) ∧
    NumOp.add.eval .exact (.int m) (.int n) = some (.integer (m + n)) ∧ (Lit.integer (m + n)).small = true :=
  ⟨rfl, rfl, Lit.integer_small _⟩

/-! ## Untyped code

`+` of untyped code takes any numbers. It switches to big numbers, and gives the same as typed code (`NumOp.number_exact`, `NumOp.fixed_exact`). -/

abbrev untyped2 (op : NumOp) (a b : Lit) : Shown := ((Code.op2 (.arith op) (.lit a) (.lit b)).embed id).shown

#guard untyped2 .add (.int maxInt) (.int 1) = .value (.big (2 ^ 62))
#guard untyped2 .add (.int 1) (.string "a") = .error "wrong type"
#guard untyped2 .div (.int 1) (.int 3) = .value (.ratio (1 / 3))
#guard untyped2 .div (.int 6) (.int 3) = .value (.int 2)
#guard untyped2 .div (.int 1) (.int 0) = .error "no result"
#guard untyped2 .add (.ratio (1 / 3)) (.ratio (1 / 6)) = .value (.ratio (1 / 2))
#guard untyped2 .mul (.ratio (1 / 3)) (.int 3) = .value (.int 1)
-- `i · i = -1`, and complex numbers have no order.
#guard untyped2 .mul (.exactComplex 0 1) (.exactComplex 0 1) = .value (.int (-1))
#guard untyped2 .div (.int 1) (.exactComplex 0 1) = .value (.exactComplex 0 (-1))
#guard untyped2 .less (.int 1) (.exactComplex 0 1) = .error "no result"

/-! ## Floats and exact numbers -/

#guard untyped2 .add (.int 1) (.float 0.5) = .value (.float 1.5)
#guard untyped2 .div (.float 1.0) (.float 0.0) = .value (.float (1.0 / 0.0))
#guard untyped2 .div (.float 1.0) (.int 0) = .error "no result"
-- Comparison uses the exact values: the float nearest to 1/3 is less than 1/3.
#guard untyped2 .less (.float (1.0 / 3.0)) (.ratio (1 / 3)) = .value (.bool true)
#guard untyped2 .equal (.float 0.5) (.ratio (1 / 2)) = .value (.bool true)
-- Complex numbers with floats: `(1+2i) · (3.0+4.0i) = -5+10i` and `(1.0+2.0i) / (3.0+4.0i) = 0.44+0.08i`.
#guard untyped2 .mul (.exactComplex 1 2) (.complex (some 3.0) 4.0) = .value (.complex (some (-5.0)) 10.0)
#guard untyped2 .div (.complex (some 1.0) 2.0) (.complex (some 3.0) 4.0) = .value (.complex (some 0.44) 0.08)
-- `(+2.0i) · (+2.0i)` has a float as the real part, and an exact zero times it is exact.
#guard untyped2 .mul (.int 0) (.complex none 2.0) = .value (.int 0)
-- NaN is not equal to itself.
#guard untyped2 .equal (.float (0.0 / 0.0)) (.float (0.0 / 0.0)) = .value (.bool false)

/-- An `Int` times a `Float` is not always a `Float`: `(* 0 1.5)` is the exact 0. So its type is `Number`. -/
theorem zero_stays_exact : NumOp.mul.eval .number (.int 0) (.float 1.5) = some (.int 0) := by decide +kernel

/-- `Float` times `Float` always is one. -/
theorem float_times_float (x y : Float) : NumOp.mul.eval .float (.float x) (.float y) = some (.float (x * y)) := rfl

/-- The order in which floats are added changes the result. -/
theorem floats_not_associative : ((0.1 : Float) + 0.2) + 0.3 ≠ 0.1 + (0.2 + 0.3) := by decide +kernel

/-! ## In types

The kernel computes with integers of any size, and never with numbers that wrap around. -/

#guard equalAt {} 20 [] (calc2 .add .fixed (int maxInt) (int 1)) (int (2 ^ 62)) (base .int)
#guard !equalAt {} 20 [] (calc2 .add .fixed (int maxInt) (int 1)) (int (-(2 ^ 62))) (base .int)
#guard equalAt {} 20 [] (calc2 .add .exact (asBig (int maxInt)) (asBig (int 1))) (lit (.big (2 ^ 62))) (base .bigInt)
-- It does not compute with floats.
#guard !equalAt {} 20 [] (calc2 .add .float (lit (.float 1.0)) (lit (.float 1.0))) (lit (.float 2.0)) (base .float)

end Typekernel.Core
