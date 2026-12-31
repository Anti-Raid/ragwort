import Typekernel.InTypes
import Typekernel.Total
import Typekernel.Variants
import Typekernel.NumberExamples

/-!
# Lists with their length in the type

`{x : A | test}` is enough for sizes: the test may call `length`, which is total. So a list of exactly `n` numbers is `{xs : (List Int) | (= (length xs) n)}`,
and the kernel needs no rule for it. The length exists only in types, so it costs nothing at run time.

`first` takes a list that is not empty. Its arm for `Nil` is closed with a proof, so it has no error case and no check.
-/

namespace Typekernel.Core

open Term

abbrev numbers : Term := listOf (base .int)
abbrev len (xs : Term) : Term := lengthOf (base .int) xs

/-- `(List-of n)`: the lists of `n` numbers -/
abbrev sized (n : Term) : Term := such numbers (sameInt (len (var 0)) (n.shift 1))
/-- The lists with at least one number -/
abbrev nonEmpty : Term := such numbers (call2 (prim .less) (int 0) (len (var 0)))

section
variable {Γ : Ctx}

theorem numbers_ok : Ok containers (typed Γ numbers type0) := listType .base

theorem len_ok {xs : Term} (h : Ok containers (typed Γ xs numbers)) : Ok containers (typed Γ (len xs) (base .int)) := by
  obtain ⟨_, l⟩ := listLength_accepted (Γ := Γ)
  exact call l.inTypes (.argsErased .base (.next h .argsDone)) .base

theorem op_ok {op : NumOp} {b : Base} {x y : Term} (ty : (Prim.arith op .fixed).ty = pi .many (base .int) (pi .many (base .int) (ret .total (base b))))
    (hx : Ok containers (typed Γ x (base .int))) (hy : Ok containers (typed Γ y (base .int))) : Ok containers (typed Γ (calc2 op .fixed x y) (base b)) := by
  have hf := Ok.prim (M := containers) (p := .erased) (Γ := Γ) (f := .arith op .fixed)
  rw [ty] at hf
  exact call hf (.next hx (.next hy .argsDone)) .base

/-- **A length in a type.** `n` can be any total term, such as a variable. -/
theorem sized_ok {n : Term} (h : Ok containers (typed (⟨.many, numbers, none, false, false⟩ :: Γ) (n.shift 1) (base .int))) : Ok containers (typed Γ (sized n) type0) :=
  .such (l := 0) numbers_ok (op_ok rfl (len_ok (.var (p := .erased) (i := 0) (e := ⟨.many, numbers, none, false, false⟩) rfl rfl)) h)

theorem nonEmpty_ok : Ok containers (typed Γ nonEmpty type0) :=
  .such (l := 0) numbers_ok (op_ok rfl (.lit (l := .int 0)) (len_ok (.var (p := .erased) (i := 0) (e := ⟨.many, numbers, none, false, false⟩) rfl rfl)))
end

/-- The type of a function that takes a number `n` and a list of that length: `(=> ([n Int] [xs (List-of n)]) Int)` -/
theorem dependent_ok : Ok containers (typed [] (pi .erased (base .int) (pi .many (sized (var 0)) (ret .total (base .int)))) type0) :=
  .tele (.telePi (l := 0) .base (.telePi (l := 0) (sized_ok (.var (p := .erased) (i := 1) (e := ⟨.erased, base .int, none, false, false⟩) rfl rfl)) (.teleRet (l := 0) .base)))

/-! ## Values -/

theorem kernel_equal {a b A : Term} {n : Nat} (hA : Ok containers (typed [] A type0)) (ha : Ok containers (typed [] a A)) (hb : Ok containers (typed [] b A))
    (h : equalAt containers n [] a b A = true) : Ok containers (.same [] a b A) := .compared .contextNil hA ha hb h

/-- `three` has the type `(List-of 3)`. The proof is `refl`: the kernel computes the length. -/
theorem three_sized : ∃ U, Ok containers (.term .runtime [] (down (sized (int 3)) three (atom .refl)) (sized (int 3)) .total U) := by
  obtain ⟨_, h⟩ := three_ok (Γ := [])
  have test : Ok containers (typed [] (sameInt (len three) (int 3)) (base .bool)) := op_ok rfl (len_ok h.inTypes) (.lit (l := .int 3))
  exact ⟨_, .down h (.such _ _ _) (.refl (.eqType .base test (.lit (l := .bool true))) (kernel_equal (n := 40) .base test (.lit (l := .bool true)) (by decide +kernel)))
    (sized_ok (.lit (l := .int 3)))⟩

-- A wrong length is refused: the kernel does not find the test and `#t` equal.
#guard equalAt containers 40 [] (sameInt (len three) (int 3)) yes (base .bool)
#guard !equalAt containers 40 [] (sameInt (len three) (int 4)) yes (base .bool)

/-! ## `first` -/

/-- `(total: (first [xs NonEmpty]) Int (match xs [(Cons n rest) n]))`: the arm for `Nil` is closed with the proof `q`. -/
def first (q : Term) : Term :=
  lam .many nonEmpty (body .total (mat 1 (up numbers (var 0))
    (case (lam .erased (eq numbers (up numbers (var 0)) (nil (base .int))) (body .total (node .absurd (base .int) q)))
      (case (lam .many (base .int) (lam .many numbers (lam .erased (eq numbers (up numbers (var 2)) (consOf (base .int) (var 1) (var 0))) (body .total (var 2))))) done))))

/-- A list that passed the test is not `Nil`. -/
theorem not_nil : ∃ q, Ok containers (.term .erased [⟨.erased, eq numbers (up numbers (var 0)) (nil (base .int)), none, false, false⟩, ⟨.many, nonEmpty, none, false, false⟩] q
    (atom .false) .total Uses.none) := by
  let xs : Entry := ⟨.many, nonEmpty, none, false, false⟩
  let isNil : Entry := ⟨.erased, eq numbers (up numbers (var 0)) (nil (base .int)), none, false, false⟩
  let Γ : Ctx := [isNil, xs]
  let test (t : Term) : Term := call2 (prim .less) (int 0) (len t)
  have bit {Δ : Ctx} (b : Bool) : Ok containers (typed Δ (lit (.bool b)) (base .bool)) := .lit (l := .bool b)
  have test_ok {Δ : Ctx} {t : Term} (h : Ok containers (typed Δ t numbers)) : Ok containers (typed Δ (test t) (base .bool)) := op_ok rfl (.lit (l := .int 0)) (len_ok h)
  have x : Ok containers (typed Γ (var 1) nonEmpty) := .var (p := .erased) (i := 1) (e := xs) rfl rfl
  have wide := Ok.up x .subSuch numbers_ok
  have passed := Ok.passes (test := test (var 0)) x
  have passed := Ok.conv passed (B := eq (base .bool) (test (up numbers (var 1))) yes)
    (.node .refl (.node (.node .refl (.node .refl (.node (.node .refl (.node .refl (.node (.symm .up) .refl))) .refl))) .refl)) (.eqType .base (test_ok wide) (bit _))
  have q : Ok containers (typed Γ (var 0) (eq numbers (up numbers (var 1)) (nil (base .int)))) := .var (p := .erased) (i := 0) (e := isNil) rfl rfl
  have moved := Ok.cast (B := eq (base .bool) (test (var 0)) yes) passed q (nil_type .base) (s := .prop 0)
    (.eqType .base (test_ok (.var (p := .erased) (i := 0) (e := ⟨.many, numbers, none, false, false⟩) rfl rfl)) (bit _))
  have empty : Equal Γ (test (nil (base .int))) no := quick_equal 40 (by decide +kernel)
  exact false_of_no_yes (.conv moved (.node .refl (.node empty .refl)) (.eqType .base (bit _) (bit _)))

theorem first_accepted : ∃ q U, Ok containers (.term .runtime [] (first q) (pi .many nonEmpty (ret .total (base .int))) .total U) := by
  let xs : Entry := ⟨.many, nonEmpty, none, false, false⟩
  let n : Entry := ⟨.many, base .int, none, false, false⟩
  let rest : Entry := ⟨.many, numbers, none, false, false⟩
  let isCons : Entry := ⟨.erased, eq numbers (up numbers (var 2)) (consOf (base .int) (var 1) (var 0)), none, false, false⟩
  obtain ⟨q, never⟩ := not_nil
  have value {p : Place} {Δ : Ctx} (i : Nat) (h : Δ[i]? = some xs) := Ok.up (.var (M := containers) (p := p) (Γ := Δ) h rfl) .subSuch numbers_ok
  have result {Δ : Ctx} : Ok containers (.runs Δ (base .int) .total) := .runsTotal .base
  have armNil := Ok.lamsLam (M := containers) (p := .runtime) (Γ := [xs]) (π := .erased) (A := eq numbers (up numbers (var 0)) (nil (base .int)))
    (Ok.lamsBody (ε := .total) (.absurd (s := .type 0) (A := base .int) .base never) rfl) rfl
  have armCons := Ok.lamsLam (Ok.lamsLam (Ok.lamsLam (Ok.lamsBody (ε := .total)
    (.var (M := containers) (p := .runtime) (Γ := [isCons, rest, n, xs]) (i := 2) (e := n) rfl rfl) rfl) rfl) (π := .many) rfl) (π := .many) rfl
  have nilType : Ok containers (.tele [xs] (pi .erased (eq numbers (up numbers (var 0)) (nil (base .int))) (ret .total (base .int))) ((Level.type 0).above 0)) :=
    .telePiProof (.eqType (l := 0) numbers_ok (value (p := .erased) 0 rfl) (nil_type .base)) (.teleRet (l := 0) .base)
  have cons : Ok containers (typed [rest, n, xs] (consOf (base .int) (var 1) (var 0)) numbers) :=
    call (.ctor (d := 0) (c := 1) (D := BuiltinList) rfl rfl) (.argsErased .base (.next (.var (p := .erased) (i := 1) (e := n) rfl rfl)
      (.next (.var (p := .erased) (i := 0) (e := rest) rfl rfl) .argsDone))) numbers_ok
  have consType : Ok containers (.tele [xs] (pi .many (base .int) (pi .many numbers (pi .erased (eq numbers (up numbers (var 2)) (consOf (base .int) (var 1) (var 0)))
      (ret .total (base .int))))) ((((Level.type 0).above 0).above 0).above 0)) :=
    .telePi (l := 0) .base (.telePi (l := 0) numbers_ok (.telePiProof (.eqType (l := 0) numbers_ok (value (p := .erased) 2 rfl) cons) (.teleRet (l := 0) .base)))
  have arms := Ok.casesCase (d := 0) (ps := arg .erased (base .int) done) (v := some (up numbers (var 0))) (c := 0) (C := BuiltinList.ctors[0]) (B := base .int) rfl
    nilType armNil (.casesCase (C := BuiltinList.ctors[1]) rfl consType armCons .casesDone)
  have use := Ok.matchTotal (D := BuiltinList) (B := base .int) rfl rfl (value (p := .runtime) (Δ := [xs]) 0 rfl) arms (s := .type 0) .base result
  exact ⟨q, _, .lam (s := .type 0) (.telePi (l := 0) nonEmpty_ok (.teleRet .base)) (.lamsLam (.lamsBody use rfl) rfl)⟩

/-- `three` is not empty. -/
theorem three_nonEmpty : ∃ U, Ok containers (.term .runtime [] (down nonEmpty three (atom .refl)) nonEmpty .total U) := by
  obtain ⟨_, h⟩ := three_ok (Γ := [])
  have test : Ok containers (typed [] (call2 (prim .less) (int 0) (len three)) (base .bool)) := op_ok rfl (.lit (l := .int 0)) (len_ok h.inTypes)
  exact ⟨_, .down h (.such _ _ _) (.refl (.eqType .base test (.lit (l := .bool true))) (kernel_equal (n := 40) .base test (.lit (l := .bool true)) (by decide +kernel))) nonEmpty_ok⟩

/-- **`(first three)` is accepted and never goes wrong**, without a check at run time. -/
theorem first_never_wrong : ∃ q, ∀ n, (app (first q) (arg .many (down nonEmpty three (atom .refl)) done)).run n ≠ .wrong := by
  obtain ⟨q, _, h⟩ := first_accepted
  obtain ⟨_, hs⟩ := three_nonEmpty
  exact ⟨q, Live.never_wrong containers_good (.app h (.argsTotal (π := .many) (by decide) hs .argsDone) (.runsTotal .base))⟩

#guard (app (first (atom .refl)) (arg .many (down nonEmpty three (atom .refl)) done)).shown = .value (.int 7)
-- `(first Nil)` is refused: the kernel does not find `(< 0 (length Nil))` and `#t` equal.
#guard !equalAt containers 40 [] (call2 (prim .less) (int 0) (len (nil (base .int)))) yes (base .bool)

/-! ## Sums with unknown numbers -/

abbrev addInts (a b : Term) : Term := call2 (prim .add) a b
abbrev unknown : Ctx := [param (base .int), param (base .int), param numbers]

#guard equalAt containers 40 unknown (len (consOf (base .int) (int 5) (var 2))) (addInts (int 1) (len (var 2))) (base .int)
#guard equalAt containers 40 unknown (addInts (int 1) (var 0)) (addInts (var 0) (int 1)) (base .int)
#guard equalAt containers 40 unknown (addInts (addInts (int 1) (var 0)) (var 1)) (addInts (int 1) (addInts (var 0) (var 1))) (base .int)
-- `(List-of (+ 1 n))` and `(List-of (+ n 1))` are the same type, and `(List-of n)` is another one.
#guard equalAt containers 40 unknown (sized (addInts (int 1) (var 0))) (sized (addInts (var 0) (int 1))) type0
#guard !equalAt containers 40 unknown (sized (var 0)) (sized (addInts (var 0) (int 1))) type0

end Typekernel.Core
