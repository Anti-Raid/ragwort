import Typekernel.Check
import Typekernel.Containers

/-!
# Conversions that need no rule

* A struct is equal to the same struct put together again from its fields. That is a theorem for each struct without mutable fields, and `cast` can
  use it.
* A pair that ends in a list becomes a list with a small function.
* A definition that works at each level, or for each mode, is checked once for each one that is used.
-/

namespace Typekernel.Core

open Term

section
variable (a b : Base)

abbrev basePair : Term := pairOf (base a) (base b)
abbrev makePair (x y : Term) : Term :=
  app (atom (.ctor 1 0 [false, false, false, false])) (arg .erased (base a) (arg .erased (base b) (arg .many x (arg .many y done))))

/-- `(= z (Pair (car z) (cdr z)))` -/
abbrev rebuilt (z : Term) : Term := eq (basePair a b) z (makePair a b (field 2 z) (field 3 z))

/-- The proof looks at the pair with `match`. -/
def rebuiltProof : Term :=
  lam .many (basePair a b) (body .total (mat 2 (var 0) (case (lam .many (base a) (lam .many (base b)
    (lam .erased (eq (basePair a b) (var 2) (makePair a b (var 1) (var 0))) (body .total
      (down (rebuilt a b (var 3)) (atom .refl) (down (eq (basePair a b) (makePair a b (var 2) (var 1)) (var 3)) (atom .refl) (var 0))))))) done)))

/-- **Each pair is the pair of its two parts.** -/
theorem rebuilt_accepted : Ok containers (.term .erased [] (rebuiltProof a b) (pi .many (basePair a b) (all (rebuilt a b (var 0)))) .total Uses.none) := by
  let s : Entry := ⟨.many, basePair a b, none, false, false⟩
  let x : Entry := ⟨.many, base a, none, false, false⟩
  let y : Entry := ⟨.many, base b, none, false, false⟩
  let same : Entry := ⟨.erased, eq (basePair a b) (var 2) (makePair a b (var 1) (var 0)), none, false, false⟩
  have type {Γ : Ctx} : Ok containers (.term .erased Γ (basePair a b) type0 .total Uses.none) :=
    .app (.data (M := containers) (d := 1) (D := BuiltinPair) rfl) (.argsErased .base (.argsErased .base .argsDone)) (.runsTotal (by types))
  have made {Γ : Ctx} {x y : Term} (hx : Ok containers (.term .erased Γ x (base a) .total Uses.none))
      (hy : Ok containers (.term .erased Γ y (base b) .total Uses.none)) : Ok containers (.term .erased Γ (makePair a b x y) (basePair a b) .total Uses.none) :=
    .app (.ctor (M := containers) (d := 1) (c := 0) (D := BuiltinPair) rfl rfl) (.argsErased .base (.argsErased .base
      (.argsTotal (π := .many) (by decide) hx (.argsTotal (π := .many) (by decide) hy .argsDone)))) (.runsTotal (by types))
  have statement {Γ : Ctx} {z : Term} (hz : Ok containers (.term .erased Γ z (basePair a b) .total Uses.none)) :
      Ok containers (.term .erased Γ (rebuilt a b z) (sort (.prop 0)) .total Uses.none) :=
    .eqType type hz (made (.field (D := BuiltinPair) (i := 2) rfl rfl hz rfl .here (fun h => by cases h) rfl (by types))
      (.field (D := BuiltinPair) (i := 3) rfl rfl hz rfl (.later .here) (fun h => by cases h) rfl (by types)))
  let Γ : Ctx := [same, y, x, s]
  have hs : Ok containers (.term .erased Γ (var 3) (basePair a b) .total Uses.none) := .var (p := .erased) (i := 3) (e := s) rfl rfl
  have hm : Ok containers (.term .erased Γ (makePair a b (var 2) (var 1)) (basePair a b) .total Uses.none) :=
    made (.var (p := .erased) (i := 2) (e := x) rfl rfl) (.var (p := .erased) (i := 1) (e := y) rfl rfl)
  have back := Ok.cast (p := .erased) (B := eq (basePair a b) (var 0) (var 4)) (A := basePair a b) (a := var 3) (b := makePair a b (var 2) (var 1))
    (.refl (.eqType (l := 0) type hs hs) (.sameRuns (by types) (by types) .refl)) (.var (p := .erased) (Γ := Γ) (i := 0) (e := same) rfl rfl) (by types) (by types)
  have fields : Equal Γ (makePair a b (var 2) (var 1))
      (makePair a b (field 2 (makePair a b (var 2) (var 1))) (field 3 (makePair a b (var 2) (var 1)))) :=
    .node .refl (.node .refl (.node .refl (.node (.symm (.field rfl rfl)) (.node (.symm (.field rfl rfl)) .refl))))
  have result := Ok.cast (p := .erased) (B := rebuilt a b (var 0)) (.refl (statement hm) (.sameRuns (by types) (by types) fields)) back hs (statement (.var (p := .erased) (i := 0) (e := ⟨.many, basePair a b, none, false, false⟩) rfl rfl))
  have arm := Ok.lamsLam (Ok.lamsLam (Ok.lamsLam (Ok.lamsBody (ε := .total) result rfl) rfl) (π := .many) rfl) (π := .many) rfl
  have arms := Ok.casesCase (d := 1) (ps := arg .erased (base a) (arg .erased (base b) done)) (v := some (var 0)) (c := 0)
    (C := BuiltinPair.ctors[0]) (B := rebuilt a b (var 0)) rfl (by types) arm .casesDone
  have pair : Ok containers (.term .erased [s] (var 0) (basePair a b) .total Uses.none) := .var (p := .erased) (i := 0) (e := s) rfl rfl
  have use := Ok.matchTotal (D := BuiltinPair) rfl rfl pair arms (statement pair) (.runsTotal (by types))
  exact .lam (.telePi type (.teleAll (statement pair))) (.lamsLam (.lamsProof use) rfl)
end

/-! ## Pairs as lists -/

/-- `(lambda (p) (Cons (car p) (cdr p)))`, for each type of elements. At run time a pair and a `Cons` look the same, so the compiler can leave
out the call. -/
def pairToList : Term :=
  lam .erased type0 (lam .many (pairOf (var 0) (listOf (var 0))) (body .total (consOf (var 1) (field 2 (var 0)) (field 3 (var 0)))))

theorem pairToList_accepted : ∃ U, Ok containers (.term .runtime [] pairToList
    (pi .erased type0 (pi .many (pairOf (var 0) (listOf (var 0))) (ret .total (listOf (var 1))))) .total U) := by
  let a : Entry := ⟨.erased, type0, none, false, false⟩
  let p : Entry := ⟨.many, pairOf (var 0) (listOf (var 0)), none, false, false⟩
  have param {Γ : Ctx} (i : Nat) (h : Γ[i]? = some a) : Ok containers (.term .erased Γ (var i) type0 .total Uses.none) := .var (p := .erased) h rfl
  have pair := Ok.var (M := containers) (p := .runtime) (Γ := [p, a]) (i := 0) (e := p) rfl rfl
  have first := Ok.field (D := BuiltinPair) (i := 2) (A := var 1) rfl rfl pair rfl .here (fun h => by cases h) rfl (by types)
  have rest := Ok.field (D := BuiltinPair) (i := 3) (A := listOf (var 1)) rfl rfl pair rfl (.later .here) (fun h => by cases h) rfl (by types)
  have made := Ok.app (M := containers) (p := .runtime) (Γ := [p, a]) (B := listOf (var 1)) (.ctor (d := 0) (c := 1) (D := BuiltinList) rfl rfl)
    (.argsErased (param 1 rfl) (.argsTotal (π := .many) (by decide) first (.argsTotal (π := .many) (by decide) rest .argsDone))) (.runsTotal (by types))
  have pairType : Ok containers (.term .erased [a] (pairOf (var 0) (listOf (var 0))) type0 .total Uses.none) :=
    .app (.data (M := containers) (d := 1) (D := BuiltinPair) rfl) (.argsErased (param 0 rfl) (.argsErased (listType (param 0 rfl)) .argsDone)) (.runsTotal (by types))
  exact ⟨_, .lam (.telePi .sort (.telePi (l := 0) pairType (.teleRet (l := 0) (listType (param 1 rfl))))) (.lamsLam (.lamsLam (.lamsBody made rfl) rfl) rfl)⟩

/-! ## Each level and each mode -/

/-- `(lambda (a x) x)` is accepted at each level `l`. -/
theorem identity_each_level {M : Module} (l : Nat) : ∃ U, Ok M (.term .runtime [] (lam .erased (sort (.type l)) (lam .many (var 0) (body .total (var 0))))
    (pi .erased (sort (.type l)) (pi .many (var 0) (ret .total (var 1)))) .total U) := by
  let a : Entry := ⟨.erased, sort (.type l), none, false, false⟩
  let x : Entry := ⟨.many, var 0, none, false, false⟩
  have type (Γ : Ctx) (i : Nat) (h : Γ[i]? = some a) : Ok M (.term .erased Γ (var i) (sort (.type l)) .total Uses.none) := .var (p := .erased) h rfl
  exact ⟨_, .lam (.telePi .sort (.telePi (type [a] 0 rfl) (.teleRet (type [x, a] 1 rfl))))
    (.lamsLam (.lamsLam (.lamsBody (.var (p := .runtime) (Γ := [x, a]) (i := 0) (e := x) rfl rfl) rfl) rfl) rfl)⟩

/-- `(lambda (f x) (f x))` is total if `f` is, and a program if `f` is one. The term is the same up to the marks for the mode. -/
theorem call_each_mode {M : Module} (ε : Mode) : ∃ U, Ok M (.term .runtime []
    (lam .many (pi .many (base .int) (ret ε (base .int))) (lam .many (base .int) (body ε (node (.app ε) (var 1) (arg .many (var 0) done)))))
    (pi .many (pi .many (base .int) (ret ε (base .int))) (pi .many (base .int) (ret ε (base .int)))) .total U) := by
  let f : Entry := ⟨.many, pi .many (base .int) (ret ε (base .int)), none, false, false⟩
  let x : Entry := ⟨.many, base .int, none, false, false⟩
  have join : Mode.total.join ε = ε := by cases ε <;> rfl
  have call := Ok.app (M := M) (p := .runtime) (Γ := [x, f]) (δ := .total) (ε := ε) (B := base .int) (.var (i := 1) (e := f) rfl rfl)
    (.argsTotal (π := .many) (by decide) (.var (i := 0) (e := x) rfl rfl) .argsDone) (by cases ε <;> first | exact .runsTotal .base | exact .runsProg (l := 0) .base)
  rw [join] at call
  exact ⟨_, .lam (.telePi (l := 0) (.tele (.telePi (l := 0) .base (.teleRet (l := 0) .base))) (.telePi (l := 0) .base (.teleRet (l := 0) .base)))
    (.lamsLam (.lamsLam (.lamsBody call (by cases ε <;> rfl)) rfl) rfl)⟩

end Typekernel.Core
