import Typekernel.Check
import Typekernel.Examples

/-!
# Single variants, and enums of symbols

`Shape:Square` is the type of the shapes for which the test `Shape:Square?` gives `#t`. The test is an ordinary `match`, so the kernel knows
nothing about variants. An enum with `#:symbols` works in the same way, with a test that compares symbols.
-/

namespace Typekernel.Core

open Term

/-! ## A false equation -/

/-- The type `False` for `#t`, and a true statement for `#f`. -/
def falseIf (test : Term) : Term :=
  ite test (eq (base .bool) test yes) (atom .false) (eq (base .bool) test no) (eq (base .bool) yes yes)

/-- If `#f` were `#t`, everything would be true. A branch that cannot run is closed in this way. -/
theorem false_of_no_yes {M : Module} {Γ : Ctx} {q : Term} (h : Ok M (.term .erased Γ q (eq (base .bool) no yes) .total Uses.none)) :
    ∃ r, Ok M (.term .erased Γ r (atom .false) .total Uses.none) := by
  have lit {Γ : Ctx} (b : Bool) : Ok M (.term .erased Γ (lit (.bool b)) (base .bool) .total Uses.none) := .lit (l := .bool b)
  have trivially {Γ : Ctx} : Ok M (.term .erased Γ (eq (base .bool) yes yes) (sort (.prop 0)) .total Uses.none) := .eqType .base (lit _) (lit _)
  have falseIf_ok (b : Bool) : Ok M (.term .erased Γ (falseIf (Term.lit (.bool b))) (sort (.prop 0)) .total Uses.none) :=
    .iteTotal (U := Uses.none) (V := Uses.none) (W := Uses.none) (lit b) rfl rfl .falsum rfl trivially rfl (.runsTotal (by types))
  have start := Ok.conv (.refl trivially (.sameRuns (by types) (by types) .refl)) (Equal.iteFalse (Γ := Γ) (v := no) (P := eq (base .bool) no yes) (t := atom .false)
    (Q := eq (base .bool) no no) (u := eq (base .bool) yes yes) rfl rfl).symm (falseIf_ok false)
  have moved := Ok.cast (B := falseIf (var 0)) start h (lit _) (by unfold falseIf; types)
  exact ⟨_, .conv moved (.iteTrue rfl rfl) .falsum⟩

/-! ## `Shape:Square` -/

/-- `(Shape:Square? v)`, that is `(match v [(Square n) #t] [(Empty) #f])` -/
def isSquare (v : Term) : Term :=
  mat 0 v (case (lam .many (base .int) (lam .erased (eq shape (v.shift 1) (square (var 0))) (body .total yes)))
    (case (lam .erased (eq shape v empty) (body .total no)) done))

abbrev squareType : Term := such shape (isSquare (var 0))

/-- One arm has a new variable, so `v` has to be right there too. -/
theorem isSquare_ok {Γ : Ctx} {v : Term} (h : Ok shapes (.term .erased Γ v shape .total Uses.none))
    (h' : Ok shapes (.term .erased (⟨.many, base .int, none, false, false⟩ :: Γ) (v.shift 1) shape .total Uses.none)) :
    Ok shapes (.term .erased Γ (isSquare v) (base .bool) .total Uses.none) := by
  have armSquare := Ok.lamsLam (M := shapes) (p := .erased) (Γ := Γ) (π := .many) (A := base .int)
    (Ok.lamsLam (π := .erased) (A := eq shape (v.shift 1) (square (var 0))) (Ok.lamsBody (ε := .total) (.lit (l := .bool true)) rfl) rfl) rfl
  have armEmpty := Ok.lamsLam (M := shapes) (p := .erased) (Γ := Γ) (π := .erased) (A := eq shape v empty)
    (Ok.lamsBody (ε := .total) (.lit (l := .bool false)) rfl) rfl
  have arms := Ok.casesCase (d := 0) (ps := done) (v := some v) (c := 0) (C := ⟨pi .many (base .int) (ret .total shape), [false]⟩)
    (B := base .bool) rfl (by types) armSquare (.casesCase (C := ⟨ret .total shape, []⟩) rfl (by types) armEmpty .casesDone)
  exact .matchTotal (D := Shape) rfl rfl h arms (s := .type 0) .base (.runsTotal (by types))

theorem squareType_ok {Γ : Ctx} : Ok shapes (.term .erased Γ squareType type0 .total Uses.none) :=
  .such (l := 0) (shape_ok rfl) (isSquare_ok (by types) (by types))

/-- `Shape:Square` may enter `Any`, as `Shape` may. -/
theorem squareType_safe {Γ : Ctx} : Ok shapes (.anySafe Γ squareType) := .safeSuch (.safeData (D := Shape) rfl rfl .safeArgsDone)

/-- The test of `(Empty)` gives `#f`. -/
theorem isSquare_empty {Γ : Ctx} : Equal Γ (isSquare empty) no :=
  .trans (.caseOf (arm := lam .erased (eq shape empty empty) (body .total no)) .done rfl) (.trans .param .body)

/-- A proof that `v` is `(Empty)` contradicts that it passed the test. -/
theorem no_empty_square {Γ : Ctx} {i : Nat} {q : Term} (hi : Γ[i]? = some ⟨.many, squareType, none, false, false⟩)
    (hq : Ok shapes (.term .erased Γ q (eq shape (up shape (var i)) empty) .total Uses.none)) :
    ∃ r, Ok shapes (.term .erased Γ r (atom .false) .total Uses.none) := by
  have x := Ok.var (M := shapes) (p := .erased) hi rfl
  have wide := Ok.up x .subSuch (shape_ok (Γ := Γ) rfl)
  have empty_ok : Ok shapes (.term .erased Γ empty shape .total Uses.none) :=
    .app (.ctor (M := shapes) (d := 0) (D := Shape) (c := 1) rfl rfl) .argsDone (.runsTotal (by types))
  have bit (b : Bool) : Ok shapes (.term .erased Γ (lit (.bool b)) (base .bool) .total Uses.none) := .lit (l := .bool b)
  have x' := Ok.var (M := shapes) (p := .erased) (Γ := ⟨.many, base .int, none, false, false⟩ :: Γ) (i := i + 1) hi rfl
  have wide' := Ok.up x' .subSuch (shape_ok (Γ := ⟨.many, base .int, none, false, false⟩ :: Γ) rfl)
  have statement : Ok shapes (.term .erased Γ (eq (base .bool) (isSquare (up shape (var i))) yes) (sort (.prop 0)) .total Uses.none) :=
    .eqType .base (isSquare_ok wide wide') (bit _)
  have passed := Ok.passes (test := isSquare (var 0)) x
  have same : Equal Γ (isSquare (var i)) (isSquare (up shape (var i))) :=
    .node (.symm .up) (.node (.bind (e := .hidden) rfl .refl (.bind (e := .hidden) rfl (.node .refl (.node (.symm .up) .refl)) .refl))
      (.node (.bind (e := .hidden) rfl (.node .refl (.node (.symm .up) .refl)) .refl) .refl))
  have passed := Ok.conv passed (.node .refl (.node same .refl)) statement
  have moved := Ok.cast (B := eq (base .bool) (isSquare (var 0)) yes) passed hq empty_ok (s := .prop 0) (.eqType .base (isSquare_ok (by types) (by types)) .lit)
  exact false_of_no_yes (.conv moved (.node .refl (.node isSquare_empty .refl)) (.eqType .base (bit _) (bit _)))

/-- `(lambda ([s Shape:Square]) (match s [(Square n) n]))`: the other arm is closed with the proof `q`. -/
def sideOf (q : Term) : Term :=
  lam .many squareType (body .total (mat 0 (up shape (var 0))
    (case (lam .many (base .int) (lam .erased (eq shape (up shape (var 1)) (square (var 0))) (body .total (var 1))))
      (case (lam .erased (eq shape (up shape (var 0)) empty) (body .total (node .absurd (base .int) q))) done))))

theorem sideOf_accepted : ∃ q U, Ok shapes (.term .runtime [] (sideOf q) (pi .many squareType (ret .total (base .int))) .total U) := by
  let s : Entry := ⟨.many, squareType, none, false, false⟩
  let side : Entry := ⟨.many, base .int, none, false, false⟩
  let isEmpty : Entry := ⟨.erased, eq shape (up shape (var 0)) empty, none, false, false⟩
  let isSquare : Entry := ⟨.erased, eq shape (up shape (var 1)) (square (var 0)), none, false, false⟩
  obtain ⟨q, never⟩ := no_empty_square (Γ := [isEmpty, s]) (i := 1) rfl (.var (p := .erased) (i := 0) (e := isEmpty) rfl rfl)
  have armSquare := Ok.lamsLam (Ok.lamsLam (Ok.lamsBody (ε := .total)
    (.var (M := shapes) (p := .runtime) (Γ := [isSquare, side, s]) (i := 1) (e := side) rfl rfl) rfl) rfl) (π := .many) rfl
  have armEmpty := Ok.lamsLam (M := shapes) (p := .runtime) (Γ := [s]) (π := .erased) (A := eq shape (up shape (var 0)) empty)
    (Ok.lamsBody (ε := .total) (.absurd (s := .type 0) (A := base .int) .base never) rfl) rfl
  have arms := Ok.casesCase (d := 0) (ps := done) (v := some (up shape (var 0))) (c := 0)
    (C := ⟨pi .many (base .int) (ret .total shape), [false]⟩) (B := base .int) rfl (by types) armSquare
    (.casesCase (C := ⟨ret .total shape, []⟩) rfl (by types) armEmpty .casesDone)
  have value := Ok.up (.var (M := shapes) (p := .runtime) (Γ := [s]) (i := 0) (e := s) rfl rfl) .subSuch (shape_ok rfl)
  have use := Ok.matchTotal (D := Shape) rfl rfl value arms (s := .type 0) .base (.runsTotal (by types))
  exact ⟨q, _, .lam (s := .type 0) (.telePi (l := 0) squareType_ok (.teleRet .base)) (.lamsLam (.lamsBody use rfl) rfl)⟩

/-- `(Square n)` has the type `Shape:Square`. -/
theorem square_is_square (n : Int) : ∃ U, Ok shapes (.term .runtime [] (down squareType (square (int n)) (atom .refl)) squareType .total U) := by
  obtain ⟨_, h⟩ := square_ok (p := .runtime) (Γ := []) n
  have erased : Ok shapes (.term .erased [] (square (int n)) shape .total Uses.none) :=
    .app (.ctor (M := shapes) (d := 0) (D := Shape) (c := 0) rfl rfl) (.argsTotal (π := .many) (by decide) (.lit (l := .int n)) .argsDone) (.runsTotal (by types))
  have runs : Equal [] (isSquare (square (int n))) yes :=
    .trans (.caseOf (arm := lam .many (base .int) (lam .erased (eq shape (square (int n)) (square (var 0))) (body .total yes))) (.arg .done) rfl)
      (.trans .param (.trans .param .body))
  exact ⟨_, .down h (.such _ _ _) (.refl (.eqType .base (isSquare_ok erased (by types)) (.lit (l := .bool true))) (.sameRuns (isSquare_ok erased (by types)) (by types) runs)) squareType_ok⟩

theorem sideOf_never_wrong : ∃ q, ∀ k n, (app (sideOf q) (arg .many (down squareType (square (int k)) (atom .refl)) done)).run n ≠ .wrong := by
  obtain ⟨q, _, h⟩ := sideOf_accepted
  refine ⟨q, fun k n => ?_⟩
  obtain ⟨_, hs⟩ := square_is_square k
  exact Live.never_wrong shapes_good (.app h (.argsTotal (π := .many) (by decide) hs .argsDone) (.runsTotal (by types))) n

#guard (app (sideOf (atom .refl)) (arg .many (down squareType (square (int 4)) (atom .refl)) done)).shown = .value (.int 4)

/-! ## `(enum: Color #:symbols red blue)` -/

abbrev symbolType : Term := base (.other 0)
abbrev symbol (n : Nat) : Term := lit (.other 0 n)
abbrev sameSymbol (a b : Term) : Term := call2 (prim (.same 0)) a b

/-- `(or (eq? v 'red) (eq? v 'blue))` -/
def isColor (v : Term) : Term :=
  ite (sameSymbol v (symbol 0)) (eq (base .bool) (sameSymbol v (symbol 0)) yes) yes
    (eq (base .bool) (sameSymbol v (symbol 0)) no) (sameSymbol (v.shift 1) (symbol 1))

abbrev color : Term := such symbolType (isColor (var 0))

theorem isColor_ok {M : Module} {Γ : Ctx} (n : Nat) : Ok M (.term .erased Γ (isColor (symbol n)) (base .bool) .total Uses.none) := by
  have test {Γ : Ctx} (m : Nat) := Ok.app (M := M) (p := .erased) (Γ := Γ) (T := Prim.ty (.same 0)) (B := base .bool) .prim
    (.argsTotal (π := .many) (by decide) (.lit (l := .other 0 n)) (.argsTotal (π := .many) (by decide) (.lit (l := .other 0 m)) .argsDone)) (.runsTotal (by types))
  exact .iteTotal (U := Uses.none) (V := Uses.none) (W := Uses.none) (test 0) rfl rfl (.lit (l := .bool true)) rfl (test 1) rfl (.runsTotal (by types))

theorem isColor_eq {Γ : Ctx} (n : Nat) : Equal Γ (isColor (symbol n)) (lit (.bool (n = 0 || n = 1))) := by
  have test {Γ : Ctx} (m : Nat) : Equal Γ (sameSymbol (symbol n) (symbol m)) (lit (.bool (decide (n = m)))) := .prim (.same 0 n m)
  have first := Equal.node (g := .ite) (test (Γ := Γ) 0) (.refl (a := node .branches
    (bind .branch (eq (base .bool) (sameSymbol (symbol n) (symbol 0)) yes) yes)
    (bind .branch (eq (base .bool) (sameSymbol (symbol n) (symbol 0)) no) (sameSymbol (symbol n) (symbol 1)))))
  by_cases h : n = 0
  · rw [show (n = 0 || n = 1 : Bool) = true by simp [h]]
    rw [show decide (n = 0) = true by simp [h]] at first
    exact first.trans (.iteTrue rfl rfl)
  · rw [show (n = 0 || n = 1 : Bool) = decide (n = 1) by simp [h]]
    rw [show decide (n = 0) = false by simp [h]] at first
    exact first.trans (.trans (.iteFalse rfl rfl) (test 1))

/-- `'blue` is a `Color`. -/
theorem blue_ok {M : Module} : ∃ U, Ok M (.term .runtime [] (down color (symbol 1) (atom .refl)) color .total U) :=
  ⟨_, .down (.lit (l := .other 0 1)) (.such _ _ _) (.refl (.eqType .base (isColor_ok 1) (.lit (l := .bool true))) (.sameRuns (isColor_ok 1) (by types) (isColor_eq 1))) (by unfold color isColor; types)⟩

/-- `'green` is not, whatever proof is given. -/
theorem green_refused {q : Term} : ¬ Ok shapes (.term .erased [] q (eq (base .bool) (isColor (symbol 2)) yes) .total Uses.none) := by
  intro h
  obtain ⟨_, h⟩ := false_of_no_yes (.conv h (.node .refl (.node (isColor_eq 2) .refl))
    (.eqType .base (.lit (l := .bool false)) (.lit (l := .bool true))))
  exact no_proof_of_false shapes_good h

end Typekernel.Core
