import Typekernel.Check
import Typekernel.Containers
import Typekernel.Limits

/-!
# Total functions that call themselves

`length` calls itself on the rest of a list, and `sumTo` on a smaller number. Types and proofs may use both, since each call ends.
-/

namespace Typekernel.Core

open Term

/-- `t` has the type `A`, as other types see it. -/
abbrev typed (Γ : Ctx) (t A : Term) : Judg := .term .erased Γ t A .total Uses.none

abbrev param (A : Term) : Entry := ⟨.many, A, none, false, false⟩

/-- `(lambda ([x Int]) (f x))` -/
abbrev wrapped (f : Term) : Term := lam .many (base .int) (body .total (app (f.shift 1) (arg .many (var 0) done)))

section
variable {M : Module} {Γ : Ctx}

/-- A call of a total function. -/
theorem call {f as T B : Term} {s : Level} (hf : Ok M (typed Γ f T)) (has : Ok M (.args .erased Γ as T B .total Uses.none)) (hB : Ok M (typed Γ B (sort s))) :
    Ok M (typed Γ (app f as) B) := .app hf has (.runsTotal hB)

theorem Ok.next {a as A T B : Term} (ha : Ok M (typed Γ a A)) (has : Ok M (.args .erased Γ as (T.inst a) B .total Uses.none)) :
    Ok M (.args .erased Γ (arg .many a as) (pi .many A T) B .total Uses.none) := .argsTotal (π := .many) (by decide) ha has

theorem intToInt_tele : Ok M (.tele Γ intToInt (.type 0)) := .telePi (l := 0) .base (.teleRet (l := 0) .base)
theorem intToInt_type : Ok M (typed Γ intToInt type0) := .tele intToInt_tele
end

/-! ## The length of a list -/

abbrev listLengthType : Term := pi .erased type0 (pi .many (listOf (var 0)) (ret .total (base .int)))

/-- The function as its body sees it. The last argument proves that the list of the call is smaller. -/
abbrev listLengthSelf : Term := selfType .parts (listOf (var 1)) (var 0) listLengthType

example : listLengthSelf = pi .erased type0 (pi .many (listOf (var 0)) (pi .erased (partOf (listOf (var 1)) (var 0) (listOf (var 3)) (var 2)) (ret .total (base .int)))) := rfl

/-- `(total: (length [a] [xs (List a)]) -> Int (match xs [(Nil) 0] [(Cons first rest) (+ 1 (length rest))]))` -/
def listLengthBody : Term :=
  lam .erased type0 (lam .many (listOf (var 0)) (lam .many listLengthSelf (body .total (mat 1 (var 1)
    (case (lam .erased (eq (listOf (var 2)) (var 1) (nil (var 2))) (body .total (int 0)))
      (case (lam .many (var 2) (lam .many (listOf (var 3)) (lam .erased (eq (listOf (var 4)) (var 3) (consOf (var 4) (var 1) (var 0)))
        (body .total (call2 (prim .add) (int 1)
          (app (var 3) (arg .erased (var 5) (arg .many (var 1) (arg .erased (proof (var 0)) done))))))))) done))))))

def listLength : Term := fix 2 listLengthBody

section
variable {Γ : Ctx} {A : Term}

theorem nil_type (hA : Ok containers (typed Γ A type0)) : Ok containers (typed Γ (nil A) (listOf A)) :=
  call (.ctor (d := 0) (c := 0) (D := BuiltinList) rfl rfl) (.argsErased hA .argsDone) (listType hA)
end

abbrev three : Term := consOf (base .int) (int 7) (consOf (base .int) (int 8) (consOf (base .int) (int 9) (nil (base .int))))
abbrev lengthOf (A xs : Term) : Term := app listLength (arg .erased A (arg .many xs done))

#guard (lengthOf (base .int) three).shown = .value (.int 3)

theorem listLength_accepted {Γ : Ctx} : ∃ U, Ok containers (.term .runtime Γ listLength listLengthType .total U) := by
  let a : Entry := ⟨.erased, type0, none, false, false⟩
  let xs : Entry := ⟨.many, listOf (var 0), none, false, false⟩
  let self : Entry := ⟨.many, listLengthSelf, none, false, false⟩
  let first : Entry := ⟨.many, var 2, none, false, false⟩
  let rest : Entry := ⟨.many, listOf (var 3), none, false, false⟩
  let isNil : Entry := ⟨.erased, eq (listOf (var 2)) (var 1) (nil (var 2)), none, false, false⟩
  let isCons : Entry := ⟨.erased, eq (listOf (var 4)) (var 3) (consOf (var 4) (var 1) (var 0)), none, false, false⟩
  have elem {Γ : Ctx} (i : Nat) (h : Γ[i]? = some a) : Ok containers (typed Γ (var i) type0) := .var (p := .erased) h rfl
  have list {Γ : Ctx} (i : Nat) (h : Γ[i]? = some a) : Ok containers (typed Γ (listOf (var i)) type0) := listType (elem i h)
  have result {Γ : Ctx} : Ok containers (.runs Γ (base .int) .total) := .runsTotal .base
  have type : Ok containers (.tele Γ listLengthType (.type 1)) := .telePi .sort (.telePi (l := 0) (list 0 rfl) (.teleRet (l := 0) .base))
  let inner : Ctx := isCons :: rest :: first :: self :: xs :: a :: Γ
  have isPart : Ok containers (typed inner (partOf (listOf (var 5)) (var 1) (listOf (var 5)) (var 4)) (sort (.prop 0))) :=
    .partType (l := 0) (m := 0) (list 5 rfl) (.var (p := .erased) (i := 1) (e := rest) rfl rfl) (list 5 rfl) (.var (p := .erased) (i := 4) (e := xs) rfl rfl)
  have smaller : Ok containers (typed inner (proof (var 0)) (partOf (listOf (var 5)) (var 1) (listOf (var 5)) (var 4))) :=
    .partField (D := BuiltinList) (d := 0) (c := 1) (C := BuiltinList.ctors[1]) (ps := arg .erased (var 5) done)
      (fs := arg .many (var 2) (arg .many (var 1) done)) rfl rfl rfl (.var (p := .erased) (i := 0) (e := isCons) rfl rfl) rfl (.later .here) isPart
  have again := Ok.app (M := containers) (p := .runtime) (Γ := inner) (f := var 3) (T := listLengthSelf.shift 4) (B := base .int)
    (.var (i := 3) (e := self) rfl rfl)
    (.argsErased (elem 5 rfl) (.argsTotal (π := .many) (by decide) (.var (i := 1) (e := rest) rfl rfl) (.argsErased smaller .argsDone))) result
  have sum := Ok.app (M := containers) (p := .runtime) (Γ := inner) (T := Prim.ty .add) (B := base .int) .prim
    (.argsTotal (π := .many) (by decide) (.lit (l := .int 1)) (.argsTotal (π := .many) (by decide) again .argsDone)) result
  -- The arms, and their types.
  let outer : Ctx := self :: xs :: a :: Γ
  have armNil := Ok.lamsLam (M := containers) (p := .runtime) (Γ := outer) (π := .erased) (A := eq (listOf (var 2)) (var 1) (nil (var 2)))
    (Ok.lamsBody (ε := .total) (.lit (l := .int 0)) rfl) rfl
  have armCons := Ok.lamsLam (Ok.lamsLam (Ok.lamsLam (Ok.lamsBody (ε := .total) sum rfl) rfl) (π := .many) rfl) (π := .many) rfl
  have nilType : Ok containers (.tele outer (pi .erased (eq (listOf (var 2)) (var 1) (nil (var 2))) (ret .total (base .int))) ((Level.type 0).above 0)) :=
    .telePiProof (.eqType (l := 0) (list 2 rfl) (.var (p := .erased) (i := 1) (e := xs) rfl rfl) (nil_type (elem 2 rfl))) (.teleRet (l := 0) .base)
  have cons : Ok containers (typed (rest :: first :: outer) (consOf (var 4) (var 1) (var 0)) (listOf (var 4))) :=
    call (.ctor (d := 0) (c := 1) (D := BuiltinList) rfl rfl) (.argsErased (elem 4 rfl) (.next (.var (p := .erased) (i := 1) (e := first) rfl rfl)
      (.next (.var (p := .erased) (i := 0) (e := rest) rfl rfl) .argsDone))) (list 4 rfl)
  have consType : Ok containers (.tele outer (pi .many (var 2) (pi .many (listOf (var 3)) (pi .erased (eq (listOf (var 4)) (var 3) (consOf (var 4) (var 1) (var 0)))
      (ret .total (base .int))))) ((((Level.type 0).above 0).above 0).above 0)) :=
    .telePi (l := 0) (elem 2 rfl) (.telePi (l := 0) (list 3 rfl) (.telePiProof (.eqType (l := 0) (list 4 rfl) (.var (p := .erased) (i := 3) (e := xs) rfl rfl) cons)
      (.teleRet (l := 0) .base)))
  have arms := Ok.casesCase (d := 0) (ps := arg .erased (var 2) done) (v := some (var 1)) (c := 0) (C := BuiltinList.ctors[0]) (B := base .int) rfl
    nilType armNil (.casesCase (C := BuiltinList.ctors[1]) rfl consType armCons .casesDone)
  have use := Ok.matchTotal (D := BuiltinList) (B := base .int) rfl rfl (.var (p := .runtime) (Γ := outer) (i := 1) (e := xs) rfl rfl) arms
    (s := .type 0) .base result
  have selfOk : Ok containers (typed (xs :: a :: Γ) listLengthSelf (sort (.type 1))) :=
    .tele (.telePi .sort (.telePi (l := 0) (list 0 rfl) (.telePiProof
      (.partType (l := 0) (m := 0) (list 1 rfl) (.var (p := .erased) (i := 0) (e := xs) rfl rfl) (list 3 rfl) (.var (p := .erased) (i := 2) (e := xs) rfl rfl))
      (.teleRet (l := 0) .base))))
  have made := Ok.lam (M := containers) (p := .runtime) (Γ := Γ) (T := addLast .many listLengthSelf listLengthType)
    (.telePi .sort (.telePi (l := 0) (list 0 rfl) (.telePi selfOk (.teleRet (l := 0) .base))))
    (.lamsLam (.lamsLam (.lamsLam (.lamsBody use rfl) rfl) rfl) rfl)
  exact ⟨_, .fix (o := .parts) (measure := var 0) (A := listOf (var 1)) type (.pi (.pi .ret)) trivial (.var (p := .erased) (i := 0) (e := xs) rfl rfl) made⟩

theorem three_ok {Γ : Ctx} : ∃ U, Ok containers (.term .runtime Γ three (listOf (base .int)) .total U) := by
  have empty := Ok.app (M := containers) (p := .runtime) (Γ := Γ) (B := listOf (base .int)) (.ctor (d := 0) (c := 0) (D := BuiltinList) rfl rfl)
    (.argsErased .base .argsDone) (.runsTotal (by types))
  have add (n : Int) {xs : Term} {U : Uses} (h : Ok containers (.term .runtime Γ xs (listOf (base .int)) .total U)) :=
    Ok.app (M := containers) (p := .runtime) (Γ := Γ) (B := listOf (base .int)) (.ctor (d := 0) (c := 1) (D := BuiltinList) rfl rfl)
      (.argsErased .base (.argsTotal (π := .many) (by decide) (.lit (l := .int n)) (.argsTotal (π := .many) (by decide) h .argsDone))) (.runsTotal (by types))
  exact ⟨_, add 7 (add 8 (add 9 empty))⟩

theorem lengthOf_never_wrong (n : Nat) : (lengthOf (base .int) three).run n ≠ .wrong := by
  obtain ⟨_, h⟩ := listLength_accepted (Γ := [])
  obtain ⟨_, hxs⟩ := three_ok (Γ := [])
  exact Live.never_wrong containers_good (.app h (.argsErased .base (.argsTotal (π := .many) (by decide) hxs .argsDone)) (.runsTotal (by types))) n

/-! ## A number that gets smaller -/

abbrev sumToType : Term := pi .many (base .int) (ret .total (base .int))
abbrev sumToSelf : Term := selfType .ints (base .int) (var 0) sumToType

abbrev previous (n : Term) : Term := call2 (prim .add) n (int (-1))
abbrev negative (n : Term) : Term := call2 (prim .less) n (int 0)

/-- What a call of itself has to prove: `n - 1` is not below 0, and is below `n`. -/
abbrev inRange (y x : Term) : Term :=
  ite (negative y) (eq (base .bool) (negative y) yes) no (eq (base .bool) (negative y) no) ((call2 (prim .less) y x).shift 1)

/-- `(total: (sum-to [n Int]) -> Int (if (and (<= 0 (- n 1)) (< (- n 1) n)) (+ n (sum-to (- n 1))) 0))`. The test is the proof. -/
def sumToBody : Term :=
  lam .many (base .int) (lam .many sumToSelf (body .total
    (ite (inRange (previous (var 1)) (var 1)) (eq (base .bool) (inRange (previous (var 1)) (var 1)) yes)
      (call2 (prim .add) (var 2) (app (var 1) (arg .many (previous (var 2)) (arg .erased (var 0) done))))
      (eq (base .bool) (inRange (previous (var 1)) (var 1)) no) (int 0))))

def sumTo : Term := fix 1 sumToBody

#guard (call1 sumTo (int 4)).shown = .value (.int 10)
#guard (call1 sumTo (int (-3))).shown = .value (.int 0)

theorem sumTo_accepted {M : Module} : ∃ U, Ok M (.term .runtime [] sumTo sumToType .total U) := by
  let n : Entry := ⟨.many, base .int, none, false, false⟩
  let self : Entry := ⟨.many, sumToSelf, none, false, false⟩
  let passed : Entry := ⟨.erased, eq (base .bool) (inRange (previous (var 1)) (var 1)) yes, none, false, false⟩
  have two {p : Place} {Γ : Ctx} {f : Prim} {b : Base} {x y : Term} {U V : Uses} (ty : f.ty = pi .many (base .int) (pi .many (base .int) (ret .total (base b))))
      (hx : Ok M (.term p Γ x (base .int) .total U)) (hy : Ok M (.term p Γ y (base .int) .total V)) :=
    have args : Ok M (.args p Γ (arg .many x (arg .many y done)) f.ty (base b) .total ((U.times .many).plus ((V.times .many).plus Uses.none))) := by
      rw [ty]
      exact .argsTotal (π := .many) (by decide) hx (.argsTotal (π := .many) (by decide) hy .argsDone)
    Ok.app (M := M) (p := p) (Γ := Γ) (f := prim f) (T := f.ty) (B := base b) .prim args (.runsTotal (by types))
  have range {p : Place} {Γ : Ctx} {x y : Term} (hy : ∀ e, ∃ U, U 0 = .erased ∧ Ok M (.term p (e :: Γ) (y.shift 1) (base .int) .total U))
      (hx : ∀ e, ∃ U, U 0 = .erased ∧ Ok M (.term p (e :: Γ) (x.shift 1) (base .int) .total U)) {V : Uses} (hy' : Ok M (.term p Γ y (base .int) .total V)) :
      ∃ W, Ok M (.term p Γ (inRange y x) (base .bool) .total W) := by
    obtain ⟨U1, h1, o1⟩ := hy ⟨.erased, eq (base .bool) (negative y) no, none, false, false⟩
    obtain ⟨U2, h2, o2⟩ := hx ⟨.erased, eq (base .bool) (negative y) no, none, false, false⟩
    exact ⟨_, .iteTotal (two (f := .less) rfl hy' (.lit (l := .int 0))) rfl rfl (.lit (l := .bool false)) rfl (two (f := .less) rfl o1 o2)
      (by simp [Uses.plus, Uses.times, Uses.none, h1, h2]; rfl) (.runsTotal (by types))⟩
  have number (p : Place) (Γ : Ctx) (i : Nat) (h : Γ[i]? = some n) : Ok M (.term p Γ (var i) (base .int) .total (p.use i)) := .var h rfl
  have before (p : Place) (Γ : Ctx) (i : Nat) (h : Γ[i]? = some n) := two (f := .add) rfl (number p Γ i h) (.lit (l := .int (-1)))
  obtain ⟨_, test⟩ := range (p := .runtime) (Γ := [self, n]) (x := var 1) (y := previous (var 1))
    (fun e => ⟨_, rfl, before .runtime [e, self, n] 2 rfl⟩) (fun e => ⟨_, rfl, number .runtime [e, self, n] 2 rfl⟩) (before .runtime [self, n] 1 rfl)
  have again := Ok.app (M := M) (p := .runtime) (Γ := [passed, self, n]) (f := var 1) (T := sumToSelf.shift 2) (B := base .int)
    (.var (i := 1) (e := self) rfl rfl) (.argsTotal (π := .many) (by decide) (before .runtime [passed, self, n] 2 rfl)
      (.argsErased (.var (p := .erased) (i := 0) (e := passed) rfl rfl) .argsDone)) (.runsTotal (by types))
  have more := two (f := .add) rfl (number .runtime [passed, self, n] 2 rfl) again
  have all := Ok.iteTotal (B := base .int) test rfl rfl more rfl (.lit (l := .int 0)) rfl (.runsTotal (by types))
  obtain ⟨W, statement⟩ := range (p := .erased) (Γ := [n, n]) (x := var 1) (y := var 0)
    (fun e => ⟨_, rfl, number .erased [e, n, n] 1 rfl⟩) (fun e => ⟨_, rfl, number .erased [e, n, n] 2 rfl⟩) (number .erased [n, n] 0 rfl)
  have statement : Ok M (.term .erased [n, n] (inRange (var 0) (var 1)) (base .bool) .total Uses.none) :=
    .iteTotal (U := Uses.none) (V := Uses.none) (W := Uses.none) (two (f := .less) rfl (number .erased [n, n] 0 rfl) (.lit (l := .int 0))) rfl rfl
      (.lit (l := .bool false)) rfl (two (f := .less) rfl (number .erased [_, n, n] 1 rfl) (number .erased [_, n, n] 2 rfl)) rfl (.runsTotal (by types))
  have selfOk : Ok M (.term .erased [n] sumToSelf type0 .total Uses.none) :=
    .tele (.telePi (l := 0) .base (.telePiProof (.eqType .base statement (.lit (l := .bool true))) (.teleRet (l := 0) .base)))
  have made := Ok.lam (M := M) (p := .runtime) (Γ := []) (T := addLast .many sumToSelf sumToType)
    (.telePi (l := 0) .base (.telePi selfOk (.teleRet (l := 0) .base))) (.lamsLam (.lamsLam (.lamsBody all rfl) rfl) rfl)
  exact ⟨_, .fix (o := .ints) (measure := var 0) (A := base .int) (.telePi (l := 0) .base (.teleRet (l := 0) .base)) (.pi .ret) rfl
    (.var (p := .erased) (i := 0) (e := n) rfl rfl) made⟩

/-! ## What is refused -/

/-- **Nothing proves that a value is smaller than itself.** So a total function cannot call itself with the argument it got. -/
theorem not_smaller {M : Module} (hM : Accepted M) {A x q : Term} : ¬ Ok M (typed [] q (partOf A x A x)) := by
  let _ : Decls := ⟨M.data⟩
  intro h
  obtain ⟨P, hP, _, hq⟩ := sound (facts_of_accepted hM fun _ _ h => h) h rfl var var (.nil _ _)
  obtain ⟨Q, Q', h1, h2, e⟩ := Means.part_inv (A := A.subst var) (B := A.subst var) hP
  cases h1.unique h2
  obtain ⟨m, n, hm, hn, less⟩ := e.mp hq
  cases (h1.graded.trans hm hn).1
  exact Nat.lt_irrefl _ less

end Typekernel.Core
