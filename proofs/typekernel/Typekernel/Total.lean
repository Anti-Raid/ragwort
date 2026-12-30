import Typekernel.Containers

/-!
# Total functions that call themselves

`length` calls itself on the rest of a list, and `sumTo` on a smaller number. Types and proofs may use both, since each call ends.
-/

namespace Typekernel

open Term

/-! ## The length of a list -/

abbrev listLengthType : Term := pi .erased type0 (pi .many (listOf (var 0)) (ret .total (base .int)))

/-- The function as its body sees it. The last argument proves that the call gets a part of the list. -/
abbrev listLengthSelf : Term := selfType .parts (var 0) listLengthType

example : listLengthSelf = pi .erased type0 (pi .many (listOf (var 0)) (pi .erased (part (var 0) (var 2)) (ret .total (base .int)))) := rfl

/-- `(total: (length [a] [xs (List a)]) -> Int (match xs [(Nil) 0] [(Cons first rest) (+ 1 (length rest))]))` -/
def listLengthBody : Term :=
  lam .erased type0 (lam .many (listOf (var 0)) (lam .many listLengthSelf (body .total (mat 1 (var 1)
    (case (lam .erased (eq (listOf (var 2)) (var 1) (nil (var 2))) (body .total (int 0)))
      (case (lam .many (var 2) (lam .many (listOf (var 3)) (lam .erased (eq (listOf (var 4)) (var 3) (consOf (var 4) (var 1) (var 0)))
        (body .total (call2 (prim .add) (int 1)
          (app (var 3) (arg .erased (var 5) (arg .many (var 1) (arg .erased (proof (var 0)) done))))))))) done))))))

def listLength : Term := fix 2 listLengthBody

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
  have param {Γ : Ctx} (i : Nat) (h : Γ[i]? = some a) : Ok containers (.term .erased Γ (var i) type0 .total Uses.none) := .var (p := .erased) h rfl
  have type : Ok containers (.tele Γ listLengthType (.type 1)) :=
    .telePi .sort (.telePi (l := 0) (listType (param 0 rfl)) (.teleRet (l := 0) .base))
  let inner : Ctx := isCons :: rest :: first :: self :: xs :: a :: Γ
  have smaller : Ok containers (.term .erased inner (proof (var 0)) (part (var 1) (var 4)) .total Uses.none) :=
    .partField (D := BuiltinList) (d := 0) (c := 1) (C := BuiltinList.ctors[1]) (ps := arg .erased (var 5) done)
      (fs := arg .many (var 2) (arg .many (var 1) done)) rfl rfl rfl
      (.var (p := .erased) (i := 4) (e := xs) rfl rfl) (.var (p := .erased) (i := 0) (e := isCons) rfl rfl) rfl (.later .here) (.data (.arg .done))
  have again := Ok.app (M := containers) (p := .runtime) (Γ := inner) (f := var 3) (T := listLengthSelf.shift 4) (B := base .int)
    (.var (i := 3) (e := self) rfl rfl)
    (.argsErased (param 5 rfl) (.argsTotal (π := .many) (by decide) (.var (i := 1) (e := rest) rfl rfl) (.argsErased smaller .argsDone))) .runsTotal
  have sum := Ok.app (M := containers) (p := .runtime) (Γ := inner) (T := Prim.ty .add) (B := base .int) .prim
    (.argsTotal (π := .many) (by decide) (.lit (l := .int 1)) (.argsTotal (π := .many) (by decide) again .argsDone)) .runsTotal
  have armNil := Ok.lamsLam (M := containers) (p := .runtime) (Γ := self :: xs :: a :: Γ) (π := .erased) (A := eq (listOf (var 2)) (var 1) (nil (var 2)))
    (Ok.lamsBody (ε := .total) (.lit (l := .int 0)) rfl) rfl
  have armCons := Ok.lamsLam (Ok.lamsLam (Ok.lamsLam (Ok.lamsBody (ε := .total) sum rfl) rfl) (π := .many) rfl) (π := .many) rfl
  have arms := Ok.casesCase (d := 0) (params := arg .erased (var 2) done) (v := some (var 1)) (c := 0) (C := BuiltinList.ctors[0]) (B := base .int) rfl
    armNil (.casesCase (C := BuiltinList.ctors[1]) rfl armCons .casesDone)
  have use := Ok.matchTotal (D := BuiltinList) (B := base .int) rfl rfl (.var (p := .runtime) (Γ := self :: xs :: a :: Γ) (i := 1) (e := xs) rfl rfl) arms
    (s := .type 0) .base .runsTotal
  have partType : Ok containers (.term .erased (xs :: a :: self :: xs :: a :: Γ) (var 0) (listOf (var 1)) .total Uses.none) :=
    .var (p := .erased) (i := 0) (e := xs) rfl rfl
  have selfOk : Ok containers (.term .erased (xs :: a :: Γ) listLengthSelf (sort (.type 1)) .total Uses.none) :=
    .tele (.telePi .sort (.telePi (l := 0) (listType (param 0 rfl)) (.telePiProof
      (.partType (.var (p := .erased) (i := 0) (e := xs) rfl rfl) (listType (param 1 rfl)) (.var (p := .erased) (i := 2) (e := xs) rfl rfl)
        (listType (param 3 rfl))) (.teleRet (l := 0) .base))))
  have made := Ok.lam (M := containers) (p := .runtime) (Γ := Γ) (T := addLast .many listLengthSelf listLengthType)
    (.telePi .sort (.telePi (l := 0) (listType (param 0 rfl)) (.telePi selfOk (.teleRet (l := 0) .base))))
    (.lamsLam (.lamsLam (.lamsLam (.lamsBody use rfl) rfl) rfl) rfl)
  exact ⟨_, .fix (o := .parts) (measure := var 0) (A := listOf (var 1)) type (.pi (.pi .ret)) (.data (.arg .done))
    (.var (p := .erased) (i := 0) (e := xs) rfl rfl) made⟩

theorem three_ok {Γ : Ctx} : ∃ U, Ok containers (.term .runtime Γ three (listOf (base .int)) .total U) := by
  have empty := Ok.app (M := containers) (p := .runtime) (Γ := Γ) (B := listOf (base .int)) (.ctor (d := 0) (c := 0) (D := BuiltinList) rfl rfl)
    (.argsErased .base .argsDone) .runsTotal
  have add (n : Int) {xs : Term} {U : Uses} (h : Ok containers (.term .runtime Γ xs (listOf (base .int)) .total U)) :=
    Ok.app (M := containers) (p := .runtime) (Γ := Γ) (B := listOf (base .int)) (.ctor (d := 0) (c := 1) (D := BuiltinList) rfl rfl)
      (.argsErased .base (.argsTotal (π := .many) (by decide) (.lit (l := .int n)) (.argsTotal (π := .many) (by decide) h .argsDone))) .runsTotal
  exact ⟨_, add 7 (add 8 (add 9 empty))⟩

theorem lengthOf_never_wrong (n : Nat) : (lengthOf (base .int) three).run n ≠ .wrong := by
  obtain ⟨_, h⟩ := listLength_accepted (Γ := [])
  obtain ⟨_, hxs⟩ := three_ok (Γ := [])
  exact never_wrong containers_good (.app h (.argsErased .base (.argsTotal (π := .many) (by decide) hxs .argsDone)) .runsTotal) n

/-! ## A number that gets smaller -/

abbrev sumToType : Term := pi .many (base .int) (ret .total (base .int))
abbrev sumToSelf : Term := selfType .ints (var 0) sumToType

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
    Ok.app (M := M) (p := p) (Γ := Γ) (f := prim f) (T := f.ty) (B := base b) .prim args .runsTotal
  have range {p : Place} {Γ : Ctx} {x y : Term} (hy : ∀ e, ∃ U, U 0 = .erased ∧ Ok M (.term p (e :: Γ) (y.shift 1) (base .int) .total U))
      (hx : ∀ e, ∃ U, U 0 = .erased ∧ Ok M (.term p (e :: Γ) (x.shift 1) (base .int) .total U)) {V : Uses} (hy' : Ok M (.term p Γ y (base .int) .total V)) :
      ∃ W, Ok M (.term p Γ (inRange y x) (base .bool) .total W) := by
    obtain ⟨U1, h1, o1⟩ := hy ⟨.erased, eq (base .bool) (negative y) no, none, false, false⟩
    obtain ⟨U2, h2, o2⟩ := hx ⟨.erased, eq (base .bool) (negative y) no, none, false, false⟩
    exact ⟨_, .iteTotal (two (f := .less) rfl hy' (.lit (l := .int 0))) rfl rfl (.lit (l := .bool false)) rfl (two (f := .less) rfl o1 o2)
      (by simp [Uses.plus, Uses.times, Uses.none, h1, h2]; rfl) .runsTotal⟩
  have number (p : Place) (Γ : Ctx) (i : Nat) (h : Γ[i]? = some n) : Ok M (.term p Γ (var i) (base .int) .total (p.use i)) := .var h rfl
  have before (p : Place) (Γ : Ctx) (i : Nat) (h : Γ[i]? = some n) := two (f := .add) rfl (number p Γ i h) (.lit (l := .int (-1)))
  obtain ⟨_, test⟩ := range (p := .runtime) (Γ := [self, n]) (x := var 1) (y := previous (var 1))
    (fun e => ⟨_, rfl, before .runtime [e, self, n] 2 rfl⟩) (fun e => ⟨_, rfl, number .runtime [e, self, n] 2 rfl⟩) (before .runtime [self, n] 1 rfl)
  have again := Ok.app (M := M) (p := .runtime) (Γ := [passed, self, n]) (f := var 1) (T := sumToSelf.shift 2) (B := base .int)
    (.var (i := 1) (e := self) rfl rfl) (.argsTotal (π := .many) (by decide) (before .runtime [passed, self, n] 2 rfl)
      (.argsErased (.var (p := .erased) (i := 0) (e := passed) rfl rfl) .argsDone)) .runsTotal
  have more := two (f := .add) rfl (number .runtime [passed, self, n] 2 rfl) again
  have all := Ok.iteTotal (B := base .int) test rfl rfl more rfl (.lit (l := .int 0)) rfl .runsTotal
  obtain ⟨W, statement⟩ := range (p := .erased) (Γ := [n, n]) (x := var 1) (y := var 0)
    (fun e => ⟨_, rfl, number .erased [e, n, n] 1 rfl⟩) (fun e => ⟨_, rfl, number .erased [e, n, n] 2 rfl⟩) (number .erased [n, n] 0 rfl)
  have statement : Ok M (.term .erased [n, n] (inRange (var 0) (var 1)) (base .bool) .total Uses.none) :=
    .iteTotal (U := Uses.none) (V := Uses.none) (W := Uses.none) (two (f := .less) rfl (number .erased [n, n] 0 rfl) (.lit (l := .int 0))) rfl rfl
      (.lit (l := .bool false)) rfl (two (f := .less) rfl (number .erased [_, n, n] 1 rfl) (number .erased [_, n, n] 2 rfl)) rfl .runsTotal
  have selfOk : Ok M (.term .erased [n] sumToSelf type0 .total Uses.none) :=
    .tele (.telePi (l := 0) .base (.telePiProof (.eqType .base statement (.lit (l := .bool true))) (.teleRet (l := 0) .base)))
  have made := Ok.lam (M := M) (p := .runtime) (Γ := []) (T := addLast .many sumToSelf sumToType)
    (.telePi (l := 0) .base (.telePi selfOk (.teleRet (l := 0) .base))) (.lamsLam (.lamsLam (.lamsBody all rfl) rfl) rfl)
  exact ⟨_, .fix (o := .ints) (measure := var 0) (A := base .int) (.telePi (l := 0) .base (.teleRet (l := 0) .base)) (.pi .ret) .ints
    (.var (p := .erased) (i := 0) (e := n) rfl rfl) made⟩

/-! ## What is refused -/

/-- Nothing proves that a value is a part of itself. So a function cannot call itself with the argument it got. -/
theorem no_part_of_itself {M : Module} (hM : M.Good) {d : Nat} {ps x q : Term} (hps : IsArgs ps)
    (hx : Ok M (.term .erased [] x (dataType d ps) .total Uses.none)) : ¬ Ok M (.term .erased [] q (part x x) .total Uses.none) := by
  let _ : Decls := ⟨M.data⟩
  intro h
  have facts := facts_of_good hM (fun _ _ h => h) hM.wide
  obtain ⟨P, hP, hx⟩ := sound facts hx rfl var (.nil _)
  obtain ⟨Q, hQ, hq⟩ := sound facts h rfl var (.nil _)
  rw [hQ.unique ⟨0, .part _ _⟩] at hq
  have ends := parts_end hP (.data (.refl _) (hps.subst _)) hx
  have irreflexive {a : Term} (h : Acc PartOf a) : ¬ PartOf a a := by
    induction h with
    | intro a _ ih => exact fun h => ih a h h
  exact irreflexive ends hq

end Typekernel
