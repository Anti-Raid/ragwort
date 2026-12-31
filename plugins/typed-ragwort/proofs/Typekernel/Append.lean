import Typekernel.SizedLists
import Typekernel.Counts

/-!
# `append` with sizes

A list of `m` elements and a list of `n` elements give a list of `m + n` elements, for all `m` and `n` and each type `a` of the elements:

    (total: (append [a Type #:erased] [m Int #:erased] [n Int #:erased] [xs (List-of a m)] [ys (List-of a n)]) (List-of a (+ m n)) ...)

It has three parts: an ordinary recursive function (`appendLists`), a proof by recursion that the lengths add up (`lengths`), and the function with the sizes
(`append`), which calls the first and uses the second as its proof. Nothing of the type `a` and the sizes is left at run time.
-/

namespace Typekernel.Core.Sized

open Term

/-- `(List-of a n)`: the lists of `n` elements of the type `A` -/
abbrev sizedOf (A n : Term) : Term := such (listOf A) (sameInt (lengthOf (A.shift 1) (var 0)) (n.shift 1))

example (n : Term) : sizedOf (base .int) n = sized n := rfl

/-! ## The function -/

abbrev listsType : Term := pi .erased type0 (pi .many (listOf (var 0)) (pi .many (listOf (var 1)) (ret .total (listOf (var 2)))))
abbrev listsSelf : Term := selfType .parts (listOf (var 2)) (var 1) listsType

abbrev isNil (a : Nat) (xs : Term) : Term := eq (listOf (var a)) xs (nil (var a))
abbrev isCons (a : Nat) (xs : Term) : Term := eq (listOf (var a)) xs (consOf (var a) (var 1) (var 0))

/-- `(match xs [(Nil) ys] [(Cons first rest) (Cons first (append rest ys))])` -/
def listsBody : Term :=
  lam .erased type0 (lam .many (listOf (var 0)) (lam .many (listOf (var 1)) (lam .many listsSelf (body .total (mat 1 (var 2)
    (case (lam .erased (isNil 3 (var 2)) (body .total (var 2)))
      (case (lam .many (var 3) (lam .many (listOf (var 4)) (lam .erased (isCons 5 (var 4)) (body .total
        (consOf (var 6) (var 2) (app (var 3) (arg .erased (var 6) (arg .many (var 1) (arg .many (var 4) (arg .erased (proof (var 0)) done)))))))))) done)))))))

def appendLists : Term := fix 3 listsBody
abbrev joined (A xs ys : Term) : Term := app appendLists (arg .erased A (arg .many xs (arg .many ys done)))

#guard equalAt containers 60 [] (len (joined (base .int) three three)) (int 6) (base .int)

abbrev typeEntry : Entry := ⟨.erased, type0, none, false, false⟩
abbrev listEntry (a : Nat) : Entry := ⟨.many, listOf (var a), none, false, false⟩
abbrev elemEntry (a : Nat) : Entry := ⟨.many, var a, none, false, false⟩
abbrev numberEntry : Entry := ⟨.many, base .int, none, false, false⟩

section
variable {Γ : Ctx}

theorem type_var {i : Nat} (h : Γ[i]? = some typeEntry) : Ok containers (typed Γ (var i) type0) := .var (p := .erased) h rfl
theorem number_var {i : Nat} (h : Γ[i]? = some numberEntry) : Ok containers (typed Γ (var i) (base .int)) := .var (p := .erased) h rfl
theorem list_var {i j a : Nat} (h : Γ[i]? = some (listEntry j)) (e : j + (i + 1) = a) : Ok containers (typed Γ (var i) (listOf (var a))) := by
  subst e; exact .var (p := .erased) h rfl
theorem elem_var {i j a : Nat} (h : Γ[i]? = some (elemEntry j)) (e : j + (i + 1) = a) : Ok containers (typed Γ (var i) (var a)) := by
  subst e; exact .var (p := .erased) h rfl
theorem list_ok {a : Nat} (h : Γ[a]? = some typeEntry) : Ok containers (typed Γ (listOf (var a)) type0) := listType (type_var h)

theorem length_ok {A xs : Term} (hA : Ok containers (typed Γ A type0)) (h : Ok containers (typed Γ xs (listOf A))) : Ok containers (typed Γ (lengthOf A xs) (base .int)) := by
  obtain ⟨_, l⟩ := listLength_accepted (Γ := Γ)
  exact call l.inTypes (.argsErased hA (.next h .argsDone)) .base

theorem addInts_ok {a b : Term} (ha : Ok containers (typed Γ a (base .int))) (hb : Ok containers (typed Γ b (base .int))) :
    Ok containers (typed Γ (addInts a b) (base .int)) := op_ok rfl ha hb

theorem cons_ok {a : Nat} {x xs : Term} (ha : Γ[a]? = some typeEntry) (hx : Ok containers (typed Γ x (var a))) (hxs : Ok containers (typed Γ xs (listOf (var a)))) :
    Ok containers (typed Γ (consOf (var a) x xs) (listOf (var a))) :=
  call (.ctor (d := 0) (c := 1) (D := BuiltinList) rfl rfl) (.argsErased (type_var ha) (.next hx (.next hxs .argsDone))) (list_ok ha)

/-- In the arm for `Cons`, the rest is smaller than the list. -/
theorem rest_smaller {i a : Nat} (ha : Γ[a]? = some typeEntry) (hq : Ok containers (typed Γ (var 0) (eq (listOf (var a)) (var i) (consOf (var a) (var 2) (var 1)))))
    (hr : Ok containers (typed Γ (var 1) (listOf (var a)))) (hx : Ok containers (typed Γ (var i) (listOf (var a)))) :
    Ok containers (typed Γ (proof (var 0)) (partOf (listOf (var a)) (var 1) (listOf (var a)) (var i))) :=
  .partField (D := BuiltinList) (d := 0) (c := 1) (C := BuiltinList.ctors[1]) (ps := arg .erased (var a) done)
    (fs := arg .many (var 2) (arg .many (var 1) done)) rfl rfl rfl hq rfl (.later .here)
    (.partType (l := 0) (m := 0) (list_ok ha) hr (list_ok ha) hx)

theorem listsType_ok : Ok containers (.tele Γ listsType (.type 1)) :=
  .telePi .sort (.telePi (l := 0) (list_ok rfl) (.telePi (l := 0) (list_ok rfl) (.teleRet (l := 0) (list_ok rfl))))

/-- The parameters of `appendLists` -/
abbrev params (Γ : Ctx) : Ctx := listEntry 1 :: listEntry 0 :: typeEntry :: Γ

theorem listsSelf_ok : Ok containers (typed (params Γ) listsSelf (sort (.type 1))) :=
  .tele (.telePi .sort (.telePi (l := 0) (list_ok rfl) (.telePi (l := 0) (list_ok rfl) (.telePiProof
    (.partType (l := 0) (m := 0) (list_ok rfl) (list_var (i := 1) rfl rfl) (list_ok rfl) (list_var (i := 4) rfl rfl)) (.teleRet (l := 0) (list_ok rfl))))))

theorem appendLists_ok : ∃ U, Ok containers (.term .runtime Γ appendLists listsType .total U) := by
  let self : Entry := ⟨.many, listsSelf, none, false, false⟩
  let outer : Ctx := self :: params Γ
  let consEntry : Entry := ⟨.erased, isCons 5 (var 4), none, false, false⟩
  let inner : Ctx := consEntry :: listEntry 4 :: elemEntry 3 :: outer
  have result {Δ : Ctx} {a : Nat} (h : Δ[a]? = some typeEntry) : Ok containers (.runs Δ (listOf (var a)) .total) := .runsTotal (list_ok h)
  have again := Ok.app (M := containers) (p := .runtime) (Γ := inner) (f := var 3) (T := listsSelf.shift 4) (B := listOf (var 6)) (.var (i := 3) (e := self) rfl rfl)
    (.argsErased (type_var rfl) (.argsTotal (π := .many) (by decide) (.var (i := 1) (e := listEntry 4) rfl rfl) (.argsTotal (π := .many) (by decide)
      (.var (i := 4) (e := listEntry 1) rfl rfl)
      (.argsErased (rest_smaller (a := 6) (i := 5) rfl (.var (p := .erased) (i := 0) (e := consEntry) rfl rfl) (list_var rfl rfl) (list_var rfl rfl)) .argsDone)))) (result rfl)
  have made := Ok.app (M := containers) (p := .runtime) (Γ := inner) (B := listOf (var 6)) (.ctor (d := 0) (c := 1) (D := BuiltinList) rfl rfl)
    (.argsErased (type_var rfl) (.argsTotal (π := .many) (by decide) (.var (i := 2) (e := elemEntry 3) rfl rfl) (.argsTotal (π := .many) (by decide) again .argsDone))) (result rfl)
  have armNil := Ok.lamsLam (M := containers) (p := .runtime) (Γ := outer) (π := .erased) (A := isNil 3 (var 2))
    (Ok.lamsBody (ε := .total) (.var (i := 2) (e := listEntry 1) rfl rfl) rfl) rfl
  have armCons := Ok.lamsLam (Ok.lamsLam (Ok.lamsLam (Ok.lamsBody (ε := .total) made rfl) rfl) (π := .many) rfl) (π := .many) rfl
  have nilType : Ok containers (.tele outer (pi .erased (isNil 3 (var 2)) (ret .total (listOf (var 4)))) ((Level.type 0).above 0)) :=
    .telePiProof (.eqType (l := 0) (list_ok rfl) (list_var rfl rfl) (nil_type (type_var rfl))) (.teleRet (l := 0) (list_ok rfl))
  have consType : Ok containers (.tele outer (pi .many (var 3) (pi .many (listOf (var 4)) (pi .erased (isCons 5 (var 4)) (ret .total (listOf (var 6))))))
      ((((Level.type 0).above 0).above 0).above 0)) :=
    .telePi (l := 0) (type_var rfl) (.telePi (l := 0) (list_ok rfl) (.telePiProof (.eqType (l := 0) (list_ok rfl) (list_var (i := 4) rfl rfl)
      (cons_ok rfl (elem_var rfl rfl) (list_var rfl rfl))) (.teleRet (l := 0) (list_ok rfl))))
  have arms := Ok.casesCase (d := 0) (ps := arg .erased (var 3) done) (v := some (var 2)) (c := 0) (C := BuiltinList.ctors[0]) (B := listOf (var 3)) rfl
    nilType armNil (.casesCase (C := BuiltinList.ctors[1]) rfl consType armCons .casesDone)
  have use := Ok.matchTotal (D := BuiltinList) (B := listOf (var 3)) rfl rfl (.var (p := .runtime) (Γ := outer) (i := 2) (e := listEntry 0) rfl rfl) arms
    (s := .type 0) (list_ok rfl) (result rfl)
  have made := Ok.lam (M := containers) (p := .runtime) (Γ := Γ) (T := addLast .many listsSelf listsType)
    (.telePi .sort (.telePi (l := 0) (list_ok rfl) (.telePi (l := 0) (list_ok rfl) (.telePi listsSelf_ok (.teleRet (l := 0) (list_ok rfl))))))
    (.lamsLam (.lamsLam (.lamsLam (.lamsLam (.lamsBody use rfl) rfl) rfl) rfl) rfl)
  exact ⟨_, .fix (o := .parts) (measure := var 1) (A := listOf (var 2)) listsType_ok (.pi (.pi (.pi .ret))) trivial (list_var (i := 1) rfl rfl) made⟩

theorem joined_ok {a : Nat} {xs ys : Term} (ha : Γ[a]? = some typeEntry) (hx : Ok containers (typed Γ xs (listOf (var a)))) (hy : Ok containers (typed Γ ys (listOf (var a)))) :
    Ok containers (typed Γ (joined (var a) xs ys) (listOf (var a))) := by
  obtain ⟨_, h⟩ := appendLists_ok (Γ := Γ)
  exact call h.inTypes (.argsErased (type_var ha) (.next hx (.next hy .argsDone))) (list_ok ha)

/-! ## The lengths add up -/

/-- `(= (length (append xs ys)) (+ (length xs) (length ys)))` -/
abbrev adds (A xs ys : Term) : Term := eq (base .int) (lengthOf A (joined A xs ys)) (addInts (lengthOf A xs) (lengthOf A ys))

theorem adds_ok {a : Nat} {xs ys : Term} (ha : Γ[a]? = some typeEntry) (hx : Ok containers (typed Γ xs (listOf (var a)))) (hy : Ok containers (typed Γ ys (listOf (var a)))) :
    Ok containers (typed Γ (adds (var a) xs ys) (sort (.prop 0))) :=
  .eqType .base (length_ok (type_var ha) (joined_ok ha hx hy)) (addInts_ok (length_ok (type_var ha) hx) (length_ok (type_var ha) hy))

abbrev lengthsType : Term := pi .erased type0 (pi .many (listOf (var 0)) (pi .many (listOf (var 1)) (ret .total (adds (var 2) (var 1) (var 0)))))
abbrev lengthsSelf : Term := selfType .parts (listOf (var 2)) (var 1) lengthsType

theorem lengthsSelf_ok : Ok containers (typed (params Γ) lengthsSelf (sort (.type 1))) :=
  .tele (.telePi .sort (.telePi (l := 0) (list_ok rfl) (.telePi (l := 0) (list_ok rfl) (.telePiProof
    (.partType (l := 0) (m := 0) (list_ok rfl) (list_var (i := 1) rfl rfl) (list_ok rfl) (list_var (i := 4) rfl rfl))
    (.teleRetProof (l := 0) (adds_ok (a := 3) (xs := var 2) (ys := var 1) rfl (list_var rfl rfl) (list_var rfl rfl)))))))

/-- `made = xs`, if `xs = made` -/
theorem swap {i j a : Nat} {made q : Term} (ha : Γ[a]? = some typeEntry) (hx : Γ[i]? = some (listEntry j)) (e : j + (i + 1) = a)
    (hb : Ok containers (typed Γ made (listOf (var a)))) (hq : Ok containers (typed Γ q (eq (listOf (var a)) (var i) made))) :
    Ok containers (typed Γ (down (eq (listOf (var a)) made (var i)) (atom .refl) q) (eq (listOf (var a)) made (var i))) := by
  have x := list_var hx e
  have start : Ok containers (typed Γ (atom .refl) (eq (listOf (var a)) (var i) (var i))) := .refl (.eqType (l := 0) (list_ok ha) x x) (.sameRuns x x .refl)
  exact Ok.cast (B := eq (listOf (var (a + 1))) (var 0) (var (i + 1))) (s := .prop 0) start hq hb
    (.eqType (l := 0) (list_ok ha) (list_var rfl rfl) (list_var hx (by omega)))
end

/-- The parameters of `append`, as its body sees them. In its proofs `Γ` is known, so that Lean can compute with it. -/
abbrev sizes : Ctx := [⟨.many, sizedOf (var 3) (var 1), none, false, false⟩, ⟨.many, sizedOf (var 2) (var 1), none, false, false⟩,
  ⟨.erased, base .int, none, false, false⟩, ⟨.erased, base .int, none, false, false⟩, typeEntry]

/-- By recursion on `xs`. The two sides of a sum are grouped differently in the arm for `Cons`, so this needs the rule for sums. -/
theorem lengths_ok : ∃ t, Ok containers (typed sizes t lengthsType) := by
  let self : Entry := ⟨.many, lengthsSelf, none, false, false⟩
  let outer : Ctx := self :: params sizes
  let nilEntry : Entry := ⟨.erased, isNil 3 (var 2), none, false, false⟩
  let consEntry : Entry := ⟨.erased, isCons 5 (var 4), none, false, false⟩
  let inner : Ctx := consEntry :: listEntry 4 :: elemEntry 3 :: outer
  have one {Δ : Ctx} : Ok containers (typed Δ (int 1) (base .int)) := .lit (l := .int 1)
  have size {Δ : Ctx} {a : Nat} {t : Term} (ha : Δ[a]? = some typeEntry) (h : Ok containers (typed Δ t (listOf (var a)))) := length_ok (type_var ha) h
  -- `Nil`
  have q := Ok.var (M := containers) (p := .erased) (Γ := nilEntry :: outer) (i := 0) (e := nilEntry) rfl rfl
  have ys : Ok containers (typed (nilEntry :: outer) (var 2) (listOf (var 4))) := list_var rfl rfl
  have none_ok : Ok containers (typed (nilEntry :: outer) (nil (var 4)) (listOf (var 4))) := nil_type (type_var rfl)
  have zero := addInts_ok (.lit (l := .int 0)) (size rfl ys)
  have nothing : Ok containers (typed (nilEntry :: outer) (atom .refl) (adds (var 4) (nil (var 4)) (var 2))) :=
    .refl (adds_ok rfl none_ok ys) (.sameTrans (.sameRuns (size rfl (joined_ok rfl none_ok ys)) (size rfl ys) (quick_equal 40 (by decide +kernel)))
      (.sameTrans (.sameSums (b := addInts (int 0) (lengthOf (var 4) (var 2))) (.inl rfl) (size rfl ys) zero (by decide +kernel))
        (.sameRuns zero (addInts_ok (size rfl none_ok) (size rfl ys)) (quick_equal 40 (by decide +kernel)))))
  have nilProof := Ok.cast (B := adds (var 5) (var 0) (var 3)) (s := .prop 0) nothing (swap (i := 3) (a := 4) rfl rfl rfl none_ok q) (list_var rfl rfl)
    (adds_ok rfl (list_var rfl rfl) (list_var rfl rfl))
  have armNil := Ok.lamsLam (M := containers) (p := .erased) (Γ := outer) (π := .erased) (A := isNil 3 (var 2)) (Ok.lamsBody (ε := .total) nilProof rfl) rfl
  -- `Cons`
  have q := Ok.var (M := containers) (p := .erased) (Γ := inner) (i := 0) (e := consEntry) rfl rfl
  have ys : Ok containers (typed inner (var 4) (listOf (var 6))) := list_var rfl rfl
  have rest : Ok containers (typed inner (var 1) (listOf (var 6))) := list_var rfl rfl
  have made : Ok containers (typed inner (consOf (var 6) (var 2) (var 1)) (listOf (var 6))) := cons_ok rfl (elem_var rfl rfl) rest
  have again := call (M := containers) (Γ := inner) (f := var 3) (T := lengthsSelf.shift 4) (B := adds (var 6) (var 1) (var 4)) (.var (p := .erased) (i := 3) (e := self) rfl rfl)
    (.argsErased (type_var rfl) (.next rest (.next ys (.argsErased
      (rest_smaller (a := 6) (i := 5) rfl (.var (p := .erased) (i := 0) (e := consEntry) rfl rfl) rest (list_var rfl rfl)) .argsDone)))) (adds_ok rfl rest ys)
  let L := lengthOf (var 6) (joined (var 6) (var 1) (var 4))
  have hL : Ok containers (typed inner L (base .int)) := size rfl (joined_ok rfl rest ys)
  have sum := addInts_ok (size rfl rest) (size rfl ys)
  have start : Ok containers (typed inner (atom .refl) (eq (base .int) (addInts (int 1) L) (addInts (int 1) L))) :=
    .refl (.eqType .base (addInts_ok one hL) (addInts_ok one hL)) (.sameRuns (addInts_ok one hL) (addInts_ok one hL) .refl)
  -- `1 + L` below one more variable, which is a number
  have below : Ok containers (typed (numberEntry :: inner) (addInts (int 1) (lengthOf (var 7) (joined (var 7) (var 2) (var 5)))) (base .int)) :=
    addInts_ok one (size rfl (joined_ok rfl (list_var rfl rfl) (list_var rfl rfl)))
  have next := Ok.cast (B := eq (base .int) (addInts (int 1) (lengthOf (var 7) (joined (var 7) (var 2) (var 5)))) (addInts (int 1) (var 0))) (s := .prop 0) start again sum
    (.eqType .base below (addInts_ok one (number_var rfl)))
  have grouped : Ok containers (.same inner (addInts (int 1) (addInts (lengthOf (var 6) (var 1)) (lengthOf (var 6) (var 4))))
      (addInts (addInts (int 1) (lengthOf (var 6) (var 1))) (lengthOf (var 6) (var 4))) (base .int)) :=
    .sameSums (.inl rfl) (addInts_ok one sum) (addInts_ok (addInts_ok one (size rfl rest)) (size rfl ys)) (by decide +kernel)
  have next := Ok.convSame next (Ok.sameInside (t := eq (base .int) (addInts (int 1) (lengthOf (var 7) (joined (var 7) (var 2) (var 5)))) (var 0)) (B := sort (.prop 0)) grouped
    (.eqType .base below (number_var rfl)))
  have next : Ok containers (typed inner _ (adds (var 6) (consOf (var 6) (var 2) (var 1)) (var 4))) := .conv next (quick_equal 40 (by decide +kernel)) (adds_ok rfl made ys)
  have consProof := Ok.cast (B := adds (var 7) (var 0) (var 5)) (s := .prop 0) next (swap (i := 5) (a := 6) rfl rfl rfl made q) (list_var rfl rfl)
    (adds_ok rfl (list_var rfl rfl) (list_var rfl rfl))
  have armCons := Ok.lamsLam (Ok.lamsLam (Ok.lamsLam (Ok.lamsBody (ε := .total) consProof rfl) rfl) (π := .many) rfl) (π := .many) rfl
  -- The function
  have nilType : Ok containers (.tele outer (pi .erased (isNil 3 (var 2)) (ret .total (adds (var 4) (var 3) (var 2)))) ((Level.type 0).above 0)) :=
    .telePiProof (.eqType (l := 0) (list_ok rfl) (list_var rfl rfl) (nil_type (type_var rfl))) (.teleRetProof (adds_ok rfl (list_var rfl rfl) (list_var rfl rfl)))
  have consType : Ok containers (.tele outer (pi .many (var 3) (pi .many (listOf (var 4)) (pi .erased (isCons 5 (var 4)) (ret .total (adds (var 6) (var 5) (var 4))))))
      ((((Level.type 0).above 0).above 0).above 0)) :=
    .telePi (l := 0) (type_var rfl) (.telePi (l := 0) (list_ok rfl) (.telePiProof (.eqType (l := 0) (list_ok rfl) (list_var (i := 4) rfl rfl)
      (cons_ok rfl (elem_var rfl rfl) (list_var rfl rfl))) (.teleRetProof (adds_ok rfl (list_var rfl rfl) (list_var rfl rfl)))))
  have result : Ok containers (typed outer (adds (var 3) (var 2) (var 1)) (sort (.prop 0))) := adds_ok rfl (list_var rfl rfl) (list_var rfl rfl)
  have arms := Ok.casesCase (d := 0) (ps := arg .erased (var 3) done) (v := some (var 2)) (c := 0) (C := BuiltinList.ctors[0]) (B := adds (var 3) (var 2) (var 1)) rfl
    nilType armNil (.casesCase (C := BuiltinList.ctors[1]) rfl consType armCons .casesDone)
  have use := Ok.matchTotal (D := BuiltinList) (B := adds (var 3) (var 2) (var 1)) rfl rfl (.var (p := .erased) (Γ := outer) (i := 2) (e := listEntry 0) rfl rfl)
    arms result (.runsTotal result)
  have type {Δ : Ctx} : Ok containers (.tele Δ lengthsType (.type 1)) :=
    .telePi .sort (.telePi (l := 0) (list_ok rfl) (.telePi (l := 0) (list_ok rfl) (.teleRetProof (l := 0) (adds_ok (a := 2) (xs := var 1) (ys := var 0) rfl (list_var rfl rfl) (list_var rfl rfl)))))
  have made := Ok.lam (M := containers) (p := .erased) (Γ := sizes) (T := addLast .many lengthsSelf lengthsType)
    (.telePi .sort (.telePi (l := 0) (list_ok rfl) (.telePi (l := 0) (list_ok rfl) (.telePi lengthsSelf_ok (.teleRetProof (adds_ok rfl (list_var rfl rfl) (list_var rfl rfl)))))))
    (.lamsLam (.lamsLam (.lamsLam (.lamsLam (.lamsBody use rfl) rfl) rfl) rfl) rfl)
  exact ⟨_, .fix (o := .parts) (measure := var 1) (A := listOf (var 2)) type (.pi (.pi (.pi .ret))) trivial (list_var (i := 1) rfl rfl) made⟩

/-! ## `append` -/

abbrev appendType : Term := pi .erased type0 (pi .erased (base .int) (pi .erased (base .int) (pi .many (sizedOf (var 2) (var 1)) (pi .many (sizedOf (var 3) (var 1))
  (ret .total (sizedOf (var 4) (addInts (var 3) (var 2))))))))

/-- The proof `q` says that the result has `m + n` elements. -/
def append (q : Term) : Term :=
  lam .erased type0 (lam .erased (base .int) (lam .erased (base .int) (lam .many (sizedOf (var 2) (var 1)) (lam .many (sizedOf (var 3) (var 1)) (body .total
    (down (sizedOf (var 4) (addInts (var 3) (var 2))) (joined (var 4) (up (listOf (var 4)) (var 1)) (up (listOf (var 4)) (var 0))) q))))))

theorem size_var {Γ : Ctx} {i : Nat} (h : Γ[i]? = some ⟨.erased, base .int, none, false, false⟩) : Ok containers (typed Γ (var i) (base .int)) := .var (p := .erased) h rfl

theorem sizedOf_ok {Γ : Ctx} {a : Nat} {n : Term} (ha : Γ[a]? = some typeEntry) (h : Ok containers (typed (listEntry a :: Γ) (n.shift 1) (base .int))) :
    Ok containers (typed Γ (sizedOf (var a) n) type0) :=
  .such (l := 0) (list_ok ha) (op_ok rfl (length_ok (type_var (i := a + 1) ha) (list_var rfl rfl)) h)

/-- **`append` has the type that says how long its result is**, for each type of the elements. -/
theorem append_accepted : ∃ q U, Ok containers (.term .runtime [] (append q) appendType .total U) := by
  let xs := up (listOf (var 4)) (var 1)
  let ys := up (listOf (var 4)) (var 0)
  have m : Ok containers (typed sizes (var 3) (base .int)) := size_var rfl
  have n : Ok containers (typed sizes (var 2) (base .int)) := size_var rfl
  have x := Ok.var (M := containers) (p := .erased) (Γ := sizes) (i := 1) rfl rfl
  have y := Ok.var (M := containers) (p := .erased) (Γ := sizes) (i := 0) rfl rfl
  have hx : Ok containers (typed sizes xs (listOf (var 4))) := .up x .subSuch (list_ok rfl)
  have hy : Ok containers (typed sizes ys (listOf (var 4))) := .up y .subSuch (list_ok rfl)
  have lx : Ok containers (typed sizes (lengthOf (var 4) xs) (base .int)) := length_ok (type_var rfl) hx
  have ly : Ok containers (typed sizes (lengthOf (var 4) ys) (base .int)) := length_ok (type_var rfl) hy
  -- What the types of `xs` and `ys` say
  have ex : Ok containers (typed sizes _ (eq (base .int) (lengthOf (var 4) xs) (var 3))) := .equalOfTest lx m
    (.conv (.passes (A := listOf (var 4)) (test := sameInt (lengthOf (var 5) (var 0)) (var 4)) x) (quick_equal 40 (by decide +kernel)) (.eqType .base (op_ok rfl lx m) (.lit (l := .bool true))))
  have ey : Ok containers (typed sizes _ (eq (base .int) (lengthOf (var 4) ys) (var 2))) := .equalOfTest ly n
    (.conv (.passes (A := listOf (var 4)) (test := sameInt (lengthOf (var 5) (var 0)) (var 3)) y) (quick_equal 40 (by decide +kernel)) (.eqType .base (op_ok rfl ly n) (.lit (l := .bool true))))
  -- `length (append xs ys)` is `length xs + length ys`, so `m + length ys`, so `m + n`.
  obtain ⟨_, all⟩ := lengths_ok
  have total := call (B := adds (var 4) xs ys) all (.argsErased (type_var rfl) (.next hx (.next hy .argsDone))) (adds_ok rfl hx hy)
  let xs' := up (listOf (var 5)) (var 2)
  let ys' := up (listOf (var 5)) (var 1)
  let more : Ctx := numberEntry :: sizes
  have hx' : Ok containers (typed more xs' (listOf (var 5))) := .up (.var (p := .erased) (i := 2) rfl rfl) .subSuch (list_ok rfl)
  have hy' : Ok containers (typed more ys' (listOf (var 5))) := .up (.var (p := .erased) (i := 1) rfl rfl) .subSuch (list_ok rfl)
  have both : Ok containers (typed more (lengthOf (var 5) (joined (var 5) xs' ys')) (base .int)) := length_ok (type_var rfl) (joined_ok rfl hx' hy')
  have total := Ok.cast (B := eq (base .int) (lengthOf (var 5) (joined (var 5) xs' ys')) (addInts (var 0) (lengthOf (var 5) ys'))) (s := .prop 0) total ex m
    (.eqType .base both (addInts_ok (number_var rfl) (length_ok (type_var rfl) hy')))
  have total := Ok.cast (B := eq (base .int) (lengthOf (var 5) (joined (var 5) xs' ys')) (addInts (var 4) (var 0))) (s := .prop 0) total ey n
    (.eqType .base both (addInts_ok (size_var rfl) (number_var rfl)))
  have passes := Ok.testOfEqual (length_ok (type_var rfl) (joined_ok rfl hx hy)) (addInts_ok m n) total
  have x := Ok.up (.var (M := containers) (p := .runtime) (Γ := sizes) (i := 1) rfl rfl) .subSuch (list_ok (a := 4) rfl)
  have y := Ok.up (.var (M := containers) (p := .runtime) (Γ := sizes) (i := 0) rfl rfl) .subSuch (list_ok (a := 4) rfl)
  obtain ⟨_, f⟩ := appendLists_ok (Γ := sizes)
  have list := Ok.app f (.argsErased (type_var (i := 4) rfl) (.argsTotal (π := .many) (by decide) x (.argsTotal (π := .many) (by decide) y .argsDone))) (.runsTotal (list_ok (a := 4) rfl))
  have size : Ok containers (typed sizes (sizedOf (var 4) (addInts (var 3) (var 2))) type0) := sizedOf_ok rfl (addInts_ok (size_var rfl) (size_var rfl))
  have result := Ok.down list (.such _ _ _) passes size
  have counts := counted_of_ok result rfl
  refine ⟨_, _, .lam (s := .type 1) (.telePi .sort (.telePi (l := 0) .base (.telePi (l := 0) .base (.telePi (l := 0) (sizedOf_ok rfl (size_var rfl))
    (.telePi (l := 0) (sizedOf_ok rfl (size_var rfl)) (.teleRet (l := 0) size))))))
    (.lamsLam (.lamsLam (.lamsLam (.lamsLam (.lamsLam (.lamsBody result rfl) rfl) rfl) ?_) ?_) ?_)⟩
  · exact (congrArg (Count.allows .erased) (counts 2)).trans rfl
  · exact (congrArg (Count.allows .erased) (counts 3)).trans rfl
  · exact (congrArg (Count.allows .erased) (counts 4)).trans rfl

/-- `t` has the type `T` and mentions no variables, so it can stand anywhere in a type. -/
def Fixed (t T : Term) : Prop := t.Closed ∧ ∀ Γ, Ok containers (typed Γ t T)

/-- **`append` never goes wrong**, whatever the type of the elements, the sizes and the lists are. -/
theorem append_never_wrong : ∃ q, ∀ {A m n xs ys : Term} {U V : Uses}, Fixed A type0 → Fixed m (base .int) → Fixed n (base .int) →
    Ok containers (.term .runtime [] xs (sizedOf A m) .total U) → Ok containers (.term .runtime [] ys (sizedOf A n) .total V) →
    ∀ k, (app (append q) (arg .erased A (arg .erased m (arg .erased n (arg .many xs (arg .many ys done)))))).run k ≠ .wrong := by
  obtain ⟨q, _, h⟩ := append_accepted
  refine ⟨q, fun {A m n xs ys U V} hA hm hn hx hy k => ?_⟩
  let _ : Decls := ⟨containers.data⟩
  have eA (k : Nat) := hA.1.shift_eq k
  have em (k : Nat) := hm.1.shift_eq k
  have en (k : Nat) := hn.1.shift_eq k
  have size : Ok containers (typed [] (sizedOf A (addInts m n)) type0) := by
    have x : Ok containers (typed [⟨.many, listOf A, none, false, false⟩] (var 0) (listOf (A.shift 1))) :=
      .var (p := .erased) (i := 0) (e := ⟨.many, listOf A, none, false, false⟩) rfl rfl
    refine .such (l := 0) (listType (hA.2 _)) (op_ok rfl (length_ok ?_ x) (addInts_ok ?_ ?_))
    · rw [eA]; exact hA.2 _
    · show Ok containers (typed _ (m.shift 1) _)
      rw [em]; exact hm.2 _
    · show Ok containers (typed _ (n.shift 1) _)
      rw [en]; exact hn.2 _
  -- The parameters that are left, after the type and the sizes are known
  let left : Term := pi .many (sizedOf (var 2) (var 1)) (pi .many (sizedOf (var 3) (var 1)) (ret .total (sizedOf (var 4) (addInts (var 3) (var 2)))))
  let last : Term := ret .total (sizedOf A (addInts m n))
  have sA (σ : Nat → Term) := hA.1.subst_eq σ
  have sm (σ : Nat → Term) := hm.1.subst_eq σ
  have sn (σ : Nat → Term) := hn.1.subst_eq σ
  have rA := eA 1
  have rm := em 1
  have rn := en 1
  simp only [shift] at rA rm rn
  have known : ((left.subst (liftSubst (liftSubst A.single))).subst (liftSubst m.single)).inst n = pi .many (sizedOf A m) (pi .many (sizedOf A n) last) := by
    simp [left, last, inst, subst, liftSubst, single, rename, shift, rA, rm, rn, sA, sm, lengthOf, listLength]
    exact ⟨rfl, rfl, rfl⟩
  have afterYs : last.inst ys = last := by
    simp [last, inst, subst, liftSubst, rename, shift, rA, rm, rn, sA, sm, sn, lengthOf, listLength]
    rfl
  have afterXs : (pi .many (sizedOf A n) last).inst xs = pi .many (sizedOf A n) last := by
    simp [last, inst, subst, liftSubst, rename, shift, rA, rm, rn, sA, sm, sn, lengthOf, listLength]
    exact ⟨rfl, rfl⟩
  have args := Ok.argsTotal (M := containers) (p := .runtime) (Γ := []) (π := .many) (T := pi .many (sizedOf A n) last) (B := sizedOf A (addInts m n)) (ε := .total) (by decide) hx
    (by rw [afterXs]; exact .argsTotal (π := .many) (by decide) hy (by rw [afterYs]; exact .argsDone))
  rw [← known] at args
  exact Live.never_wrong containers_good (.app h (.argsErased (hA.2 _) (.argsErased (hm.2 _) (.argsErased (hn.2 _) args))) (.runsTotal size)) k

/-! ## Examples -/

/-- The empty list and `three`: a list of lists -/
abbrev lists : Term := consOf numbers (nil (base .int)) (consOf numbers three (nil numbers))
abbrev appended (A m n xs ys : Term) : Term :=
  app (append (atom .refl)) (arg .erased A (arg .erased m (arg .erased n (arg .many (down (sizedOf A m) xs (atom .refl)) (arg .many (down (sizedOf A n) ys (atom .refl)) done)))))

-- Types and sizes for which `append_never_wrong` can be used
theorem fixed_int : Fixed (base .int) type0 := ⟨fun _ h => by simp [Free] at h, fun _ => .base⟩
theorem fixed_numbers : Fixed numbers type0 := ⟨fun _ h => by simp [Free] at h, fun _ => numbers_ok⟩
theorem fixed_size (n : Int) : Fixed (int n) (base .int) := ⟨fun _ h => by simp [Free] at h, fun _ => .lit (l := .int n)⟩

example : ∃ q, ∀ k, (app (append q) (arg .erased (base .int) (arg .erased (int 3) (arg .erased (int 3)
    (arg .many (down (sized (int 3)) three (atom .refl)) (arg .many (down (sized (int 3)) three (atom .refl)) done)))))).run k ≠ .wrong := by
  obtain ⟨q, h⟩ := append_never_wrong
  obtain ⟨_, hs⟩ := three_sized
  exact ⟨q, h fixed_int (fixed_size 3) (fixed_size 3) hs hs⟩

#guard (lengthOf (base .int) (up numbers (appended (base .int) (int 3) (int 3) three three))).shown = .value (.int 6)
#guard (lengthOf numbers (up (listOf numbers) (appended numbers (int 2) (int 2) lists lists))).shown = .value (.int 4)

-- The kernel knows that a list of `n + m` elements is a list of `m + n` elements, but not that it is one of `m`. Here `a` is unknown too.
abbrev unknownType : Ctx := [param (base .int), param (base .int), typeEntry]
#guard equalAt containers 40 unknownType (sizedOf (var 2) (addInts (var 0) (var 1))) (sizedOf (var 2) (addInts (var 1) (var 0))) type0
#guard !equalAt containers 40 unknownType (sizedOf (var 2) (addInts (var 0) (var 1))) (sizedOf (var 2) (var 0)) type0
-- The type of the elements still counts.
#guard !equalAt containers 40 unknownType (sizedOf (var 2) (var 0)) (sizedOf (base .int) (var 0)) type0

end Typekernel.Core.Sized
