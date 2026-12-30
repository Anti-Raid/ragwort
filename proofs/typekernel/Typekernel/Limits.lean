import Typekernel.Modules

/-!
# What evaluation in types can and cannot do

A closed total term always has a result (`closed_ends`). A term with variables need not have one: a variable can stand for a proof of something
false, and then a term can run in a circle (`loop_accepted`, `loop_circle`). So no proof can show that comparing two types always ends, and the
kernel needs its limit.

The usual rule that `f` is the same as `(lambda (x) (f x))` cannot be added either, since a test of a function sees the difference (`eta_differs`).
-/

namespace Typekernel.Core

open Term

/-! ## Closed terms -/

/-- **A closed total term of a basic type evaluates to a literal of that type.** -/
theorem closed_ends {M : Module} (hM : Accepted M) {b : Base} (hb : b ≠ .any) {p : Place} {t : Term} {U : Uses} (h : Ok M (.term p [] t (base b) .total U)) :
    ∃ l, b.holds l = true ∧ Steps t (lit l) := by
  let _ : Decls := ⟨M.data⟩
  have ht := Live.member (facts_of_accepted hM fun _ _ h => h) h (.nil var) (P := Live.baseMeaning b) ⟨0, .base b⟩
  rw [subst_var] at ht
  exact (baseMem_iff hb).mp ht

/-- **A closed total term of a data type evaluates to a constructor.** -/
theorem closed_data_ends {M : Module} (hM : Accepted M) {d : Nat} {ps : Term} (hps : IsArgs ps) {p : Place} {t : Term} {U : Uses}
    (h : Ok M (.term p [] t (dataType d ps) .total U)) : ∃ c cells as, Steps t (app (atom (.ctor d c cells)) as) := by
  let _ : Decls := ⟨M.data⟩
  have facts := facts_of_accepted hM fun _ _ h => h
  obtain ⟨P, ⟨l, hP⟩⟩ := Live.typed facts h (.nil var)
  have ht := Live.member facts h (.nil var) ⟨l, hP⟩
  obtain ⟨_, _, _, _, _, mem, _⟩ := Live.data_parts (hps.subst _) hP
  obtain ⟨c, C, _, _, _, _, steps, _⟩ := (mem _).mp ht
  rw [subst_var] at steps
  exact ⟨c, _, _, steps⟩

/-! ## A circle -/

abbrev intToInt : Term := pi .many (base .int) (ret .total (base .int))

/-- A proof that `Int` is a type of functions. There is none, but a function can ask for one. -/
abbrev wrongProof : Entry := ⟨.erased, eq type0 (base .int) intToInt, none, false, false⟩

/-- The same equation from right to left. -/
abbrev wrongBack : Term := down (eq type0 intToInt (base .int)) (atom .refl) (var 0)

/-- `(lambda ([x Int]) (x x))`, where `x` is taken for a function. -/
abbrev callSelf : Term := lam .many (base .int) (body .total (app (down intToInt (var 0) (var 1)) (arg .many (var 0) done)))
abbrev asNumber : Term := down (base .int) callSelf wrongBack
abbrev loop : Term := app callSelf (arg .many asNumber done)

theorem loop_accepted {M : Module} : Ok M (.term .erased [wrongProof] loop (base .int) .total Uses.none) := by
  let x : Entry := ⟨.many, base .int, none, false, false⟩
  have type {Γ : Ctx} : Ok M (.term .erased Γ intToInt type0 .total Uses.none) := .tele (.telePi (l := 0) .base (.teleRet .base))
  have same {Γ : Ctx} {a b : Term} (ha : Ok M (.term .erased Γ a type0 .total Uses.none)) (hb : Ok M (.term .erased Γ b type0 .total Uses.none)) :
      Ok M (.term .erased Γ (eq type0 a b) (sort (.prop 1)) .total Uses.none) := .eqType .sort ha hb
  have back := Ok.cast (M := M) (p := .erased) (Γ := [wrongProof]) (B := eq type0 (var 0) (base .int)) (A := type0) (a := base .int) (b := intToInt)
    (.refl (same .base .base) (.sameRuns .base .base .refl)) (.var (p := .erased) (i := 0) (e := wrongProof) rfl rfl) type
    (same (.var (p := .erased) (i := 0) (e := ⟨.many, type0, none, false, false⟩) rfl rfl) .base)
  have asFunction := Ok.cast (M := M) (p := .erased) (Γ := [x, wrongProof]) (B := var 0) (A := type0) (a := base .int) (b := intToInt)
    (.var (i := 0) (e := x) rfl rfl) (.var (p := .erased) (i := 1) (e := wrongProof) rfl rfl) type
    (.var (p := .erased) (i := 0) (e := ⟨.many, type0, none, false, false⟩) rfl rfl)
  have call := Ok.app (B := base .int) asFunction (.argsTotal (π := .many) (by decide) (.var (i := 0) (e := x) rfl rfl) .argsDone) (.runsTotal .base)
  have fn := Ok.lam (M := M) (p := .erased) (Γ := [wrongProof]) (T := intToInt) (.telePi (l := 0) .base (.teleRet (l := 0) .base))
    (.lamsLam (.lamsBody call rfl) rfl)
  have number := Ok.cast (B := var 0) (A := type0) (a := intToInt) (b := base .int) fn back .base
    (.var (p := .erased) (i := 0) (e := ⟨.many, type0, none, false, false⟩) rfl rfl)
  exact .app fn (.argsTotal (π := .many) (by decide) number .argsDone) (.runsTotal .base)

/-- After three rounds of evaluation, `loop` is itself again. -/
theorem loop_circle : ∃ u v, Par loop u ∧ Par u v ∧ Par v loop ∧ u ≠ loop :=
  ⟨app (body .total (app (down intToInt asNumber (var 0)) (arg .many asNumber done))) done, app (down intToInt asNumber (var 0)) (arg .many asNumber done),
    .param (.refl _) (.refl _) (.refl _), .body (.refl _),
    -- The function is `asNumber`, seen as a function, and that is `callSelf`.
    .node (.down (.down (.refl _))) (.refl _), by decide⟩

/-! ## A function and a function that only calls it -/

abbrev isTrue (t : Term) : Term := app (prim .truthy) (arg .erased (base .any) (arg .many t done))

/-- `(if (lambda (x) (f x)) ...)` takes the first branch, while `(if f ...)` does not evaluate for an unknown `f`. -/
theorem eta_differs : Steps (isTrue (lam .many (base .int) (body .total (app (var 1) (arg .many (var 0) done))))) yes ∧ ¬ Join (isTrue (var 0)) yes := by
  refine ⟨.one (.typedTest (s := .function) rfl rfl), fun ⟨c, h1, h2⟩ => ?_⟩
  have stuck : ∀ {t y : Term}, Steps t y → t = isTrue (var 0) → y = isTrue (var 0) := by
    intro t y h
    induction h with
    | refl => exact id
    | head step _ ih =>
      intro e
      subst e
      refine ih ?_
      cases step with
      | node hf has =>
        cases hf
        cases has with
        | node hA has => cases hA; cases has with | node hx hd => cases hx; cases hd; rfl
      | typedTest h => cases h
  rw [h2.atom_inv, ] at h1
  have := stuck h1 rfl
  cases this

end Typekernel.Core
