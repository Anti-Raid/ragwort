import Typekernel.Check
import Typekernel.Containers

/-!
# Optional arguments, rest arguments, and several results

None of these needs a rule of its own:

* A `case-lambda` is a struct with one function for each number of arguments, and a call picks the field. An optional argument is a second
  clause that calls the first one with the default.
* A rest argument is one parameter that takes a list.
* `(values a b)` is a struct, and `let-values` reads its fields.

As with `Vector`, the runtime has its own representation for these, which the compiler has to keep equal to the definitions here.
-/

namespace Typekernel.Core

open Term

abbrev clausesOf (A B : Term) : Term := dataType 1 (arg .erased A (arg .erased B done))
abbrev valuesOf (A B : Term) : Term := dataType 2 (arg .erased A (arg .erased B done))

/-- `(case-> A B)`. More clauses are nested. Untyped code may call it if it may call each clause. -/
def Clauses : Data := { BuiltinPair with covariant := [] }

/-- The results of `(values a b)`. It does not claim to be safe: several results are no value that a variable can hold. -/
def Results : Data where
  ty := BuiltinPair.ty
  ctors := [⟨pi .erased type0 (pi .erased type0 (pi .many (var 1) (pi .many (var 1) (ret .total (valuesOf (var 3) (var 2)))))),
    [false, false, false, false]⟩]
  positive := [true, true]
  group := 2

def functions : Module := { data := fun | 0 => some BuiltinList | 1 => some Clauses | 2 => some Results | _ => none }

theorem functions_good : Accepted functions := by
  have no {P : Prop} : false = true → P := fun h => by cases h
  intro d D h
  match d with
  | 0 => cases h; exact builtinList_good rfl
  | 1 =>
    cases h
    refine ⟨fun i h => by simp [Clauses, BuiltinPair, Free] at h, fun h => no h, 0,
      .positive rfl (Nat.le_refl 0) (.positive rfl (Nat.le_refl 0) .done), fun C hC => ?_⟩
    simp only [Clauses, BuiltinPair, List.mem_cons, List.not_mem_nil, or_false] at hC
    subst hC
    exact ⟨fun i h => by simp [Free] at h, .positive rfl (.positive rfl (.fields (.recursive (by decide) (.var rfl)
      (.recursive (by decide) (.var rfl) (.done rfl)))))⟩
  | 2 =>
    cases h
    refine ⟨fun i h => by simp [Results, BuiltinPair, Free] at h, fun h => no h, 0,
      .positive rfl (Nat.le_refl 0) (.positive rfl (Nat.le_refl 0) .done), fun C hC => ?_⟩
    simp only [Results, List.mem_cons, List.not_mem_nil, or_false] at hC
    subst hC
    exact ⟨fun i h => by simp [Free] at h, .positive rfl (.positive rfl (.fields (.recursive (by decide) (.var rfl)
      (.recursive (by decide) (.var rfl) (.done rfl)))))⟩
  | n + 3 => cases h

/-! ## An optional argument -/

abbrev oneInt : Term := pi .many (base .int) (ret .total (base .int))
abbrev twoInts : Term := pi .many (base .int) (pi .many (base .int) (ret .total (base .int)))
abbrev plus (a b : Term) : Term := call2 (prim .add) a b

/-- `(define: (add-to [n Int] [m Int 10]) -> Int (+ n m))` -/
def addTo : Term :=
  app (atom (.ctor 1 0 [false, false, false, false])) (arg .erased oneInt (arg .erased twoInts
    (arg .many (lam .many (base .int) (body .total (plus (var 0) (int 10))))
      (arg .many (lam .many (base .int) (lam .many (base .int) (body .total (plus (var 1) (var 0))))) done))))

/-- `(+ (add-to 1) (add-to 1 2))`. The kernel sees which clause each call picks, and the call stays total. -/
def callsAddTo : Term := plus (call1 (field 2 addTo) (int 1)) (call2 (field 3 addTo) (int 1) (int 2))

#guard callsAddTo.shown = .value (.int 14)

section
variable {Γ : Ctx} {a b : Term} {U V : Uses}

theorem plus_ok {M : Module} {p : Place} (ha : Ok M (.term p Γ a (base .int) .total U)) (hb : Ok M (.term p Γ b (base .int) .total V)) :
    ∃ W, Ok M (.term p Γ (plus a b) (base .int) .total W) :=
  ⟨_, .app (T := Prim.ty .add) .prim (.argsTotal (π := .many) (by decide) ha (.argsTotal (π := .many) (by decide) hb .argsDone)) (.runsTotal (by types))⟩

theorem oneInt_ok {M : Module} : Ok M (.tele Γ oneInt (.type 0)) := .telePi (l := 0) .base (.teleRet .base)
theorem twoInts_ok {M : Module} : Ok M (.tele Γ twoInts (.type 0)) := .telePi (l := 0) .base (.telePi (l := 0) .base (.teleRet .base))
end

theorem addTo_accepted : ∃ U, Ok functions (.term .runtime [] addTo (clausesOf oneInt twoInts) .total U) := by
  let n : Entry := ⟨.many, base .int, none, false, false⟩
  have param (Γ : Ctx) (i : Nat) (h : Γ[i]? = some n) : Ok functions (.term .runtime Γ (var i) (base .int) .total (Uses.one i)) :=
    .var (p := .runtime) h rfl
  have first := Ok.app (T := Prim.ty .add) (B := base .int) .prim (.argsTotal (π := .many) (by decide) (param [n] 0 rfl)
    (.argsTotal (π := .many) (by decide) (.lit (l := .int 10)) .argsDone)) (.runsTotal (by types))
  have second := Ok.app (T := Prim.ty .add) (B := base .int) .prim (.argsTotal (π := .many) (by decide) (param [n, n] 1 rfl)
    (.argsTotal (π := .many) (by decide) (param [n, n] 0 rfl) .argsDone)) (.runsTotal (by types))
  have first := Ok.lam (T := oneInt) oneInt_ok (.lamsLam (.lamsBody (ε := .total) first rfl) rfl)
  have second := Ok.lam (T := twoInts) twoInts_ok (.lamsLam (.lamsLam (.lamsBody (ε := .total) second rfl) rfl) rfl)
  exact ⟨_, .app (.ctor (M := functions) (d := 1) (c := 0) (D := Clauses) rfl rfl) (.argsErased (.tele oneInt_ok) (.argsErased (.tele twoInts_ok)
    (.argsTotal (π := .many) (by decide) first (.argsTotal (π := .many) (by decide) second .argsDone)))) (.runsTotal (by types))⟩

theorem callsAddTo_accepted : ∃ U, Ok functions (.term .runtime [] callsAddTo (base .int) .total U) := by
  obtain ⟨_, h⟩ := addTo_accepted
  have first := Ok.field (D := Clauses) (i := 2) (A := oneInt) rfl rfl h rfl .here (fun h => by cases h) rfl (by types)
  have second := Ok.field (D := Clauses) (i := 3) (A := twoInts) rfl rfl h rfl (.later .here) (fun h => by cases h) rfl (by types)
  have one := Ok.app first (.argsTotal (π := .many) (by decide) (.lit (l := .int 1)) .argsDone) (.runsTotal (by types))
  have two := Ok.app second (.argsTotal (π := .many) (by decide) (.lit (l := .int 1))
    (.argsTotal (π := .many) (by decide) (.lit (l := .int 2)) .argsDone)) (.runsTotal (by types))
  exact plus_ok one two

theorem callsAddTo_never_wrong (n : Nat) : callsAddTo.run n ≠ .wrong := by
  obtain ⟨_, h⟩ := callsAddTo_accepted
  exact Live.never_wrong functions_good h n

/-- Untyped code may get a `(case-> (-> Any) (-> Any Any))`. -/
theorem anyClauses_safe {Γ : Ctx} :
    Ok functions (.anySafe Γ (clausesOf (ret .prog (base .any)) (pi .many (base .any) (ret .prog (base .any))))) :=
  .safeData (D := Clauses) rfl rfl (.safeArgsArg (.safeRet .safeBase) (fun h => by cases h)
    (.safeArgsArg (.safePi (.safeRet .safeBase)) (fun h => by cases h) .safeArgsDone))

/-- If one clause is typed, it may not. -/
theorem typedClause_refused {Γ : Ctx} : ¬ Ok functions (.anySafe Γ (clausesOf (ret .prog (base .any)) oneInt)) := by
  intro h
  obtain ⟨_, steps, form⟩ := safe_form h
  obtain ⟨_, rfl, inner⟩ := data_steps steps
  obtain ⟨_, _, rfl, _, inner⟩ := Steps.node_inv rfl inner
  obtain ⟨_, _, rfl, hA, _⟩ := Steps.node_inv rfl inner
  cases form with
  | data _ forms =>
    cases forms with
    | arg _ _ _ forms =>
      cases forms with
      | arg steps form =>
        obtain ⟨_, _, rfl, hA, _⟩ := (hA.trans steps).bind_inv
        cases hA.atom_inv
        cases form

/-! ## A rest argument -/

/-- `(define: (first-of [n Int] . [more Int]) -> Int n)` -/
def firstOf : Term := lam .many (base .int) (lam .many (listOf (base .int)) (body .total (var 1)))

/-- `(first-of 1 2 3)`: the elaborator puts `2` and `3` into a list. -/
def callsFirstOf : Term :=
  call2 firstOf (int 1) (consOf (base .int) (int 2) (consOf (base .int) (int 3) (nil (base .int))))

#guard callsFirstOf.shown = .value (.int 1)

theorem callsFirstOf_accepted : ∃ U, Ok functions (.term .runtime [] callsFirstOf (base .int) .total U) := by
  let n : Entry := ⟨.many, base .int, none, false, false⟩
  let more : Entry := ⟨.many, listOf (base .int), none, false, false⟩
  have ints {Γ : Ctx} : Ok functions (.term .erased Γ (listOf (base .int)) type0 .total Uses.none) :=
    .app (.data (M := functions) (d := 0) (D := BuiltinList) rfl) (.argsErased .base .argsDone) (.runsTotal (by types))
  have none := Ok.app (M := functions) (p := .runtime) (Γ := []) (B := listOf (base .int)) (.ctor (d := 0) (c := 0) (D := BuiltinList) rfl rfl)
    (.argsErased .base .argsDone) (.runsTotal (by types))
  have add (k : Int) {rest : Term} {U : Uses} (h : Ok functions (.term .runtime [] rest (listOf (base .int)) .total U)) :=
    Ok.app (M := functions) (p := .runtime) (Γ := []) (B := listOf (base .int)) (.ctor (d := 0) (c := 1) (D := BuiltinList) rfl rfl)
      (.argsErased .base (.argsTotal (π := .many) (by decide) (.lit (l := .int k)) (.argsTotal (π := .many) (by decide) h .argsDone))) (.runsTotal (by types))
  have fn := Ok.lam (M := functions) (p := .runtime) (Γ := []) (T := pi .many (base .int) (pi .many (listOf (base .int)) (ret .total (base .int))))
    (s := .type 0) (.telePi (l := 0) .base (.telePi (l := 0) ints (.teleRet .base)))
    (.lamsLam (.lamsLam (.lamsBody (.var (Γ := [more, n]) (i := 1) (e := n) rfl rfl) rfl) rfl) rfl)
  exact ⟨_, .app fn (.argsTotal (π := .many) (by decide) (.lit (l := .int 1)) (.argsTotal (π := .many) (by decide) (add 2 (add 3 none)) .argsDone))
    (.runsTotal (by types))⟩

theorem callsFirstOf_never_wrong (n : Nat) : callsFirstOf.run n ≠ .wrong := by
  obtain ⟨_, h⟩ := callsFirstOf_accepted
  exact Live.never_wrong functions_good h n

/-! ## Several results -/

/-- `(values 7 2)` -/
def sevenTwo : Term :=
  app (atom (.ctor 2 0 [false, false, false, false])) (arg .erased (base .int) (arg .erased (base .int) (arg .many (int 7) (arg .many (int 2) done))))

/-- `(let-values ([(q r) (values 7 2)]) (+ q r))` -/
def sumOfResults : Term := letIn .many (valuesOf (base .int) (base .int)) sevenTwo (plus (field 2 (var 0)) (field 3 (var 0)))

#guard sumOfResults.shown = .value (.int 9)

theorem sumOfResults_accepted : ∃ U, Ok functions (.term .runtime [] sumOfResults (base .int) .total U) := by
  let results : Entry := ⟨.many, valuesOf (base .int) (base .int), some sevenTwo, false, false⟩
  have type : Ok functions (.term .erased [] (valuesOf (base .int) (base .int)) type0 .total Uses.none) :=
    .app (.data (M := functions) (d := 2) (D := Results) rfl) (.argsErased .base (.argsErased .base .argsDone)) (.runsTotal (by types))
  have made := Ok.app (M := functions) (p := .runtime) (Γ := []) (B := valuesOf (base .int) (base .int))
    (.ctor (d := 2) (c := 0) (D := Results) rfl rfl)
    (.argsErased .base (.argsErased .base (.argsTotal (π := .many) (by decide) (.lit (l := .int 7))
      (.argsTotal (π := .many) (by decide) (.lit (l := .int 2)) .argsDone)))) (.runsTotal (by types))
  have x := Ok.var (M := functions) (p := .runtime) (Γ := [results]) (i := 0) (e := results) rfl rfl
  have q := Ok.field (D := Results) (i := 2) (A := base .int) rfl rfl x rfl .here (fun h => by cases h) rfl (by types)
  have r := Ok.field (D := Results) (i := 3) (A := base .int) rfl rfl x rfl (.later .here) (fun h => by cases h) rfl (by types)
  have sum := Ok.app (T := Prim.ty .add) (B := base .int) .prim (.argsTotal (π := .many) (by decide) q
    (.argsTotal (π := .many) (by decide) r .argsDone)) (.runsTotal (by types))
  exact ⟨_, .letTotal (l := 0) (B := base .int) (by decide) type made sum rfl⟩

theorem sumOfResults_never_wrong (n : Nat) : sumOfResults.run n ≠ .wrong := by
  obtain ⟨_, h⟩ := sumOfResults_accepted
  exact Live.never_wrong functions_good h n

end Typekernel.Core
