import Typekernel.Check
import Typekernel.Examples

/-!
# Answers whose type depends on the request

`(define: Ask (make-effect [r Bool] (if r Int String)))`: the request `#t` gets an `Int`, and `#f` gets a `String`. The handler learns from a test
of the request which one it has to give.
-/

namespace Typekernel.Core

open Term

/-- `(lambda ([r Bool]) (if r Int String))` -/
def intOrString : Term :=
  lam .many (base .bool) (body .total (ite (var 0) (eq (base .bool) (var 0) yes) (base .int) (eq (base .bool) (var 0) no) (base .string)))

section
variable {M : Module} {Γ : Ctx}

theorem intOrString_ok : Ok M (.term .erased Γ intOrString (pi .many (base .bool) (ret .total type0)) .total Uses.none) := by
  let r : Entry := ⟨.many, base .bool, none, false, false⟩
  have pick := Ok.iteTotal (M := M) (p := .erased) (Γ := r :: Γ) (b := var 0) (t := base .int) (u := base .string) (B := type0) (ε := .total) (U := Uses.none) (V := Uses.none) (W := Uses.none)
    (.var (p := .erased) (i := 0) (e := r) rfl rfl) rfl rfl .base rfl .base rfl (.runsTotal (by types))
  exact .lam (.telePi (l := 0) .base (.teleRet .sort)) (.lamsLam (.lamsBody pick rfl) rfl)

/-- The type of the answer to `r`. -/
theorem answer_type {r : Term} (hr : Ok M (.term .erased Γ r (base .bool) .total Uses.none)) :
    Ok M (.term .erased Γ (answerTo intOrString r) type0 .total Uses.none) :=
  .app intOrString_ok (.argsTotal (π := .many) (by decide) hr .argsDone) (.runsTotal (by types))

theorem answer_yes : Equal Γ (answerTo intOrString yes) (base .int) := .trans .param (.trans .body (.iteTrue rfl rfl))
theorem answer_no : Equal Γ (answerTo intOrString no) (base .string) := .trans .param (.trans .body (.iteFalse rfl rfl))
end

abbrev askEither : Term := effect (base .bool) intOrString

/-- `(k x)`, where `x` is cast to the type of the answer to the request `r`. -/
abbrev giveAnswer (x back : Term) : Term :=
  node (.app .prog) (up (pi .many (answerTo intOrString (var 2)) (ret .prog (base .int))) (var 1)) (arg .many (down (answerTo intOrString (var 2)) x back) done)

/-- The proof that the test gives, from right to left. -/
abbrev flipped (b : Bool) : Term := down (eq (base .bool) (lit (.bool b)) (var 2)) (atom .refl) (var 0)

/-- `(handle (+ (perform Ask #t) 1) ((Ask r k) (if r (k 5) (k "five"))))` -/
def asked : Term :=
  letRun .many false askEither (node (.app .prog) (prim .makeEffect) (arg .erased (base .bool) (arg .erased intOrString done)))
    (node .handle (node (.app .prog) (prim .add) (arg .many (perform (var 0) yes) (arg .many (int 1) done)))
      (arm .many (var 0) (base .bool) (resumption (answerTo intOrString (var 0)) (base .int))
        (ite (var 1) (eq (base .bool) (var 1) yes) (giveAnswer (int 5) (flipped true))
          (eq (base .bool) (var 1) no) (giveAnswer (lit (.string "five")) (flipped false))) done))

#guard asked.shown = .value (.int 6)

theorem asked_accepted {M : Module} : ∃ U, Ok M (.term .runtime [] asked (base .int) .prog U) := by
  let ask : Entry := ⟨.many, askEither, none, false, false⟩
  let r : Entry := ⟨.many, base .bool, none, false, false⟩
  let k : Entry := ⟨.many, resumption (answerTo intOrString (var 0)) (base .int), none, false, false⟩
  have int {Γ : Ctx} : Ok M (.runs Γ (base .int) .prog) := .runsProg (l := 0) .base
  have type {Γ : Ctx} : Ok M (.term .erased Γ askEither type0 .total Uses.none) := .effect .base intOrString_ok
  have made := Ok.app (M := M) (p := .runtime) (Γ := []) (T := Prim.ty .makeEffect) (B := askEither) (δ := .total) .prim
    (.argsErased (A := type0) .base (.argsErased intOrString_ok .argsDone)) (.runsProg (l := 0) type)
  have question := Ok.performFor (M := M) (p := .runtime) (Γ := [ask]) (a := yes) (F := intOrString) (.var (i := 0) (e := ask) rfl rfl) (.lit (l := .bool true))
    (.runsProg (l := 0) (answer_type (.lit (l := .bool true))))
  have work := Ok.app (M := M) (p := .runtime) (Γ := [ask]) (T := Prim.ty .add) (B := base .int) (δ := .total) .prim
    (.argsProg (π := .many) (T := pi .many (base .int) (ret .total (base .int))) (by decide) (.conv question answer_yes .base)
      (.argsTotal (π := .many) (by decide) (.lit (l := .int 1)) .argsDone)) int
  -- In a branch, the test tells the type of the answer.
  have give (b : Bool) (A x : Term) (hx : Ok M (.term .runtime [⟨.erased, eq (base .bool) (var 1) (lit (.bool b)), none, false, false⟩, k, r, ask] x A .total Uses.none))
      (hA : ∀ Γ, Equal Γ (answerTo intOrString (lit (.bool b))) A) :
      Ok M (.term .runtime [⟨.erased, eq (base .bool) (var 1) (lit (.bool b)), none, false, false⟩, k, r, ask] (giveAnswer x (flipped b)) (base .int) .prog
        ((Uses.one 1).plus ((Uses.none.times .many).plus Uses.none))) := by
    let test : Entry := ⟨.erased, eq (base .bool) (var 1) (lit (.bool b)), none, false, false⟩
    have hr : Ok M (.term .erased [test, k, r, ask] (var 2) (base .bool) .total Uses.none) := .var (p := .erased) (i := 2) (e := r) rfl rfl
    have hb : Ok M (.term .erased [test, k, r, ask] (lit (.bool b)) (base .bool) .total Uses.none) := .lit (l := .bool b)
    have back := Ok.cast (p := .erased) (B := eq (base .bool) (var 0) (var 3)) (A := base .bool) (a := var 2) (b := lit (.bool b))
      (.refl (.eqType (l := 0) .base hr hr) (.sameRuns (by types) (by types) .refl)) (.var (p := .erased) (Γ := [test, k, r, ask]) (i := 0) (e := test) rfl rfl) (by types) (by types)
    have answer := Ok.cast (B := answerTo intOrString (var 0)) (a := lit (.bool b)) (b := var 2) (.conv hx (hA _).symm (answer_type hb)) back hr (answer_type (by types))
    have fn := Ok.up (M := M) (.var (p := .runtime) (Γ := [test, k, r, ask]) (i := 1) (e := k) rfl rfl) .subResumption (s := .type 0)
      (.tele (.telePi (l := 0) (answer_type hr) (.teleRet .base)))
    exact .app (T := pi .many (answerTo intOrString (var 2)) (ret .prog (base .int))) fn (.argsTotal (π := .many) (by decide) answer .argsDone) int
  have both := Ok.iteTotal (M := M) (p := .runtime) (Γ := [k, r, ask]) (b := var 1) (B := base .int) (ε := .prog) (.var (i := 1) (e := r) rfl rfl) rfl rfl
    (give true (base .int) (Term.lit (.int 5)) (.lit (l := .int 5)) fun _ => answer_yes) rfl
    (give false (base .string) (Term.lit (.string "five")) (.lit (l := .string "five")) fun _ => answer_no) rfl int
  have handled := Ok.handle work (.armsArm (l := 0) (B := base .int) (.var (i := 0) (e := ask) rfl rfl) .refl rfl
    (.resumption (answer_type (.var (p := .erased) (i := 0) (e := r) rfl rfl)) .base) both (by simp [Count.allows]) .armsDone) int
  exact ⟨_, .letProg (π := .many) (l := 0) (B := base .int) (by decide) type made handled (by simp [Count.allows]) int⟩

theorem asked_never_wrong (n : Nat) : asked.run n ≠ .wrong := by
  obtain ⟨_, h⟩ := asked_accepted (M := {})
  exact Live.never_wrong (.of_none fun _ => rfl) h n

end Typekernel.Core
