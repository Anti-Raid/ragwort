import Typekernel.Check
import Typekernel.Examples

/-!
# Clean-up steps

`dynamic-wind` runs an `after` thunk when its body ends. The runtime does that itself, but a program can say the same: the thunk is an ordinary
typed function, and it runs at one more place. So it needs no rule. Here are the two ways in which a body can end without an effect, with a
value and with an error. A handler that ends the body calls the thunks from a list.
-/

namespace Typekernel.Core

open Term

abbrev callThunk (f : Term) : Term := node (.app .prog) f done

/-- `(All (a) (-> (-> a) (-> Void) a))` -/
abbrev withAfterType : Term := pi .erased type0 (pi .many (ret .prog (var 0)) (pi .many (ret .prog (base .void)) (ret .prog (var 2))))

/-- `(define (with-after body after) (let ([result (guard (e (#t (after) (raise e))) (body))]) (after) result))` -/
def withAfter : Term :=
  lam .erased type0 (lam .many (ret .prog (var 0)) (lam .many (ret .prog (base .void)) (body .prog
    (letRun .many false (var 2)
      (guard (callThunk (var 1)) (letRun .many false (base .void) (callThunk (var 1))
        (up (var 4) (node (.app .prog) (prim .raise) (arg .many (var 1) done)))))
      (letRun .many false (base .void) (callThunk (var 1)) (var 1))))))

/-- It is accepted once, for every type of result. -/
theorem withAfter_accepted (M : Module) : ∃ U, Ok M (.term .runtime [] withAfter withAfterType .total U) := by
  let A : Entry := ⟨.erased, type0, none, false, false⟩
  let work : Entry := ⟨.many, ret .prog (var 0), none, false, false⟩
  let after : Entry := ⟨.many, ret .prog (base .void), none, false, false⟩
  let e : Entry := ⟨.many, base .any, none, false, false⟩
  let ended : Entry := ⟨.many, base .void, none, false, false⟩
  let result : Entry := ⟨.many, var 2, none, false, false⟩
  have type (Γ : Ctx) (i : Nat) (h : Γ[i]? = some A) : Ok M (.term .erased Γ (var i) type0 .total Uses.none) := .var (p := .erased) h rfl
  have void {Γ : Ctx} : Ok M (.runs Γ (base .void) .prog) := .runsProg (l := 0) .base
  have clean (Γ : Ctx) (i : Nat) (h : Γ[i]? = some after) : Ok M (.term .runtime Γ (callThunk (var i)) (base .void) .prog _) :=
    .app (δ := .total) (T := ret .prog (base .void)) (.var (p := .runtime) h rfl) .argsDone void
  have run := Ok.app (M := M) (p := .runtime) (Γ := [after, work, A]) (f := var 1) (T := ret .prog (var 2)) (B := var 2) (δ := .total)
    (.var (i := 1) (e := work) rfl rfl) .argsDone (.runsProg (l := 0) (type _ 2 rfl))
  have again := Ok.app (M := M) (p := .runtime) (Γ := [ended, e, after, work, A]) (T := Prim.ty .raise) (B := base .never) (δ := .total) .prim
    (.argsTotal (π := .many) (by decide) (.var (i := 1) (e := e) rfl rfl) .argsDone) (.runsProg (l := 0) .base)
  have again := Ok.up again (.subNever (A := var 4)) (type _ 4 rfl)
  have failed := Ok.letProg (π := .many) (l := 0) (B := var 3) (by decide) .base (clean [e, after, work, A] 1 rfl) again rfl
    (.runsProg (l := 0) (type _ 3 rfl))
  have guarded := Ok.guard (B := var 2) run failed (.runsProg (l := 0) (type _ 2 rfl))
  have finish := Ok.letProg (π := .many) (l := 0) (B := var 3) (by decide) .base (clean [result, after, work, A] 1 rfl)
    (.var (p := .runtime) (Γ := [ended, result, after, work, A]) (i := 1) (e := result) rfl rfl) rfl (.runsProg (l := 0) (type _ 3 rfl))
  have all := Ok.letProg (π := .many) (l := 0) (B := var 2) (by decide) (type _ 2 rfl) guarded finish rfl (.runsProg (l := 0) (type _ 2 rfl))
  have work_ok : Ok M (.term .erased [A] (ret .prog (var 0)) type0 .total Uses.none) := .tele (.teleRet (l := 0) (type _ 0 rfl))
  have after_ok {Γ : Ctx} : Ok M (.term .erased Γ (ret .prog (base .void)) type0 .total Uses.none) := .tele (.teleRet (l := 0) .base)
  exact ⟨_, .lam (.telePi .sort (.telePi work_ok (.telePi after_ok (.teleRet (l := 0) (type _ 2 rfl)))))
    (.lamsLam (.lamsLam (.lamsLam (.lamsBody all rfl) rfl) rfl) rfl)⟩

/-- `(let ([b (box 0)]) (guard (e (#t (unbox b))) (with-after body (lambda () (set-box! b 1))) (unbox b)))`: 1 if the thunk ran. -/
def cleaned (work : Term) : Term :=
  let read (i : Nat) := node (.app .prog) (prim .unbox) (arg .erased (base .int) (arg .many (var i) done))
  letRun .many false intBox (newBox 0) (guard
    (letRun .many false (base .int) (node (.app .prog) withAfter (arg .erased (base .int) (arg .many (body .prog work)
      (arg .many (body .prog (node (.app .prog) (prim .setBox) (arg .erased (base .int) (arg .many (var 0) (arg .many (int 1) done))))) done))))
      (read 1))
    (read 1))

#guard (cleaned (int 5)).shown = .value (.int 1)
#guard (cleaned (node (.app .prog) (prim .raise) (arg .many (int 5) done))).shown = .value (.int 1)

end Typekernel.Core
