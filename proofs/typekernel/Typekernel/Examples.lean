import Typekernel.NeverWrong

/-!
# Examples

Programs that the machine runs, and a program that the rules accept.
-/

namespace Typekernel

open Term

/-! ## Runs -/

/-- What a finished run shows. -/
inductive Shown where
  | value (l : Lit)
  | other
  | error (message : String)
  | wrong
  | unfinished
  deriving DecidableEq, Repr

def Outcome.show : Outcome → Shown
  | .next _ => .unfinished
  | .done (.lit l) => .value l
  | .done _ => .other
  | .raised (.lit (.string message)) => .error message
  | .raised _ => .error ""
  | .wrong => .wrong

def Term.shown (t : Term) : Shown := (t.run 1000).show

abbrev int (n : Int) : Term := lit (.int n)
abbrev call1 (f a : Term) : Term := app f (arg .many a done)
abbrev call2 (f a b : Term) : Term := app f (arg .many a (arg .many b done))
/-- An `if` for the machine, which does not look at the proofs of the branches. -/
abbrev when (b t u : Term) : Term := ite b hole t hole u

-- All three false values take the second branch, and nothing else does.
#guard (when no (int 1) (int 2)).shown = .value (.int 2)
#guard (when (lit .nil) (int 1) (int 2)).shown = .value (.int 2)
#guard (when (lit .none) (int 1) (int 2)).shown = .value (.int 2)
#guard (when (int 0) (int 1) (int 2)).shown = .value (.int 1)
#guard (when (lit .void) (int 1) (int 2)).shown = .value (.int 1)
-- `#nil` and `#none` are different values.
#guard (call1 (prim .isNone) (lit .none)).shown = .value (.bool true)
#guard (call1 (prim .isNone) (lit .nil)).shown = .value (.bool false)

#guard (call2 (prim .add) (int 2) (int 3)).shown = .value (.int 5)
#guard (call2 (prim .add) (int (2 ^ 62 - 1)) (int 1)).shown = .error "overflow"
#guard (call2 (prim .add) (int 1) (lit (.string "a"))).shown = .wrong
-- The same mistake in a call of an untyped value is an ordinary error.
#guard (node .appAny (prim .add) (arg .many (int 1) (arg .many (lit (.string "a")) done))).shown = .error "wrong arguments"
-- Reading an erased argument is wrong.
#guard (app (lam .erased hole (body .total (var 0))) (arg .erased hole done)).shown = .wrong

/-- `(letrec ((sum (lambda (n total) (if (< n 1) total (sum (+ n -1) (+ total n)))))) (sum 5 0))` -/
def sumTo5 : Term :=
  letRec hole
    (lam .many hole (lam .many hole (body .prog
      (when (call2 (prim .less) (var 1) (int 1)) (var 1)
        -- Each branch is below the binder of its proof.
        (call2 (var 3) (call2 (prim .add) (var 2) (int (-1))) (call2 (prim .add) (var 1) (var 2)))))))
    (call2 (var 0) (int 5) (int 0))
#guard sumTo5.shown = .value (.int 15)
#guard (letRec hole (var 0) (var 0)).shown = .error "variable used before its definition"

/-- Runs `t` with a new effect as variable 0. -/
abbrev withEffect (t : Term) : Term :=
  letRun .many false hole (app (prim .makeEffect) (arg .erased hole (arg .erased hole done))) t

-- The handler answers with the request plus 10, and the body adds 1.
#guard (withEffect (node .handle (call2 (prim .add) (perform (var 0) (int 5)) (int 1))
  (arm .once (var 0) hole hole (call1 (var 0) (call2 (prim .add) (var 1) (int 10))) done))).shown = .value (.int 16)
-- An arm that drops `k` ends the body early.
#guard (withEffect (node .handle (call2 (prim .add) (perform (var 0) (int 5)) (int 1))
  (arm .once (var 0) hole hole (var 1) done))).shown = .value (.int 5)
-- A second use of `k` is an error, and not a wrong value.
#guard (withEffect (node .handle (perform (var 0) (int 5))
  (arm .many (var 0) hole hole (call2 (prim .add) (call1 (var 0) (int 1)) (call1 (var 0) (int 2))) done))).shown
  = .error "continuation used"
#guard (withEffect (perform (var 0) (int 5))).shown = .error "unhandled effect"
#guard (guard (call1 (prim .raise) (int 7)) (call2 (prim .add) (var 0) (int 1))).shown = .value (.int 8)
#guard (call2 (prim .add) (app (prim .callcc) (arg .erased hole
  (arg .many (lam .many hole (body .prog (call2 (prim .add) (int 100) (call1 (var 0) (int 1))))) done))) (int 1)).shown
  = .value (.int 2)

-- `call/cc` takes any procedure, not only one that the program wrote.
#guard (guard (app (prim .callcc) (arg .erased hole (arg .many (prim .raise) done))) (int 3)).shown = .value (.int 3)

/-! ### Data -/

abbrev call0 (f : Term) : Term := app f done

/-- `(enum: Shape (Square [side Int]) Empty)` -/
abbrev square (side : Term) : Term := call1 (atom (.ctor 0 0 [false])) side
abbrev empty : Term := call0 (atom (.ctor 0 1 []))
/-- `(match shape [(Shape:Square side) (+ side side)] [Shape:Empty 0])`. The proof of an arm is variable 0. -/
def areaOf (shape : Term) : Term :=
  mat 0 shape (case (lam .many (base .int) (lam .erased hole (body .total (call2 (prim .add) (var 1) (var 1)))))
    (case (lam .erased hole (body .total (int 0))) done))
#guard (areaOf (square (int 4))).shown = .value (.int 8)
#guard (areaOf empty).shown = .value (.int 0)
#guard (field 0 (square (int 4))).shown = .value (.int 4)
#guard (call1 (atom (.isData 0)) empty).shown = .value (.bool true)
#guard (call1 (atom (.isData 1)) empty).shown = .value (.bool false)
#guard (call1 (atom (.isData 0)) (int 1)).shown = .value (.bool false)

/-- `(let ((c (Counter 1))) (set! c.count (+ c.count 5)) c.count)`, for a struct with one mutable field. -/
def count : Term :=
  letRun .many false hole (call1 (atom (.ctor 1 0 [true])) (int 1))
    (letRun .many false hole (node (.setField 0) (var 0) (call2 (prim .add) (field 0 (var 0)) (int 5))) (field 0 (var 1)))
#guard count.shown = .value (.int 6)
-- An immutable field cannot be written.
#guard (node (.setField 0) (square (int 1)) (int 2)).shown = .wrong
-- A constructor with a parameter: `(Some Int 7)`, where the parameter is erased.
#guard (field 1 (app (atom (.ctor 2 0 [false, false])) (arg .erased hole (arg .many (int 7) done)))).shown = .value (.int 7)

/-! ## A program that the rules accept -/

/-- The test `(int? x)` for the innermost variable. -/
abbrev isIntX : Term := call1 (prim .isInt) (var 0)
abbrev P : Term := eq (base .bool) isIntX yes
abbrev Q : Term := eq (base .bool) isIntX no

/-- `(define: (inc [x Any]) -> Int (if (int? x) (+ x 1) 0))`. In the first branch, `x` is variable 1 and the proof is variable 0. -/
def inc : Term :=
  lam .many (base .any) (body .total (ite isIntX P (call2 (prim .add) (down (base .int) (var 1) (var 0)) (int 1)) Q (int 0)))

#guard (call1 inc (int 4)).shown = .value (.int 5)
#guard (call1 inc (lit (.string "a"))).shown = .value (.int 0)
#guard (call1 inc (lit .none)).shown = .value (.int 0)

/-- A call of a primitive with one argument, whose type no other type mentions. -/
theorem isInt_accepted {M : Module} {p : Place} {Γ : Ctx} {x : Term} {U : Uses} (h : Ok M (.term p Γ x (base .any) .total U)) :
    Ok M (.term p Γ (call1 (prim .isInt) x) (base .bool) .total (Uses.none.plus ((U.times .many).plus Uses.none))) :=
  .app .prim (.argsTotal (by decide) h .argsDone) .runsTotal

theorem inc_accepted (M : Module) : ∃ U, Ok M (.term .runtime [] inc (pi .many (base .any) (ret .total (base .int))) .total U) := by
  let x : Entry := ⟨.many, base .any, none, false, false⟩
  let proof : Entry := ⟨.erased, P, none, false, false⟩
  have isInt : Ok M (.term .erased [proof, x] (var 0) (eq (base .bool) (call1 (prim .isInt) (var 1)) yes) .total Uses.none) :=
    .var (p := .erased) (e := proof) rfl rfl
  have narrowed := Ok.down (p := .runtime) (.var (Γ := [proof, x]) (i := 1) (e := x) rfl rfl) (.anyInt _) isInt
  have sum := Ok.app (f := prim .add) (T := Prim.ty .add) (B := base .int) (ε := .total) .prim (.argsTotal (π := .many) (by decide) narrowed (.argsTotal (π := .many) (by decide) (.lit (l := .int 1)) .argsDone)) .runsTotal
  have test := isInt_accepted (M := M) (p := .runtime) (.var (Γ := [x]) (i := 0) (e := x) rfl rfl)
  have branches := Ok.iteTotal (B := base .int) test rfl rfl sum rfl (.lit (l := .int 0)) rfl .runsTotal
  exact ⟨_, .lam (s := .type 0) (.telePi (l := 0) .base (.teleRet .base)) (.lamsLam (.lamsBody branches rfl) rfl)⟩

/-- `(inc "a")`. The argument counts as an `Any`, so `inc` has to test it. -/
def incText : Term := call1 inc (up (base .any) (lit (.string "a")))

theorem incText_accepted (M : Module) : ∃ U, Ok M (.term .runtime [] incText (base .int) .total U) := by
  obtain ⟨_, h⟩ := inc_accepted M
  have text : Ok M (.term .runtime [] (up (base .any) (lit (.string "a"))) (base .any) .total _) :=
    .up (.lit (l := .string "a")) (.subAny .base .safeBase) .base
  exact ⟨_, .app h (.argsTotal (π := .many) (by decide) text .argsDone) .runsTotal⟩

/-- The proof about all programs covers this one, for any number of steps. -/
theorem incText_never_wrong (n : Nat) : incText.run n ≠ .wrong := by
  obtain ⟨_, h⟩ := incText_accepted {}
  exact never_wrong_plain (fun _ => rfl) (fun _ => rfl) h (by decide) n

/-! ### The enum `Shape` -/

abbrev shape : Term := dataType 0 done

def Shape : Data where
  ty := ret .total type0
  ctors := [⟨pi .many (base .int) (ret .total shape), [false]⟩, ⟨ret .total shape, []⟩]
  safe := true

def shapes : Module := { data := fun | 0 => some Shape | _ => none }

/-- The arm for `Square` gets the side, and a proof that the value is the square with this side. -/
example : armType .total (pi .many (base .int) (ret .total shape)) (some (var 0)) (base .int) (call0 (atom (.ctor 0 0 [false]))) =
    pi .many (base .int) (pi .erased (eq shape (var 1) (square (var 0))) (ret .total (base .int))) := rfl

/-- In types, `(area (Square 4))` is `(+ 4 4)`, with the arm still to be called. -/
example (M : Module) (arms arm : Term) (h : arms.nthCase 0 = some arm) : Equal M [] (mat 0 (square (int 4)) arms)
    (app arm (arg .many (int 4) (arg .erased (proof (atom .refl)) done))) := .caseOf (.arg .done) h

theorem shape_ok {p : Place} {Γ : Ctx} : p = .erased → Ok shapes (.term p Γ shape type0 .total Uses.none) := by
  rintro rfl
  exact .app (.data (M := shapes) (d := 0) (D := Shape) rfl) .argsDone .runsTotal

theorem shapes_good : shapes.Good := by
  refine ⟨?_, fun c d h => by cases h⟩
  intro d D h
  match d with
  | 0 =>
    cases h
    refine ⟨⟨.type 1, .tele (.teleRet .sort)⟩, ?_⟩
    intro C hC
    simp only [Shape, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl
    · exact .fields (.field .base (Nat.le_refl 0) (.absent trivial) (fun _ => .safeBase) (.done rfl))
    · exact .fields (.done rfl)
  | n + 1 => cases h

/-- `(define: (area [s Shape]) -> Int (match s ...))`. Each arm names its proof. -/
def area : Term :=
  lam .many shape (body .total (mat 0 (var 0)
    (case (lam .many (base .int) (lam .erased (eq shape (var 1) (square (var 0))) (body .total (call2 (prim .add) (var 1) (var 1)))))
      (case (lam .erased (eq shape (var 0) empty) (body .total (int 0))) done))))

theorem area_accepted : ∃ U, Ok shapes (.term .runtime [] area (pi .many shape (ret .total (base .int))) .total U) := by
  let s : Entry := ⟨.many, shape, none, false, false⟩
  let side : Entry := ⟨.many, base .int, none, false, false⟩
  let proof : Entry := ⟨.erased, eq shape (var 1) (square (var 0)), none, false, false⟩
  have var1 : Ok shapes (.term .runtime [proof, side, s] (var 1) (base .int) .total (Uses.one 1)) :=
    .var (p := .runtime) (i := 1) (e := side) rfl rfl
  have sum := Ok.app (f := prim .add) (T := Prim.ty .add) (B := base .int) (ε := .total) .prim
    (.argsTotal (π := .many) (by decide) var1 (.argsTotal (π := .many) (by decide) var1 .argsDone)) .runsTotal
  have armSquare := Ok.lamsLam (Ok.lamsLam (Ok.lamsBody (ε := .total) sum rfl) rfl) (π := .many) rfl
  have armEmpty := Ok.lamsLam (M := shapes) (p := .runtime) (Γ := [s]) (π := .erased) (A := eq shape (var 0) empty)
    (Ok.lamsBody (ε := .total) (.lit (l := .int 0)) rfl) rfl
  have arms := Ok.casesCase (d := 0) (params := done) (v := some (var 0)) (c := 0) (C := ⟨pi .many (base .int) (ret .total shape), [false]⟩)
    (B := base .int) rfl armSquare (.casesCase (C := ⟨ret .total shape, []⟩) rfl armEmpty .casesDone)
  have area := Ok.matchTotal (D := Shape) rfl rfl (.var (p := .runtime) (Γ := [s]) (i := 0) (e := s) rfl rfl) arms .runsTotal
  exact ⟨_, .lam (s := .type 0) (.telePi (l := 0) (shape_ok rfl) (.teleRet .base)) (.lamsLam (.lamsBody area rfl) rfl)⟩

end Typekernel
