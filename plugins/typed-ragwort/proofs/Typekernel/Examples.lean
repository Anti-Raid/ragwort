import Typekernel.Check
import Typekernel.Untyped
import Typekernel.Attacks
import Typekernel.Safety

/-!
# Examples

Programs that the machine runs, and a program that the rules accept.
-/

namespace Typekernel.Core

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

def _root_.Typekernel.Outcome.show : Outcome → Shown
  | .next _ => .unfinished
  | .done (.lit l) => .value l
  | .done _ => .other
  | .raised (.lit (.string message)) => .error message
  | .raised _ => .error ""
  | .wrong => .wrong

def _root_.Typekernel.Term.shown (t : Term) : Shown := (t.run 1000).show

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
#guard (call1 (prim (.is .none)) (lit .none)).shown = .value (.bool true)
#guard (call1 (prim (.is .none)) (lit .nil)).shown = .value (.bool false)

#guard (call2 (prim .add) (int 2) (int 3)).shown = .value (.int 5)
#guard (call2 (prim .add) (int (2 ^ 62 - 1)) (int 1)).shown = .error "overflow"
#guard (call2 (prim .add) (int 1) (lit (.string "a"))).shown = .wrong
-- The same mistake in a call of an untyped value is an ordinary error.
#guard (node .appAny (prim .add) (arg .many (int 1) (arg .many (lit (.string "a")) done))).shown = .error "wrong arguments"
-- Writing to an address that does not exist is wrong, as reading it is. No accepted program does that.
#guard State.step { control := .value (.lit .void), frames := [.assign 0], heap := [.hole] } matches .next _
#guard State.step { control := .value (.lit .void), frames := [.assign 1], heap := [.hole] } matches .wrong
#guard State.step { control := .value (.lit .void), frames := [.recIn 0 [] hole], heap := [] } matches .wrong
#guard State.step { control := .value (.lit .void), frames := [.store 0 (.data 0 0 [.cell 3])], heap := [] } matches .wrong
#guard State.callPrim { control := .value .hole, heap := [] } true .setBox [.hole, .box 0, .lit .void] matches .wrong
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
abbrev isIntX : Term := call1 (prim (.is .int)) (var 0)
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
    Ok M (.term p Γ (call1 (prim (.is .int)) x) (base .bool) .total (Uses.none.plus ((U.times .many).plus Uses.none))) :=
  .app .prim (.argsTotal (by decide) h .argsDone) (.runsTotal (by types))

theorem inc_accepted (M : Module) : ∃ U, Ok M (.term .runtime [] inc (pi .many (base .any) (ret .total (base .int))) .total U) := by
  let x : Entry := ⟨.many, base .any, none, false, false⟩
  let proof : Entry := ⟨.erased, P, none, false, false⟩
  have isInt : Ok M (.term .erased [proof, x] (var 0) (eq (base .bool) (call1 (prim (.is .int)) (var 1)) yes) .total Uses.none) :=
    .var (p := .erased) (e := proof) rfl rfl
  have narrowed := Ok.down (p := .runtime) (.var (Γ := [proof, x]) (i := 1) (e := x) rfl rfl) (.anyBase _ (by decide)) isInt (by types)
  have sum := Ok.app (f := prim .add) (T := Prim.ty .add) (B := base .int) (ε := .total) .prim (.argsTotal (π := .many) (by decide) narrowed (.argsTotal (π := .many) (by decide) (.lit (l := .int 1)) .argsDone)) (.runsTotal (by types))
  have test := isInt_accepted (M := M) (p := .runtime) (.var (Γ := [x]) (i := 0) (e := x) rfl rfl)
  have branches := Ok.iteTotal (B := base .int) test rfl rfl sum rfl (.lit (l := .int 0)) rfl (.runsTotal (by types))
  exact ⟨_, .lam (s := .type 0) (.telePi (l := 0) .base (.teleRet .base)) (.lamsLam (.lamsBody branches rfl) rfl)⟩

/-- `(inc "a")`. The argument counts as an `Any`, so `inc` has to test it. -/
def incText : Term := call1 inc (up (base .any) (lit (.string "a")))

theorem incText_accepted (M : Module) : ∃ U, Ok M (.term .runtime [] incText (base .int) .total U) := by
  obtain ⟨_, h⟩ := inc_accepted M
  have text : Ok M (.term .runtime [] (up (base .any) (lit (.string "a"))) (base .any) .total _) :=
    .up (.lit (l := .string "a")) (.subAny .base .safeBase) .base
  exact ⟨_, .app h (.argsTotal (π := .many) (by decide) text .argsDone) (.runsTotal (by types))⟩

/-- The proof about all programs covers this one, for any number of steps. -/
theorem incText_never_wrong (n : Nat) : incText.run n ≠ .wrong := by
  obtain ⟨_, h⟩ := incText_accepted {}
  exact Live.never_wrong (.of_none fun _ => rfl) h n

/-! ### A function that calls itself -/

/-- `(< n 1)` for a variable `n` -/
abbrev isLast (n : Nat) : Term := call2 (prim .less) (var n) (int 1)

/-- `(lambda ([n Int]) (if (< n 1) 0 (countdown (+ n -1))))`, where `countdown` is the variable outside the function. -/
def countdownFn : Term :=
  lam .many (base .int) (body .prog (ite (isLast 0) (eq (base .bool) (isLast 0) yes) (int 0) (eq (base .bool) (isLast 0) no)
    (node (.app .prog) (var 2) (arg .many (call2 (prim .add) (var 1) (int (-1))) done))))

abbrev countdownType : Term := pi .many (base .int) (ret .prog (base .int))

/-- `(letrec ((countdown ...)) (countdown 5))` -/
def countdown : Term := letRec countdownType countdownFn (node (.app .prog) (var 0) (arg .many (int 5) done))

#guard countdown.shown = .value (.int 0)

theorem int_call {M : Module} {p : Place} {Γ : Ctx} {f : Prim} {a b : Term} {B : Base} {U V : Uses}
    (hf : f.ty = pi .many (base .int) (pi .many (base .int) (ret .total (base B)))) (ha : Ok M (.term p Γ a (base .int) .total U))
    (hb : Ok M (.term p Γ b (base .int) .total V)) : ∃ W, Ok M (.term p Γ (call2 (prim f) a b) (base B) .total W) := by
  have h := Ok.prim (M := M) (p := p) (Γ := Γ) (f := f)
  rw [hf] at h
  exact ⟨_, .app h (.argsTotal (π := .many) (by decide) ha (.argsTotal (π := .many) (by decide) hb .argsDone)) (.runsTotal (by types))⟩

theorem countdown_accepted (M : Module) : ∃ U, Ok M (.term .runtime [] countdown (base .int) .prog U) := by
  let loop : Entry := ⟨.many, countdownType, none, true, false⟩
  let n : Entry := ⟨.many, base .int, none, false, false⟩
  let proof : Entry := ⟨.erased, eq (base .bool) (isLast 0) no, none, false, false⟩
  have int {Γ : Ctx} : Ok M (.runs Γ (base .int) .prog) := .runsProg (l := 0) .base
  have type {Γ : Ctx} : Ok M (.term .erased Γ countdownType type0 .total Uses.none) :=
    .tele (.telePi (l := 0) (s := .type 0) .base (.teleRet .base))
  have test := Ok.app (M := M) (p := .runtime) (Γ := [n, loop]) (f := prim .less) (T := Prim.ty .less) (B := base .bool) .prim
    (.argsTotal (π := .many) (by decide) (.var (i := 0) (e := n) rfl rfl) (.argsTotal (π := .many) (by decide) (.lit (l := .int 1)) .argsDone))
    (.runsTotal (by types))
  have less := Ok.app (M := M) (p := .runtime) (Γ := [proof, n, loop]) (f := prim .add) (T := Prim.ty .add) (B := base .int) .prim
    (.argsTotal (π := .many) (by decide) (.var (i := 1) (e := n) rfl rfl)
      (.argsTotal (π := .many) (by decide) (.lit (l := .int (-1))) .argsDone))
    (.runsTotal (by types))
  have again := Ok.app (M := M) (p := .runtime) (Γ := [proof, n, loop]) (f := var 2) (T := countdownType) (B := base .int)
    (.late (i := 2) (e := loop) rfl rfl) (.argsTotal (π := .many) (by decide) less .argsDone) int
  have branches := Ok.iteTotal (B := base .int) test rfl rfl (.asProg (.lit (l := .int 0)) int) rfl again rfl int
  have fn := Ok.lam (M := M) (p := .runtime) (Γ := [loop]) (T := countdownType) (s := .type 0)
    (.telePi (l := 0) .base (.teleRet .base)) (.lamsLam (.lamsBody branches rfl) rfl)
  have call := Ok.app (M := M) (p := .runtime) (Γ := [loop]) (f := var 0) (T := countdownType) (B := base .int)
    (.late (i := 0) (e := loop) rfl rfl) (.argsTotal (π := .many) (by decide) (.lit (l := .int 5)) .argsDone) int
  exact ⟨_, .letRec (l := 0) (A := countdownType) (B := base .int) type fn call int⟩

theorem countdown_never_wrong (n : Nat) : countdown.run n ≠ .wrong := by
  obtain ⟨_, h⟩ := countdown_accepted {}
  exact Live.never_wrong (.of_none fun _ => rfl) h n

/-! ### An assigned variable -/

/-- `(let ((x 1)) (begin (set! x (+ x 1)) x))` -/
def assignX : Term :=
  letRun .many true (base .int) (int 1)
    (letRun .many false (base .void) (node .assign (var 0) (letRun .many false (base .int) (var 0) (call2 (prim .add) (var 0) (int 1))))
      (var 1))

#guard assignX.shown = .value (.int 2)

theorem assignX_accepted (M : Module) : ∃ U, Ok M (.term .runtime [] assignX (base .int) .prog U) := by
  let x : Entry := ⟨.many, base .int, none, true, false⟩
  let old : Entry := ⟨.many, base .int, none, false, false⟩
  let unit : Entry := ⟨.many, base .void, none, false, false⟩
  have int {Γ : Ctx} : Ok M (.runs Γ (base .int) .prog) := .runsProg (l := 0) .base
  have sum := Ok.app (M := M) (p := .runtime) (Γ := [old, x]) (f := prim .add) (T := Prim.ty .add) (B := base .int) .prim
    (.argsTotal (π := .many) (by decide) (.var (i := 0) (e := old) rfl rfl)
      (.argsTotal (π := .many) (by decide) (.lit (l := .int 1)) .argsDone))
    (.runsTotal (by types))
  have value := Ok.letProg (π := .many) (l := 0) (B := base .int) (by decide) .base (.late (i := 0) (e := x) rfl rfl) sum rfl int
  have set := Ok.assign (M := M) (p := .runtime) (Γ := [x]) (i := 0) (e := x) rfl rfl value
  have read := Ok.late (M := M) (p := .runtime) (Γ := [unit, x]) (i := 1) (e := x) rfl rfl
  have both := Ok.letProg (π := .many) (l := 0) (B := base .int) (by decide) .base set read rfl int
  exact ⟨_, .letAssigned (l := 0) (B := base .int) .base (.lit (l := .int 1)) both int⟩

theorem assignX_never_wrong (n : Nat) : assignX.run n ≠ .wrong := by
  obtain ⟨_, h⟩ := assignX_accepted {}
  exact Live.never_wrong (.of_none fun _ => rfl) h n

/-! ### Telling boxes apart -/

abbrev intBox : Term := boxOf (base .int)
abbrev newBox (n : Int) : Term := node (.app .prog) (prim .box) (arg .erased (base .int) (arg .many (int n) done))
abbrev sameBox (a b : Term) : Term := app (prim .sameBox) (arg .erased (base .int) (arg .many a (arg .many b done)))

/-- `(let ((a (box 1)) (b (box 1))) (eq? a b))`, or with `a` twice -/
def twoBoxes (second : Nat) : Term :=
  letRun .many false intBox (newBox 1) (letRun .many false intBox (newBox 1) (sameBox (var 1) (var second)))

-- Two boxes with the same content are different boxes.
#guard (twoBoxes 0).shown = .value (.bool false)
#guard (twoBoxes 1).shown = .value (.bool true)

/-- Types can tell boxes apart as well. -/
example : Equal [] (sameBox (address 0) (address 1)) no := .prim (.sameBox _ 0 1)

theorem intBox_type {M : Module} {Γ : Ctx} : Ok M (.term .erased Γ intBox type0 .total Uses.none) := .boxOf (l := 0) .base

/-- `(lambda ([a (Box Int)] [b (Box Int)]) (eq? a b))` is total. -/
theorem sameBoxFn_accepted (M : Module) : ∃ U, Ok M (.term .runtime []
    (lam .many intBox (lam .many intBox (body .total (sameBox (var 1) (var 0)))))
    (pi .many intBox (pi .many intBox (ret .total (base .bool)))) .total U) := by
  let box : Entry := ⟨.many, intBox, none, false, false⟩
  have test := Ok.app (M := M) (p := .runtime) (Γ := [box, box]) (T := Prim.ty .sameBox) (B := base .bool) .prim
    (.argsErased (A := type0) .base (.argsTotal (π := .many) (by decide) (.var (i := 1) (e := box) rfl rfl)
      (.argsTotal (π := .many) (by decide) (.var (i := 0) (e := box) rfl rfl) .argsDone))) (.runsTotal (by types))
  exact ⟨_, .lam (s := .type 0) (.telePi (l := 0) intBox_type (.telePi (l := 0) intBox_type (.teleRet .base)))
    (.lamsLam (.lamsLam (.lamsBody test rfl) rfl) rfl)⟩

theorem twoBoxes_accepted (M : Module) : ∃ U, Ok M (.term .runtime [] (twoBoxes 0) (base .bool) .prog U) := by
  let box : Entry := ⟨.many, intBox, none, false, false⟩
  have new {Γ : Ctx} := Ok.app (M := M) (p := .runtime) (Γ := Γ) (T := Prim.ty .box) (B := intBox) .prim
    (.argsErased (A := type0) .base (.argsTotal (π := .many) (by decide) (.lit (l := .int 1)) .argsDone)) (.runsProg (l := 0) intBox_type)
  have bool {Γ : Ctx} : Ok M (.runs Γ (base .bool) .prog) := .runsProg (l := 0) .base
  have test := Ok.app (M := M) (p := .runtime) (Γ := [box, box]) (T := Prim.ty .sameBox) (B := base .bool) .prim
    (.argsErased (A := type0) .base (.argsTotal (π := .many) (by decide) (.var (i := 1) (e := box) rfl rfl)
      (.argsTotal (π := .many) (by decide) (.var (i := 0) (e := box) rfl rfl) .argsDone))) (.runsTotal (by types))
  have inner := Ok.letProg (π := .many) (l := 0) (B := base .bool) (by decide) intBox_type new test rfl bool
  exact ⟨_, .letProg (π := .many) (l := 0) (B := base .bool) (by decide) intBox_type new inner rfl bool⟩

theorem twoBoxes_never_wrong (n : Nat) : (twoBoxes 0).run n ≠ .wrong := by
  obtain ⟨_, h⟩ := twoBoxes_accepted {}
  exact Live.never_wrong (.of_none fun _ => rfl) h n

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
example (arms arm : Term) (h : arms.nthCase 0 = some arm) : Equal [] (mat 0 (square (int 4)) arms)
    (app arm (arg .many (int 4) (arg .erased (proof (atom .refl)) done))) := .caseOf (.arg .done) h

theorem shape_ok {p : Place} {Γ : Ctx} : p = .erased → Ok shapes (.term p Γ shape type0 .total Uses.none) := by
  rintro rfl
  exact .app (.data (M := shapes) (d := 0) (D := Shape) rfl) .argsDone (.runsTotal (by types))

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
    (.argsTotal (π := .many) (by decide) var1 (.argsTotal (π := .many) (by decide) var1 .argsDone)) (.runsTotal (by types))
  have armSquare := Ok.lamsLam (Ok.lamsLam (Ok.lamsBody (ε := .total) sum rfl) rfl) (π := .many) rfl
  have armEmpty := Ok.lamsLam (M := shapes) (p := .runtime) (Γ := [s]) (π := .erased) (A := eq shape (var 0) empty)
    (Ok.lamsBody (ε := .total) (.lit (l := .int 0)) rfl) rfl
  have arms := Ok.casesCase (d := 0) (ps := done) (v := some (var 0)) (c := 0) (C := ⟨pi .many (base .int) (ret .total shape), [false]⟩)
    (B := base .int) rfl (by types) armSquare (.casesCase (C := ⟨ret .total shape, []⟩) rfl (by types) armEmpty .casesDone)
  have area := Ok.matchTotal (D := Shape) rfl rfl (.var (p := .runtime) (Γ := [s]) (i := 0) (e := s) rfl rfl) arms (s := .type 0) .base (.runsTotal (by types))
  exact ⟨_, .lam (s := .type 0) (.telePi (l := 0) (shape_ok rfl) (.teleRet .base)) (.lamsLam (.lamsBody area rfl) rfl)⟩

theorem shapes_good : Accepted shapes := by
  intro d D h
  match d with
  | 0 =>
    cases h
    refine ⟨fun i h => by simp [Shape, Free] at h, (fun h => by cases h), 0, .done, ?_⟩
    intro C hC
    simp only [Shape, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl
    · exact ⟨fun i h => by simp [Free] at h, .fields (.field .base (Nat.le_refl 0) (fun _ => .safeBase) (.done rfl))⟩
    · exact ⟨fun i h => by simp [Free] at h, .fields (.done rfl)⟩
  | n + 1 => cases h

theorem square_ok {p : Place} {Γ : Ctx} (n : Int) : ∃ U, Ok shapes (.term p Γ (square (int n)) shape .total U) :=
  ⟨_, .app (.ctor (M := shapes) (d := 0) (D := Shape) (c := 0) rfl rfl) (.argsTotal (π := .many) (by decide) (.lit (l := .int n)) .argsDone)
    (.runsTotal (by types))⟩

/-- `(area (Square 4))` -/
theorem area_never_wrong (n : Nat) : (app area (arg .many (square (int 4)) done)).run n ≠ .wrong := by
  obtain ⟨_, h⟩ := area_accepted
  obtain ⟨_, hs⟩ := square_ok (p := .runtime) (Γ := []) 4
  exact Live.never_wrong shapes_good (.app h (.argsTotal (π := .many) (by decide) hs .argsDone) (.runsTotal (by types))) n

#guard (app area (arg .many (square (int 4)) done)).shown = .value (.int 8)

/-- `(lambda ([x Any]) (if (Shape? x) (match x ...) 0))`. The test turns the `Any` into a `Shape`. -/
def areaAny : Term :=
  let test := app (atom (.isData 0)) (arg .many (var 0) done)
  lam .many (base .any) (body .prog (ite test (eq (base .bool) test yes)
    (letRun .many false shape (down shape (var 1) (var 0))
      (mat 0 (var 0) (case (lam .many (base .int) (lam .erased (eq (base .bool) yes yes) (body .total (var 1))))
        (case (lam .erased (eq (base .bool) yes yes) (body .total (int 0))) done))))
    (eq (base .bool) test no) (int 0)))

#guard (app areaAny (arg .many (square (int 4)) done)).shown = .value (.int 4)
#guard (app areaAny (arg .many (int 7) done)).shown = .value (.int 0)

theorem areaAny_accepted : ∃ U, Ok shapes (.term .runtime [] areaAny (pi .many (base .any) (ret .prog (base .int))) .total U) := by
  let x : Entry := ⟨.many, base .any, none, false, false⟩
  let passed : Entry := ⟨.erased, eq (base .bool) (app (atom (.isData 0)) (arg .many (var 0) done)) yes, none, false, false⟩
  let s : Entry := ⟨.many, shape, none, false, false⟩
  let side : Entry := ⟨.many, base .int, none, false, false⟩
  let nothing : Entry := ⟨.erased, eq (base .bool) yes yes, none, false, false⟩
  have run {Γ : Ctx} : Ok shapes (.runs Γ (base .int) .prog) := .runsProg (l := 0) .base
  have test := Ok.app (M := shapes) (p := .runtime) (Γ := [x]) (B := base .bool) (.isData (d := 0) (D := Shape) rfl)
    (.argsTotal (π := .many) (by decide) (.var (i := 0) (e := x) rfl rfl) .argsDone) (.runsTotal (by types))
  have narrow := Ok.downData (M := shapes) (p := .runtime) (Γ := [passed, x]) (x := var 1) (q := var 0) (d := 0) (D := Shape) rfl rfl
    (.var (i := 1) (e := x) rfl rfl) (.var (p := .erased) (i := 0) (e := passed) rfl rfl) (.runsProg (l := 0) (shape_ok rfl))
  have armSquare := Ok.lamsLam (Ok.lamsLam (Ok.lamsBody (ε := .total)
    (.var (M := shapes) (p := .runtime) (Γ := [nothing, side, s, passed, x]) (i := 1) (e := side) rfl rfl) rfl) rfl) (π := .many) rfl
  have armEmpty := Ok.lamsLam (M := shapes) (p := .runtime) (Γ := [s, passed, x]) (π := .erased) (A := eq (base .bool) yes yes)
    (Ok.lamsBody (ε := .total) (.lit (l := .int 0)) rfl) rfl
  have arms := Ok.casesCase (d := 0) (ps := done) (v := none) (c := 0) (C := ⟨pi .many (base .int) (ret .total shape), [false]⟩)
    (B := base .int) rfl (by types) armSquare (.casesCase (C := ⟨ret .total shape, []⟩) rfl (by types) armEmpty .casesDone)
  have use := Ok.matchProg (D := Shape) rfl (.var (p := .runtime) (Γ := [s, passed, x]) (i := 0) (e := s) rfl rfl) arms run
  have yes := Ok.letProg (π := .many) (l := 0) (B := base .int) (by decide) (shape_ok rfl) narrow use rfl run
  have branches := Ok.iteTotal (B := base .int) test rfl rfl yes rfl (.asProg (.lit (l := .int 0)) run) rfl run
  exact ⟨_, .lam (s := .type 0) (.telePi (l := 0) .base (.teleRet .base)) (.lamsLam (.lamsBody branches rfl) rfl)⟩

/-- Every value may be passed, here a number. -/
theorem areaAny_never_wrong (k : Int) (n : Nat) :
    (node (.app .prog) areaAny (arg .many (up (base .any) (int k)) done)).run n ≠ .wrong := by
  obtain ⟨_, h⟩ := areaAny_accepted
  have k := Ok.up (M := shapes) (p := .runtime) (Γ := []) (.lit (l := .int k)) (.subAny .base .safeBase) (s := .type 0) .base
  exact Live.never_wrong shapes_good
    (.app h (.argsTotal (π := .many) (by decide) k .argsDone) (.runsProg (l := 0) .base)) n

/-! ### The generic struct `Pair` -/

/-- `(struct: (a b) Pair ([first a] [second b]))` -/
def Pair : Data where
  ty := pi .erased type0 (pi .erased type0 (ret .total type0))
  ctors := [⟨pi .erased type0 (pi .erased type0 (pi .many (var 1) (pi .many (var 1)
    (ret .total (dataType 0 (arg .erased (var 3) (arg .erased (var 2) done))))))), [false, false, false, false]⟩]
  safe := true

def pairs : Module := { data := fun | 0 => some Pair | _ => none }

theorem pairs_good : Accepted pairs := by
  intro d D h
  match d with
  | 0 =>
    cases h
    refine ⟨fun i h => by simp [Pair, Free] at h, (fun h => by cases h), 0, .fixed rfl .sort (.fixed rfl .sort .done), ?_⟩
    intro C hC
    simp only [Pair, List.mem_cons, List.not_mem_nil, or_false] at hC
    subst hC
    refine ⟨fun i h => by simp [Free] at h, .fixed rfl (.fixed rfl (.fields ?_))⟩
    let param : Entry := ⟨.erased, type0, none, false, false⟩
    exact .field (m := 0) (.var (p := .erased) (i := 1) (e := param) rfl rfl) (Nat.le_refl 0) (fun _ => .safeVar rfl rfl rfl)
      (.field (m := 0) (.var (p := .erased) (i := 1) (e := param) rfl rfl) (Nat.le_refl 0) (fun _ => .safeVar rfl rfl rfl) (.done rfl))
  | n + 1 => cases h

/-- `(Pair-first (Pair 1 "x"))`. The parameters `Int` and `String` are gone at run time. -/
def firstOfPair : Term :=
  field 2 (app (atom (.ctor 0 0 [false, false, false, false]))
    (arg .erased (base .int) (arg .erased (base .string) (arg .many (int 1) (arg .many (lit (.string "x")) done)))))

#guard firstOfPair.shown = .value (.int 1)

theorem firstOfPair_accepted : ∃ U, Ok pairs (.term .runtime [] firstOfPair (base .int) .total U) := by
  have pair := Ok.app (M := pairs) (p := .runtime) (Γ := []) (B := dataType 0 (arg .erased (base .int) (arg .erased (base .string) done)))
    (.ctor (d := 0) (c := 0) (D := Pair) rfl rfl)
    (.argsErased .base (.argsErased .base (.argsTotal (π := .many) (by decide) (.lit (l := .int 1))
      (.argsTotal (π := .many) (by decide) (.lit (l := .string "x")) .argsDone)))) (.runsTotal (by types))
  exact ⟨_, .field (D := Pair) rfl rfl pair rfl .here (fun h => by cases h) rfl (by types)⟩

theorem firstOfPair_never_wrong (n : Nat) : firstOfPair.run n ≠ .wrong := by
  obtain ⟨_, h⟩ := firstOfPair_accepted
  exact Live.never_wrong pairs_good h n

/-! ### Lists, and trees with a list of children -/

abbrev listOf (A : Term) : Term := dataType 0 (arg .erased A done)
abbrev treeOf (A : Term) : Term := dataType 1 (arg .erased A done)

/-- `(enum: (a) List (Nil) (Cons [first a] [rest (List a)]))` -/
def ListData : Data where
  ty := pi .erased type0 (ret .total type0)
  ctors := [⟨pi .erased type0 (ret .total (listOf (var 0))), [false]⟩,
    ⟨pi .erased type0 (pi .many (var 0) (pi .many (listOf (var 1)) (ret .total (listOf (var 2))))), [false, false, false]⟩]
  safe := true
  positive := [true]

/-- `(struct: (a) Tree ([value a] [children (List (Tree a))]))` -/
def TreeData : Data where
  ty := pi .erased type0 (ret .total type0)
  ctors := [⟨pi .erased type0 (pi .many (var 0) (pi .many (listOf (treeOf (var 1))) (ret .total (treeOf (var 2))))), [false, false, false]⟩]
  safe := true
  positive := [true]
  group := 1

def forest : Module := { data := fun | 0 => some ListData | 1 => some TreeData | _ => none }

theorem list_good {M : Module} (h : M.data 0 = some ListData) : ListData.ty.Closed ∧
    (ListData.covariant.any id = true → ∀ C ∈ ListData.ctors, CovariantCtor (M.before 1).data [] ListData.ty ListData.covariant C.ty C.cells) ∧ ∃ l, ParamsOk (M.before 0) l [] ListData.positive ListData.ty ∧
    ∀ C ∈ ListData.ctors, C.ty.Closed ∧ CtorOk (M.before 0) (M.group 0) 0 ListData l 0 [] [] [] ListData.ty ListData.positive C.ty C.cells := by
  refine ⟨fun i h => by simp [ListData, Free] at h, (fun h => by cases h), 0, .positive rfl (Nat.le_refl 0) .done, ?_⟩
  intro C hC
  simp only [ListData, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl
  · exact ⟨fun i h => by simp [Free] at h, .positive rfl (.fields (.done rfl))⟩
  · exact ⟨fun i h => by simp [Free] at h, .positive rfl (.fields (.recursive (by decide) (.var rfl)
      (.recursive (by decide) (.group (E := ListData) (by simp [Module.group, h, ListData]) (fun _ => rfl) (.nested rfl (.var rfl) (fun _ h => by cases h) (.done (Nat.le_refl 0)))) (.done rfl))))⟩

theorem forest_good : Accepted forest := by
  intro d D h
  match d with
  | 0 => cases h; exact list_good rfl
  | 1 =>
    cases h
    refine ⟨fun i h => by simp [TreeData, Free] at h, (fun h => by cases h), 0, .positive rfl (Nat.le_refl 0) .done, ?_⟩
    intro C hC
    simp only [TreeData, List.mem_cons, List.not_mem_nil, or_false] at hC
    subst hC
    exact ⟨fun i h => by simp [Free] at h, .positive rfl (.fields (.recursive (by decide) (.var rfl)
      (.recursive (by decide) (.data (e := 0) (E := ListData) rfl (fun _ => rfl)
        (.nested rfl (.group (E := TreeData) rfl (fun _ => rfl) (.nested rfl (.var rfl) (fun _ h => by cases h) (.done (Nat.le_refl 0)))) (fun _ h => by cases h) (.done (Nat.le_refl 0)))) (.done rfl))))⟩
  | n + 2 => cases h

abbrev nil (A : Term) : Term := app (atom (.ctor 0 0 [false])) (arg .erased A done)
abbrev consOf (A first rest : Term) : Term :=
  app (atom (.ctor 0 1 [false, false, false])) (arg .erased A (arg .many first (arg .many rest done)))
abbrev treeNode (A value children : Term) : Term :=
  app (atom (.ctor 1 0 [false, false, false])) (arg .erased A (arg .many value (arg .many children done)))

section
variable {p : Place} {Γ : Ctx} {A a b : Term} {U V : Uses}

theorem list_type (hA : Ok forest (.term .erased Γ A type0 .total Uses.none)) : Ok forest (.term .erased Γ (listOf A) type0 .total Uses.none) :=
  .app (.data (M := forest) (d := 0) (D := ListData) rfl) (.argsErased hA .argsDone) (.runsTotal (by types))

theorem tree_type (hA : Ok forest (.term .erased Γ A type0 .total Uses.none)) : Ok forest (.term .erased Γ (treeOf A) type0 .total Uses.none) :=
  .app (.data (M := forest) (d := 1) (D := TreeData) rfl) (.argsErased hA .argsDone) (.runsTotal (by types))
end

abbrev ints : Term := listOf (base .int)

/-- `(lambda ([xs (List Int)]) (match xs [(Nil) 0] [(Cons first rest) (+ 1 (length rest))]))`, where `length` is the variable outside. -/
def lengthFn : Term :=
  let nothing := eq (base .bool) yes yes
  lam .many ints (body .prog (mat 1 (var 0)
    (case (lam .erased nothing (body .prog (int 0)))
      (case (lam .many (base .int) (lam .many ints (lam .erased nothing (body .prog
        (node (.app .prog) (prim .add) (arg .many (int 1)
          (arg .many (node (.app .prog) (var 4) (arg .many (var 1) done)) done))))))) done))))

abbrev lengthType : Term := pi .many ints (ret .prog (base .int))

/-- `(letrec ((length ...)) (length (list 7 8 9)))` -/
def lengthOf3 : Term :=
  letRec lengthType lengthFn (node (.app .prog) (var 0) (arg .many
    (consOf (base .int) (int 7) (consOf (base .int) (int 8) (consOf (base .int) (int 9) (nil (base .int))))) done))

#guard lengthOf3.shown = .value (.int 3)

theorem nil_ok {Γ : Ctx} : ∃ U, Ok forest (.term .runtime Γ (nil (base .int)) ints .total U) :=
  ⟨_, .app (.ctor (M := forest) (d := 0) (c := 0) (D := ListData) rfl rfl) (.argsErased .base .argsDone) (.runsTotal (by types))⟩

theorem cons_ok {Γ : Ctx} (n : Int) {rest : Term} {U : Uses} (h : Ok forest (.term .runtime Γ rest ints .total U)) :
    ∃ V, Ok forest (.term .runtime Γ (consOf (base .int) (int n) rest) ints .total V) :=
  ⟨_, .app (.ctor (M := forest) (d := 0) (c := 1) (D := ListData) rfl rfl) (.argsErased .base
    (.argsTotal (π := .many) (by decide) (.lit (l := .int n)) (.argsTotal (π := .many) (by decide) h .argsDone))) (.runsTotal (by types))⟩

theorem lengthOf3_accepted : ∃ U, Ok forest (.term .runtime [] lengthOf3 (base .int) .prog U) := by
  let loop : Entry := ⟨.many, lengthType, none, true, false⟩
  let xs : Entry := ⟨.many, ints, none, false, false⟩
  let first : Entry := ⟨.many, base .int, none, false, false⟩
  let nothing : Entry := ⟨.erased, eq (base .bool) yes yes, none, false, false⟩
  have int {Γ : Ctx} : Ok forest (.runs Γ (base .int) .prog) := .runsProg (l := 0) .base
  have fnTele {Γ : Ctx} : Ok forest (.tele Γ lengthType (.type 0)) := .telePi (l := 0) (list_type .base) (.teleRet .base)
  have again := Ok.app (M := forest) (p := .runtime) (Γ := [nothing, xs, first, xs, loop]) (f := var 4) (T := lengthType) (B := base .int)
    (.late (i := 4) (e := loop) rfl rfl) (.argsTotal (π := .many) (by decide) (.var (i := 1) (e := xs) rfl rfl) .argsDone) int
  have sum := Ok.app (M := forest) (p := .runtime) (Γ := [nothing, xs, first, xs, loop]) (f := prim .add) (T := Prim.ty .add) (B := base .int) .prim
    (.argsTotal (π := .many) (by decide) (.lit (l := .int 1)) (.argsProg (π := .many) (T := ret .total (base .int)) (by decide) again .argsDone)) int
  have armNil := Ok.lamsLam (M := forest) (p := .runtime) (Γ := [xs, loop]) (π := .erased) (A := eq (base .bool) yes yes)
    (Ok.lamsBody (ε := .prog) (.lit (l := .int 0)) rfl) rfl
  have armCons := Ok.lamsLam (Ok.lamsLam (Ok.lamsLam (Ok.lamsBody (ε := .prog) sum rfl) rfl) (π := .many) rfl) (π := .many) rfl
  have arms := Ok.casesCase (d := 0) (ps := arg .erased (base .int) done) (v := none) (c := 0) (C := ListData.ctors[0]) (B := base .int) rfl (by types) armNil
    (.casesCase (C := ListData.ctors[1]) rfl (by types) armCons .casesDone)
  have use := Ok.matchProg (D := ListData) rfl (.var (p := .runtime) (Γ := [xs, loop]) (i := 0) (e := xs) rfl rfl) arms int
  have fn := Ok.lam (M := forest) (p := .runtime) (Γ := [loop]) (T := lengthType) (s := .type 0) fnTele (.lamsLam (.lamsBody use rfl) rfl)
  obtain ⟨_, l0⟩ := nil_ok (Γ := [loop])
  obtain ⟨_, l1⟩ := cons_ok 9 l0
  obtain ⟨_, l2⟩ := cons_ok 8 l1
  obtain ⟨_, l3⟩ := cons_ok 7 l2
  have call := Ok.app (M := forest) (p := .runtime) (Γ := [loop]) (f := var 0) (T := lengthType) (B := base .int)
    (.late (i := 0) (e := loop) rfl rfl) (.argsTotal (π := .many) (by decide) l3 .argsDone) int
  exact ⟨_, .letRec (l := 0) (A := lengthType) (B := base .int) (.tele fnTele) fn call int⟩

theorem lengthOf3_never_wrong (n : Nat) : lengthOf3.run n ≠ .wrong := by
  obtain ⟨_, h⟩ := lengthOf3_accepted
  exact Live.never_wrong forest_good h n

abbrev intTree : Term := treeOf (base .int)

/-- `(Tree-children (Tree 1 (list (Tree 2 (Nil)))))` -/
abbrev someTrees : Term :=
  field 2 (treeNode (base .int) (int 1) (consOf intTree (treeNode (base .int) (int 2) (nil intTree)) (nil intTree)))

/-- `(match (Tree-children tree) [(Nil) 0] [(Cons first rest) (Tree-value first)])`, where `tree` is `(Tree 1 (list (Tree 2 (Nil))))` -/
def firstChild : Term :=
  mat 1 someTrees
    (case (lam .erased (eq (listOf intTree) someTrees (nil intTree)) (body .total (int 0)))
      (case (lam .many intTree (lam .many (listOf intTree) (lam .erased (eq (listOf intTree) someTrees (consOf intTree (var 1) (var 0)))
        (body .total (field 1 (var 2)))))) done))

#guard firstChild.shown = .value (.int 2)

theorem firstChild_accepted : ∃ U, Ok forest (.term .runtime [] firstChild (base .int) .total U) := by
  have tree {Γ : Ctx} : Ok forest (.term .erased Γ intTree type0 .total Uses.none) := tree_type .base
  have noTrees := Ok.app (M := forest) (p := .runtime) (Γ := []) (B := listOf intTree) (.ctor (d := 0) (c := 0) (D := ListData) rfl rfl)
    (.argsErased tree .argsDone) (.runsTotal (by types))
  have node {a b : Term} {U V : Uses} (ha : Ok forest (.term .runtime [] a (base .int) .total U))
      (hb : Ok forest (.term .runtime [] b (listOf intTree) .total V)) := Ok.app (M := forest) (p := .runtime) (Γ := []) (B := intTree)
    (.ctor (d := 1) (c := 0) (D := TreeData) rfl rfl)
    (.argsErased .base (.argsTotal (π := .many) (by decide) ha (.argsTotal (π := .many) (by decide) hb .argsDone))) (.runsTotal (by types))
  have one := Ok.app (M := forest) (p := .runtime) (Γ := []) (B := listOf intTree) (.ctor (d := 0) (c := 1) (D := ListData) rfl rfl)
    (.argsErased tree (.argsTotal (π := .many) (by decide) (node (.lit (l := .int 2)) noTrees) (.argsTotal (π := .many) (by decide) noTrees .argsDone)))
    (.runsTotal (by types))
  have children := Ok.field (M := forest) (D := TreeData) (i := 2) rfl rfl (node (.lit (l := .int 1)) one) rfl (.later .here) (fun h => by cases h) rfl (by types)
  let child : Entry := ⟨.many, intTree, none, false, false⟩
  let rest : Entry := ⟨.many, listOf intTree, none, false, false⟩
  have armNil := Ok.lamsLam (M := forest) (p := .runtime) (Γ := []) (π := .erased) (A := eq (listOf intTree) someTrees (nil intTree))
    (Ok.lamsBody (ε := .total) (.lit (l := .int 0)) rfl) rfl
  let proof : Entry := ⟨.erased, eq (listOf intTree) someTrees (consOf intTree (var 1) (var 0)), none, false, false⟩
  have value := Ok.field (M := forest) (p := .runtime) (Γ := [proof, rest, child]) (D := TreeData) (i := 1) (A := base .int) rfl rfl
    (.var (i := 2) (e := child) rfl rfl) rfl .here (fun h => by cases h) rfl (by types)
  have armCons := Ok.lamsLam (Ok.lamsLam (Ok.lamsLam (Ok.lamsBody (ε := .total) value rfl) rfl) (π := .many) rfl) (π := .many) rfl
  exact ⟨_, .matchTotal (D := ListData) (B := base .int) rfl rfl children
    (.casesCase (C := ListData.ctors[0]) rfl (by types) armNil (.casesCase (C := ListData.ctors[1]) rfl (by types) armCons .casesDone)) (s := .type 0) .base (.runsTotal (by types))⟩

theorem firstChild_never_wrong (n : Nat) : firstChild.run n ≠ .wrong := by
  obtain ⟨_, h⟩ := firstChild_accepted
  exact Live.never_wrong forest_good h n

/-! ### Types that refer to each other, and total functions that return their own type -/

abbrev folder : Term := dataType 1 done
abbrev entry : Term := dataType 2 done
abbrev choice : Term := dataType 3 done

/-- `(struct: Folder ([size Int] [entries (List Entry)]))` -/
def FolderData : Data where
  ty := ret .total type0
  ctors := [⟨pi .many (base .int) (pi .many (listOf entry) (ret .total folder)), [false, false]⟩]
  safe := true
  group := 1

/-- `(enum: Entry (File [size Int]) (Sub [folder Folder]))` -/
def EntryData : Data where
  ty := ret .total type0
  ctors := [⟨pi .many (base .int) (ret .total entry), [false]⟩, ⟨pi .many folder (ret .total entry), [false]⟩]
  safe := true
  group := 1

abbrev nextType : Term := pi .many (base .bool) (ret .total choice)

/-- `(enum: Choice (Leaf [value Int]) (Node [next (=> (Bool) Choice)]))` -/
def ChoiceData : Data where
  ty := ret .total type0
  ctors := [⟨pi .many (base .int) (ret .total choice), [false]⟩, ⟨pi .many nextType (ret .total choice), [false]⟩]
  group := 2

def menu : Module := { data := fun | 0 => some ListData | 1 => some FolderData | 2 => some EntryData | 3 => some ChoiceData | _ => none }

theorem menu_good : Accepted menu := by
  intro d D h
  match d with
  | 0 => cases h; exact list_good rfl
  | 1 =>
    cases h
    refine ⟨fun i h => by simp [FolderData, Free] at h, (fun h => by cases h), 0, .done, ?_⟩
    intro C hC
    simp only [FolderData, List.mem_cons, List.not_mem_nil, or_false] at hC
    subst hC
    exact ⟨fun i h => by simp [Free] at h, .fields (.field .base (Nat.le_refl 0) (fun _ => .safeBase)
      (.recursive (by decide) (.data (e := 0) (E := ListData) rfl (fun _ => rfl)
        (.nested rfl (.group (E := EntryData) rfl (fun _ => rfl) (.done (Nat.le_refl 0))) (fun _ h => by cases h) (.done (Nat.le_refl 0)))) (.done rfl)))⟩
  | 2 =>
    cases h
    refine ⟨fun i h => by simp [EntryData, Free] at h, (fun h => by cases h), 0, .done, ?_⟩
    intro C hC
    simp only [EntryData, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl
    · exact ⟨fun i h => by simp [Free] at h, .fields (.field .base (Nat.le_refl 0) (fun _ => .safeBase) (.done rfl))⟩
    · exact ⟨fun i h => by simp [Free] at h, .fields (.recursive (by decide)
        (.group (E := FolderData) rfl (fun _ => rfl) (.done (Nat.le_refl 0))) (.done rfl))⟩
  | 3 =>
    cases h
    refine ⟨fun i h => by simp [ChoiceData, Free] at h, (fun h => by cases h), 0, .done, ?_⟩
    intro C hC
    simp only [ChoiceData, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl
    · exact ⟨fun i h => by simp [Free] at h, .fields (.field .base (Nat.le_refl 0) (fun h => by cases h) (.done rfl))⟩
    · exact ⟨fun i h => by simp [Free] at h, .fields (.recursive (by decide)
        (.function rfl (.needs (s := .type 0) .base (Nat.le_refl 0)
          (.returns (.group (E := ChoiceData) rfl (fun h => h) (.done (Nat.le_refl 0)))))) (.done rfl))⟩
  | n + 4 => cases h

theorem menu_type {d : Nat} {D : Data} {Γ : Ctx} (hD : menu.data d = some D) (ty : D.ty = ret .total type0) :
    Ok menu (.term .erased Γ (dataType d done) type0 .total Uses.none) := by
  have h := Ok.data (M := menu) (Γ := Γ) hD
  rw [ty] at h
  exact .app h .argsDone (.runsTotal (by types))

theorem menu_int {Γ : Ctx} : Ok menu (.runs Γ (base .int) .prog) := .runsProg (l := 0) .base

abbrev nothing : Term := eq (base .bool) yes yes

/-- `(lambda ([f Folder]) (match f.entries [(Nil) 0] [(Cons first rest) (match first [(File size) size] [(Sub inner) inner.size])]))` -/
def firstEntry : Term :=
  lam .many folder (body .prog (mat 1 (field 1 (var 0))
    (case (lam .erased nothing (body .prog (int 0)))
      (case (lam .many entry (lam .many (listOf entry) (lam .erased nothing (body .prog (mat 0 (var 2)
        (case (lam .many (base .int) (lam .erased nothing (body .prog (var 1))))
          (case (lam .many folder (lam .erased nothing (body .prog (field 0 (var 1))))) done))))))) done))))

abbrev folderOf (size entries : Term) : Term := call2 (atom (.ctor 1 0 [false, false])) size entries

/-- `(Folder 1 (list (Sub (Folder 7 (Nil)))))` -/
abbrev nestedFolder : Term :=
  folderOf (int 1) (consOf entry (call1 (atom (.ctor 2 1 [false])) (folderOf (int 7) (nil entry))) (nil entry))

def firstOfFolder : Term := node (.app .prog) firstEntry (arg .many nestedFolder done)

#guard firstOfFolder.shown = .value (.int 7)

theorem firstOfFolder_accepted : ∃ U, Ok menu (.term .runtime [] firstOfFolder (base .int) .prog U) := by
  let f : Entry := ⟨.many, folder, none, false, false⟩
  let first : Entry := ⟨.many, entry, none, false, false⟩
  let rest : Entry := ⟨.many, listOf entry, none, false, false⟩
  let size : Entry := ⟨.many, base .int, none, false, false⟩
  let no : Entry := ⟨.erased, nothing, none, false, false⟩
  have folderT {Γ : Ctx} : Ok menu (.term .erased Γ folder type0 .total Uses.none) := menu_type (D := FolderData) rfl rfl
  have entryT {Γ : Ctx} : Ok menu (.term .erased Γ entry type0 .total Uses.none) := menu_type (D := EntryData) rfl rfl
  have armFile := Ok.lamsLam (Ok.lamsLam (Ok.lamsBody (ε := .prog)
    (.var (M := menu) (p := .runtime) (Γ := [no, size, no, rest, first, f]) (i := 1) (e := size) rfl rfl) rfl) rfl) (π := .many) rfl
  have inner := Ok.field (M := menu) (p := .runtime) (Γ := [no, f, no, rest, first, f]) (D := FolderData) (i := 0) (A := base .int) rfl rfl
    (.var (i := 1) (e := f) rfl rfl) rfl .here (fun h => by cases h) rfl (by types)
  have armSub := Ok.lamsLam (Ok.lamsLam (Ok.lamsBody (ε := .prog) inner rfl) rfl) (π := .many) rfl
  have look := Ok.matchProg (D := EntryData) rfl (.var (M := menu) (p := .runtime) (Γ := [no, rest, first, f]) (i := 2) (e := first) rfl rfl)
    (.casesCase (d := 2) (ps := done) (v := none) (c := 0) (C := EntryData.ctors[0]) (B := base .int) rfl (by types) armFile
      (.casesCase (C := EntryData.ctors[1]) rfl (by types) armSub .casesDone)) menu_int
  have armCons := Ok.lamsLam (Ok.lamsLam (Ok.lamsLam (Ok.lamsBody (ε := .prog) look rfl) rfl) (π := .many) rfl) (π := .many) rfl
  have armNil := Ok.lamsLam (M := menu) (p := .runtime) (Γ := [f]) (π := .erased) (A := nothing)
    (Ok.lamsBody (ε := .prog) (.lit (l := .int 0)) rfl) rfl
  have entries := Ok.field (M := menu) (p := .runtime) (Γ := [f]) (D := FolderData) (i := 1) (A := listOf entry) rfl rfl
    (.var (i := 0) (e := f) rfl rfl) rfl (.later .here) (fun h => by cases h) rfl (by types)
  have use := Ok.matchProg (D := ListData) rfl entries (.casesCase (d := 0) (ps := arg .erased entry done) (v := none) (c := 0)
    (C := ListData.ctors[0]) (B := base .int) rfl (by types) armNil (.casesCase (C := ListData.ctors[1]) rfl (by types) armCons .casesDone)) menu_int
  have fn := Ok.lam (M := menu) (p := .runtime) (Γ := []) (T := pi .many folder (ret .prog (base .int))) (s := .type 0)
    (.telePi (l := 0) folderT (.teleRet .base)) (.lamsLam (.lamsBody use rfl) rfl)
  have empty := Ok.app (M := menu) (p := .runtime) (Γ := []) (B := listOf entry) (.ctor (d := 0) (c := 0) (D := ListData) rfl rfl)
    (.argsErased entryT .argsDone) (.runsTotal (by types))
  have make {n : Int} {a : Term} {U : Uses} (h : Ok menu (.term .runtime [] a (listOf entry) .total U)) :=
    Ok.app (M := menu) (p := .runtime) (Γ := []) (B := folder) (.ctor (d := 1) (c := 0) (D := FolderData) rfl rfl)
      (.argsTotal (π := .many) (by decide) (.lit (l := .int n)) (.argsTotal (π := .many) (by decide) h .argsDone)) (.runsTotal (by types))
  have sub := Ok.app (M := menu) (p := .runtime) (Γ := []) (B := entry) (.ctor (d := 2) (c := 1) (D := EntryData) rfl rfl)
    (.argsTotal (π := .many) (by decide) (make (n := 7) empty) .argsDone) (.runsTotal (by types))
  have one := Ok.app (M := menu) (p := .runtime) (Γ := []) (B := listOf entry) (.ctor (d := 0) (c := 1) (D := ListData) rfl rfl)
    (.argsErased entryT (.argsTotal (π := .many) (by decide) sub (.argsTotal (π := .many) (by decide) empty .argsDone))) (.runsTotal (by types))
  exact ⟨_, .app fn (.argsTotal (π := .many) (by decide) (make (n := 1) one) .argsDone) menu_int⟩

theorem firstOfFolder_never_wrong (n : Nat) : firstOfFolder.run n ≠ .wrong := by
  obtain ⟨_, h⟩ := firstOfFolder_accepted
  exact Live.never_wrong menu_good h n

abbrev leaf (n : Term) : Term := call1 (atom (.ctor 3 0 [false])) n
abbrev choiceNode (next : Term) : Term := call1 (atom (.ctor 3 1 [false])) next

/-- `(lambda ([c Choice]) (match c [(Leaf value) value] [(Node next) (match (next #t) [(Leaf value) value] [(Node next) 0])]))`. It is
total, and calls the function in the field. -/
def followTrue : Term :=
  let next := call1 (var 1) yes
  lam .many choice (body .total (mat 0 (var 0)
    (case (lam .many (base .int) (lam .erased (eq choice (var 1) (leaf (var 0))) (body .total (var 1))))
      (case (lam .many nextType (lam .erased (eq choice (var 1) (choiceNode (var 0))) (body .total (mat 0 next
        (case (lam .many (base .int) (lam .erased (eq choice (next.shift 1) (leaf (var 0))) (body .total (var 1))))
          (case (lam .many nextType (lam .erased (eq choice (next.shift 1) (choiceNode (var 0))) (body .total (int 0)))) done)))))) done))))

/-- `(followTrue (Node (lambda ([b Bool]) (Leaf 4))))` -/
def followed : Term := call1 followTrue (choiceNode (lam .many (base .bool) (body .total (leaf (int 4)))))

#guard followed.shown = .value (.int 4)

theorem followed_accepted : ∃ U, Ok menu (.term .runtime [] followed (base .int) .total U) := by
  let c : Entry := ⟨.many, choice, none, false, false⟩
  let value : Entry := ⟨.many, base .int, none, false, false⟩
  let next : Entry := ⟨.many, nextType, none, false, false⟩
  let isLeaf : Entry := ⟨.erased, eq choice (var 1) (leaf (var 0)), none, false, false⟩
  let isNode : Entry := ⟨.erased, eq choice (var 1) (choiceNode (var 0)), none, false, false⟩
  let nextLeaf : Entry := ⟨.erased, eq choice ((call1 (var 1) yes).shift 1) (leaf (var 0)), none, false, false⟩
  let nextNode : Entry := ⟨.erased, eq choice ((call1 (var 1) yes).shift 1) (choiceNode (var 0)), none, false, false⟩
  have choiceT {Γ : Ctx} : Ok menu (.term .erased Γ choice type0 .total Uses.none) := menu_type (D := ChoiceData) rfl rfl
  have nextT {Γ : Ctx} : Ok menu (.tele Γ nextType (.type 0)) := .telePi (l := 0) .base (.teleRet choiceT)
  have call := Ok.app (M := menu) (p := .runtime) (Γ := [isNode, next, c]) (f := var 1) (T := nextType) (B := choice)
    (.var (i := 1) (e := next) rfl rfl) (.argsTotal (π := .many) (by decide) (.lit (l := .bool true)) .argsDone) (.runsTotal (by types))
  have innerLeaf := Ok.lamsLam (Ok.lamsLam (Ok.lamsBody (ε := .total)
    (.var (M := menu) (p := .runtime) (Γ := [nextLeaf, value, isNode, next, c]) (i := 1) (e := value) rfl rfl) rfl) rfl) (π := .many) rfl
  have innerNode := Ok.lamsLam (Ok.lamsLam (Ok.lamsBody (ε := .total)
    (.lit (M := menu) (p := .runtime) (Γ := [nextNode, next, isNode, next, c]) (l := .int 0)) rfl) rfl) (π := .many) rfl
  have look := Ok.matchTotal (D := ChoiceData) rfl rfl call (.casesCase (d := 3) (ps := done) (v := some (call1 (var 1) yes)) (c := 0)
    (C := ChoiceData.ctors[0]) (B := base .int) rfl (by types) innerLeaf (.casesCase (C := ChoiceData.ctors[1]) rfl (by types) innerNode .casesDone))
    (s := .type 0) .base (.runsTotal (by types))
  have armNode := Ok.lamsLam (Ok.lamsLam (Ok.lamsBody (ε := .total) look rfl) rfl) (π := .many) rfl
  have armLeaf := Ok.lamsLam (Ok.lamsLam (Ok.lamsBody (ε := .total)
    (.var (M := menu) (p := .runtime) (Γ := [isLeaf, value, c]) (i := 1) (e := value) rfl rfl) rfl) rfl) (π := .many) rfl
  have use := Ok.matchTotal (D := ChoiceData) rfl rfl (.var (M := menu) (p := .runtime) (Γ := [c]) (i := 0) (e := c) rfl rfl)
    (.casesCase (d := 3) (ps := done) (v := some (var 0)) (c := 0) (C := ChoiceData.ctors[0]) (B := base .int) rfl (by types) armLeaf
      (.casesCase (C := ChoiceData.ctors[1]) rfl (by types) armNode .casesDone)) (s := .type 0) .base (.runsTotal (by types))
  have fn := Ok.lam (M := menu) (p := .runtime) (Γ := []) (T := pi .many choice (ret .total (base .int))) (s := .type 0)
    (.telePi (l := 0) choiceT (.teleRet .base)) (.lamsLam (.lamsBody use rfl) rfl)
  have made := Ok.app (M := menu) (p := .runtime) (Γ := [⟨.many, base .bool, none, false, false⟩]) (B := choice)
    (.ctor (d := 3) (c := 0) (D := ChoiceData) rfl rfl) (.argsTotal (π := .many) (by decide) (.lit (l := .int 4)) .argsDone) (.runsTotal (by types))
  have pick := Ok.lam (M := menu) (p := .runtime) (Γ := []) (T := nextType) nextT (.lamsLam (.lamsBody made rfl) rfl)
  have arg := Ok.app (M := menu) (p := .runtime) (Γ := []) (B := choice) (.ctor (d := 3) (c := 1) (D := ChoiceData) rfl rfl)
    (.argsTotal (π := .many) (by decide) pick .argsDone) (.runsTotal (by types))
  exact ⟨_, .app fn (.argsTotal (π := .many) (by decide) arg .argsDone) (.runsTotal (by types))⟩

theorem followed_never_wrong (n : Nat) : followed.run n ≠ .wrong := by
  obtain ⟨_, h⟩ := followed_accepted
  exact Live.never_wrong menu_good h n

/-! ### Callbacks and mutable fields -/

abbrev widget : Term := dataType 0 done
abbrev button : Term := dataType 1 done
abbrev treeItem : Term := dataType 2 done

/-- `(-> (A) Int)` -/
abbrev handlerOf (A : Term) : Term := pi .many A (ret .prog (base .int))

/-- `(struct: Widget ([size Int] [on-click (-> (Widget) Int)]))` -/
def Widget : Data where
  ty := ret .total type0
  ctors := [⟨pi .many (base .int) (pi .many (handlerOf widget) (ret .total widget)), [false, false]⟩]

/-- `(struct: Button ([size Int] [on-click (-> (Button) Int) #:mutable]))` -/
def Button : Data where
  ty := ret .total type0
  ctors := [⟨pi .many (base .int) (pi .many (handlerOf button) (ret .prog button)), [false, true]⟩]
  group := 1

/-- `(struct: Item ([value Int] [parent (U Item Nil) #:mutable]))` -/
def TreeItem : Data where
  ty := ret .total type0
  ctors := [⟨pi .many (base .int) (pi .many (nullable treeItem) (ret .prog treeItem)), [false, true]⟩]
  group := 2

/-- `(struct: Holder ([value Any #:mutable]))`, which untyped code may get -/
def Holder : Data where
  ty := ret .total type0
  ctors := [⟨pi .many (base .any) (ret .prog (dataType 3 done)), [true]⟩]
  safe := true
  group := 3

def screen : Module := { data := fun | 0 => some Widget | 1 => some Button | 2 => some TreeItem | 3 => some Holder | _ => none }

theorem screen_good : Accepted screen := by
  intro d D h
  match d with
  | 0 =>
    cases h
    refine ⟨fun i h => by simp [Widget, Free] at h, (fun h => by cases h), 0, .done, ?_⟩
    intro C hC
    simp only [Widget, List.mem_cons, List.not_mem_nil, or_false] at hC
    subst hC
    exact ⟨fun i h => by simp [Free] at h, .fields (.field .base (Nat.le_refl 0) (fun h => by cases h)
      (.recursive (by decide) (.program rfl (.takes (.group (E := Widget) rfl (fun h => h) (.done (Nat.le_refl 0))) (.gives (.plain .base (Nat.le_refl 0) fun h => by cases h))))
        (.done rfl)))⟩
  | 1 =>
    cases h
    refine ⟨fun i h => by simp [Button, Free] at h, (fun h => by cases h), 0, .done, ?_⟩
    intro C hC
    simp only [Button, List.mem_cons, List.not_mem_nil, or_false] at hC
    subst hC
    exact ⟨fun i h => by simp [Free] at h, .fields (.field .base (Nat.le_refl 0) (fun h => by cases h)
      (.cell (T := ret .prog button)
        (.program rfl (.takes (.group (E := Button) rfl (fun h => h) (.done (Nat.le_refl 0))) (.gives (.plain .base (Nat.le_refl 0) fun h => by cases h))))
        (fun h => by cases h) (.done rfl)))⟩
  | 2 =>
    cases h
    refine ⟨fun i h => by simp [TreeItem, Free] at h, (fun h => by cases h), 0, .done, ?_⟩
    intro C hC
    simp only [TreeItem, List.mem_cons, List.not_mem_nil, or_false] at hC
    subst hC
    exact ⟨fun i h => by simp [Free] at h, .fields (.field .base (Nat.le_refl 0) (fun h => by cases h)
      (.cell (T := ret .prog treeItem) (.nullable (.group (E := TreeItem) rfl (fun h => h) (.done (Nat.le_refl 0)))) (fun h => by cases h) (.done rfl)))⟩
  | 3 =>
    cases h
    refine ⟨fun i h => by simp [Holder, Free] at h, (fun h => by cases h), 0, .done, ?_⟩
    intro C hC
    simp only [Holder, List.mem_cons, List.not_mem_nil, or_false] at hC
    subst hC
    exact ⟨fun i h => by simp [Free] at h, .fields
      (.cell (T := ret .prog (dataType 3 done)) (.plain .base (Nat.le_refl 0) fun _ => .safeBase) (fun _ => .refl) (.done rfl))⟩
  | n + 4 => cases h

/-- A type of the module. -/
theorem screen_type {d : Nat} {D : Data} {Γ : Ctx} (hD : screen.data d = some D) (ty : D.ty = ret .total type0) :
    Ok screen (.term .erased Γ (dataType d done) type0 .total Uses.none) := by
  have h := Ok.data (M := screen) (Γ := Γ) hD
  rw [ty] at h
  exact .app h .argsDone (.runsTotal (by types))

theorem screen_int {Γ : Ctx} : Ok screen (.runs Γ (base .int) .prog) := .runsProg (l := 0) .base

/-- `(lambda ([self A]) self.size)` -/
abbrev sizeFn (A : Term) : Term := lam .many A (body .prog (field 0 (var 0)))

/-- `(let ((w (Widget 5 (lambda ([self Widget]) self.size)))) (w.on-click w))` -/
def clickWidget : Term :=
  letRun .many false widget (call2 (atom (.ctor 0 0 [false, false])) (int 5) (sizeFn widget))
    (node (.app .prog) (field 1 (var 0)) (arg .many (var 0) done))

#guard clickWidget.shown = .value (.int 5)

theorem clickWidget_accepted : ∃ U, Ok screen (.term .runtime [] clickWidget (base .int) .prog U) := by
  let self : Entry := ⟨.many, widget, none, false, false⟩
  have type {Γ : Ctx} : Ok screen (.term .erased Γ widget type0 .total Uses.none) := screen_type (D := Widget) rfl rfl
  have w {Γ : Ctx} := Ok.var (M := screen) (p := .runtime) (Γ := self :: Γ) (i := 0) (e := self) rfl rfl
  have fnType {Γ : Ctx} : Ok screen (.tele Γ (handlerOf widget) (.type 0)) := .telePi (l := 0) type (.teleRet .base)
  have size := Ok.fieldProg (M := screen) (D := Widget) (i := 0) rfl rfl (w (Γ := [])) rfl .here (by decide) (by decide) screen_int
  have fn := Ok.lam (M := screen) (p := .runtime) (Γ := []) (s := .type 0) fnType (.lamsLam (.lamsBody size rfl) rfl)
  have made := Ok.app (M := screen) (p := .runtime) (Γ := []) (B := widget) (.ctor (d := 0) (c := 0) (D := Widget) rfl rfl)
    (.argsTotal (π := .many) (by decide) (.lit (l := .int 5)) (.argsTotal (π := .many) (by decide) fn .argsDone)) (.runsTotal (by types))
  have handler := Ok.fieldProg (M := screen) (D := Widget) (i := 1) (A := handlerOf widget) rfl rfl (w (Γ := [])) rfl
    (.later (T := pi .many (handlerOf widget) (ret .total widget)) .here) (by decide) (by decide) (.runsProg (l := 0) (.tele fnType))
  have click := Ok.app (M := screen) (p := .runtime) (B := base .int) handler (.argsTotal (π := .many) (by decide) (w (Γ := [])) .argsDone) screen_int
  exact ⟨_, .letProg (π := .many) (l := 0) (B := base .int) (by decide) type (.asProg made (.runsProg (l := 0) type)) click rfl screen_int⟩

theorem clickWidget_never_wrong (n : Nat) : clickWidget.run n ≠ .wrong := by
  obtain ⟨_, h⟩ := clickWidget_accepted
  exact Live.never_wrong screen_good h n

/-- `(let ((b (Button 5 (lambda ([self Button]) 0)))) (begin (set! b.on-click handler) (b.on-click b)))` -/
def clickButton (handler : Term) : Term :=
  letRun .many false button (node (.app .prog) (atom (.ctor 1 0 [false, true]))
      (arg .many (int 5) (arg .many (lam .many button (body .prog (int 0))) done)))
    (letRun .many false (base .void) (node (.setField 1) (var 0) handler)
      (node (.app .prog) (field 1 (var 1)) (arg .many (var 1) done)))

/-- `(lambda ([self Button]) (self.on-click self))`: as the handler of a button, it calls itself without a `letrec`. -/
def clickAgain : Term := lam .many button (body .prog (node (.app .prog) (field 1 (var 0)) (arg .many (var 0) done)))

#guard (clickButton (sizeFn button)).shown = .value (.int 5)
-- This is why reading a mutable field is not total.
#guard (clickButton clickAgain).shown = .unfinished

theorem button_type {Γ : Ctx} : Ok screen (.term .erased Γ button type0 .total Uses.none) := screen_type (D := Button) rfl rfl

theorem handler_type {Γ : Ctx} : Ok screen (.tele Γ (handlerOf button) (.type 0)) := .telePi (l := 0) button_type (.teleRet .base)

/-- Calling the handler of a button with the button itself. -/
theorem click_ok {Γ : Ctx} {i : Nat} (h : Γ[i]? = some ⟨.many, button, none, false, false⟩) :
    ∃ U, Ok screen (.term .runtime Γ (node (.app .prog) (field 1 (var i)) (arg .many (var i) done)) (base .int) .prog U) :=
  have b := Ok.var (M := screen) (p := .runtime) h rfl
  ⟨_, .app (T := handlerOf button)
    (.fieldProg (D := Button) (i := 1) rfl rfl b rfl (.later (T := pi .many (handlerOf button) (ret .prog button)) .here) (by decide) (by decide)
      (.runsProg (l := 0) (.tele handler_type)))
    (.argsTotal (π := .many) (by decide) b .argsDone) screen_int⟩

theorem clickButton_accepted {handler : Term} {U : Uses}
    (h : Ok screen (.term .runtime [⟨.many, button, none, false, false⟩] handler (handlerOf button) .total U)) :
    ∃ U, Ok screen (.term .runtime [] (clickButton handler) (base .int) .prog U) := by
  let b : Entry := ⟨.many, button, none, false, false⟩
  let unit : Entry := ⟨.many, base .void, none, false, false⟩
  have first := Ok.lam (M := screen) (p := .runtime) (Γ := []) (s := .type 0) handler_type
    (.lamsLam (.lamsBody (.asProg (.lit (l := .int 0)) screen_int) rfl) rfl)
  have made := Ok.app (M := screen) (p := .runtime) (Γ := []) (B := button) (.ctor (d := 1) (c := 0) (D := Button) rfl rfl)
    (.argsTotal (π := .many) (by decide) (.lit (l := .int 5)) (.argsTotal (π := .many) (by decide) first .argsDone)) (.runsProg (l := 0) button_type)
  have set := Ok.setField (M := screen) (p := .runtime) (Γ := [b]) (D := Button) (i := 1) rfl rfl (.var (i := 0) (e := b) rfl rfl) rfl
    (.later (T := pi .many (handlerOf button) (ret .prog button)) .here) rfl h
  obtain ⟨_, click⟩ := click_ok (Γ := [unit, b]) (i := 1) rfl
  have both := Ok.letProg (π := .many) (l := 0) (B := base .int) (by decide) .base set click rfl screen_int
  exact ⟨_, .letProg (π := .many) (l := 0) (B := base .int) (by decide) button_type made both rfl screen_int⟩

theorem clickButton_never_wrong (n : Nat) : (clickButton (sizeFn button)).run n ≠ .wrong := by
  let self : Entry := ⟨.many, button, none, false, false⟩
  have size := Ok.fieldProg (M := screen) (p := .runtime) (Γ := [self, self]) (D := Button) (i := 0) rfl rfl (.var (i := 0) (e := self) rfl rfl) rfl .here
    (by decide) (by decide) screen_int
  obtain ⟨_, h⟩ := clickButton_accepted (.lam (s := .type 0) handler_type (.lamsLam (.lamsBody size rfl) rfl))
  exact Live.never_wrong screen_good h n

/-- It runs forever, which is not wrong. -/
theorem clickAgain_never_wrong (n : Nat) : (clickButton clickAgain).run n ≠ .wrong := by
  let self : Entry := ⟨.many, button, none, false, false⟩
  obtain ⟨_, click⟩ := click_ok (Γ := [self, self]) (i := 0) rfl
  obtain ⟨_, h⟩ := clickButton_accepted (.lam (s := .type 0) handler_type (.lamsLam (.lamsBody click rfl) rfl))
  exact Live.never_wrong screen_good h n

/-- `(let* ((a (Item 7 nil)) (_ (set! a.parent a)) (p a.parent)) (if (nil? p) 0 p.value))`: an item that is its own parent -/
def ownParent : Term :=
  let test := app (prim .isNil) (arg .erased (nullable treeItem) (arg .many (var 0) done))
  letRun .many false treeItem (node (.app .prog) (atom (.ctor 2 0 [false, true])) (arg .many (int 7) (arg .many (up (nullable treeItem) (lit .nil)) done)))
    (letRun .many false (base .void) (node (.setField 1) (var 0) (up (nullable treeItem) (var 0)))
      (letRun .many false (nullable treeItem) (field 1 (var 1))
        (ite test (eq (base .bool) test yes) (int 0) (eq (base .bool) test no) (field 0 (down treeItem (var 1) (var 0))))))

#guard ownParent.shown = .value (.int 7)

theorem ownParent_accepted : ∃ U, Ok screen (.term .runtime [] ownParent (base .int) .prog U) := by
  let a : Entry := ⟨.many, treeItem, none, false, false⟩
  let unit : Entry := ⟨.many, base .void, none, false, false⟩
  let p : Entry := ⟨.many, nullable treeItem, none, false, false⟩
  let some : Entry := ⟨.erased, eq (base .bool) (app (prim .isNil) (arg .erased (nullable treeItem) (arg .many (var 0) done))) no, none, false, false⟩
  have type {Γ : Ctx} : Ok screen (.term .erased Γ treeItem type0 .total Uses.none) := screen_type (D := TreeItem) rfl rfl
  have parent {Γ : Ctx} : Ok screen (.term .erased Γ (nullable treeItem) type0 .total Uses.none) := .nullable (l := 0) type
  have made := Ok.app (M := screen) (p := .runtime) (Γ := []) (B := treeItem) (.ctor (d := 2) (c := 0) (D := TreeItem) rfl rfl)
    (.argsTotal (π := .many) (by decide) (.lit (l := .int 7))
      (.argsTotal (π := .many) (by decide) (.up (.lit (l := .nil)) .subNil (s := .type 0) parent) .argsDone)) (.runsProg (l := 0) type)
  have at_parent : PlainFieldType 0 (pi .many (base .int) (pi .many (nullable treeItem) (ret .prog treeItem))) 1 .many (nullable treeItem) :=
    .later (T := pi .many (nullable treeItem) (ret .prog treeItem)) .here
  have set := Ok.setField (M := screen) (p := .runtime) (Γ := [a]) (D := TreeItem) (i := 1) rfl rfl (.var (i := 0) (e := a) rfl rfl) rfl at_parent rfl
    (.up (.var (i := 0) (e := a) rfl rfl) .subSome (s := .type 0) parent)
  have read := Ok.fieldProg (M := screen) (p := .runtime) (Γ := [unit, a]) (D := TreeItem) (i := 1) rfl rfl (.var (i := 1) (e := a) rfl rfl) rfl at_parent
    (by decide) (by decide) (.runsProg (l := 0) parent)
  have test := Ok.app (M := screen) (p := .runtime) (Γ := [p, unit, a]) (T := Prim.ty .isNil) (B := base .bool) .prim
    (.argsErased (A := type0) parent (.argsTotal (π := .many) (by decide) (.var (i := 0) (e := p) rfl rfl) .argsDone)) (.runsTotal (by types))
  have found := Ok.down (M := screen) (p := .runtime) (Γ := [some, p, unit, a]) (x := var 1) (q := var 0) (B := treeItem)
    (.var (i := 1) (e := p) rfl rfl) (.notNil treeItem (var 1)) (.var (p := .erased) (i := 0) (e := some) rfl rfl) (by types)
  have value := Ok.fieldProg (M := screen) (D := TreeItem) (i := 0) (A := base .int) rfl rfl found rfl .here (by decide) (by decide) screen_int
  have branches := Ok.iteTotal (B := base .int) test rfl rfl (.asProg (.lit (l := .int 0)) screen_int) rfl value rfl screen_int
  have inner := Ok.letProg (π := .many) (l := 0) (B := base .int) (by decide) parent read branches rfl screen_int
  have both := Ok.letProg (π := .many) (l := 0) (B := base .int) (by decide) .base set inner rfl screen_int
  exact ⟨_, .letProg (π := .many) (l := 0) (B := base .int) (by decide) type made both rfl screen_int⟩

theorem ownParent_never_wrong (n : Nat) : ownParent.run n ≠ .wrong := by
  obtain ⟨_, h⟩ := ownParent_accepted
  exact Live.never_wrong screen_good h n

/-! ### A frozen struct -/

abbrev holder : Term := dataType 3 done

/-- `(let* ((h (Holder 1)) (_ (table-freeze! h))) rest)`, where `h` is variable 1 of `rest` -/
def withFrozen (rest : Term) : Term :=
  letRun .many false holder (node (.app .prog) (atom (.ctor 3 0 [true])) (arg .many (up (base .any) (int 1)) done))
    (letRun .many false (base .any) (node (.app .prog) (prim .freeze) (arg .many (up (base .any) (var 0)) done)) rest)

/-- `(set! h.value 2)` -/
def writeFrozen : Term := node (.setField 0) (var 1) (up (base .any) (int 2))

-- The write is an ordinary error, also in typed code. Reading still works.
#guard (withFrozen writeFrozen).shown = .error "immutable"
#guard (withFrozen (field 0 (var 1))).shown = .value (.int 1)
#guard (node (.app .prog) (prim .freeze) (arg .many (int 1) done)).shown = .error "wrong type"

theorem writeFrozen_accepted : ∃ U, Ok screen (.term .runtime [] (withFrozen writeFrozen) (base .void) .prog U) := by
  let h : Entry := ⟨.many, holder, none, false, false⟩
  let result : Entry := ⟨.many, base .any, none, false, false⟩
  have type {Γ : Ctx} : Ok screen (.term .erased Γ holder type0 .total Uses.none) := screen_type (D := Holder) rfl rfl
  have any {Γ : Ctx} (n : Int) : Ok screen (.term .runtime Γ (up (base .any) (int n)) (base .any) .total Uses.none) :=
    .up (.lit (l := .int n)) (.subAny .base .safeBase) (s := .type 0) .base
  have made := Ok.app (M := screen) (p := .runtime) (Γ := []) (B := holder) (.ctor (d := 3) (c := 0) (D := Holder) rfl rfl)
    (.argsTotal (π := .many) (by decide) (any 1) .argsDone) (.runsProg (l := 0) type)
  have asAny := Ok.up (M := screen) (p := .runtime) (Γ := [h]) (B := base .any) (.var (i := 0) (e := h) rfl rfl)
    (.subAny type (.safeData (D := Holder) rfl rfl .safeArgsDone)) (s := .type 0) .base
  have freeze := Ok.app (M := screen) (p := .runtime) (Γ := [h]) (T := Prim.ty .freeze) (B := base .any) .prim
    (.argsTotal (π := .many) (by decide) asAny .argsDone) (.runsProg (l := 0) .base)
  have write := Ok.setField (M := screen) (p := .runtime) (Γ := [result, h]) (D := Holder) (i := 0) rfl rfl (.var (i := 1) (e := h) rfl rfl) rfl .here rfl
    (any 2)
  have void {Γ : Ctx} : Ok screen (.runs Γ (base .void) .prog) := .runsProg (l := 0) .base
  have inner := Ok.letProg (π := .many) (l := 0) (B := base .void) (by decide) .base freeze write rfl void
  exact ⟨_, .letProg (π := .many) (l := 0) (B := base .void) (by decide) type made inner rfl void⟩

theorem writeFrozen_never_wrong (n : Nat) : (withFrozen writeFrozen).run n ≠ .wrong := by
  obtain ⟨_, h⟩ := writeFrozen_accepted
  exact Live.never_wrong screen_good h n

/-! ### Effects -/

abbrev askType : Term := plainEffect (base .int) (base .int)
abbrev answerType : Term := pi .many (base .int) (ret .prog (base .int))
/-- `(Resume Int Int)` -/
abbrev resumeType : Term := resumption (base .int) (base .int)

/-- `(+ (perform Ask 5) 1)`, where `Ask` is variable `i` -/
abbrev question (i : Nat) : Term :=
  node (.app .prog) (prim .add) (arg .many (perform (var i) (int 5)) (arg .many (int 1) done))

/-- `(let ((Ask (make-effect))) rest)` -/
def withAsk (rest : Term) : Term :=
  letRun .many false askType (node (.app .prog) (prim .makeEffect) (arg .erased (base .int) (arg .erased (constant (base .int) (base .int)) done))) rest

/-- `(handle (+ (perform Ask 5) 1) ((Ask n k) t))`, where `k` is variable 0 of `t` and `n` is variable 1 -/
def asking (t : Term) : Term :=
  withAsk (node .handle (question 0) (arm .many (var 0) (base .int) resumeType t done))

/-- `(k x)`. A continuation can be used as a function. -/
abbrev resumeWith (x : Term) : Term := node (.app .prog) (up answerType (var 0)) (arg .many x done)

/-- `(+ (k 1) (k 2))` -/
def twice : Term := node (.app .prog) (prim .add) (arg .many (resumeWith (int 1)) (arg .many (resumeWith (int 2)) done))

#guard (asking (resumeWith (var 1))).shown = .value (.int 6)
-- An arm that does not use `k` leaves the body.
#guard (asking (var 1)).shown = .value (.int 5)
-- `k` works once. After that, it is an ordinary error.
#guard (asking twice).shown = .error "continuation used"
#guard (withAsk (question 0)).shown = .error "unhandled effect"

theorem question_ok {M : Module} {Γ : Ctx} {i : Nat} (h : Γ[i]? = some ⟨.many, askType, none, false, false⟩) :
    ∃ U, Ok M (.term .runtime Γ (question i) (base .int) .prog U) :=
  have int {Γ : Ctx} : Ok M (.runs Γ (base .int) .prog) := .runsProg (l := 0) .base
  ⟨_, .app (T := Prim.ty .add) .prim (.argsProg (π := .many) (T := pi .many (base .int) (ret .total (base .int))) (by decide)
    (.perform (Q := base .int) (R := base .int) (.var h rfl) (.lit (l := .int 5)) int)
    (.argsTotal (π := .many) (by decide) (.lit (l := .int 1)) .argsDone)) int⟩

theorem withAsk_ok {M : Module} {rest : Term} {U : Uses}
    (h : Ok M (.term .runtime [⟨.many, askType, none, false, false⟩] rest (base .int) .prog U)) :
    ∃ U, Ok M (.term .runtime [] (withAsk rest) (base .int) .prog U) := by
  have family {Γ : Ctx} : Ok M (.term .erased Γ (constant (base .int) (base .int)) (pi .many (base .int) (ret .total type0)) .total Uses.none) :=
    .lam (.telePi (l := 0) .base (.teleRet .sort)) (.lamsLam (.lamsBody (ε := .total) .base rfl) rfl)
  have type {Γ : Ctx} : Ok M (.term .erased Γ askType type0 .total Uses.none) := .effect .base family
  have made := Ok.app (M := M) (p := .runtime) (Γ := []) (T := Prim.ty .makeEffect) (B := askType) .prim
    (.argsErased (A := type0) .base (.argsErased family .argsDone)) (.runsProg (l := 0) type)
  exact ⟨_, .letProg (π := .many) (l := 0) (B := base .int) (by decide) type made h (by simp [Count.allows]) (.runsProg (l := 0) .base)⟩

/-- Any arm of the right type is allowed. -/
theorem asking_ok {M : Module} {t : Term} {ε : Mode} {U : Uses} (h : Ok M (.term .runtime
    [⟨.many, resumeType, none, false, false⟩, ⟨.many, base .int, none, false, false⟩, ⟨.many, askType, none, false, false⟩] t (base .int) ε U)) :
    ∃ U, Ok M (.term .runtime [] (asking t) (base .int) .prog U) := by
  let ask : Entry := ⟨.many, askType, none, false, false⟩
  obtain ⟨_, body⟩ := question_ok (M := M) (Γ := [ask]) (i := 0) rfl
  exact withAsk_ok (.handle body (.armsArm (l := 0) (B := base .int) (S := base .int) (.var (i := 0) (e := ask) rfl rfl) (.symm (.trans .param .body)) rfl
    (.resumption .base .base) h (by simp [Count.allows]) .armsDone) (.runsProg (l := 0) .base))

theorem resumeWith_ok {M : Module} {Γ : Ctx} {x : Term} {U : Uses} (hx : Ok M (.term .runtime (⟨.many, resumeType, none, false, false⟩ :: Γ) x (base .int) .total U)) :
    ∃ U, Ok M (.term .runtime (⟨.many, resumeType, none, false, false⟩ :: Γ) (resumeWith x) (base .int) .prog U) :=
  ⟨_, .app (T := answerType) (.up (.var (i := 0) (e := ⟨.many, resumeType, none, false, false⟩) rfl rfl) .subResumption (s := .type 0)
      (.tele (.telePi (l := 0) .base (.teleRet .base))))
    (.argsTotal (π := .many) (by decide) hx .argsDone) (.runsProg (l := 0) .base)⟩

theorem resuming_never_wrong (n : Nat) : (asking (resumeWith (var 1))).run n ≠ .wrong := by
  obtain ⟨_, h⟩ := resumeWith_ok (M := {}) (x := var 1) (Γ := [⟨.many, base .int, none, false, false⟩, ⟨.many, askType, none, false, false⟩]) (.var (i := 1) (e := ⟨.many, base .int, none, false, false⟩) rfl rfl)
  obtain ⟨_, h⟩ := asking_ok h
  exact Live.never_wrong (.of_none fun _ => rfl) h n

theorem leaving_never_wrong (n : Nat) : (asking (var 1)).run n ≠ .wrong := by
  obtain ⟨_, h⟩ := asking_ok (M := {}) (t := var 1) (.var (i := 1) (e := ⟨.many, base .int, none, false, false⟩) rfl rfl)
  exact Live.never_wrong (.of_none fun _ => rfl) h n

theorem twice_never_wrong (n : Nat) : (asking twice).run n ≠ .wrong := by
  obtain ⟨_, first⟩ := resumeWith_ok (M := {}) (x := int 1) (Γ := [⟨.many, base .int, none, false, false⟩, ⟨.many, askType, none, false, false⟩]) (.lit (l := .int 1))
  obtain ⟨_, second⟩ := resumeWith_ok (M := {}) (x := int 2) (Γ := [⟨.many, base .int, none, false, false⟩, ⟨.many, askType, none, false, false⟩]) (.lit (l := .int 2))
  obtain ⟨_, h⟩ := asking_ok (M := {}) (t := twice) (.app (T := Prim.ty .add) .prim
    (.argsProg (π := .many) (T := pi .many (base .int) (ret .total (base .int))) (by decide) first
      (.argsProg (π := .many) (T := ret .total (base .int)) (by decide) second .argsDone)) (.runsProg (l := 0) .base))
  exact Live.never_wrong (.of_none fun _ => rfl) h n

theorem unhandled_never_wrong (n : Nat) : (withAsk (question 0)).run n ≠ .wrong := by
  obtain ⟨_, h⟩ := question_ok (M := {}) (Γ := [⟨.many, askType, none, false, false⟩]) (i := 0) rfl
  obtain ⟨_, h⟩ := withAsk_ok h
  exact Live.never_wrong (.of_none fun _ => rfl) h n

/-- `(let ((again (effect/copy k))) (+ (k 1) (again 2)))` -/
def bothWays : Term :=
  letRun .many false resumeType (node (.app .prog) (prim .copy) (arg .erased (base .int) (arg .erased (base .int) (arg .many (var 0) done))))
    (node (.app .prog) (prim .add) (arg .many (node (.app .prog) (up answerType (var 1)) (arg .many (int 1) done))
      (arg .many (resumeWith (int 2)) done)))

/-- `(begin (effect/cancel k) (k 1))` -/
def cancelled : Term :=
  letRun .many false (base .void) (node (.app .prog) (prim .cancel) (arg .erased (base .int) (arg .erased (base .int) (arg .many (var 0) done))))
    (node (.app .prog) (up answerType (var 1)) (arg .many (int 1) done))

#guard (asking bothWays).shown = .value (.int 5)
#guard (asking cancelled).shown = .error "continuation used"

theorem bothWays_never_wrong (n : Nat) : (asking bothWays).run n ≠ .wrong := by
  let k : Entry := ⟨.many, resumeType, none, false, false⟩
  let rest : Ctx := [⟨.many, base .int, none, false, false⟩, ⟨.many, askType, none, false, false⟩]
  have runs {Γ : Ctx} : Ok {} (.runs Γ (base .int) .prog) := .runsProg (l := 0) .base
  have type {Γ : Ctx} : Ok {} (.term .erased Γ resumeType type0 .total Uses.none) := .resumption .base .base
  have copy := Ok.app (M := {}) (p := .runtime) (Γ := k :: rest) (T := Prim.ty .copy) (B := resumeType) .prim
    (.argsErased (A := type0) .base (.argsErased (A := type0) .base
      (.argsTotal (π := .many) (by decide) (.var (i := 0) (e := k) rfl rfl) .argsDone))) (.runsProg (l := 0) type)
  have first := Ok.app (M := {}) (p := .runtime) (Γ := k :: k :: rest) (T := answerType) (B := base .int)
    (.up (.var (i := 1) (e := k) rfl rfl) .subResumption (s := .type 0) (.tele (.telePi (l := 0) .base (.teleRet .base))))
    (.argsTotal (π := .many) (by decide) (.lit (l := .int 1)) .argsDone) runs
  obtain ⟨_, second⟩ := resumeWith_ok (M := {}) (x := int 2) (Γ := k :: rest) (.lit (l := .int 2))
  have sum := Ok.app (B := base .int) (T := Prim.ty .add) .prim
    (.argsProg (π := .many) (T := pi .many (base .int) (ret .total (base .int))) (by decide) first
      (.argsProg (π := .many) (T := ret .total (base .int)) (by decide) second .argsDone)) runs
  obtain ⟨_, h⟩ := asking_ok (M := {}) (t := bothWays)
    (.letProg (π := .many) (l := 0) (B := base .int) (by decide) type copy sum (by simp [Count.allows]) runs)
  exact Live.never_wrong (.of_none fun _ => rfl) h n

/-- `effect/copy` does not get an ordinary function. The library calls its argument with a marker, which an `(-> (Int) Int)` would take for
an `Int`. -/
theorem function_not_resumption : ¬ Ok {} (.sub [] answerType resumeType) := by
  intro h
  let _ : Decls := ⟨fun _ => none⟩
  have facts : Facts {} := fun _ _ h => by cases h
  let f : Term := lam .many (base .int) (body .prog (int 0))
  have made : Ok {} (.term .erased [] f answerType .total Uses.none) := by types
  obtain ⟨P, hP⟩ := Live.typed facts made (.nil var)
  have mem := Live.wider facts h (.nil var) hP ⟨0, .resumption _ _⟩ (Live.member facts made (.nil var) hP)
  obtain ⟨n, x⟩ := mem
  obtain ⟨_, _, e, _, _⟩ := Steps.bind_inv x
  cases e

/-! ### Definitions -/

abbrev testType : Term := pi .many (base .int) (ret .prog (base .bool))

/-- `(lambda ([n Int]) (if (< n 1) last (other (+ n -1))))`, where `other` is variable `i` outside of the function. -/
def alternate (i : Nat) (last : Bool) : Term :=
  lam .many (base .int) (body .prog (ite (isLast 0) (eq (base .bool) (isLast 0) yes) (lit (.bool last)) (eq (base .bool) (isLast 0) no)
    (node (.app .prog) (var (i + 2)) (arg .many (call2 (prim .add) (var 1) (int (-1))) done))))

/-- `(define: (even? [n Int]) -> Bool (if (< n 1) #t (odd? (+ n -1))))`, and `odd?` likewise. Each calls the other one. -/
def parity : List Item :=
  [.declare testType, .declare testType, .run (base .void) (node .assign (var 1) (alternate 0 true)),
    .run (base .void) (node .assign (var 1) (alternate 2 false))]

/-- `(even? k)` -/
def isEven (k : Int) : Term := node (.app .prog) (var 3) (arg .many (int k) done)

#guard (program parity (isEven 4)).shown = .value (.bool true)
#guard (program parity (isEven 7)).shown = .value (.bool false)
-- A call before the definition has run is an ordinary error.
#guard (program (parity.take 3) (node (.app .prog) (var 2) (arg .many (int 4) done))).shown = .error "variable used before its definition"

theorem testType_ok {M : Module} {Γ : Ctx} : Ok M (.tele Γ testType (.type 0)) := .telePi (l := 0) .base (.teleRet .base)

theorem alternate_ok {M : Module} {Γ : Ctx} {i : Nat} (last : Bool) (h : Γ[i]? = some ⟨.many, testType, none, true, false⟩) :
    ∃ U, Ok M (.term .runtime Γ (alternate i last) testType .total U) := by
  let n : Entry := ⟨.many, base .int, none, false, false⟩
  let proof : Entry := ⟨.erased, eq (base .bool) (isLast 0) no, none, false, false⟩
  have bool {Γ : Ctx} : Ok M (.runs Γ (base .bool) .prog) := .runsProg (l := 0) .base
  have test := Ok.app (M := M) (p := .runtime) (Γ := n :: Γ) (f := prim .less) (T := Prim.ty .less) (B := base .bool) .prim
    (.argsTotal (π := .many) (by decide) (.var (i := 0) (e := n) rfl rfl) (.argsTotal (π := .many) (by decide) (.lit (l := .int 1)) .argsDone))
    (.runsTotal (by types))
  have less := Ok.app (M := M) (p := .runtime) (Γ := proof :: n :: Γ) (f := prim .add) (T := Prim.ty .add) (B := base .int) .prim
    (.argsTotal (π := .many) (by decide) (.var (i := 1) (e := n) rfl rfl)
      (.argsTotal (π := .many) (by decide) (.lit (l := .int (-1))) .argsDone))
    (.runsTotal (by types))
  have other := Ok.app (M := M) (p := .runtime) (Γ := proof :: n :: Γ) (f := var (i + 2)) (T := testType) (B := base .bool)
    (.late (i := i + 2) (e := ⟨.many, testType, none, true, false⟩) h rfl) (.argsTotal (π := .many) (by decide) less .argsDone) bool
  have branches := Ok.iteTotal (B := base .bool) test rfl rfl (.asProg (.lit (l := .bool last)) bool) rfl other rfl bool
  exact ⟨_, .lam (s := .type 0) testType_ok (.lamsLam (.lamsBody branches rfl) (by simp [Count.allows]))⟩

theorem runnable {Γ : Ctx} {U : Uses} (h : ∀ e ∈ Γ, e.count ≠ .erased) : Runnable Γ U := fun _ _ hi he => absurd he (h _ (List.mem_of_getElem? hi))

theorem parity_ok (M : Module) : ItemsOk M [] parity
    [⟨.many, base .void, none, false, false⟩, ⟨.many, base .void, none, false, false⟩, ⟨.many, testType, none, true, false⟩,
      ⟨.many, testType, none, true, false⟩] := by
  let f : Entry := ⟨.many, testType, none, true, false⟩
  let unit : Entry := ⟨.many, base .void, none, false, false⟩
  obtain ⟨_, even⟩ := alternate_ok (M := M) (Γ := [f, f]) (i := 0) true rfl
  obtain ⟨_, odd⟩ := alternate_ok (M := M) (Γ := [unit, f, f]) (i := 2) false rfl
  exact .cons (.declare (.tele testType_ok)) (runnable (by simp)) (.cons (.declare (.tele testType_ok)) (runnable (by simp [Item.entry]))
    (.cons (.run (l := 0) .base (.assign (i := 1) (e := f) rfl rfl even)) (runnable (by simp [Item.entry]))
      (.cons (.run (l := 0) .base (.assign (i := 1) (e := f) rfl rfl odd)) (runnable (by simp [Item.entry])) .nil)))

theorem parity_never_wrong (k : Int) (n : Nat) : (program parity (isEven k)).run n ≠ .wrong := by
  let f : Entry := ⟨.many, testType, none, true, false⟩
  let unit : Entry := ⟨.many, base .void, none, false, false⟩
  have main := Ok.app (M := {}) (p := .runtime) (Γ := [unit, unit, f, f]) (B := base .bool) (T := testType) (.late (i := 3) (e := f) rfl rfl)
    (.argsTotal (π := .many) (by decide) (.lit (l := .int k)) .argsDone) (.runsProg (l := 0) .base)
  exact never_wrong_module (.of_none fun _ => rfl) (parity_ok {}) main (runnable (by simp)) n

/-- `(+ x 1)` -/
abbrev plusOne (x : Term) : Term := call2 (prim .add) x (int 1)

/-- `(define-type Count Int)`, `(define: (next [n Count]) -> Count (+ n 1))` and `(theorem: next-4 (= Int (next 4) 5) refl)` -/
def counting : List Item :=
  [.erased type0 (base .int), .known (pi .many (var 0) (ret .total (var 1))) (lam .many (var 0) (body .total (plusOne (var 0)))),
    .erased (eq (base .int) (call1 (var 0) (int 4)) (int 5)) (atom .refl)]

#guard (program counting (call1 (var 1) (int 4))).shown = .value (.int 5)

/-- Later types know what a name stands for, and what a total function computes. -/
theorem counting_ok (M : Module) : ∃ Δ, ItemsOk M [] counting Δ := by
  let count : Entry := ⟨.erased, type0, some (base .int), false, false⟩
  let next : Entry := ⟨.many, pi .many (var 0) (ret .total (var 1)), some (lam .many (var 0) (body .total (plusOne (var 0)))), false, false⟩
  let n : Entry := ⟨.many, var 0, none, false, false⟩
  have name {Γ : Ctx} {i : Nat} (h : Γ[i]? = some count) : Ok M (.term .erased Γ (var i) type0 .total Uses.none) := .var (p := .erased) h rfl
  have same {Γ : Ctx} {i : Nat} (h : Γ[i]? = some count) : Equal Γ (var i) (base .int) := .known h rfl
  have type : Ok M (.tele [count] (pi .many (var 0) (ret .total (var 1))) (.type 0)) := .telePi (l := 0) (name rfl) (.teleRet (l := 0) (name rfl))
  have asInt := Ok.conv (M := M) (p := .runtime) (Γ := [n, count]) (B := base .int) (s := .type 0) (.var (i := 0) (e := n) rfl rfl) (same rfl) .base
  have sum := Ok.app (M := M) (p := .runtime) (Γ := [n, count]) (T := Prim.ty .add) (B := base .int) .prim
    (.argsTotal (π := .many) (by decide) asInt (.argsTotal (π := .many) (by decide) (.lit (l := .int 1)) .argsDone)) (.runsTotal (by types))
  have body := Ok.conv (B := var 1) (s := .type 0) sum (.symm (same rfl)) (name rfl)
  have fn := Ok.lam (M := M) (p := .runtime) (Γ := [count]) (s := .type 0) type (.lamsLam (.lamsBody body rfl) rfl)
  have four := Ok.conv (M := M) (p := .erased) (Γ := [next, count]) (B := var 1) (s := .type 0) (.lit (l := .int 4)) (.symm (same rfl)) (name rfl)
  have call := Ok.app (M := M) (p := .erased) (Γ := [next, count]) (T := pi .many (var 1) (ret .total (var 2))) (B := var 1)
    (.var (i := 0) (e := next) rfl rfl) (.argsTotal (π := .many) (by decide) four .argsDone) (.runsTotal (by types))
  have callInt := Ok.conv (B := base .int) (s := .type 0) call (same rfl) .base
  have statement := Ok.eqType (M := M) (l := 0) .base callInt (.lit (p := .erased) (l := .int 5))
  -- `(next 4)` unfolds to `(+ 4 1)`, and that is `5`.
  have unfold : Equal [next, count] (call1 (var 0) (int 4)) (int 5) :=
    .trans (.node (.known (i := 0) (e := next) rfl rfl) .refl) (.trans .param (.trans .body (.prim (.add 4 1))))
  exact ⟨_, .cons (.erased .sort .base) (fun _ _ h => by simp at h)
    (.cons (.known (l := 0) (.tele type) fn) (fun i e hi _ => by
      match i with
      | 0 => rfl
      | i + 1 => simp at hi)
      (.cons (.erased statement (.refl statement (.sameRuns callInt .lit unfold))) (fun _ _ _ _ => rfl) .nil))⟩

/-- A definition cannot prove `False` by mentioning itself. -/
theorem selfProof_refused (M : Module) (hM : Accepted M) {Δ : Ctx} : ¬ ItemsOk M [] [.erased (atom .false) (var 0)] Δ := no_circular_proof hM

/-! ### Types that would break total code

With each of these, total code could run forever or prove `False`. -/

section
variable {M : Module} {G : Nat → Option Data} {d params l fields : Nat} {D : Data} {Γ Δ : Ctx} {uses cells : List Bool} {mutable : Bool} {A B T : Term}

/-- An immutable field has a type that is known without the group, or one that `Recursive` allows. -/
theorem first_field {π : Count} (h : FieldsOk M G d D params l Γ Δ uses fields mutable (pi π A T) (false :: cells)) :
    ((∃ s, Ok M (.term .erased Γ A (sort s) .total Uses.none)) ∨ Recursive M G D l uses Γ Δ (.type A)) ∧
      ∃ Γ' Δ' uses', FieldsOk M G d D params l Γ' Δ' uses' (fields + 1) mutable T cells := by
  generalize hX : pi π A T = X at h
  generalize hc : false :: cells = c at h
  cases h with
  | proof hA _ h | erased hA _ h | field hA _ _ h => cases hX; cases hc; exact ⟨.inl ⟨_, hA⟩, _, _, _, h⟩
  | recursive _ hA h => cases hX; cases hc; exact ⟨.inr hA, _, _, _, h⟩
  | cell => cases hc
  | done => cases hX

/-- What a total function takes has to be known without the group. -/
theorem recursive_total {π : Count} (h : Recursive M G D l uses Γ Δ (.type (pi π A (ret .total B)))) :
    ∃ s, Ok M (.term .erased Γ A (sort s) .total Uses.none) := by
  cases h with
  | plain hA => exact parameter_type hA
  | program _ h => cases h with | takes _ h | takesPlain _ _ h => cases h
  | function _ h => cases h with | needs h => exact ⟨_, h⟩

end

/-- `(struct: Bad ([run (=> (Bad) Never)]))` -/
def Bad : Data where
  ty := ret .total type0
  ctors := [⟨pi .many (pi .many (dataType 0 done) (ret .total (base .never))) (ret .total (dataType 0 done)), [false]⟩]

theorem bad_refused : ¬ Accepted { data := fun | 0 => some Bad | _ => none } := by
  intro h
  obtain ⟨_, _, _, _, ctors⟩ := h 0 Bad rfl
  obtain ⟨_, made⟩ := ctors _ (.head _)
  cases made with
  | fields made =>
    obtain ⟨_, hA⟩ := (first_field made).1.elim (fun ⟨_, h⟩ => parameter_type h) recursive_total
    exact no_unknown_type rfl hA

/-- `(struct: (a) Pred ([test (=> (a) Bool)]))`, which claims to use `a` positively or not -/
def Pred (positive : Bool) : Data where
  ty := pi .erased type0 (ret .total type0)
  ctors := [⟨pi .erased type0 (pi .many (pi .many (var 0) (ret .total (base .bool))) (ret .total (dataType 0 (arg .erased (var 1) done)))), [false, false]⟩]
  positive := [positive]

/-- The claim is checked. -/
theorem pred_not_positive : ¬ Accepted { data := fun | 0 => some (Pred true) | _ => none } := by
  intro h
  obtain ⟨_, _, _, _, ctors⟩ := h 0 (Pred true) rfl
  obtain ⟨_, made⟩ := ctors _ (.head _)
  cases made with
  | fixed h => cases h
  | positive _ made =>
    cases made with
    | fields made =>
      obtain ⟨_, hA⟩ := (first_field made).1.elim (fun ⟨_, h⟩ => parameter_type h) recursive_total
      let _ : Decls := ⟨fun _ => none⟩
      have no_data : Facts (Module.before { data := fun | 0 => some (Pred true) | _ => none } 0) := fun d D h => by simp [Module.before] at h
      obtain ⟨P, ⟨l, hP⟩, _⟩ := (sound no_data hA rfl (cons (int 5) var) (cons (int 5) var) (hidden_fits (.nil _ _) _ _)).sort.same.means
      rcases Interp.atom_inv hP with ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩ <;> cases h

/-- `(struct: Hidden ([pred (Pred Hidden)]))`: as `Bad`, with the arrow inside of another type -/
def Hidden : Data where
  ty := ret .total type0
  ctors := [⟨pi .many (dataType 0 (arg .erased (dataType 1 done) done)) (ret .total (dataType 1 done)), [false]⟩]
  group := 1

theorem hidden_refused : ¬ Accepted { data := fun | 0 => some (Pred false) | 1 => some Hidden | _ => none } := by
  intro h
  obtain ⟨_, _, _, _, ctors⟩ := h 1 Hidden rfl
  obtain ⟨_, made⟩ := ctors _ (.head _)
  let M : Module := { data := fun | 0 => some (Pred false) | 1 => some Hidden | _ => none }
  let _ : Decls := ⟨(M.before 1).data⟩
  have facts : Facts (M.before 1) := facts_of_accepted (h.before 1) fun _ _ h => h
  -- `Hidden` itself has no meaning yet.
  have unknown {s : Level} (hA : Ok (M.before 1) (.term .erased [] (dataType 1 done) (sort s) .total Uses.none)) : False := by
    obtain ⟨P, ⟨l, hP⟩, _⟩ := (sound facts hA rfl var var (.nil _ _)).sort.same.means
    obtain ⟨_, _, h, _⟩ := Interp.data_inv (univ_good _) .done hP
    cases h
  -- A meaning for `(Pred Hidden)` would need one for `Hidden`.
  have no_field {s : Level} (hA : Ok (M.before 1) (.term .erased [] (dataType 0 (arg .erased (dataType 1 done) done)) (sort s) .total
      Uses.none)) : False := by
    obtain ⟨P, ⟨l, hP⟩, _⟩ := (sound facts hA rfl var var (.nil _ _)).sort.same.means
    obtain ⟨_, _, hD, _, hR, _⟩ := Interp.data_inv (univ_good _) (.arg .done) hP
    cases hD
    obtain ⟨_, _, hT, _⟩ := Interp.fieldsPi_inv (hR 0 _ rfl)
    obtain ⟨_, hC, _⟩ := Interp.function_inv (b := false) (n := 1) rfl hT
    obtain ⟨_, _, hH, _⟩ := Interp.pi_inv hC
    obtain ⟨_, _, h, _⟩ := Interp.data_inv (univ_good _) .done hH
    cases h
  cases made with
  | fields made =>
    rcases (first_field made).1 with ⟨_, hA⟩ | h
    · exact no_field hA
    · cases h with
      | plain hA => exact no_field hA
      | program _ h => cases h
      | function _ h => cases h
      | group hE => cases hE
      | data hE _ h =>
        cases hE
        cases h with
        | fixed _ hp => exact unknown (s := .type 0) hp
        | nested h => cases h

/-- `(struct: Open ([count Int #:mutable]))`, which claims that its values may enter `Any` -/
def Open : Data where
  ty := ret .total type0
  ctors := [⟨pi .many (base .int) (ret .prog (dataType 0 done)), [true]⟩]
  safe := true

/-- Untyped code could write a string into `count`, so the claim is refused. -/
theorem open_refused : ¬ Accepted { data := fun | 0 => some Open | _ => none } := by
  intro h
  obtain ⟨_, _, _, _, ctors⟩ := h 0 Open rfl
  obtain ⟨_, made⟩ := ctors _ (.head _)
  cases made with
  | fields made =>
    generalize hX : pi .many (base .int) (ret .prog (dataType 0 done)) = X at made
    cases made with
    | cell _ safe =>
      have content := (Term.bind.inj hX).2.1
      subst content
      exact absurd (base_inj (safe rfl)) (by decide)

/-- `(struct: Caller ([run (=> (Carrier) Never)]))` -/
def Caller : Data where
  ty := ret .total type0
  ctors := [⟨pi .many (pi .many (dataType 1 done) (ret .total (base .never))) (ret .total (dataType 0 done)), [false]⟩]

/-- `(struct: Carrier ([caller Caller]))`: as `Bad`, in two steps -/
def Carrier : Data where
  ty := ret .total type0
  ctors := [⟨pi .many (dataType 0 done) (ret .total (dataType 1 done)), [false]⟩]

/-- A group gives no way around the rule. -/
theorem group_refused : ¬ Accepted { data := fun | 0 => some Caller | 1 => some Carrier | _ => none } := by
  intro h
  obtain ⟨_, _, _, _, ctors⟩ := h 0 Caller rfl
  obtain ⟨_, made⟩ := ctors _ (.head _)
  cases made with
  | fields made =>
    obtain ⟨_, hA⟩ := (first_field made).1.elim (fun ⟨_, h⟩ => parameter_type h) recursive_total
    exact no_unknown_type rfl hA

/-- `(struct: Chain ([next (U Chain Nil)] [same (= next next)]))` -/
def Chain : Data where
  ty := ret .total type0
  ctors := [⟨pi .many (nullable (dataType 0 done)) (pi .erased (eq (nullable (dataType 0 done)) (var 0) (var 0)) (ret .total (dataType 0 done))),
    [false, false]⟩]

/-- The type of a later field cannot mention a field that contains the type itself. Lean refuses such types too. -/
theorem chain_refused : ¬ Accepted { data := fun | 0 => some Chain | _ => none } := by
  intro h
  obtain ⟨_, _, _, _, ctors⟩ := h 0 Chain rfl
  obtain ⟨_, made⟩ := ctors _ (.head _)
  have unknown {Γ : Ctx} {S : Term} (hA : Ok (Module.before { data := fun | 0 => some Chain | _ => none } 0) (.term .erased Γ
      (eq (nullable (dataType 0 done)) (var 0) (var 0)) S .total Uses.none)) : False := by
    obtain ⟨_, h⟩ := equation_type hA
    obtain ⟨_, h⟩ := nullable_type h
    exact no_unknown_type rfl h
  cases made with
  | fields made =>
    obtain ⟨_, _, _, _, rest⟩ := first_field made
    rcases (first_field rest).1 with ⟨_, hA⟩ | hA
    · exact unknown hA
    · cases hA with
      | plain hA => exact unknown hA
      | program _ h | function _ h => cases h

/-! ## Untyped code -/

section
open Code

abbrev Code.num (n : Int) : Code := .lit (.int n)
abbrev Code.text (t : String) : Code := .lit (.string t)
abbrev Code.call1 (f a : Code) : Code := .call f (.cons a .nil)
/-- `(begin a b)`, where `b` counts one more variable. -/
abbrev Code.andThen (a b : Code) : Code := .letIn a b

/-- Coroutines, as a program of the untyped language. `(make-coroutine f)` returns a function that resumes the coroutine, and `yield` is the
effect in the variable outside. The box holds what runs next. A resume that is not allowed is an ordinary error.

```text
(lambda (f)
  (let ((next (box #nil)))
    (set-box! next (lambda (v) (handle (f v) ((yield value k) (set-box! next k) value))))
    (lambda (v) ((unbox next) v))))
``` -/
def makeCoroutine : Code :=
  .fn 1 (.letIn (.box (.lit .nil)) (.andThen
    (.setBox (.var 0) (.fn 1 (.handle (.var 3) (.call1 (.var 2) (.var 0)) (.andThen (.setBox (.var 3) (.var 0)) (.var 2)))))
    (.fn 1 (.call1 (.unbox (.var 2)) (.var 0)))))

/-- Resumes a coroutine with 1 and then with 10. Its body is `(lambda (a) (+ a (yield (+ a 1))))`. -/
def coroutineSum (rest : Code) : Code :=
  .letIn .makeEffect (.letIn makeCoroutine (.letIn
    (.call1 (.var 0) (.fn 1 (.op2 .add (.var 0) (.perform (.var 2) (.op2 .add (.var 0) (.num 1))))))
    (.andThen (.op2 .add (.call1 (.var 0) (.num 1)) (.call1 (.var 0) (.num 10))) rest)))

#guard ((coroutineSum (.var 0)).embed id).shown = .value (.int 13)
-- The coroutine has ended.
#guard ((coroutineSum (.call1 (.var 1) (.num 5))).embed id).shown = .error "continuation used"

theorem coroutine_never_wrong (n : Nat) : ((coroutineSum (.var 0)).embed id).run n ≠ .wrong :=
  untyped_never_wrong (M := {}) (.of_none fun _ => rfl) .nil (Δ := []) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
    (by simp [coroutineSum, makeCoroutine, Code.Scoped, Codes.Scoped]) n

/-- `(area 5)`, `(area shape)` and `(table-ref shape 0)` in untyped code. The typed module exports `areaAny` and the shape `(Square 4)`. -/
abbrev exports : List Item := [.known (pi .many (base .any) (ret .prog (base .int))) areaAny, .known shape (square (int 4))]

abbrev readSide : Code := .op2 .read (.var 0) (.num 0)

#guard (program exports ((Code.call1 (.var 1) (.var 0)).embed id)).shown = .value (.int 4)
#guard (program exports ((Code.call1 (.var 1) (.text "a")).embed id)).shown = .value (.int 0)
#guard (program exports (readSide.embed id)).shown = .value (.int 4)
#guard (program exports ((Code.op2 .read (.var 0) (.num 7)).embed id)).shown = .value .nil
-- The attacks of untyped code are ordinary errors.
#guard (program exports ((Code.write (.var 0) (.num 0) (.text "a")).embed id)).shown = .error "immutable"
#guard (program exports ((Code.write (.var 0) (.num 7) (.text "a")).embed id)).shown = .error "sealed"
#guard (program exports ((Code.unbox (.var 0)).embed id)).shown = .error "wrong type"
#guard (program exports ((Code.perform (.var 0) (.num 1)).embed id)).shown = .error "wrong type"
#guard (program exports ((Code.op2 .add readSide (.text "a")).embed id)).shown = .error "wrong type"

theorem exports_ok : ItemsOk shapes [] exports [⟨.many, shape, some (square (int 4)), false, false⟩,
    ⟨.many, pi .many (base .any) (ret .prog (base .int)), some areaAny, false, false⟩] := by
  obtain ⟨_, h⟩ := areaAny_accepted
  obtain ⟨_, hs⟩ := square_ok (p := .runtime) (Γ := [Item.entry (.known (pi .many (base .any) (ret .prog (base .int))) areaAny)]) 4
  have empty {Γ : Ctx} {U : Uses} (h : ∀ i (e : Entry), Γ[i]? = some e → e.count ≠ .erased) : Runnable Γ U := fun i e hi he => absurd he (h i e hi)
  refine .cons (.known (l := 0) (.tele (.telePi (l := 0) .base (.teleRet .base))) h) (empty fun i e hi => by simp at hi)
    (.cons (.known (l := 0) (shape_ok rfl) hs) (empty fun i e hi => ?_) .nil)
  match i with
  | 0 => cases hi; exact fun h => by cases h
  | i + 1 => simp at hi

/-- **No untyped code** that uses the two exports makes the typed code go wrong. -/
theorem exports_never_wrong {c : Code} (h : c.Scoped shapes [.plain, .plain]) (n : Nat) : (program exports (c.embed id)).run n ≠ .wrong := by
  refine untyped_never_wrong shapes_good exports_ok (fun i kind hi => ?_) (fun i e hi he => ?_) h n
  · match i with
    | 0 =>
      cases hi
      exact ⟨_, rfl, ⟨fun _ h => by simp [Free] at h, fun _ => .subAny (shape_ok rfl) (.safeData (D := Shape) rfl rfl .safeArgsDone)⟩,
        fun h => (by cases h), fun h => by cases h⟩
    | 1 =>
      cases hi
      have type {Γ : Ctx} : Ok shapes (.term .erased Γ (pi .many (base .any) (ret .prog (base .int))) type0 .total Uses.none) :=
        .tele (.telePi (l := 0) .base (.teleRet .base))
      exact ⟨_, rfl, ⟨fun _ h => by simp [Free] at h, fun _ => .subAny type (.safePi (.safeRet .safeBase))⟩, fun h => (by cases h), fun h => by cases h⟩
    | i + 2 => simp at hi
  · match i with
    | 0 | 1 => cases hi; cases he
    | i + 2 => simp at hi
end

/-- `(struct: (a) Wrap ([content a]))`, which makes no claim about how it uses `a` -/
def Wrap : Data where
  ty := pi .erased type0 (ret .total type0)
  ctors := [⟨pi .erased type0 (pi .many (var 0) (ret .total (dataType 0 (arg .erased (var 1) done)))), [false, false]⟩]
  safe := true

abbrev intFn : Term := pi .many (base .int) (ret .total (base .int))

/-- `(struct: Leak ([wrap (Wrap (=> (Int) Int))]))`, which claims that its values may enter `Any` -/
def Leak : Data where
  ty := ret .total type0
  ctors := [⟨pi .many (dataType 0 (arg .erased intFn done)) (ret .total (dataType 1 done)), [false]⟩]
  safe := true
  group := 1

/-- `(table-ref (table-ref leak 0) 1)`: untyped code would get the function and could call it with a string. -/
def leaked (argument : Code) : Term :=
  letRun .many false (base .any) (call1 (atom (.ctor 1 0 [false])) (app (atom (.ctor 0 0 [false, false]))
    (arg .erased intFn (arg .many (lam .many (base .int) (body .total (call2 (prim .add) (var 0) (int 1)))) done))))
    ((Code.call1 (.op2 .read (.op2 .read (.var 0) (.num 0)) (.num 1)) argument).embed id)

#guard (leaked (.num 1)).shown = .value (.int 2)
#guard (leaked (.text "a")).shown = .wrong

/-- So the claim is refused. -/
theorem leak_refused : ¬ Accepted { data := fun | 0 => some Wrap | 1 => some Leak | _ => none } := by
  intro h
  obtain ⟨_, _, _, _, ctors⟩ := h 1 Leak rfl
  obtain ⟨_, made⟩ := ctors _ (.head _)
  have no_function {M : Module} {Γ : Ctx} : ¬ Ok M (.anySafe Γ intFn) := parameter_not_safe (by decide)
  have no_wrap {M : Module} {Γ : Ctx} : ¬ Ok M (.anySafe Γ (dataType 0 (arg .erased intFn done))) := by
    intro h
    obtain ⟨_, steps, form⟩ := safe_form h
    obtain ⟨_, rfl, inner⟩ := data_steps steps
    obtain ⟨_, _, rfl, hA, _⟩ := Steps.node_inv rfl inner
    cases form with
    | data _ forms =>
      cases forms with
      | arg steps form =>
        obtain ⟨_, _, rfl, hA, _⟩ := (hA.trans steps).bind_inv
        cases hA.atom_inv
        cases form
  cases made with
  | fields made =>
    generalize hX : pi .many (dataType 0 (arg .erased intFn done)) (ret .total (dataType 1 done)) = X at made
    generalize hc : [false] = cells at made
    cases made with
    | field _ _ safe => cases hX; exact no_wrap (safe rfl)
    | cell => cases hc
    | recursive _ h =>
      cases hX
      cases h with
      | plain _ _ safe => exact no_wrap (safe rfl)
      | program _ h | function _ h => cases h
      | group hE => cases hE
      | data hE _ h =>
        cases hE
        cases h with
        | fixed _ _ safe => exact no_function (safe rfl).1
        | nested h => cases h
    | _ => cases hX

/-- Untyped code must not get the type of a `struct:`. If it called the constructor with a value of a wrong type, `area` would go wrong. So
`make-typed-table` has to refuse such a type, or check the fields (Gate A in the plan). -/
def forged : Term := app area (arg .many (node .appAny (atom (.ctor 0 0 [false])) (arg .many (lit (.string "a")) done)) done)

#guard forged.shown = .wrong

end Typekernel.Core
