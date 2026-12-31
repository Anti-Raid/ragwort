import Typekernel.Examples
import Typekernel.NumberExamples
import Typekernel.Containers
import Typekernel.Cleanup
import Typekernel.Functions
import Typekernel.Total
import Typekernel.Conversions
import Typekernel.Answers
import Typekernel.LocalState

/-!
# Programs for the Rust kernel

The programs that are proven to be accepted or refused, as text. The tests of `plugins/typed-ragwort/kernel` read `examples/programs.txt` and have to agree. `ExportPrograms.lean`
writes that file, and the build fails in `ExportCheck.lean` if it is old.
-/

namespace Typekernel

def Mode.text : Mode → String
  | .total => "total"
  | .prog => "prog"

def Count.text : Count → String
  | .erased => "erased"
  | .once => "once"
  | .many => "many"

def Base.text : Base → String
  | .any => "Any" | .never => "Never" | .int => "Int" | .number => "Number" | .string => "String" | .bool => "Bool" | .void => "Void" | .nil => "Nil"
  | .none => "None" | .bigInt => "BigInt" | .float => "Float"
  | .other kind => s!"(other {kind})"

def flag (b : Bool) : String := if b then "#t" else "#f"

def flags (bs : List Bool) : String := "(" ++ " ".intercalate (bs.map flag) ++ ")"

/-- Literals that the examples do not use have no text, so the Rust reader stops at them. -/
def Lit.text : Lit → String
  | .int n => s!"(int {n})"
  | .big n => s!"(big {n})"
  | .string t => s!"(string {t.quote})"
  | .bool b => flag b
  | .void => "#void" | .nil => "#nil" | .none => "#none"
  | .other kind n => s!"(symbol {kind} {n})"
  | _ => "(unknown-literal)"

def NumOp.text : NumOp → String
  | .add => "add" | .sub => "sub" | .mul => "mul" | .div => "div" | .less => "less" | .equal => "equal"

def NumRow.text : NumRow → String
  | .fixed => "fixed" | .exact => "exact" | .float => "float" | .number => "number"

def Prim.text : Prim → String
  | .arith op row => s!"(arith {op.text} {row.text})"
  | .same kind => s!"(same {kind})"
  | .is b => s!"(is {b.text})"
  | .stringLength => "(prim string-length)" | .isNil => "(prim is-nil)" | .truthy => "(prim truthy)" | .box => "(prim box)" | .unbox => "(prim unbox)"
  | .setBox => "(prim set-box)" | .sameBox => "(prim same-box)" | .freeze => "(prim freeze)" | .copyTable => "(prim copy-table)" | .read => "(prim read)"
  | .write => "(prim write)" | .asBox => "(prim as-box)" | .asEffect => "(prim as-effect)" | .raise => "(prim raise)" | .callcc => "(prim callcc)"
  | .makeEffect => "(prim make-effect)" | .copy => "(prim copy)" | .cancel => "(prim cancel)"
  | .host .. => "(unknown-prim)"

/-- Each form has the name of its variant in `Term` of the Rust kernel, and the same parts. -/
def Term.text : Term → String
  | var i => s!"{i}"
  | atom (.sort (.type l)) => s!"(type {l})"
  | atom (.sort (.prop l)) => s!"(prop {l})"
  | atom (.base b) => b.text
  | atom (.lit l) => l.text
  | atom (.prim p) => p.text
  | atom (.data d) => s!"(data {d})"
  | atom (.ctor d c _) => s!"(ctor {d} {c})"
  | atom (.isData d) => s!"(is-data {d})"
  | atom .false => "False"
  | atom .refl => "refl"
  | atom .done => "done"
  | atom .hole => "(hole)"
  | atom (.address n) => s!"(address {n})"
  | bind (.pi π) A T => s!"(pi {π.text} {A.text} {T.text})"
  | bind (.lam π) A t => s!"(lam {π.text} {A.text} {t.text})"
  | bind .such A t => s!"(such {A.text} {t.text})"
  | bind .recVar A (node .recIn t u) => s!"(let-rec {A.text} {t.text} {u.text})"
  | bind .recVar A (node .declare u _) => s!"(declare {A.text} {u.text})"
  | node (.ret ε) B _ => s!"(ret {ε.text} {B.text})"
  | node .all B _ => s!"(all {B.text})"
  | node (.body ε) t _ => s!"(body {ε.text} {t.text})"
  | node (.app ε) f as => s!"(app {ε.text} {f.text} {as.text})"
  | node .appAny f as => s!"(app-any {f.text} {as.text})"
  | node (.arg π) a rest => s!"(arg {π.text} {a.text} {rest.text})"
  | node .boxOf A _ => s!"(box-of {A.text})"
  | node .nullable A _ => s!"(nullable {A.text})"
  | node .effect Q F => s!"(effect {Q.text} {F.text})"
  | node .resumption R B => s!"(resumption {R.text} {B.text})"
  | node .eq A (node .sides a b) => s!"(eq {A.text} {a.text} {b.text})"
  | node .part (node .sides A y) (node .sides B x) => s!"(part {A.text} {y.text} {B.text} {x.text})"
  | node (.fix n) F _ => s!"(fix {n} {F.text})"
  | node (.again n) F _ => s!"(again {n} {F.text})"
  | node .ite b (node .branches (bind .branch P t) (bind .branch Q u)) => s!"(ite {b.text} {P.text} {t.text} {Q.text} {u.text})"
  | node (.mat n) v arms => s!"(match {n} {v.text} {arms.text})"
  | node .case arm rest => s!"(case {arm.text} {rest.text})"
  | node (.field i) v _ => s!"(field {i} {v.text})"
  | node (.setField i) v a => s!"(set-field {i} {v.text} {a.text})"
  | node (.letIn _ .total) t (bind (.letVar π false) A u) => s!"(let {π.text} {A.text} {t.text} {u.text})"
  | node (.letIn _ .prog) t (bind (.letVar π assigned) A u) => s!"(let-run {π.text} {flag assigned} {A.text} {t.text} {u.text})"
  | node .assign x a => s!"(assign {x.text} {a.text})"
  | node .up B t => s!"(up {B.text} {t.text})"
  | node .the B t => s!"(the {B.text} {t.text})"
  | node .down B (node .evidence x q) => s!"(down {B.text} {x.text} {q.text})"
  | node .proof q _ => s!"(proof {q.text})"
  | node .absurd A q => s!"(absurd {A.text} {q.text})"
  | node .perform f a => s!"(perform {f.text} {a.text})"
  | node .handle t arms => s!"(handle {t.text} {arms.text})"
  | node .arms (node .arm f (bind .request Q (bind (.resume π) K t))) rest => s!"(arm {π.text} {f.text} {Q.text} {K.text} {t.text} {rest.text})"
  | node .guard t (bind .caught _ h) => s!"(guard {t.text} {h.text})"
  | node (.assert b) t _ => s!"(assert {b.text} {t.text})"
  | node .sides a b => s!"(sides {a.text} {b.text})"
  | _ => "(unknown-form)"

def Ctor.text (c : Ctor) : String := s!"(ctor {c.ty.text} {flags c.cells})"

def Data.text (D : Data) : String :=
  s!"(data {D.ty.text} {flags D.positive} {flag D.safe} {flags D.exact} {flags D.covariant} {D.group} {" ".intercalate (D.ctors.map Ctor.text)})"

/-- All types of a module that numbers its types from 0. -/
def Module.text (M : Module) : String := "\n ".intercalate ((List.range 10).filterMap fun d => (M.data d).map Data.text)

/-- Writes the type `B` on each `if`, `match`, `guard` and `handle` that has it. The Rust kernel does not find the types of these forms itself. In untyped code, all
of them have the type `Any`. -/
def Term.annotated : Term → Term → Term
  | node g a b, B =>
    let t := node g (a.annotated B) (b.annotated B)
    match g, b with
    -- An `if` between two basic types is a type.
    | .ite, node .branches (bind .branch _ (atom (.base _))) _ => the type0 t
    | .ite, _ | .mat _, _ | .guard, _ | .handle, _ => the B t
    | _, _ => t
  | bind g a b, B => bind g (a.annotated B) (b.annotated (B.shift 1))
  | t, _ => t

namespace Core.Export

open Term

/-- `t` has the type `A` in the module `M`, at run time. -/
def accepted (name : String) (M : Module) (t A : Term) (ε : Mode) : String :=
  s!"(accepted {name.quote} ({M.text})\n {ε.text}\n {A.text}\n {t.text})\n"

/-- The same for a program in which each `if`, `match` and `handle` has the type `Int`. -/
def withInts (name : String) (M : Module) (t A : Term) (ε : Mode) : String := accepted name M (t.annotated (base .int)) A ε

def refused (name : String) (M : Module) (t A : Term) : String := s!"(refused {name.quote} ({M.text})\n {A.text}\n {t.text})\n"

/-- The rules for declarations refuse the module. -/
def noModule (name : String) (M : Module) : String := s!"(refused-module {name.quote} ({M.text}))\n"

/-- The exports of `Examples.lean`, whose `if` and `match` have the type `Int`. -/
def typedExports : List Item := [.known (pi .many (base .any) (ret .prog (base .int))) (areaAny.annotated (base .int)), .known shape (square (int 4))]

/-- As `flipped`, with the place in the type that changes written out: `z = r` for `z`. -/
def writtenFlipped (b : Bool) : Term := down (app (lam .many (base .bool) (body .total (eq (base .bool) (var 0) (var 3)))) (arg .many (lit (.bool b)) done)) (atom .refl) (var 0)

/-- As `asked`, with `writtenFlipped`. -/
def writtenAsked : Term :=
  letRun .many false askEither (node (.app .prog) (prim .makeEffect) (arg .erased (base .bool) (arg .erased intOrString done)))
    (node .handle (node (.app .prog) (prim .add) (arg .many (perform (var 0) yes) (arg .many (int 1) done)))
      (arm .many (var 0) (base .bool) (resumption (answerTo intOrString (var 0)) (base .int))
        (ite (var 1) (eq (base .bool) (var 1) yes) (giveAnswer (int 5) (writtenFlipped true))
          (eq (base .bool) (var 1) no) (giveAnswer (lit (.string "five")) (writtenFlipped false))) done))

/-- Untyped code after some definitions. -/
def untyped (name : String) (M : Module) (items : List Item) (c : Code) : String :=
  accepted name M (program items ((c.embed id).annotated (base .any))) (base .any) .prog

abbrev intType : Term := base .int

/-- All of these are proven, by the theorem with this name or by the one that is named in the comment. -/
def programs : List String := [
  accepted "inc" {} inc (pi .many (base .any) (ret .total intType)) .total,
  withInts "incText" {} incText intType .total,
  accepted "countdown" {} countdown intType .prog,
  accepted "assignX" {} assignX intType .prog,
  accepted "sameBoxFn" {} (lam .many intBox (lam .many intBox (body .total (sameBox (var 1) (var 0))))) (pi .many intBox (pi .many intBox (ret .total (base .bool)))) .total,
  accepted "twoBoxes" {} (twoBoxes 0) (base .bool) .prog,
  accepted "area" shapes area (pi .many shape (ret .total intType)) .total,
  withInts "areaAny" shapes areaAny (pi .many (base .any) (ret .prog intType)) .total,
  accepted "firstOfPair" pairs firstOfPair intType .total,
  accepted "lengthOf3" forest lengthOf3 intType .prog,
  accepted "firstChild" forest firstChild intType .total,
  withInts "firstOfFolder" menu firstOfFolder intType .prog,
  withInts "followed" menu followed intType .total,
  accepted "clickWidget" screen clickWidget intType .prog,
  accepted "clickButton" screen (clickButton clickAgain) intType .prog,
  withInts "ownParent" screen ownParent intType .prog,
  accepted "writeFrozen" screen (withFrozen writeFrozen) (base .void) .prog,
  -- Effects: `resuming_never_wrong`, `leaving_never_wrong`, `twice_never_wrong` and so on
  withInts "resuming" {} (asking (resumeWith (var 1))) intType .prog,
  withInts "leaving" {} (asking (var 1)) intType .prog,
  withInts "twice" {} (asking twice) intType .prog,
  withInts "unhandled" {} (withAsk (question 0)) intType .prog,
  withInts "bothWays" {} (asking bothWays) intType .prog,
  withInts "cancelled" {} (asking cancelled) intType .prog,
  withInts "asked" {} writtenAsked intType .prog,
  -- Modules: `parity_ok` and `counting_ok`
  accepted "parity" {} (program parity (isEven 4)) (base .bool) .prog,
  accepted "counting" {} (program counting (int 0)) intType .total,
  -- Containers, functions, numbers
  accepted "widened" containers widened (listOf (base .any)) .prog,
  accepted "makeTable" containers makeTable makeTableType .total,
  accepted "withAfter" {} withAfter withAfterType .total,
  accepted "addTo" functions addTo (clausesOf oneInt twoInts) .total,
  accepted "callsAddTo" functions callsAddTo intType .total,
  accepted "callsFirstOf" functions callsFirstOf intType .total,
  accepted "sumOfResults" functions sumOfResults intType .total,
  accepted "addBig" {} addBig (pi .many intType (pi .many intType (ret .total (base .bigInt)))) .total,
  accepted "listLength" containers listLength listLengthType .total,
  accepted "sumTo" {} sumTo sumToType .total,
  accepted "pairToList" containers pairToList (pi .erased type0 (pi .many (pairOf (var 0) (listOf (var 0))) (ret .total (listOf (var 1))))) .total,
  -- Untyped code: `embed_ok`
  untyped "coroutine" {} [] (coroutineSum (.var 0)),
  untyped "endedCoroutine" {} [] (coroutineSum (.call1 (.var 1) (.num 5))),
  untyped "callExport" shapes typedExports (.call1 (.var 1) (.var 0)),
  untyped "readExport" shapes typedExports readSide,
  untyped "writeExport" shapes typedExports (.write (.var 0) (.num 0) (.text "a")),
  untyped "notABox" shapes typedExports (.unbox (.var 0)),
  untyped "notAnEffect" shapes typedExports (.perform (.var 0) (.num 1)),
  untyped "testExport" shapes typedExports (.ite (.isData 0 (.var 0)) (.num 1) (.text "a")),
  untyped "guarded" {} [] (.guard (.op2 .add (.num 1) (.text "a")) (.var 0)),
  untyped "escape" {} [] (.callcc (.fn 1 (.call1 (.var 0) (.num 1)))),
  untyped "loop" {} [] (.letRec (.fn 1 (.call1 (.var 1) (.var 0))) (.call1 (.var 0) (.num 1))),
  untyped "assigned" {} [] (.letIn (.num 1) (.andThen (.assign 0 (.text "a")) (.var 1))),
  untyped "copied" {} [] (.letIn .makeEffect (.handle (.var 0) (.perform (.var 0) (.num 1)) (.letIn (.copy 0) (.andThen (.cancel 1) (.call1 (.var 1) (.num 2)))))),
  -- `ints_refused`: untyped code would write a string into a `(Vector Int)`.
  refused "intsToAny" containers (lam .many (vectorOf intType) (body .total (up (base .any) (var 0)))) (pi .many (vectorOf intType) (ret .total (base .any))),
  -- `typedClause_refused`
  refused "typedClause" functions (lam .many (clausesOf (ret .prog (base .any)) oneInt) (body .total (up (base .any) (var 0))))
    (pi .many (clausesOf (ret .prog (base .any)) oneInt) (ret .total (base .any))),
  -- `function_not_resumption`: `effect/copy` would call an ordinary function with a marker.
  refused "functionToResumption" {} (lam .many answerType (body .total (up resumeType (var 0)))) (pi .many answerType (ret .total resumeType)),
  -- `no_circular_proof`
  refused "selfProof" {} (program [.erased (atom .false) (var 0)] (int 1)) intType,
  -- These run into a value of a wrong type (`#guard ... = .wrong` in `Examples`), so `never_wrong` says that no rule accepts them.
  refused "forged" shapes forged intType,
  noModule "bad" { data := fun | 0 => some Bad | _ => none },
  noModule "positive" { data := fun | 0 => some (Pred true) | _ => none },
  noModule "hidden" { data := fun | 0 => some (Pred false) | 1 => some Hidden | _ => none },
  noModule "open" { data := fun | 0 => some Open | _ => none },
  noModule "group" { data := fun | 0 => some Caller | 1 => some Carrier | _ => none },
  noModule "chain" { data := fun | 0 => some Chain | _ => none },
  noModule "leak" { data := fun | 0 => some Wrap | 1 => some Leak | _ => none },
  noModule "covariantVector" { data := fun | 0 => some { BuiltinList with group := 0 } | 1 => some BuiltinPair | 2 => some { Vector with covariant := [true] } | _ => none }]

/-- The table of signatures, which the kernel trusts. The type of an operation of the runtime is declared, so there is none here. -/
def signatures : List String :=
  let numbers := [NumOp.add, .sub, .mul, .div, .less, .equal].flatMap fun op => [NumRow.fixed, .exact, .float, .number].map (Prim.arith op)
  let others := [Prim.stringLength, .same 0, .is .int, .isNil, .truthy, .box, .unbox, .setBox, .sameBox, .freeze, .copyTable, .read, .write, .asBox, .asEffect,
    .raise, .callcc, .makeEffect, .copy, .cancel]
  (numbers ++ others).map fun p => s!"(signature {p.text.quote} {p.text} {p.ty.text})"

/-- Integers around the limits of an `Int`, of an `i64` and of one digit of the runtime, and what the operations give for them. -/
def computations : List String :=
  let sizes : List Int := [0, 7, 2 ^ 62 - 1, 2 ^ 62, 2 ^ 63, 2 ^ 64 - 1, 2 ^ 64, 3 ^ 100]
  let integers := sizes ++ sizes.map (- ·)
  integers.flatMap fun m => integers.flatMap fun n => [NumOp.add, .sub, .mul, .less, .equal].map fun op =>
    let call := app (prim (.arith op .exact)) (arg .many (lit (.integer m)) (arg .many (lit (.integer n)) done))
    let result := ((op.eval .exact (.integer m) (.integer n)).map lit).getD call
    s!"(computes \"{op.text} {m} {n}\" {call.text} {result.text})"

/-- Which basic types are wider than which. -/
def widerBases : List String :=
  let bases := [Base.any, .never, .int, .number, .string, .bool, .void, .nil, .none, .bigInt, .float, .other 0]
  bases.flatMap fun a => bases.map fun b => s!"(within \"{a.text} {b.text}\" {a.text} {b.text} {flag (a.within b)})"

def text : String := "; Written by ExportPrograms.lean. Do not change it by hand.\n" ++ "\n".intercalate (programs ++ signatures ++ widerBases ++ computations) ++ "\n"

end Core.Export

end Typekernel
