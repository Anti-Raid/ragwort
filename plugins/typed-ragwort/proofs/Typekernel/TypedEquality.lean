import Typekernel.Terms
import Typekernel.Machine
import Typekernel.Compare

/-!
# Equality that knows types: the rules

`Equal` in `Rules.lean` compares two terms by evaluation and does not look at types, so `f` and `(lambda (x) (f x))` are different. Here,
`same Γ a b A` says that `a` and `b` are equal at the type `A`. Two total functions are equal if their calls with new variables are, and two
values of a struct are equal if their fields are.

This file is the reference for section 4 of `plugins/typed-ragwort/docs/EXP-LAMBDA-KERNEL.md`. If the two disagree, this file is right. `Rules.lean` has the
definitions that the rules use, such as contexts and data types. `RelationDeclared.lean` proves that
nothing proves `False`, and `Live/Declared.lean` that accepted programs never misuse a value.
-/

namespace Typekernel.Core

open Term

/-- The statement that `y`, a value of type `A`, is smaller than the value `x` of type `B`: it has fewer constructors inside of each other. -/
abbrev partOf (A y B x : Term) : Term := node .part (node .sides A y) (node .sides B x)

/-- The statement that `y` of the type `A` is smaller than `x` of the type `B`. -/
def smaller (A y B x : Term) : Order → Term
  | .parts => partOf A y B x
  | .ints => Order.smaller y x .ints

/-- What a function that calls itself can measure: an integer, or how many constructors a value has inside of each other. -/
def Measures : Order → Term → Prop
  | .parts, _ => True
  | .ints, A => A = base .int

/-- The type of a function as its own body sees it. After its arguments comes a proof that `measure`, which has the type `A`, gets smaller. Both are
below the parameters of the function. -/
def selfType (o : Order) (A measure T : Term) : Term :=
  addLast .erased (smaller (A.rename (skipName T.pis)) (measure.rename (skipName T.pis)) (A.shift T.pis) (measure.shift T.pis) o) (T.shift T.pis)

inductive Judg where
  /-- `Γ ⊢ε t : A ▹ U` -/
  | term (p : Place) (Γ : Ctx) (t A : Term) (ε : Mode) (U : Uses)
  /-- A function with the type `T`, below some of its parameters. -/
  | lams (p : Place) (Γ : Ctx) (t T : Term) (U : Uses)
  /-- `T` is a function type of sort `s`. -/
  | tele (Γ : Ctx) (T : Term) (s : Level)
  /-- A function of type `T` can be called with `as`. The call has the type `B`, and `ε` covers the arguments and the function's body. -/
  | args (p : Place) (Γ : Ctx) (as T B : Term) (ε : Mode) (U : Uses)
  /-- The arms of a handler whose result has the type `B`. -/
  | arms (p : Place) (Γ : Ctx) (hs B : Term) (U : Uses)
  /-- The arms of a `match` for the constructors `cs`, of which the first has the number `c`. -/
  | cases (p : Place) (Γ : Ctx) (d : Nat) (params : Term) (v : Option Term) (c : Nat) (cs : List Ctor) (arms B : Term) (ε : Mode)
      (U : Uses)
  /-- Code of mode `ε` may have the type `B`. A program never has a statement as its type. -/
  | runs (Γ : Ctx) (B : Term) (ε : Mode)
  /-- `A ≤ B` -/
  | sub (Γ : Ctx) (A B : Term)
  /-- `T ≤ T'` for two function types, seen parameter by parameter. -/
  | subTele (Γ : Ctx) (T T' : Term)
  /-- Values of type `A` are values of type `B`. For terms, this holds only up to a change of the types inside: the list `(Cons Int 1 Nil)`
  becomes `(Cons Number 1 Nil)`. So types cannot use it. -/
  | wide (Γ : Ctx) (A B : Term)
  /-- The same for the arguments of a data type. `covariant` tells which ones may differ. -/
  | wideArgs (Γ : Ctx) (covariant : List Bool) (as bs : Term)
  /-- The same for the types of two programs, seen parameter by parameter. -/
  | wideTele (Γ : Ctx) (T T' : Term)
  /-- Untyped code can use values of type `A` without breaking a type. -/
  | anySafe (Γ : Ctx) (A : Term)
  /-- All arguments of a data type are `AnySafe`. -/
  | safeArgs (Γ : Ctx) (exact : List Bool) (as : Term)
  /-- `a` and `b` are equal at the type `A`. -/
  | same (Γ : Ctx) (a b A : Term)
  /-- `f` and `g`, called with `as`, are equal at the function type `T`. -/
  | calls (Γ : Ctx) (f g as T : Term)
  /-- The structs `a` and `b` have equal fields from field `i` on. `T` is the type of the constructor from there on. -/
  | parts (Γ : Ctx) (a b : Term) (i : Nat) (T : Term)
  /-- The types of these variables, and their values if they are known, were checked. -/
  | context (Γ : Ctx)

/-- The function that only calls `f`. `T` is its type after the arguments `as`. -/
def expand : (T f as : Term) → Term
  | .bind (.pi π) A T, f, as => lam π A (expand T (f.shift 1) (snoc π (var 0) (as.shift 1)))
  | .node (.ret ε) _ _, f, as => body ε (node (.app ε) f as)
  | _, f, as => body .total (app f as)

variable (M : Module)

open Core.Judg

inductive Ok : Judg → Prop where

  -- Variables, constants, sorts

  | var {p Γ i} {e : Entry} : Γ[i]? = some e → e.late = false →
      Ok (term p Γ (var i) (e.ty.shift (i + 1)) .total (p.use i))
  | late {p Γ i} {e : Entry} : Γ[i]? = some e → e.late = true →
      Ok (term p Γ (var i) (e.ty.shift (i + 1)) .prog (p.use i))
  | prim {p Γ f} : Ok (term p Γ (prim f) f.ty .total Uses.none)
  | lit {p Γ l} : Ok (term p Γ (lit l) l.ty .total Uses.none)
  | sort {Γ s} : Ok (term .erased Γ (sort s) (sort (.type (s.number + 1))) .total Uses.none)

  -- Types. They exist only in erased places, since erasure removes them.

  | base {Γ b} : Ok (term .erased Γ (base b) type0 .total Uses.none)
  | falsum {Γ} : Ok (term .erased Γ (atom .false) (sort (.prop 0)) .total Uses.none)
  | tele {Γ T s} : Ok (tele Γ T s) → Ok (term .erased Γ T (sort s) .total Uses.none)
  | teleRet {Γ ε B l} : Ok (term .erased Γ B (sort (.type l)) .total Uses.none) → Ok (tele Γ (ret ε B) (.type l))
  /-- A total function may also return a proof without being a statement, such as the arms of a `match` that proves something. -/
  | teleRetProof {Γ B l} : Ok (term .erased Γ B (sort (.prop l)) .total Uses.none) → Ok (tele Γ (ret .total B) (.type l))
  /-- A function that returns a proof is a statement itself, and is always total. -/
  | teleAll {Γ B l} : Ok (term .erased Γ B (sort (.prop l)) .total Uses.none) → Ok (tele Γ (all B) (.prop l))
  | telePi {Γ π A T l s} : Ok (term .erased Γ A (sort (.type l)) .total Uses.none) → Ok (tele (⟨π, A, none, false, false⟩ :: Γ) T s) →
      Ok (tele Γ (pi π A T) (s.above l))
  /-- A parameter that is a proof is erased. -/
  | telePiProof {Γ A T l s} : Ok (term .erased Γ A (sort (.prop l)) .total Uses.none) →
      Ok (tele (⟨.erased, A, none, false, false⟩ :: Γ) T s) → Ok (tele Γ (pi .erased A T) (s.above l))
  | boxOf {Γ A l} : Ok (term .erased Γ A (sort (.type l)) .total Uses.none) →
      Ok (term .erased Γ (boxOf A) (sort (.type l)) .total Uses.none)
  | nullable {Γ A l} : Ok (term .erased Γ A (sort (.type l)) .total Uses.none) →
      Ok (term .erased Γ (nullable A) (sort (.type l)) .total Uses.none)
  /-- The type of one variant of an `enum:`, or of a few symbols. The test is total, so types can run it. -/
  | such {Γ A test l} : Ok (term .erased Γ A (sort (.type l)) .total Uses.none) →
      Ok (term .erased (⟨.many, A, none, false, false⟩ :: Γ) test (base .bool) .total Uses.none) →
      Ok (term .erased Γ (such A test) (sort (.type l)) .total Uses.none)
  /-- `F` is a function from requests to types. -/
  | effect {Γ Q F} : Ok (term .erased Γ Q type0 .total Uses.none) → Ok (term .erased Γ F (pi .many Q (ret .total type0)) .total Uses.none) →
      Ok (term .erased Γ (effect Q F) type0 .total Uses.none)
  | resumption {Γ R B l} : Ok (term .erased Γ R type0 .total Uses.none) → Ok (term .erased Γ B (sort (.type l)) .total Uses.none) →
      Ok (term .erased Γ (resumption R B) (sort (.type l)) .total Uses.none)
  | eqType {Γ A a b l} : Ok (term .erased Γ A (sort (.type l)) .total Uses.none) →
      Ok (term .erased Γ a A .total Uses.none) → Ok (term .erased Γ b A .total Uses.none) →
      Ok (term .erased Γ (eq A a b) (sort (.prop l)) .total Uses.none)

  -- Functions and `let`

  | lam {p Γ t T U s} : Ok (Judg.tele Γ T s) → Ok (lams p Γ t T U) → Ok (term p Γ t T .total U)
  | lamsBody {p Γ δ ε t B U} : Ok (term p Γ t B δ U) → δ.fits ε = true → Ok (lams p Γ (body ε t) (ret ε B) U)
  | lamsProof {p Γ t B U} : Ok (term p Γ t B .total U) → Ok (lams p Γ (body .total t) (all B) U)
  | lamsLam {p Γ π A t T U} : Ok (lams p (⟨π, A, none, false, false⟩ :: Γ) t T U) → π.allows (U 0) = true →
      Ok (lams p Γ (lam π A t) (pi π A T) U.outside)
  | app {p Γ f as T B δ ε U V} : Ok (term p Γ f T δ U) → Ok (args p Γ as T B ε V) → Ok (runs Γ B (δ.join ε)) →
      Ok (term p Γ (node (.app (δ.join ε)) f as) B (δ.join ε) (U.plus V))
  | argsDone {p Γ ε B} : Ok (args p Γ done (ret ε B) B ε Uses.none)
  | argsProof {p Γ B} : Ok (args p Γ done (all B) B .total Uses.none)
  | argsErased {p Γ a as A T B ε V} : Ok (term .erased Γ a A .total Uses.none) → Ok (args p Γ as (T.inst a) B ε V) →
      Ok (args p Γ (arg .erased a as) (pi .erased A T) B ε V)
  | argsTotal {p Γ π a as A T B ε U V} : π ≠ .erased → Ok (term p Γ a A .total U) → Ok (args p Γ as (T.inst a) B ε V) →
      Ok (args p Γ (arg π a as) (pi π A T) B ε ((U.times π).plus V))
  /-- Types cannot mention the argument, since its value is not known. -/
  | argsProg {p Γ π a as A T B ε U V} : π ≠ .erased → Ok (term p Γ a A .prog U) → Ok (args p Γ as T B ε V) →
      Ok (args p Γ (arg π a as) (pi π A (T.shift 1)) B .prog ((U.times π).plus V))
  | letErased {p Γ A t u B s ε V} : Ok (term .erased Γ A (sort s) .total Uses.none) → Ok (term .erased Γ t A .total Uses.none) →
      Ok (term p (⟨.erased, A, some t, false, false⟩ :: Γ) u B ε V) → V 0 = .erased →
      Ok (term p Γ (letIn .erased A t u) (B.inst t) ε V.outside)
  | letTotal {p Γ π A t u B l ε U V} : π ≠ .erased → Ok (term .erased Γ A (sort (.type l)) .total Uses.none) →
      Ok (term p Γ t A .total U) → Ok (term p (⟨π, A, some t, false, false⟩ :: Γ) u B ε V) → π.allows (V 0) = true →
      Ok (term p Γ (letIn π A t u) (B.inst t) ε ((U.times π).plus V.outside))
  | letProg {p Γ π A t u B l ε U V} : π ≠ .erased → Ok (term .erased Γ A (sort (.type l)) .total Uses.none) →
      Ok (term p Γ t A .prog U) → Ok (term p (⟨π, A, none, false, false⟩ :: Γ) u (B.shift 1) ε V) → π.allows (V 0) = true →
      Ok (runs Γ B .prog) → Ok (term p Γ (letRun π false A t u) B .prog ((U.times π).plus V.outside))
  /-- A `let` whose variable is assigned somewhere. -/
  | letAssigned {p Γ A t u B l δ ε U V} : Ok (term .erased Γ A (sort (.type l)) .total Uses.none) →
      Ok (term p Γ t A δ U) → Ok (term p (⟨.many, A, none, true, false⟩ :: Γ) u (B.shift 1) ε V) → Ok (runs Γ B .prog) →
      Ok (term p Γ (letRun .many true A t u) B .prog ((U.times .many).plus V.outside))
  /-- A `letrec` with one variable. A function that calls itself through the variable cannot be total, since reading it is not. -/
  | letRec {p Γ A t u B l δ ε U V} : Ok (term .erased Γ A (sort (.type l)) .total Uses.none) →
      Ok (term p (⟨.many, A, none, true, false⟩ :: Γ) t (A.shift 1) δ U) →
      Ok (term p (⟨.many, A, none, true, false⟩ :: Γ) u (B.shift 1) ε V) → Ok (runs Γ B .prog) →
      Ok (term p Γ (letRec A t u) B .prog ((U.outside.times .many).plus V.outside))
  /-- A variable that gets its value later, by an assignment. Definitions that call each other are declared first. -/
  | declare {p Γ A u B l ε V} : Ok (term .erased Γ A (sort (.type l)) .total Uses.none) →
      Ok (term p (⟨.many, A, none, true, false⟩ :: Γ) u (B.shift 1) ε V) → Ok (runs Γ B .prog) →
      Ok (term p Γ (declare A u) B .prog V.outside)
  | assign {p Γ i a δ U} {e : Entry} : Γ[i]? = some e → e.late = true → Ok (term p Γ a (e.ty.shift (i + 1)) δ U) →
      Ok (term p Γ (node .assign (var i) a) (base .void) .prog ((p.use i).plus U))

  -- Conditionals and proofs

  | iteTotal {p Γ b P Q t u B ε U V W} : Ok (term p Γ b (base .bool) .total U) →
      P = eq (base .bool) b yes → Q = eq (base .bool) b no →
      Ok (term p (⟨.erased, P, none, false, false⟩ :: Γ) t (B.shift 1) ε V) → V 0 = .erased →
      Ok (term p (⟨.erased, Q, none, false, false⟩ :: Γ) u (B.shift 1) ε W) → W 0 = .erased → Ok (runs Γ B ε) →
      Ok (term p Γ (ite b P t Q u) B ε (U.plus (V.outside.larger W.outside)))
  /-- A test with a value of any other type, of which only `#f`, `#nil` and `#none` count as false. -/
  | iteTruthy {p Γ b A P Q t u B ε U V W} : Ok (term .erased Γ A type0 .total Uses.none) → Ok (term p Γ b A .total U) →
      P = tested A b yes → Q = tested A b no →
      Ok (term p (⟨.erased, P, none, false, false⟩ :: Γ) t (B.shift 1) ε V) → V 0 = .erased →
      Ok (term p (⟨.erased, Q, none, false, false⟩ :: Γ) u (B.shift 1) ε W) → W 0 = .erased → Ok (runs Γ B ε) →
      Ok (term p Γ (ite b P t Q u) B ε (U.plus (V.outside.larger W.outside)))
  /-- A test that is not total tells the branches nothing. -/
  | iteProg {p Γ b A P t u B ε U V W} : Ok (term p Γ b A .prog U) → P = eq (base .bool) yes yes →
      Ok (term p (⟨.erased, P, none, false, false⟩ :: Γ) t (B.shift 1) ε V) → V 0 = .erased →
      Ok (term p (⟨.erased, P, none, false, false⟩ :: Γ) u (B.shift 1) ε W) → W 0 = .erased → Ok (runs Γ B .prog) →
      Ok (term p Γ (ite b P t P u) B .prog (U.plus (V.outside.larger W.outside)))
  | refl {Γ A a b l} : Ok (term .erased Γ (eq A a b) (sort (.prop l)) .total Uses.none) → Ok (same Γ a b A) →
      Ok (term .erased Γ (atom .refl) (eq A a b) .total Uses.none)
  | proof {Γ q P l} : Ok (term .erased Γ q P .total Uses.none) → Ok (term .erased Γ P (sort (.prop l)) .total Uses.none) →
      Ok (term .erased Γ (proof q) P .total Uses.none)
  /-- A value of type `such A test` passes the test. -/
  | passes {Γ A w} {test : Term} : Ok (term .erased Γ w (such A test) .total Uses.none) →
      Ok (term .erased Γ (proof w) (eq (base .bool) (test.inst w) yes) .total Uses.none)
  /-- If the test `(= a b)` gives `#t`, then `a` and `b` are equal. So a list that passed the test `(= (length xs) n)` has the length `n`. -/
  | equalOfTest {Γ q a b} : Ok (term .erased Γ a (base .int) .total Uses.none) → Ok (term .erased Γ b (base .int) .total Uses.none) →
      Ok (term .erased Γ q (eq (base .bool) (sameInt a b) yes) .total Uses.none) → Ok (term .erased Γ (proof q) (eq (base .int) a b) .total Uses.none)
  /-- The other way round: if `a` and `b` are equal, then the test gives `#t`. -/
  | testOfEqual {Γ q a b} : Ok (term .erased Γ a (base .int) .total Uses.none) → Ok (term .erased Γ b (base .int) .total Uses.none) →
      Ok (term .erased Γ q (eq (base .int) a b) .total Uses.none) → Ok (term .erased Γ (proof q) (eq (base .bool) (sameInt a b) yes) .total Uses.none)
  /-- Equal terms can replace each other in a type. `B` has to be a type for each `x`, and not only for `a` and `b`. With this rule, a proof that `n` is `0` turns a `(Vec n Int)` into a `(Vec 0 Int)`. -/
  | cast {p Γ t q A a b s ε U} {B : Term} : Ok (term p Γ t (B.inst a) ε U) → Ok (term .erased Γ q (eq A a b) .total Uses.none) →
      Ok (term .erased Γ b A .total Uses.none) → Ok (term .erased (⟨.many, A, none, false, false⟩ :: Γ) B (sort s) .total Uses.none) → Ok (term p Γ (down (B.inst b) t q) (B.inst b) ε U)
  | absurd {p Γ A q s} : Ok (term .erased Γ A (sort s) .total Uses.none) → Ok (term .erased Γ q (atom .false) .total Uses.none) →
      Ok (term p Γ (node .absurd A q) A .total Uses.none)

  -- Data

  -- The types of a declaration mention no variables, so they are the same everywhere.

  | data {Γ d} {D : Data} : M.data d = some D → Ok (term .erased Γ (atom (.data d)) D.ty .total Uses.none)
  | ctor {p Γ d c} {D : Data} {C : Ctor} : M.data d = some D → D.ctors[c]? = some C → Ok (term p Γ (atom (.ctor d c C.cells)) C.ty .total Uses.none)
  | isData {p Γ d} {D : Data} : M.data d = some D →
      Ok (term p Γ (atom (.isData d)) (pi .many (base .any) (ret .total (base .bool))) .total Uses.none)
  /-- Each arm learns which constructor it is for. This needs a total value without mutable fields. The type `B` has to be checked, since a
  type without constructors has no arms that would do it. -/
  | matchTotal {p Γ v d ps arms B s ε U V} {D : Data} : M.data d = some D → D.frozen = true → Ok (term p Γ v (dataType d ps) .total U) →
      Ok (cases p Γ d ps (some v) 0 D.ctors arms B ε V) → Ok (term .erased Γ B (sort s) .total Uses.none) → Ok (runs Γ B ε) →
      Ok (term p Γ (mat ps.argCount v arms) B ε (U.plus V))
  | matchProg {p Γ v d ps arms B δ ε U V} {D : Data} : M.data d = some D → Ok (term p Γ v (dataType d ps) δ U) →
      Ok (cases p Γ d ps none 0 D.ctors arms B ε V) → Ok (runs Γ B .prog) → Ok (term p Γ (mat ps.argCount v arms) B .prog (U.plus V))
  | casesDone {p Γ d ps v c B ε} : Ok (cases p Γ d ps v c [] done B ε Uses.none)
  | casesCase {p Γ d ps v c C cs T arm rest B s ε U V} : ps.applyType (Ctor.ty C) = some T →
      Ok (tele Γ (armType ε T v B (app (atom (.ctor d c C.cells)) ps)) s) →
      Ok (lams p Γ arm (armType ε T v B (app (atom (.ctor d c C.cells)) ps)) U) → Ok (cases p Γ d ps v (c + 1) cs rest B ε V) →
      Ok (cases p Γ d ps v c (C :: cs) (case arm rest) B ε (U.larger V))
  /-- An immutable field of a struct. An erased field can be read in erased places only. -/
  | field {p Γ v d ps T i π A r U} {D : Data} {C : Ctor} : M.data d = some D → D.ctors = [C] → Ok (term p Γ v (dataType d ps) .total U) →
      ps.applyType C.ty = some T → FieldType v ps.argCount T i π A → (π = .erased → p = .erased) → C.cells[i]? = some false →
      Ok (term .erased Γ A (sort r) .total Uses.none) → Ok (term p Γ (field i v) A .total U)
  /-- A field of any struct, if its type does not mention other fields. Reading a mutable field is not total. -/
  | fieldProg {p Γ v d ps T i π A δ U} {D : Data} {C : Ctor} : M.data d = some D → D.ctors = [C] → Ok (term p Γ v (dataType d ps) δ U) →
      ps.applyType C.ty = some T → PlainFieldType ps.argCount T i π A → π ≠ .erased → i < C.cells.length → Ok (runs Γ A .prog) →
      Ok (term p Γ (field i v) A .prog U)
  | setField {p Γ v a d ps T i π A δ ε U V} {D : Data} {C : Ctor} : M.data d = some D → D.ctors = [C] → Ok (term p Γ v (dataType d ps) δ U) →
      ps.applyType C.ty = some T → PlainFieldType ps.argCount T i π A → C.cells[i]? = some true → Ok (term p Γ a A ε V) →
      Ok (term p Γ (node (.setField i) v a) (base .void) .prog (U.plus (V.times .many)))

  -- Total functions that call themselves

  /-- `F` gets the function as its last argument, and can call it only where `measure` is smaller. -/
  | fix {p Γ F T measure A o s U} : Ok (tele Γ T s) → TotalType T → Measures o A → Ok (term .erased (scope T Γ) measure A .total Uses.none) →
      Ok (term p Γ F (addLast .many (selfType o A measure T) T) .total U) → Ok (term p Γ (fix T.pis F) T .total (U.times .many))
  | partType {Γ y x A B l m} : Ok (term .erased Γ A (sort (.type l)) .total Uses.none) → Ok (term .erased Γ y A .total Uses.none) →
      Ok (term .erased Γ B (sort (.type m)) .total Uses.none) → Ok (term .erased Γ x B .total Uses.none) →
      Ok (term .erased Γ (partOf A y B x) (sort (.prop (max l m))) .total Uses.none)
  /-- A `match` gives the proof that `x` is a constructor with these fields. Each field is smaller than `x`. -/
  | partField {Γ x q d D c C ps fs T B a r} : M.data d = some D → D.frozen = true → D.ctors[c]? = some C →
      Ok (term .erased Γ q (eq (dataType d ps) x (app (atom (.ctor d c C.cells)) (append ps fs))) .total Uses.none) →
      ps.applyType (Ctor.ty C) = some T → PartAt T fs B a → Ok (term .erased Γ (partOf B a (dataType d ps) x) (sort r) .total Uses.none) →
      Ok (term .erased Γ (proof q) (partOf B a (dataType d ps) x) .total Uses.none)
  /-- The same for an immutable field that is read by its name. -/
  | partRead {Γ v d ps T i π A r} {D : Data} {C : Ctor} : M.data d = some D → D.ctors = [C] → Ok (term .erased Γ v (dataType d ps) .total Uses.none) →
      ps.applyType C.ty = some T → FieldType v ps.argCount T i π A → C.cells[i]? = some false →
      Ok (term .erased Γ (partOf A (field i v) (dataType d ps) v) (sort r) .total Uses.none) →
      Ok (term .erased Γ (proof (atom .refl)) (partOf A (field i v) (dataType d ps) v) .total Uses.none)
  | partTrans {Γ A B C x y z q r} : Ok (term .erased Γ q (partOf A z B y) .total Uses.none) → Ok (term .erased Γ r (partOf B y C x) .total Uses.none) →
      Ok (term .erased Γ (proof (node .sides q r)) (partOf A z C x) .total Uses.none)
  /-- A value has the same size as a `(nullable A)`. -/
  | partNullable {Γ A B x y q} : Ok (term .erased Γ q (partOf A y B x) .total Uses.none) →
      Ok (term .erased Γ (proof q) (partOf A y (nullable B) x) .total Uses.none)

  -- Changing the type or the mode of a term

  /-- A total term may stand where a program may, such as in one branch of an `if` whose other branch is a program. -/
  | asProg {p Γ t A U} : Ok (term p Γ t A .total U) → Ok (runs Γ A .prog) → Ok (term p Γ t A .prog U)

  /-- `t` has each type that is equal to its own. -/
  | convSame {p Γ t A B s ε U} : Ok (term p Γ t A ε U) → Ok (same Γ A B (sort s)) → Ok (term p Γ t B ε U)
  | conv {p Γ t A B s ε U} : Ok (term p Γ t A ε U) → Equal Γ A B → Ok (term .erased Γ B (sort s) .total Uses.none) →
      Ok (term p Γ t B ε U)
  | up {p Γ t A B s ε U} : Ok (term p Γ t A ε U) → Ok (sub Γ A B) → Ok (term .erased Γ B (sort s) .total Uses.none) →
      Ok (term p Γ (up B t) B ε U)
  /-- A term with its type written on it. The elaborator writes one on each `if`, `match` and recursive function, so that the kernel knows their types when
  they wait for a value. -/
  | the {p Γ t B s ε U} : Ok (term p Γ t B ε U) → Ok (term .erased Γ B (sort s) .total Uses.none) → Ok (term p Γ (the B t) B ε U)
  /-- A value of a wider type, such as a `(List Number)` from a `(List Int)`. The result is a program, since its term is another one. -/
  | widen {p Γ t A B l ε U} : Ok (term p Γ t A ε U) → Ok (wide Γ A B) → Ok (term .erased Γ B (sort (.type l)) .total Uses.none) →
      Ok (term p Γ (up B t) B .prog U)
  | down {p Γ x q A B test v s U} : Ok (term p Γ x A .total U) → Narrows A B x test v →
      Ok (term .erased Γ q (eq (base .bool) test v) .total Uses.none) → Ok (term .erased Γ B (sort s) .total Uses.none) →
      Ok (term p Γ (down B x q) B .total U)

  /-- A value of type `Any` that passed the test `S?`. In types, `Any` does not say what the fields of a value are, so this is a program. -/
  | downData {p Γ x q d ps U} {D : Data} : M.data d = some D → anyArgs D.ty D.covariant D.exact = some ps → Ok (term p Γ x (base .any) .total U) →
      Ok (term .erased Γ q (eq (base .bool) (app (atom (.isData d)) (arg .many x done)) yes) .total Uses.none) →
      Ok (runs Γ (dataType d ps) .prog) → Ok (term p Γ (down (dataType d ps) x q) (dataType d ps) .prog U)

  -- Programs

  | perform {p Γ f a Q R δ ε U V} : Ok (term p Γ f (plainEffect Q R) δ U) → Ok (term p Γ a Q ε V) → Ok (runs Γ R .prog) →
      Ok (term p Γ (perform f a) R .prog (U.plus V))
  /-- The type of the answer mentions the request, so that has to be a total term. -/
  | performFor {p Γ f a Q F δ U V} : Ok (term p Γ f (effect Q F) δ U) → Ok (term p Γ a Q .total V) → Ok (runs Γ (answerTo F a) .prog) →
      Ok (term p Γ (perform f a) (answerTo F a) .prog (U.plus V))
  | handle {p Γ t hs B ε U V} : Ok (term p Γ t B ε U) → Ok (arms p Γ hs B V) → Ok (runs Γ B .prog) →
      Ok (term p Γ (node .handle t hs) B .prog ((U.plus V).times .many))
  | armsDone {p Γ B} : Ok (arms p Γ done B Uses.none)
  /-- The arm sees the request and `k`, which returns the result of the whole `handle`. -/
  | armsArm {p Γ π f Q F S K t rest l ε U V W} {B : Term} : Ok (term p Γ f (effect Q F) .total U) →
      Equal (⟨.many, Q, none, false, false⟩ :: Γ) S (answerTo (F.shift 1) (var 0)) → K = resumption S (B.shift 1) → Ok (term .erased (⟨.many, Q, none, false, false⟩ :: Γ) K (sort (.type l)) .total Uses.none) →
      Ok (term p (⟨π, K, none, false, false⟩ :: ⟨.many, Q, none, false, false⟩ :: Γ) t (B.shift 2) ε V) → π.allows (V 0) = true →
      Ok (arms p Γ rest B W) →
      Ok (arms p Γ (arm π f Q K t rest) B ((U.plus V.outside.outside).plus W))
  /-- The body can stop halfway, so its uses and those of the handler add up. -/
  | guard {p Γ t h B δ ε U V} : Ok (term p Γ t B δ U) → Ok (term p (⟨.many, base .any, none, false, false⟩ :: Γ) h (B.shift 1) ε V) →
      Ok (runs Γ B .prog) → Ok (term p Γ (guard t h) B .prog (U.plus V.outside))
  | assert {p Γ t A b ε U} : Ok (term p Γ t A ε U) → Ok (sub Γ A (base .any)) →
      Ok (term p Γ (node (.assert b) t done) (base b) .prog U)
  /-- A call of an untyped function. -/
  | appAny {p Γ f as T δ ε U V} : Ok (term p Γ f (base .any) δ U) → AnyTele T → Ok (args p Γ as T (base .any) ε V) →
      Ok (term p Γ (node .appAny f as) (base .any) .prog (U.plus V))
  | runsTotal {Γ B s} : Ok (term .erased Γ B (sort s) .total Uses.none) → Ok (runs Γ B .total)
  | runsProg {Γ B l} : Ok (term .erased Γ B (sort (.type l)) .total Uses.none) → Ok (runs Γ B .prog)

  -- When a value fits a wider type

  | subEqual {Γ A B} : Equal Γ A B → Ok (sub Γ A B)
  | subSame {Γ A B s} : Ok (same Γ A B (sort s)) → Ok (sub Γ A B)
  | subTrans {Γ A B C s} : Ok (term .erased Γ B (sort s) .total Uses.none) → Ok (sub Γ A B) → Ok (sub Γ B C) → Ok (sub Γ A C)
  | subNever {Γ A} : Ok (sub Γ (base .never) A)
  /-- For example `Int ≤ BigInt ≤ Number`. -/
  | subBase {Γ a b} : a.within b = true → Ok (sub Γ (base a) (base b))
  | subNil {Γ A} : Ok (sub Γ (base .nil) (nullable A))
  | subSuch {Γ A test} : Ok (sub Γ (such A test) A)
  | subSome {Γ A} : Ok (sub Γ A (nullable A))
  | subNullable {Γ A B} : Ok (sub Γ A B) → Ok (sub Γ (nullable A) (nullable B))
  /-- `#nil` is there only once. Such a type comes from a generic one, as `(nullable a)` with a nullable type for `a`. -/
  | subNested {Γ A} : Ok (sub Γ (nullable (nullable A)) (nullable A))
  | subLevel {Γ l m} : l ≤ m → Ok (sub Γ (Term.sort (.type l)) (Term.sort (.type m)))
  | subFunction {Γ T T'} : Ok (subTele Γ T T') → Ok (sub Γ T T')
  | subRet {Γ δ ε A B} : δ.fits ε = true → Ok (sub Γ A B) → Ok (subTele Γ (ret δ A) (ret ε B))
  /-- A continuation can be called like any function. The other direction would let `effect/copy` call an ordinary function. -/
  | subResumption {Γ R B} : Ok (sub Γ (resumption R B) (pi .many R (ret .prog (B.shift 1))))
  /-- `A'` is part of the wider type. That type was checked, so an implementation does not have to check `A'` again. -/
  | subPi {Γ π A A' T T' s} : Ok (term .erased Γ A' (sort s) .total Uses.none) → Ok (sub Γ A' A) → Ok (subTele (⟨π, A', none, false, false⟩ :: Γ) T T') →
      Ok (subTele Γ (pi π A T) (pi π A' T'))
  | subAny {Γ A} : Ok (term .erased Γ A type0 .total Uses.none) → Ok (anySafe Γ A) → Ok (sub Γ A (base .any))

  -- When a value fits a wider type, but not its term

  | wideSub {Γ A B} : Ok (sub Γ A B) → Ok (wide Γ A B)
  | wideTrans {Γ A B C s} : Ok (term .erased Γ B (sort s) .total Uses.none) → Ok (wide Γ A B) → Ok (wide Γ B C) → Ok (wide Γ A C)
  | wideNullable {Γ A B} : Ok (wide Γ A B) → Ok (wide Γ (nullable A) (nullable B))
  | wideData {Γ d ps qs} {D : Data} : M.data d = some D → D.covariant.any id = true → Ok (wideArgs Γ D.covariant ps qs) →
      Ok (wide Γ (dataType d ps) (dataType d qs))
  | wideArgsDone {Γ covariant} : Ok (wideArgs Γ covariant done done)
  | wideArgsSame {Γ covariant a b as bs} : Equal Γ a b → Ok (wideArgs Γ covariant.tail as bs) →
      Ok (wideArgs Γ covariant (arg .erased a as) (arg .erased b bs))
  | wideArgsWide {Γ covariant a b as bs} : covariant.headD false = true → Ok (wide Γ a b) → Ok (wideArgs Γ covariant.tail as bs) →
      Ok (wideArgs Γ covariant (arg .erased a as) (arg .erased b bs))
  | wideFunction {Γ T T'} : Ok (wideTele Γ T T') → Ok (wide Γ T T')
  | wideRet {Γ A B} : Ok (wide Γ A B) → Ok (wideTele Γ (ret .prog A) (ret .prog B))
  | widePi {Γ π A A' T T'} : Ok (wide Γ A' A) → Ok (wideTele Γ T T') → Ok (wideTele Γ (pi π A (T.shift 1)) (pi π A' (T'.shift 1)))

  -- What untyped code may see

  | safeBase {Γ b} : Ok (anySafe Γ (base b))
  | safeEqual {Γ A B} : Equal Γ A B → Ok (anySafe Γ B) → Ok (anySafe Γ A)
  | safeNullable {Γ A} : Ok (anySafe Γ A) → Ok (anySafe Γ (nullable A))
  | safeSuch {Γ A test} : Ok (anySafe Γ A) → Ok (anySafe Γ (such A test))
  | safeBox {Γ} : Ok (anySafe Γ (boxOf (base .any)))
  | safeEffect {Γ} : Ok (anySafe Γ (plainEffect (base .any) (base .any)))
  /-- Only functions that count as programs: `Any` would otherwise hide a total function that calls itself. -/
  | safeRet {Γ B} : Ok (anySafe Γ B) → Ok (anySafe Γ (ret .prog B))
  | safeData {Γ d params} {D : Data} : M.data d = some D → D.safe = true → Ok (safeArgs Γ D.exact params) → Ok (anySafe Γ (dataType d params))
  | safeArgsDone {Γ exact} : Ok (safeArgs Γ exact done)
  | safeArgsArg {Γ exact a as} : Ok (anySafe Γ a) → (exact.headD false = true → Equal Γ a (base .any)) → Ok (safeArgs Γ exact.tail as) →
      Ok (safeArgs Γ exact (arg .erased a as))
  | safeVar {Γ i} {e : Entry} : Γ[i]? = some e → e.safe = true → e.val = none → Ok (anySafe Γ (var i))
  | safePi {Γ T} : Ok (anySafe (⟨.many, base .any, none, false, false⟩ :: Γ) T) → Ok (anySafe Γ (pi .many (base .any) T))

  -- Equality

  /-- Terms with a common result are equal. -/
  | sameRuns {Γ a b A} : Ok (term .erased Γ a A .total Uses.none) → Ok (term .erased Γ b A .total Uses.none) → Equal Γ a b → Ok (same Γ a b A)
  | sameSymm {Γ a b A} : Ok (same Γ a b A) → Ok (same Γ b a A)
  | sameTrans {Γ a b c A} : Ok (same Γ a b A) → Ok (same Γ b c A) → Ok (same Γ a c A)
  | sameConv {Γ a b A B s} : Ok (same Γ a b A) → Ok (same Γ A B (sort s)) → Ok (same Γ a b B)
  /-- Equal terms may replace each other anywhere, also in types. -/
  | sameInside {Γ a b A t B} : Ok (same Γ a b A) → Ok (term .erased (⟨.many, A, none, false, false⟩ :: Γ) t B .total Uses.none) →
      Ok (same Γ (t.inst a) (t.inst b) (B.inst a))
  /-- **`f` is equal to `(lambda (x) (f x))`**, for programs too. -/
  | sameEta {Γ f T s} : Ok (tele Γ T s) → Ok (term .erased Γ f T .total Uses.none) → Ok (same Γ f (expand T f done) T)
  /-- Functions are equal if their calls with new variables are. -/
  | sameCalls {Γ f g T s} : Ok (tele Γ T s) → Ok (term .erased Γ f T .total Uses.none) → Ok (term .erased Γ g T .total Uses.none) →
      Ok (calls Γ f g done T) → Ok (same Γ f g T)
  | callsPi {Γ f g as π A T} : Ok (calls (⟨π, A, none, false, false⟩ :: Γ) (f.shift 1) (g.shift 1) (snoc π (var 0) (as.shift 1)) T) →
      Ok (calls Γ f g as (pi π A T))
  | callsTotal {Γ f g as B} : Ok (same Γ (app f as) (app g as) B) → Ok (calls Γ f g as (ret .total B))
  | callsProof {Γ f g as B} : Ok (same Γ (app f as) (app g as) B) → Ok (calls Γ f g as (all B))
  /-- **Two values of a struct are equal if all their fields are.** So `p` is equal to `(Vec2 (Vec2-x p) (Vec2-y p))`. This is not for structs with
  mutable fields: two of them can be different objects. -/
  | sameFields {Γ a b d ps T} {D : Data} {C : Ctor} : M.data d = some D → D.ctors = [C] → D.frozen = true → Ok (term .erased Γ a (dataType d ps) .total Uses.none) →
      Ok (term .erased Γ b (dataType d ps) .total Uses.none) → ps.applyType C.ty = some T → Ok (parts Γ a b ps.argCount T) →
      Ok (same Γ a b (dataType d ps))
  | partsDone {Γ a b i ε B} : Ok (parts Γ a b i (ret ε B))
  | partsField {Γ a b i π A T} : Ok (same Γ (field i a) (field i b) A) → Ok (parts Γ a b (i + 1) (T.inst (field i a))) →
      Ok (parts Γ a b i (pi π A T))
  /-- All proofs of a statement are equal. -/
  | sameProofs {Γ p q P l} : Ok (term .erased Γ P (sort (.prop l)) .total Uses.none) → Ok (term .erased Γ p P .total Uses.none) →
      Ok (term .erased Γ q P .total Uses.none) → Ok (same Γ p q P)
  /-- **Two sums are equal if they have the same parts**, in any order. So `(+ 1 n)` is `(+ n 1)`. -/
  | sameSums {Γ A a b} : SumsAt A a b → Ok (term .erased Γ a A .total Uses.none) → Ok (term .erased Γ b A .total Uses.none) → sumsEqual a b = true →
      Ok (same Γ a b A)
  /-- **The kernel compared two terms and found them equal.** `equalAt` is the function that it runs, and `n` is its limit. No other rule for equality is
  needed for a check: the others say which equalities hold. -/
  | compared {Γ a b A s n} : Ok (context Γ) → Ok (term .erased Γ A (sort s) .total Uses.none) → Ok (term .erased Γ a A .total Uses.none) →
      Ok (term .erased Γ b A .total Uses.none) → equalAt M n Γ a b A = true → Ok (same Γ a b A)
  | contextNil : Ok (context [])
  | contextNew {Γ s} {e : Entry} : Ok (context Γ) → Ok (term .erased Γ e.ty (sort s) .total Uses.none) → e.val = none → Ok (context (e :: Γ))
  | contextKnown {Γ s v} {e : Entry} : Ok (context Γ) → Ok (term .erased Γ e.ty (sort s) .total Uses.none) → e.val = some v →
      Ok (term .erased Γ v e.ty .total Uses.none) → Ok (context (e :: Γ))

/-! ## Declarations of data types -/

/-! A declaration is checked in the module as it was before its group existed. A type may contain itself and the others of its group, but not
as the parameter of a total function: total code could then run forever. The types of later fields and parameters cannot mention a field
that contains the group. -/

/-- `Recursive M G D l uses Γ Δ (.type A)`: a field of the type `D` may have the type `A`, which can mention the types of the group `G` and
the parameters that are used positively. `uses` tells which variables are such parameters. `Δ` is `Γ` with safe parameters, see `FieldsOk`.

A program may take and return types of `G`, since total code cannot call it. A total function may only return them. Functions and boxes never
enter `Any` with a type that mentions `G`, so they are only for types that do not claim to be safe. -/
inductive Recursive (G : Nat → Option Data) (D : Data) (l : Nat) : List Bool → Ctx → Ctx → Nested → Prop where
  | plain {uses Γ Δ A m} : Ok M (term .erased Γ A (sort (.type m)) .total Uses.none) → m ≤ l → (D.safe = true → Ok M (anySafe Δ A)) →
      Recursive G D l uses Γ Δ (.type A)
  | var {uses Γ Δ i} : uses[i]? = some true → Recursive G D l uses Γ Δ (.type (var i))
  | nullable {uses Γ Δ A} : Recursive G D l uses Γ Δ (.type A) → Recursive G D l uses Γ Δ (.type (nullable A))
  | boxOf {uses Γ Δ A} : (D.safe = true → Equal Δ A (base .any)) → Recursive G D l uses Γ Δ (.type A) → Recursive G D l uses Γ Δ (.type (boxOf A))
  | group {uses Γ Δ e ps} {E : Data} : G e = some E → (D.safe = true → E.safe = true) →
      Recursive G D l uses Γ Δ (.args E.ty E.positive E.exact ps) → Recursive G D l uses Γ Δ (.type (dataType e ps))
  | data {uses Γ Δ e ps} {E : Data} : M.data e = some E → (D.safe = true → E.safe = true) →
      Recursive G D l uses Γ Δ (.args E.ty E.positive E.exact ps) → Recursive G D l uses Γ Δ (.type (dataType e ps))
  | program {uses Γ Δ T} : D.safe = false → Recursive G D l uses Γ Δ (.calls T) → Recursive G D l uses Γ Δ (.type T)
  | gives {uses Γ Δ B} : Recursive G D l uses Γ Δ (.type B) → Recursive G D l uses Γ Δ (.calls (ret .prog B))
  | takes {uses Γ Δ π A T} : Recursive G D l uses Γ Δ (.type A) → Recursive G D l (false :: uses) (.hidden :: Γ) (.hidden :: Δ) (.calls T) →
      Recursive G D l uses Γ Δ (.calls (pi π A T))
  /-- Later types may mention a parameter whose type has nothing to do with `G`. -/
  | takesPlain {uses Γ Δ π A T s} : Ok M (term .erased Γ A (sort s) .total Uses.none) → s.number ≤ l →
      Recursive G D l (false :: uses) (.plain π A :: Γ) (.plain π A :: Δ) (.calls T) → Recursive G D l uses Γ Δ (.calls (pi π A T))
  | function {uses Γ Δ T} : D.safe = false → Recursive G D l uses Γ Δ (.total T) → Recursive G D l uses Γ Δ (.type T)
  | returns {uses Γ Δ B} : Recursive G D l uses Γ Δ (.type B) → Recursive G D l uses Γ Δ (.total (ret .total B))
  /-- The type of the parameter was accepted before the group existed. -/
  | needs {uses Γ Δ π A T s} : Ok M (term .erased Γ A (sort s) .total Uses.none) → s.number ≤ l →
      Recursive G D l (false :: uses) (.plain π A :: Γ) (.plain π A :: Δ) (.total T) → Recursive G D l uses Γ Δ (.total (pi π A T))
  | done {uses Γ Δ m positive exact} : m ≤ l → Recursive G D l uses Γ Δ (.args (ret .total (sort (.type m))) positive exact done)
  /-- Untyped code can read what the other type holds, so `p` has to be safe too. -/
  | fixed {uses Γ Δ P K positive exact p ps} : positive.headD false = false → Ok M (term .erased Γ p P .total Uses.none) →
      (D.safe = true → Ok M (anySafe Δ p) ∧ (exact.headD false = true → Equal Δ p (base .any))) →
      Recursive G D l uses Γ Δ (.args (K.inst p) positive.tail exact.tail ps) →
      Recursive G D l uses Γ Δ (.args (pi .erased P K) positive exact (arg .erased p ps))
  | nested {uses Γ Δ m K positive exact p ps} : positive.headD false = true → Recursive G D l uses Γ Δ (.type p) →
      (D.safe = true → exact.headD false = true → Equal Δ p (base .any)) →
      Recursive G D l uses Γ Δ (.args (K.inst p) positive.tail exact.tail ps) →
      Recursive G D l uses Γ Δ (.args (pi .erased (sort (.type m)) K) positive exact (arg .erased p ps))

/-- `FieldsOk M G d D params l Γ Δ uses fields mutable T cells`: the rest `T` of a constructor type is allowed after `fields` fields.
`mutable` tells whether one of them is mutable.

`Δ` is `Γ` with safe parameters: values of `d` may enter `Any` if the parameters may. The types themselves have to be right for all
parameters, so `Γ` does not assume that. No type mentions a mutable field, or a field whose type is recursive. -/
inductive FieldsOk (G : Nat → Option Data) (d : Nat) (D : Data) (params l : Nat) : Ctx → Ctx → List Bool → Nat → Bool → Term → List Bool → Prop where
  | done {Γ Δ uses fields mutable ε} : ε = (if mutable then .prog else .total) →
      FieldsOk G d D params l Γ Δ uses fields mutable (ret ε (dataType d (ownParams params fields))) []
  | proof {Γ Δ uses fields mutable A T m cells} : Ok M (term .erased Γ A (sort (.prop m)) .total Uses.none) → m ≤ l →
      FieldsOk G d D params l (.plain .erased A :: Γ) (.plain .erased A :: Δ) (false :: uses) (fields + 1) mutable T cells →
      FieldsOk G d D params l Γ Δ uses fields mutable (pi .erased A T) (false :: cells)
  | erased {Γ Δ uses fields mutable A T m cells} : Ok M (term .erased Γ A (sort (.type m)) .total Uses.none) → m ≤ l →
      FieldsOk G d D params l (.plain .erased A :: Γ) (.plain .erased A :: Δ) (false :: uses) (fields + 1) mutable T cells →
      FieldsOk G d D params l Γ Δ uses fields mutable (pi .erased A T) (false :: cells)
  | field {Γ Δ uses fields mutable A T m cells} : Ok M (term .erased Γ A (sort (.type m)) .total Uses.none) → m ≤ l →
      (D.safe = true → Ok M (anySafe Δ A)) →
      FieldsOk G d D params l (.plain .many A :: Γ) (.plain .many A :: Δ) (false :: uses) (fields + 1) mutable T cells →
      FieldsOk G d D params l Γ Δ uses fields mutable (pi .many A T) (false :: cells)
  | recursive {Γ Δ uses fields mutable π A T cells} : π ≠ .once → Recursive M G D l uses Γ Δ (.type A) →
      FieldsOk G d D params l (.hidden :: Γ) (.hidden :: Δ) (false :: uses) (fields + 1) mutable T cells →
      FieldsOk G d D params l Γ Δ uses fields mutable (pi π A T) (false :: cells)
  | cell {Γ Δ uses fields mutable A cells} {T : Term} : Recursive M G D l uses Γ Δ (.type A) → (D.safe = true → Equal Δ A (base .any)) →
      FieldsOk G d D params l (.hidden :: Γ) (.hidden :: Δ) (false :: uses) (fields + 1) true (T.shift 1) cells →
      FieldsOk G d D params l Γ Δ uses fields mutable (pi .many A (T.shift 1)) (true :: cells)

/-- `CtorOk M G d D l params Γ Δ uses K positive T cells`: `T` is the type of a constructor of `d`, after the parameters in `Γ`. `K` is what is
left of the type of `d`. -/
inductive CtorOk (G : Nat → Option Data) (d : Nat) (D : Data) (l : Nat) : Nat → Ctx → Ctx → List Bool → Term → List Bool → Term → List Bool →
    Prop where
  | fields {params Γ Δ uses positive T cells} : FieldsOk M G d D params l Γ Δ uses 0 false T cells →
      CtorOk G d D l params Γ Δ uses (ret .total (sort (.type l))) positive T cells
  | fixed {params Γ Δ uses positive P K T cells} : positive.headD false = false →
      CtorOk G d D l (params + 1) (.plain .erased P :: Γ) (.param P (D.exact.getD params false) :: Δ) (false :: uses) K positive.tail T cells →
      CtorOk G d D l params Γ Δ uses (pi .erased P K) positive (pi .erased P T) (false :: cells)
  | positive {params Γ Δ uses positive m K T cells} : positive.headD false = true →
      CtorOk G d D l (params + 1) (.hidden :: Γ) (.hiddenParam (D.exact.getD params false) :: Δ) (true :: uses) K positive.tail T cells →
      CtorOk G d D l params Γ Δ uses (pi .erased (sort (.type m)) K) positive (pi .erased (sort (.type m)) T) (false :: cells)

/-- The parameters of a data type, and the sort of the type. A parameter that is used positively is a type. -/
inductive ParamsOk (l : Nat) : Ctx → List Bool → Term → Prop where
  | done {Γ positive} : ParamsOk l Γ positive (ret .total (sort (.type l)))
  | fixed {Γ positive P K s} : positive.headD false = false → Ok M (term .erased Γ P (sort s) .total Uses.none) →
      ParamsOk l (.plain .erased P :: Γ) positive.tail K → ParamsOk l Γ positive (pi .erased P K)
  | positive {Γ positive m K} : positive.headD false = true → m ≤ l → ParamsOk l (.hidden :: Γ) positive.tail K →
      ParamsOk l Γ positive (pi .erased (sort (.type m)) K)

/-- **Every declaration is accepted.** -/
def Accepted : Prop := ∀ d D, M.data d = some D → D.ty.Closed ∧
  (D.covariant.any id = true → ∀ C ∈ D.ctors, CovariantCtor (M.before (D.group + 1)).data [] D.ty D.covariant C.ty C.cells) ∧
  ∃ l, ParamsOk (M.before D.group) l [] D.positive D.ty ∧
  ∀ C ∈ D.ctors, C.ty.Closed ∧ CtorOk (M.before D.group) (M.group D.group) d D l 0 [] [] [] D.ty D.positive C.ty C.cells

end Typekernel.Core
