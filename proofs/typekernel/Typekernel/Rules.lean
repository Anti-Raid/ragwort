import Typekernel.Syntax

/-!
# The typing rules

This file is the reference for section 4 of `docs/typed-ragwort/EXP-LAMBDA-KERNEL.md`. If the two disagree, this file is right.
`README.md` lists the rules of stage 1 that are still missing here.
-/

namespace Typekernel

open Term

/-- A variable in scope. -/
structure Entry where
  count : Count
  /-- The type, in terms of the variables outside this one. -/
  ty : Term
  /-- The value of a total `let`, in terms of the variables outside this one. -/
  val : Option Term := none
  /-- Whether reading the variable is not total: some `set!` assigns it, or its definition may not be finished. -/
  late : Bool := false
  /-- Whether this is a type parameter that stands only for types which are `AnySafe`. -/
  safe : Bool := false

/-- The variables in scope, with the innermost one first. -/
abbrev Ctx := List Entry

/-- A constructor. The type takes the parameters of the data type, erased, and then the fields. -/
structure Ctor where
  ty : Term
  /-- For each parameter and field, whether it is mutable. -/
  cells : List Bool

/-- A `struct:`, which has one constructor, or an `enum:`. -/
structure Data where
  /-- The parameters, and the sort of the type. -/
  ty : Term
  ctors : List Ctor
  /-- Whether values are `AnySafe` if the parameters are. -/
  safe : Bool := false
  /-- For each parameter, whether fields use it only as the type of a value. A type may contain itself below such a parameter, as in a tree
  with a list of trees. Missing entries count as `false`. -/
  positive : List Bool := []

/-- Whether no field is mutable. -/
def Data.frozen (D : Data) : Bool := D.ctors.all fun c => c.cells.all (!·)

structure Module where
  data : Nat → Option Data := fun _ => none
  /-- A data type whose declaration is being checked. No rule uses its constructors. -/
  names : Nat → Option Data := fun _ => none

/-- Whether a term exists at run time. Uses of variables count only there. -/
inductive Place where
  | runtime
  | erased
  deriving DecidableEq

def Place.use : Place → Nat → Uses
  | runtime, i => Uses.one i
  | erased, _ => Uses.none

abbrev type0 : Term := sort (.type 0)

/-- The types of the primitives. The kernel trusts this table. -/
def Prim.ty : Prim → Term
  | add => pi .many (base .int) (pi .many (base .int) (ret .total (base .int)))
  | less => pi .many (base .int) (pi .many (base .int) (ret .total (base .bool)))
  | stringLength => pi .many (base .string) (ret .total (base .int))
  | isInt | isString | isNone => pi .many (base .any) (ret .total (base .bool))
  | isNil | truthy => pi .erased type0 (pi .many (var 0) (ret .total (base .bool)))
  | box => pi .erased type0 (pi .many (var 0) (ret .prog (boxOf (var 1))))
  | unbox => pi .erased type0 (pi .many (boxOf (var 0)) (ret .prog (var 1)))
  | setBox => pi .erased type0 (pi .many (boxOf (var 0)) (pi .many (var 1) (ret .prog (base .void))))
  | sameBox => pi .erased type0 (pi .many (boxOf (var 0)) (pi .many (boxOf (var 1)) (ret .total (base .bool))))
  | freeze => pi .many (base .any) (ret .prog (base .any))
  | raise => pi .many (base .any) (ret .prog (base .never))
  | callcc =>
    pi .erased type0
      (pi .many (pi .many (pi .many (var 0) (ret .prog (base .never))) (ret .prog (var 1))) (ret .prog (var 1)))
  | makeEffect => pi .erased type0 (pi .erased type0 (ret .prog (effect (var 1) (var 0))))
  -- These call the continuation in a way that no ordinary function understands.
  | copy => pi .erased type0 (pi .erased type0 (pi .many (resumption (var 1) (var 0)) (ret .prog (resumption (var 2) (var 1)))))
  | cancel => pi .erased type0 (pi .erased type0 (pi .many (resumption (var 1) (var 0)) (ret .prog (base .void))))

def Lit.ty : Lit → Term
  | int _ => Term.base .int
  | string _ => Term.base .string
  | bool _ => Term.base .bool
  | void => Term.base .void
  | nil => Term.base .nil
  | none => Term.base .none

/-- `Computes f args r`: a primitive that types can evaluate, applied to values. -/
inductive Computes : Prim → Term → Term → Prop where
  | add (m n : Int) : Computes .add (arg .many (lit (.int m)) (arg .many (lit (.int n)) done)) (lit (.int (m + n)))
  | less (m n : Int) :
      Computes .less (arg .many (lit (.int m)) (arg .many (lit (.int n)) done)) (lit (.bool (decide (m < n))))
  | sameBox (A : Term) (m n : Nat) :
      Computes .sameBox (arg .erased A (arg .many (address m) (arg .many (address n) done))) (lit (.bool (decide (m = n))))
  | stringLength (t : String) : Computes .stringLength (arg .many (lit (.string t)) done) (lit (.int t.length))
  | test {f v s b} : v.shape = some s → s.test f = some b → Computes f (arg .many v done) (lit (.bool b))
  | typedTest {f A v s b} : v.shape = some s → s.typedTest f = some b →
      Computes f (arg .erased A (arg .many v done)) (lit (.bool b))

/-- `Narrows A B x test v`: if `test` gives `v`, then `x` of type `A` also has the type `B`. The kernel trusts this table. -/
inductive Narrows : (A B x test v : Term) → Prop where
  | anyInt (x) : Narrows (base .any) (base .int) x (app (prim .isInt) (arg .many x done)) yes
  | numberInt (x) : Narrows (base .number) (base .int) x (app (prim .isInt) (arg .many (up (base .any) x) done)) yes
  | anyString (x) : Narrows (base .any) (base .string) x (app (prim .isString) (arg .many x done)) yes
  | anyNone (x) : Narrows (base .any) (base .none) x (app (prim .isNone) (arg .many x done)) yes
  | notNil (A x) : Narrows (nullable A) A x (app (prim .isNil) (arg .erased (nullable A) (arg .many x done))) no

/-- `AnyTele T`: `T` is the type of a function that untyped code may be: all parameters and the result are `Any`. -/
inductive AnyTele : Term → Prop where
  | ret : AnyTele (ret .prog (base .any))
  | pi {T} : AnyTele T → AnyTele (pi .many (base .any) T)

/-- Goes below a new binder and adds its variable to a call of a constructor. -/
def addField (π : Count) : Term → Term
  | .node (.app .total) c as => app (c.shift 1) (snoc π (var 0) (as.shift 1))
  | t => t

/-- The type of a `match` arm for a constructor whose type, after its parameters, is `T`. The arm takes the fields and a
proof, and returns a `B`. `made` is the constructor with the fields so far. The proof says that `v` is `made`. Without a `v`, it says
nothing. -/
def armType (ε : Mode) (T : Term) (v : Option Term) (B made : Term) : Term :=
  match T with
  | .bind (.pi π) A T => pi π A (armType ε T (v.map (·.shift 1)) (B.shift 1) (addField π made))
  | .node (.ret _) D _ =>
    match v with
    | some v => pi .erased (eq D v made) (ret ε (B.shift 1))
    | none => pi .erased (eq (Term.base .bool) yes yes) (ret ε (B.shift 1))
  | T => T
termination_by structural T

/-- `FieldType v i T k π A`: field `k` of `v` has the count `π` and the type `A`. `T` is the type of the constructor from field `i` on.
Types of later fields can mention earlier ones. -/
inductive FieldType (v : Term) : Nat → Term → Nat → Count → Term → Prop where
  | here {i π A T} : FieldType v i (pi π A T) i π A
  | later {i k π π' A A' T} : FieldType v (i + 1) (T.inst (field i v)) k π A → FieldType v i (pi π' A' T) k π A

/-- As `FieldType`, for a constructor in which no type mentions an earlier field. -/
inductive PlainFieldType : Nat → Term → Nat → Count → Term → Prop where
  | here {i π A T} : PlainFieldType i (pi π A T) i π A
  | later {i k π π' A A'} {T : Term} : PlainFieldType (i + 1) T k π A → PlainFieldType i (pi π' A' (T.shift 1)) k π A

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
  /-- Untyped code can use values of type `A` without breaking a type. -/
  | anySafe (Γ : Ctx) (A : Term)
  /-- All arguments of a data type are `AnySafe`. -/
  | safeArgs (Γ : Ctx) (as : Term)

variable (M : Module)

/-- `Equal Γ a b`: the terms are the same after evaluation. It does not look at types, and `Γ` matters only for its known values.

Evaluation goes everywhere, also into the bodies of programs. But a call or a `let` disappears only if it is marked as total, so no
effect is dropped or repeated. -/
inductive Equal : Ctx → Term → Term → Prop where
  | refl {Γ a} : Equal Γ a a
  | symm {Γ a b} : Equal Γ a b → Equal Γ b a
  | trans {Γ a b c} : Equal Γ a b → Equal Γ b c → Equal Γ a c
  | node {Γ g a a' b b'} : Equal Γ a a' → Equal Γ b b' → Equal Γ (node g a b) (node g a' b')
  | bind {Γ g a a' b b'} {e : Entry} : e.val = none → Equal Γ a a' → Equal (e :: Γ) b b' → Equal Γ (.bind g a b) (.bind g a' b')
  | param {Γ π A t a as} : Equal Γ (app (lam π A t) (arg π a as)) (app (t.inst a) as)
  | body {Γ t} : Equal Γ (app (body .total t) done) t
  | letIn {Γ π A t u} : Equal Γ (letIn π A t u) (u.inst t)
  | known {Γ i v} {e : Entry} : Γ[i]? = some e → e.val = some v → Equal Γ (var i) (v.shift (i + 1))
  | iteTrue {Γ v s P t Q u} : v.shape = some s → s.truthy = true → Equal Γ (ite v P t Q u) (t.inst (proof (atom .refl)))
  | iteFalse {Γ v s P t Q u} : v.shape = some s → s.truthy = false → Equal Γ (ite v P t Q u) (u.inst (proof (atom .refl)))
  | prim {Γ f as r} : Computes f as r → Equal Γ (app (prim f) as) r
  | isData {Γ d v s} : v.shape = some s → Equal Γ (app (atom (.isData d)) (arg .many v done)) (lit (.bool (s.isData d)))
  | caseOf {Γ n d c cells as arms arm} : IsArgs as → arms.nthCase c = some arm →
      Equal Γ (mat n (app (atom (.ctor d c cells)) as) arms) (app arm (snoc .erased (proof (atom .refl)) (as.dropArgs n)))
  | field {Γ i d c cells as a} : as.nthArg i = some a → cells[i]? = some false →
      Equal Γ (field i (app (atom (.ctor d c cells)) as)) a
  | up {Γ B t} : Equal Γ (up B t) t
  | down {Γ B x q} : Equal Γ (down B x q) x
  | proof {Γ q q'} : Equal Γ (proof q) (proof q')

open Judg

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
  | effect {Γ Q R} : Ok (term .erased Γ Q type0 .total Uses.none) → Ok (term .erased Γ R type0 .total Uses.none) →
      Ok (term .erased Γ (effect Q R) type0 .total Uses.none)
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
  | refl {Γ A a b l} : Ok (term .erased Γ (eq A a b) (sort (.prop l)) .total Uses.none) → Equal Γ a b →
      Ok (term .erased Γ (atom .refl) (eq A a b) .total Uses.none)
  | proof {Γ q P l} : Ok (term .erased Γ q P .total Uses.none) → Ok (term .erased Γ P (sort (.prop l)) .total Uses.none) →
      Ok (term .erased Γ (proof q) P .total Uses.none)
  | absurd {p Γ A q s} : Ok (term .erased Γ A (sort s) .total Uses.none) → Ok (term .erased Γ q (atom .false) .total Uses.none) →
      Ok (term p Γ (node .absurd A q) A .total Uses.none)

  -- Data

  | data {Γ d} {D : Data} : M.data d = some D → Ok (term .erased Γ (atom (.data d)) (D.ty.shift Γ.length) .total Uses.none)
  | dataName {Γ d} {D : Data} : M.names d = some D → Ok (term .erased Γ (atom (.data d)) (D.ty.shift Γ.length) .total Uses.none)
  | ctor {p Γ d c} {D : Data} {C : Ctor} : M.data d = some D → D.ctors[c]? = some C →
      Ok (term p Γ (atom (.ctor d c C.cells)) (C.ty.shift Γ.length) .total Uses.none)
  | isData {p Γ d} {D : Data} : M.data d = some D → D.ty = ret .total type0 →
      Ok (term p Γ (atom (.isData d)) (pi .many (base .any) (ret .total (base .bool))) .total Uses.none)
  /-- Each arm learns which constructor it is for. This needs a total value without mutable fields. The type `B` has to be checked, since a
  type without constructors has no arms that would do it. -/
  | matchTotal {p Γ v d params arms B s ε U V} {D : Data} : M.data d = some D → D.frozen = true →
      Ok (term p Γ v (dataType d params) .total U) → Ok (cases p Γ d params (some v) 0 D.ctors arms B ε V) →
      Ok (term .erased Γ B (sort s) .total Uses.none) → Ok (runs Γ B ε) →
      Ok (term p Γ (mat params.argCount v arms) B ε (U.plus V))
  | matchProg {p Γ v d params arms B δ ε U V} {D : Data} : M.data d = some D →
      Ok (term p Γ v (dataType d params) δ U) → Ok (cases p Γ d params none 0 D.ctors arms B ε V) → Ok (runs Γ B .prog) →
      Ok (term p Γ (mat params.argCount v arms) B .prog (U.plus V))
  | casesDone {p Γ d params v c B ε} : Ok (cases p Γ d params v c [] done B ε Uses.none)
  | casesCase {p Γ d params v c C cs T arm rest B ε U V} : params.applyType (Ctor.ty C |>.shift Γ.length) = some T →
      Ok (lams p Γ arm (armType ε T v B (app (atom (.ctor d c C.cells)) params)) U) →
      Ok (cases p Γ d params v (c + 1) cs rest B ε V) →
      Ok (cases p Γ d params v c (C :: cs) (case arm rest) B ε (U.larger V))
  /-- An immutable field of a `struct:`. An erased field can be read in erased places only. -/
  | field {p Γ v d params C T i π A U} {D : Data} : M.data d = some D → D.ctors = [C] →
      Ok (term p Γ v (dataType d params) .total U) → params.applyType (C.ty.shift Γ.length) = some T →
      FieldType v params.argCount T i π A → (π = .erased → p = .erased) → C.cells[i]? = some false →
      Ok (term p Γ (field i v) A .total U)
  /-- A field of any `struct:`, if its type does not mention other fields. Reading a mutable field is not total. -/
  | fieldProg {p Γ v d params C T i π A δ U} {D : Data} : M.data d = some D → D.ctors = [C] →
      Ok (term p Γ v (dataType d params) δ U) → params.applyType (C.ty.shift Γ.length) = some T →
      PlainFieldType params.argCount T i π A → π ≠ .erased → i < C.cells.length → Ok (runs Γ A .prog) →
      Ok (term p Γ (field i v) A .prog U)
  | setField {p Γ v a d params C T i π A δ ε U V} {D : Data} : M.data d = some D → D.ctors = [C] →
      Ok (term p Γ v (dataType d params) δ U) → params.applyType (C.ty.shift Γ.length) = some T →
      PlainFieldType params.argCount T i π A → C.cells[i]? = some true → Ok (term p Γ a A ε V) →
      Ok (term p Γ (node (.setField i) v a) (base .void) .prog (U.plus (V.times .many)))

  -- Changing the type or the mode of a term

  /-- A total term may stand where a program may, such as in one branch of an `if` whose other branch is a program. -/
  | asProg {p Γ t A U} : Ok (term p Γ t A .total U) → Ok (runs Γ A .prog) → Ok (term p Γ t A .prog U)

  | conv {p Γ t A B s ε U} : Ok (term p Γ t A ε U) → Equal Γ A B → Ok (term .erased Γ B (sort s) .total Uses.none) →
      Ok (term p Γ t B ε U)
  | up {p Γ t A B s ε U} : Ok (term p Γ t A ε U) → Ok (sub Γ A B) → Ok (term .erased Γ B (sort s) .total Uses.none) →
      Ok (term p Γ (up B t) B ε U)
  | down {p Γ x q A B test v U} : Ok (term p Γ x A .total U) → Narrows A B x test v →
      Ok (term .erased Γ q (eq (base .bool) test v) .total Uses.none) → Ok (term p Γ (down B x q) B .total U)

  /-- A value of type `Any` that passed the test `S?`. In types, `Any` does not say what the fields of a value are, so this is a program. -/
  | downData {p Γ x q d U} {D : Data} : M.data d = some D → D.ty = ret .total type0 → Ok (term p Γ x (base .any) .total U) →
      Ok (term .erased Γ q (eq (base .bool) (app (atom (.isData d)) (arg .many x done)) yes) .total Uses.none) →
      Ok (runs Γ (dataType d done) .prog) → Ok (term p Γ (down (dataType d done) x q) (dataType d done) .prog U)

  -- Programs

  | perform {p Γ f a Q R δ ε U V} : Ok (term p Γ f (effect Q R) δ U) → Ok (term p Γ a Q ε V) → Ok (runs Γ R .prog) →
      Ok (term p Γ (perform f a) R .prog (U.plus V))
  | handle {p Γ t hs B ε U V} : Ok (term p Γ t B ε U) → Ok (arms p Γ hs B V) → Ok (runs Γ B .prog) →
      Ok (term p Γ (node .handle t hs) B .prog ((U.plus V).times .many))
  | armsDone {p Γ B} : Ok (arms p Γ done B Uses.none)
  /-- The arm sees the request and `k`, which returns the result of the whole `handle`. -/
  | armsArm {p Γ π f Q R K t rest B l ε U V W} : Ok (term p Γ f (effect Q R) .total U) →
      K = resumption (R.shift 1) (B.shift 1) → Ok (term .erased (⟨.many, Q, none, false, false⟩ :: Γ) K (sort (.type l)) .total Uses.none) →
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
  | runsTotal {Γ B} : Ok (runs Γ B .total)
  | runsProg {Γ B l} : Ok (term .erased Γ B (sort (.type l)) .total Uses.none) → Ok (runs Γ B .prog)

  -- When a value fits a wider type

  | subEqual {Γ A B} : Equal Γ A B → Ok (sub Γ A B)
  | subTrans {Γ A B C s} : Ok (term .erased Γ B (sort s) .total Uses.none) → Ok (sub Γ A B) → Ok (sub Γ B C) → Ok (sub Γ A C)
  | subNever {Γ A} : Ok (sub Γ (base .never) A)
  | subInt {Γ} : Ok (sub Γ (base .int) (base .number))
  | subNil {Γ A} : Ok (sub Γ (base .nil) (nullable A))
  | subSome {Γ A} : Ok (sub Γ A (nullable A))
  | subNullable {Γ A B} : Ok (sub Γ A B) → Ok (sub Γ (nullable A) (nullable B))
  | subLevel {Γ l m} : l ≤ m → Ok (sub Γ (Term.sort (.type l)) (Term.sort (.type m)))
  | subFunction {Γ T T'} : Ok (subTele Γ T T') → Ok (sub Γ T T')
  | subRet {Γ δ ε A B} : δ.fits ε = true → Ok (sub Γ A B) → Ok (subTele Γ (ret δ A) (ret ε B))
  /-- A continuation can be called like any function. The other direction would let `effect/copy` call an ordinary function. -/
  | subResumption {Γ R B} : Ok (sub Γ (resumption R B) (pi .many R (ret .prog (B.shift 1))))
  | subPi {Γ π A A' T T'} : Ok (sub Γ A' A) → Ok (subTele (⟨π, A', none, false, false⟩ :: Γ) T T') →
      Ok (subTele Γ (pi π A T) (pi π A' T'))
  | subAny {Γ A} : Ok (term .erased Γ A type0 .total Uses.none) → Ok (anySafe Γ A) → Ok (sub Γ A (base .any))

  -- What untyped code may see

  | safeBase {Γ b} : Ok (anySafe Γ (base b))
  | safeEqual {Γ A B} : Equal Γ A B → Ok (anySafe Γ B) → Ok (anySafe Γ A)
  | safeNullable {Γ A} : Ok (anySafe Γ A) → Ok (anySafe Γ (nullable A))
  | safeBox {Γ} : Ok (anySafe Γ (boxOf (base .any)))
  | safeEffect {Γ} : Ok (anySafe Γ (effect (base .any) (base .any)))
  /-- Only functions that count as programs: `Any` would otherwise hide a total function that calls itself. -/
  | safeRet {Γ B} : Ok (anySafe Γ B) → Ok (anySafe Γ (ret .prog B))
  | safeData {Γ d params} {D : Data} : M.data d = some D → D.safe = true → Ok (safeArgs Γ params) → Ok (anySafe Γ (dataType d params))
  | safeName {Γ d params} {D : Data} : M.names d = some D → D.safe = true → Ok (safeArgs Γ params) → Ok (anySafe Γ (dataType d params))
  | safeArgsDone {Γ} : Ok (safeArgs Γ done)
  | safeArgsArg {Γ a as} : Ok (anySafe Γ a) → Ok (safeArgs Γ as) → Ok (safeArgs Γ (arg .erased a as))
  | safeVar {Γ i} {e : Entry} : Γ[i]? = some e → e.safe = true → e.val = none → Ok (anySafe Γ (var i))
  | safePi {Γ T} : Ok (anySafe (⟨.many, base .any, none, false, false⟩ :: Γ) T) → Ok (anySafe Γ (pi .many (base .any) T))

/-! ## Declarations of data types -/

/-- `Absent d t`: the type `d` does not occur in `t`. -/
def Absent (d : Nat) : Term → Prop
  | var _ => True
  | atom (.data e) | atom (.ctor e _ _) | atom (.isData e) => e < d
  | atom _ => True
  | node _ a b | .bind _ a b => Absent d a ∧ Absent d b

/-- Whether a function type ends in the arrow of a program. -/
inductive ProgTele : Term → Prop where
  | ret {B} : ProgTele (ret .prog B)
  | pi {π A T} : ProgTele T → ProgTele (pi π A T)

/-- What must not stand to the left of a total arrow: the type that is being declared, or a parameter that claims to be used positively. -/
inductive Target where
  | data (d : Nat)
  | var (i : Nat)

/-- The same target below a binder. -/
def Target.shift : Target → Target
  | .data d => .data d
  | .var i => .var (i + 1)

def Target.AbsentFrom : Target → Term → Prop
  | .data d, t => Absent d t
  | .var i, t => ¬ Free i t

/-- What `Positive` is about: a type, or arguments for a data type with these flags. -/
inductive Part where
  | type (A : Term)
  | args (positive : List Bool) (ps : Term)

/-- `Positive M t (.type A)`: the target `t` does not stand to the left of a total arrow in `A`, since total code could then run forever.
Total code cannot call a program, so a program may take it. Below another data type, it may stand only where that type uses its parameter
positively. -/
inductive Positive (M : Module) : Target → Part → Prop where
  | absent {t A} : t.AbsentFrom A → Positive M t (.type A)
  | var {i} : Positive M (.var i) (.type (var i))
  | data {t e ps} {E : Data} : M.data e = some E ∨ M.names e = some E → Positive M t (.args E.positive ps) → Positive M t (.type (dataType e ps))
  | nullable {t A} : Positive M t (.type A) → Positive M t (.type (nullable A))
  | program {t T} : ProgTele T → Positive M t (.type T)
  /-- Reading a box is not total. -/
  | boxOf {t A} : Positive M t (.type (boxOf A))
  | ret {t ε B} : Positive M t (.type B) → Positive M t (.type (ret ε B))
  | pi {t π A T} : t.AbsentFrom A → Positive M t.shift (.type T) → Positive M t (.type (pi π A T))
  | done {t positive} : Positive M t (.args positive done)
  | unused {t positive p ps} : t.AbsentFrom p → Positive M t (.args positive.tail ps) → Positive M t (.args positive (arg .erased p ps))
  | used {t positive p ps} : positive.headD false = true → Positive M t (.type p) → Positive M t (.args positive.tail ps) →
      Positive M t (.args positive (arg .erased p ps))

/-- The parameters of a data type as arguments, seen from below `fields` fields. -/
def ownParams : (params fields : Nat) → Term
  | 0, _ => done
  | n + 1, fields => arg .erased (var (fields + n)) (ownParams n fields)

/-- What is checked of a field besides its own type: the type `d`, and all parameters that claim to be used positively. -/
inductive Checked (d : Nat) (D : Data) (params fields : Nat) : Target → Prop where
  | self : Checked d D params fields (.data d)
  | param {j} : j < params → D.positive[j]? = some true → Checked d D params fields (.var (fields + (params - 1 - j)))

/-- `FieldsOk d D params l Γ fields any T cells`: the rest `T` of a constructor type is allowed. `any` tells whether an earlier field is
mutable. -/
inductive FieldsOk (d : Nat) (D : Data) (params l : Nat) : Ctx → Nat → Bool → Term → List Bool → Prop where
  | done {Γ fields mutable ε} : ε = (if mutable then .prog else .total) →
      FieldsOk d D params l Γ fields mutable (ret ε (dataType d (ownParams params fields))) []
  | proof {Γ fields mutable A T m cells} : Ok M (term .erased Γ A (sort (.prop m)) .total Uses.none) → m ≤ l →
      (∀ t, Checked d D params fields t → t.AbsentFrom A) →
      FieldsOk d D params l (⟨.erased, A, none, false, false⟩ :: Γ) (fields + 1) mutable T cells →
      FieldsOk d D params l Γ fields mutable (pi .erased A T) (false :: cells)
  | erased {Γ fields mutable A T m cells} : Ok M (term .erased Γ A (sort (.type m)) .total Uses.none) → m ≤ l →
      (∀ t, Checked d D params fields t → Positive M t (.type A)) →
      FieldsOk d D params l (⟨.erased, A, none, false, false⟩ :: Γ) (fields + 1) mutable T cells →
      FieldsOk d D params l Γ fields mutable (pi .erased A T) (false :: cells)
  | field {Γ fields mutable A T m cells} : Ok M (term .erased Γ A (sort (.type m)) .total Uses.none) → m ≤ l →
      (∀ t, Checked d D params fields t → Positive M t (.type A)) → (D.safe = true → Ok M (anySafe Γ A)) →
      FieldsOk d D params l (⟨.many, A, none, false, false⟩ :: Γ) (fields + 1) mutable T cells →
      FieldsOk d D params l Γ fields mutable (pi .many A T) (false :: cells)
  /-- Untyped code can write a mutable field, so a safe type has only mutable fields of type `Any`. No type mentions the field. -/
  | cell {Γ fields mutable A m cells} {T : Term} : Ok M (term .erased Γ A (sort (.type m)) .total Uses.none) → m ≤ l →
      (D.safe = true → Equal Γ A (base .any)) →
      FieldsOk d D params l (⟨.many, A, none, false, false⟩ :: Γ) (fields + 1) true (T.shift 1) cells →
      FieldsOk d D params l Γ fields mutable (pi .many A (T.shift 1)) (true :: cells)

/-- `CtorOk d D l params Γ K T cells`: `T` is the type of a constructor of `d`. `K` is the type of `d` after the parameters in `Γ`. -/
inductive CtorOk (d : Nat) (D : Data) (l : Nat) : Nat → Ctx → Term → Term → List Bool → Prop where
  | fields {params Γ T cells} : FieldsOk M d D params l Γ 0 false T cells →
      CtorOk d D l params Γ (ret .total (sort (.type l))) T cells
  /-- A parameter that claims to be used positively is a type, and the types of the later parameters do not mention it. -/
  | param {params Γ P K T cells} : (D.positive[params]? = some true → ∃ m, m ≤ l ∧ P = sort (.type m)) →
      (∀ t, Checked d D params 0 t → t.AbsentFrom P) →
      CtorOk d D l (params + 1) (⟨.erased, P, none, false, D.safe⟩ :: Γ) K T cells →
      CtorOk d D l params Γ (pi .erased P K) (pi .erased P T) (false :: cells)

/-! ### Data types that the proofs cover

These rules check a declaration in the module as it was before the type existed. A type may contain itself, but not as the parameter of a
total function. The rules above also allow total functions that return the type itself, which no proof covers yet. -/

/-- The module with only the data types before `d`. -/
def Module.before (M : Module) (d : Nat) : Module := { M with data := fun e => if e < d then M.data e else none, names := fun _ => none }

/-- A variable that no type may mention: total code cannot read it. -/
def Entry.hidden : Entry := ⟨.erased, base .void, none, true, false⟩

/-- A variable for a parameter or a field that types may mention. -/
def Entry.plain (π : Count) (A : Term) : Entry := ⟨π, A, none, false, false⟩

/-- What `Recursive` is about: a type, the type of a program, or arguments for a data type. `K` is the type of the data type after the
earlier arguments. -/
inductive Nested where
  | type (A : Term)
  | calls (T : Term)
  | args (K : Term) (positive : List Bool) (ps : Term)

/-- `Recursive M d D l uses Γ Δ (.type A)`: a field of the type `d` may have the type `A`, which can mention `d` and the parameters that are
used positively. `uses` tells which variables are such parameters. `Δ` is `Γ` with safe parameters, see `SimpleFields`.

A program may take and return `d`, since total code cannot call it. A total function may not. Programs and boxes never enter `Any` with a
type that mentions `d`, so they are only for types that do not claim to be safe. -/
inductive Recursive (d : Nat) (D : Data) (l : Nat) : List Bool → Ctx → Ctx → Nested → Prop where
  | plain {uses Γ Δ A m} : Ok M (term .erased Γ A (sort (.type m)) .total Uses.none) → m ≤ l → (D.safe = true → Ok M (anySafe Δ A)) →
      Recursive d D l uses Γ Δ (.type A)
  | var {uses Γ Δ i} : uses[i]? = some true → Recursive d D l uses Γ Δ (.type (var i))
  | nullable {uses Γ Δ A} : Recursive d D l uses Γ Δ (.type A) → Recursive d D l uses Γ Δ (.type (nullable A))
  | boxOf {uses Γ Δ A} : D.safe = false → Recursive d D l uses Γ Δ (.type A) → Recursive d D l uses Γ Δ (.type (boxOf A))
  | self {uses Γ Δ ps} : Recursive d D l uses Γ Δ (.args D.ty D.positive ps) → Recursive d D l uses Γ Δ (.type (dataType d ps))
  | data {uses Γ Δ e ps} {E : Data} : M.data e = some E → (D.safe = true → E.safe = true) →
      Recursive d D l uses Γ Δ (.args E.ty E.positive ps) → Recursive d D l uses Γ Δ (.type (dataType e ps))
  | program {uses Γ Δ T} : D.safe = false → Recursive d D l uses Γ Δ (.calls T) → Recursive d D l uses Γ Δ (.type T)
  | gives {uses Γ Δ B} : Recursive d D l uses Γ Δ (.type B) → Recursive d D l uses Γ Δ (.calls (ret .prog B))
  | takes {uses Γ Δ π A T} : Recursive d D l uses Γ Δ (.type A) → Recursive d D l (false :: uses) (.hidden :: Γ) (.hidden :: Δ) (.calls T) →
      Recursive d D l uses Γ Δ (.calls (pi π A T))
  /-- Later types may mention a parameter whose type has nothing to do with `d`. -/
  | takesPlain {uses Γ Δ π A T s} : Ok M (term .erased Γ A (sort s) .total Uses.none) → s.number ≤ l →
      Recursive d D l (false :: uses) (.plain π A :: Γ) (.plain π A :: Δ) (.calls T) → Recursive d D l uses Γ Δ (.calls (pi π A T))
  | done {uses Γ Δ m positive} : m ≤ l → Recursive d D l uses Γ Δ (.args (ret .total (sort (.type m))) positive done)
  | fixed {uses Γ Δ P K positive p ps} : positive.headD false = false → Ok M (term .erased Γ p P .total Uses.none) →
      Recursive d D l uses Γ Δ (.args (K.inst p) positive.tail ps) →
      Recursive d D l uses Γ Δ (.args (pi .erased P K) positive (arg .erased p ps))
  | nested {uses Γ Δ m K positive p ps} : positive.headD false = true → Recursive d D l uses Γ Δ (.type p) →
      Recursive d D l uses Γ Δ (.args (K.inst p) positive.tail ps) →
      Recursive d D l uses Γ Δ (.args (pi .erased (sort (.type m)) K) positive (arg .erased p ps))

/-- As `FieldsOk`. `Δ` is `Γ` with safe parameters: values of `d` may enter `Any` if the parameters may. The types themselves have to be
right for all parameters, so `Γ` does not assume that. No type mentions a mutable field, or a field whose type is recursive. -/
inductive SimpleFields (d : Nat) (D : Data) (params l : Nat) : Ctx → Ctx → List Bool → Nat → Bool → Term → List Bool → Prop where
  | done {Γ Δ uses fields mutable ε} : ε = (if mutable then .prog else .total) →
      SimpleFields d D params l Γ Δ uses fields mutable (ret ε (dataType d (ownParams params fields))) []
  | proof {Γ Δ uses fields mutable A T m cells} : Ok M (term .erased Γ A (sort (.prop m)) .total Uses.none) → m ≤ l →
      SimpleFields d D params l (.plain .erased A :: Γ) (.plain .erased A :: Δ) (false :: uses) (fields + 1) mutable T cells →
      SimpleFields d D params l Γ Δ uses fields mutable (pi .erased A T) (false :: cells)
  | erased {Γ Δ uses fields mutable A T m cells} : Ok M (term .erased Γ A (sort (.type m)) .total Uses.none) → m ≤ l →
      SimpleFields d D params l (.plain .erased A :: Γ) (.plain .erased A :: Δ) (false :: uses) (fields + 1) mutable T cells →
      SimpleFields d D params l Γ Δ uses fields mutable (pi .erased A T) (false :: cells)
  | field {Γ Δ uses fields mutable A T m cells} : Ok M (term .erased Γ A (sort (.type m)) .total Uses.none) → m ≤ l →
      (D.safe = true → Ok M (anySafe Δ A)) →
      SimpleFields d D params l (.plain .many A :: Γ) (.plain .many A :: Δ) (false :: uses) (fields + 1) mutable T cells →
      SimpleFields d D params l Γ Δ uses fields mutable (pi .many A T) (false :: cells)
  | recursive {Γ Δ uses fields mutable π A T cells} : π ≠ .once → Recursive M d D l uses Γ Δ (.type A) →
      SimpleFields d D params l (.hidden :: Γ) (.hidden :: Δ) (false :: uses) (fields + 1) mutable T cells →
      SimpleFields d D params l Γ Δ uses fields mutable (pi π A T) (false :: cells)
  | cell {Γ Δ uses fields mutable A cells} {T : Term} : Recursive M d D l uses Γ Δ (.type A) → (D.safe = true → Equal Γ A (base .any)) →
      SimpleFields d D params l (.hidden :: Γ) (.hidden :: Δ) (false :: uses) (fields + 1) true (T.shift 1) cells →
      SimpleFields d D params l Γ Δ uses fields mutable (pi .many A (T.shift 1)) (true :: cells)

/-- `SimpleCtor d D l params Γ Δ uses K positive T cells`: as `CtorOk`. -/
inductive SimpleCtor (d : Nat) (D : Data) (l : Nat) : Nat → Ctx → Ctx → List Bool → Term → List Bool → Term → List Bool → Prop where
  | fields {params Γ Δ uses positive T cells} : SimpleFields M d D params l Γ Δ uses 0 false T cells →
      SimpleCtor d D l params Γ Δ uses (ret .total (sort (.type l))) positive T cells
  | fixed {params Γ Δ uses positive P K T cells} : positive.headD false = false →
      SimpleCtor d D l (params + 1) (.plain .erased P :: Γ) (⟨.erased, P, none, false, true⟩ :: Δ) (false :: uses) K positive.tail T cells →
      SimpleCtor d D l params Γ Δ uses (pi .erased P K) positive (pi .erased P T) (false :: cells)
  | positive {params Γ Δ uses positive m K T cells} : positive.headD false = true →
      SimpleCtor d D l (params + 1) (.hidden :: Γ) (.hidden :: Δ) (true :: uses) K positive.tail T cells →
      SimpleCtor d D l params Γ Δ uses (pi .erased (sort (.type m)) K) positive (pi .erased (sort (.type m)) T) (false :: cells)

/-- The parameters of a data type, and the sort of the type. A parameter that is used positively is a type. -/
inductive SimpleParams (l : Nat) : Ctx → List Bool → Term → Prop where
  | done {Γ positive} : SimpleParams l Γ positive (ret .total (sort (.type l)))
  | fixed {Γ positive P K s} : positive.headD false = false → Ok M (term .erased Γ P (sort s) .total Uses.none) →
      SimpleParams l (.plain .erased P :: Γ) positive.tail K → SimpleParams l Γ positive (pi .erased P K)
  | positive {Γ positive m K} : positive.headD false = true → m ≤ l → SimpleParams l (.hidden :: Γ) positive.tail K →
      SimpleParams l Γ positive (pi .erased (sort (.type m)) K)

def Term.Closed (t : Term) : Prop := ∀ i, ¬ Free i t

/-- Each declaration was accepted before its type existed. -/
def Module.Simple : Prop := (∀ d, M.names d = none) ∧ ∀ d D, M.data d = some D → D.ty.Closed ∧ ∃ l, SimpleParams (M.before d) l [] D.positive D.ty ∧
  ∀ C ∈ D.ctors, C.ty.Closed ∧ SimpleCtor (M.before d) d D l 0 [] [] [] D.ty D.positive C.ty C.cells

/-- The module in which the declaration of `d` is checked: the earlier types, and the name of `d`. -/
def Module.declaring (M : Module) (d : Nat) (D : Data) : Module :=
  { M.before d with names := fun e => if e = d then some D else none }

/-- Every declaration is accepted. A data type is checked before its constructors exist. `Modules.lean` has the definitions. -/
def Module.Good : Prop :=
  (∀ d, M.names d = none) ∧
  ∀ d D, M.data d = some D →
    (∃ s, Ok (M.before d) (term .erased [] D.ty (sort s) .total Uses.none)) ∧
    ∃ l, ∀ C ∈ D.ctors, CtorOk (M.declaring d D) d D l 0 [] D.ty C.ty C.cells

end Typekernel
