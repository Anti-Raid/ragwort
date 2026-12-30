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
  /-- For each parameter, whether values are `AnySafe` only if it is `Any` itself, as in a vector that untyped code can write. -/
  exact : List Bool := []
  /-- For each parameter, whether a value keeps its type when this parameter gets wider: a `(List Int)` is a `(List Number)`. -/
  covariant : List Bool := []
  /-- Types with the same number are declared together and may contain each other. All other types they mention have a smaller number. -/
  group : Nat := 0

/-- The arguments that a type has when all we know is that a value of it is an `Any`: each one is `Any`. This is right only for parameters that
may get wider, or that had to be `Any` already. `K` is the type of the data type. -/
def anyArgs : (K : Term) → (covariant exact : List Bool) → Option Term
  | .bind (.pi .erased) _ K, covariant, exact =>
    if covariant.headD false || exact.headD false then (anyArgs K covariant.tail exact.tail).map (arg .erased (base .any)) else none
  | .node (.ret _) _ _, _, _ => some done
  | _, _, _ => none

/-- Whether no field is mutable. -/
def Data.frozen (D : Data) : Bool := D.ctors.all fun c => c.cells.all (!·)

structure Module where
  data : Nat → Option Data := fun _ => none

/-- Whether a term exists at run time. Uses of variables count only there. -/
inductive Place where
  | runtime
  | erased
  deriving DecidableEq

def Place.use : Place → Nat → Uses
  | runtime, i => Uses.one i
  | erased, _ => Uses.none

abbrev type0 : Term := sort (.type 0)

/-- The type of an operation of the runtime. It is never evaluated in types. -/
def hostType : (takes : List Base) → (gives : Base) → Term
  | [], gives => ret .prog (base gives)
  | b :: takes, gives => pi .many (base b) (hostType takes gives)

/-- The types of the primitives. The kernel trusts this table. -/
def Prim.ty : Prim → Term
  | add => pi .many (base .int) (pi .many (base .int) (ret .total (base .int)))
  | less => pi .many (base .int) (pi .many (base .int) (ret .total (base .bool)))
  | same kind => pi .many (base (.other kind)) (pi .many (base (.other kind)) (ret .total (base .bool)))
  | stringLength => pi .many (base .string) (ret .total (base .int))
  | is _ => pi .many (base .any) (ret .total (base .bool))
  | isNil | truthy => pi .erased type0 (pi .many (var 0) (ret .total (base .bool)))
  | box => pi .erased type0 (pi .many (var 0) (ret .prog (boxOf (var 1))))
  | unbox => pi .erased type0 (pi .many (boxOf (var 0)) (ret .prog (var 1)))
  | setBox => pi .erased type0 (pi .many (boxOf (var 0)) (pi .many (var 1) (ret .prog (base .void))))
  | sameBox => pi .erased type0 (pi .many (boxOf (var 0)) (pi .many (boxOf (var 1)) (ret .total (base .bool))))
  | freeze | copyTable => pi .many (base .any) (ret .prog (base .any))
  | read => pi .many (base .any) (pi .many (base .any) (ret .prog (base .any)))
  | write => pi .many (base .any) (pi .many (base .any) (pi .many (base .any) (ret .prog (base .void))))
  | asBox => pi .many (base .any) (ret .prog (boxOf (base .any)))
  | asEffect => pi .many (base .any) (ret .prog (plainEffect (base .any) (base .any)))
  | host _ takes gives => hostType takes gives
  | raise => pi .many (base .any) (ret .prog (base .never))
  | callcc =>
    pi .erased type0
      (pi .many (pi .many (pi .many (var 0) (ret .prog (base .never))) (ret .prog (var 1))) (ret .prog (var 1)))
  | makeEffect => pi .erased type0 (pi .erased (pi .many (var 0) (ret .total type0)) (ret .prog (effect (var 1) (var 0))))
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
  | big _ => Term.base .bigInt
  | float _ => Term.base .float
  | number _ => Term.base .number
  | other kind _ => Term.base (.other kind)

/-- `Computes f args r`: a primitive that types can evaluate, applied to values. -/
inductive Computes : Prim → Term → Term → Prop where
  | add (m n : Int) : Computes .add (arg .many (lit (.int m)) (arg .many (lit (.int n)) done)) (lit (.int (m + n)))
  | less (m n : Int) :
      Computes .less (arg .many (lit (.int m)) (arg .many (lit (.int n)) done)) (lit (.bool (decide (m < n))))
  | same (kind m n : Nat) :
      Computes (.same kind) (arg .many (lit (.other kind m)) (arg .many (lit (.other kind n)) done)) (lit (.bool (decide (m = n))))
  | sameBox (A : Term) (m n : Nat) :
      Computes .sameBox (arg .erased A (arg .many (address m) (arg .many (address n) done))) (lit (.bool (decide (m = n))))
  | stringLength (t : String) : Computes .stringLength (arg .many (lit (.string t)) done) (lit (.int t.length))
  | test {f v s b} : v.shape = some s → s.test f = some b → Computes f (arg .many v done) (lit (.bool b))
  | typedTest {f A v s b} : v.shape = some s → s.typedTest f = some b →
      Computes f (arg .erased A (arg .many v done)) (lit (.bool b))

/-- `Narrows A B x test v`: if `test` gives `v`, then `x` of type `A` also has the type `B`. The kernel trusts this table. -/
inductive Narrows : (A B x test v : Term) → Prop where
  | anyBase {b} (x) : b ≠ .any → Narrows (base .any) (base b) x (app (prim (.is b)) (arg .many x done)) yes
  /-- For example from `Number` to `Int`. -/
  | base {a b} (x) : a ≠ .any → b ≠ .any → Narrows (base a) (base b) x (app (prim (.is b)) (arg .many (up (base .any) x) done)) yes
  | such (A test x) : Narrows A (such A test) x (test.inst x) yes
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

/-! ### Functions that call themselves -/

/-- The type of a total function or of a "for all" statement. -/
inductive TotalType : Term → Prop where
  | ret {B r} : TotalType (node (.ret .total) B r)
  | all {B r} : TotalType (node .all B r)
  | pi {π A T} : TotalType T → TotalType (pi π A T)

/-- One more parameter, the last one. Its type `S` may mention all the others. -/
def addLast (π : Count) (S : Term) : Term → Term
  | .bind (.pi ρ) A T => .bind (.pi ρ) A (addLast π S T)
  | .node g B r => pi π S (.node g (B.shift 1) (r.shift 1))
  | T => T

/-- What gets smaller with each call. -/
inductive Order where
  /-- A value of a data type, and the calls get parts of it. -/
  | parts
  /-- An integer that stays at 0 or above. -/
  | ints

/-- The types of what can get smaller. -/
inductive Order.Fits : Order → Term → Prop where
  | data {d ps} : IsArgs ps → Order.Fits .parts (dataType d ps)
  | nullable {A} : Order.Fits .parts A → Order.Fits .parts (nullable A)
  | ints : Order.Fits .ints (base .int)

/-- The statement that `y` is smaller than `x`. -/
def Order.smaller (y x : Term) : Order → Term
  | .parts => part y x
  | .ints =>
    let negative := app (prim .less) (arg .many y (arg .many (lit (.int 0)) done))
    eq (base .bool) (ite negative (eq (base .bool) negative yes) no (eq (base .bool) negative no)
      ((app (prim .less) (arg .many y (arg .many x done))).shift 1)) yes

/-- Leaves the `n` innermost variables alone, and skips `n` others. -/
def skipName (n i : Nat) : Nat := if i < n then i else i + n

/-- The type of the function itself, as its own body sees it. After its arguments comes a proof that `measure` gets smaller. It is below the
parameters of the function. -/
def selfType (o : Order) (measure T : Term) : Term :=
  addLast .erased (o.smaller (measure.rename (skipName T.pis)) (measure.shift T.pis)) (T.shift T.pis)

/-- The variables for the parameters of a function type. -/
def scope : Term → Ctx → Ctx
  | .bind (.pi π) A T, Γ => scope T (⟨π, A, none, false, false⟩ :: Γ)
  | _, Γ => Γ

/-- All arguments of `as` and then those of `rest`. -/
def append : Term → Term → Term
  | node (.arg π) a more, rest => arg π a (append more rest)
  | _, rest => rest

/-- `PartAt T fs A a`: `a` is one of the fields `fs`, and has the type `A`. -/
inductive PartAt : Term → Term → Term → Term → Prop where
  | here {π A T a rest} : PartAt (pi π A T) (arg π a rest) A a
  | later {π A T a rest B b} : PartAt (T.inst a) rest B b → PartAt (pi π A T) (arg π a rest) B b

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
  /-- One round of a function that calls itself. -/
  | fix {Γ n F as} : IsArgs as → Equal Γ (app (fix n F) as) (app F (snoc .many (again n F) as))
  | again {Γ n F as} : IsArgs as → Equal Γ (app (again n F) as) (app (fix n F) (as.takeArgs n))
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
  /-- A total function that calls itself. `F` gets the function as its last argument, and can call it only where `measure` is smaller. -/
  | fix {p Γ F T measure A o s U} : Ok (tele Γ T s) → TotalType T → Order.Fits o A →
      Ok (term .erased (scope T Γ) measure A .total Uses.none) → Ok (term p Γ F (addLast .many (selfType o measure T) T) .total U) →
      Ok (term p Γ (fix T.pis F) T .total (U.times .many))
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
  | partType {Γ y x A B l m} : Ok (term .erased Γ y A .total Uses.none) → Ok (term .erased Γ A (sort (.type l)) .total Uses.none) →
      Ok (term .erased Γ x B .total Uses.none) → Ok (term .erased Γ B (sort (.type m)) .total Uses.none) →
      Ok (term .erased Γ (part y x) (sort (.prop 0)) .total Uses.none)
  /-- A `match` gives the proof that `x` is a constructor with these fields. Each field whose type is a data type is a part of `x`. -/
  | partField {Γ x q A d D c C ps fs T B a} : M.data d = some D → D.frozen = true → D.ctors[c]? = some C →
      Ok (term .erased Γ x (dataType d ps) .total Uses.none) →
      Ok (term .erased Γ q (eq A x (app (atom (.ctor d c C.cells)) (append ps fs))) .total Uses.none) →
      ps.applyType (Ctor.ty C |>.shift Γ.length) = some T → PartAt T fs B a → Order.Fits .parts B →
      Ok (term .erased Γ (proof q) (part a x) .total Uses.none)
  | partTrans {Γ x y z q r} : Ok (term .erased Γ q (part z y) .total Uses.none) → Ok (term .erased Γ r (part y x) .total Uses.none) →
      Ok (term .erased Γ (proof (node .sides q r)) (part z x) .total Uses.none)
  /-- A value of type `such A test` passes the test. -/
  | passes {Γ A w} {test : Term} : Ok (term .erased Γ w (such A test) .total Uses.none) →
      Ok (term .erased Γ (proof w) (eq (base .bool) (test.inst w) yes) .total Uses.none)
  /-- Equal terms can replace each other in a type. With this rule, a proof that `n` is `0` turns a `(Vec n Int)` into a `(Vec 0 Int)`. -/
  | cast {p Γ t q A a b s ε U} {B : Term} : Ok (term p Γ t (B.inst a) ε U) → Ok (term .erased Γ q (eq A a b) .total Uses.none) →
      Ok (term .erased Γ (B.inst b) (sort s) .total Uses.none) → Ok (term p Γ (down (B.inst b) t q) (B.inst b) ε U)
  | absurd {p Γ A q s} : Ok (term .erased Γ A (sort s) .total Uses.none) → Ok (term .erased Γ q (atom .false) .total Uses.none) →
      Ok (term p Γ (node .absurd A q) A .total Uses.none)

  -- Data

  | data {Γ d} {D : Data} : M.data d = some D → Ok (term .erased Γ (atom (.data d)) (D.ty.shift Γ.length) .total Uses.none)
  | ctor {p Γ d c} {D : Data} {C : Ctor} : M.data d = some D → D.ctors[c]? = some C →
      Ok (term p Γ (atom (.ctor d c C.cells)) (C.ty.shift Γ.length) .total Uses.none)
  | isData {p Γ d} {D : Data} : M.data d = some D →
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
  /-- A value of a wider type, such as a `(List Number)` from a `(List Int)`. The result is a program, since its term is another one. -/
  | widen {p Γ t A B l ε U} : Ok (term p Γ t A ε U) → Ok (wide Γ A B) → Ok (term .erased Γ B (sort (.type l)) .total Uses.none) →
      Ok (term p Γ (up B t) B .prog U)
  | down {p Γ x q A B test v U} : Ok (term p Γ x A .total U) → Narrows A B x test v →
      Ok (term .erased Γ q (eq (base .bool) test v) .total Uses.none) → Ok (term p Γ (down B x q) B .total U)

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
  | runsTotal {Γ B} : Ok (runs Γ B .total)
  | runsProg {Γ B l} : Ok (term .erased Γ B (sort (.type l)) .total Uses.none) → Ok (runs Γ B .prog)

  -- When a value fits a wider type

  | subEqual {Γ A B} : Equal Γ A B → Ok (sub Γ A B)
  | subTrans {Γ A B C s} : Ok (term .erased Γ B (sort s) .total Uses.none) → Ok (sub Γ A B) → Ok (sub Γ B C) → Ok (sub Γ A C)
  | subNever {Γ A} : Ok (sub Γ (base .never) A)
  /-- For example `Int ≤ BigInt ≤ Number`. -/
  | subBase {Γ a b} : a.within b = true → Ok (sub Γ (base a) (base b))
  | subNil {Γ A} : Ok (sub Γ (base .nil) (nullable A))
  | subSuch {Γ A test} : Ok (sub Γ (such A test) A)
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

/-! ## Declarations of data types -/

/-- The parameters of a data type as arguments, seen from below `fields` fields. -/
def ownParams : (params fields : Nat) → Term
  | 0, _ => done
  | n + 1, fields => arg .erased (var (fields + n)) (ownParams n fields)

/-! A declaration is checked in the module as it was before its group existed. A type may contain itself and the others of its group, but not
as the parameter of a total function: total code could then run forever. The types of later fields and parameters cannot mention a field
that contains the group. -/

/-- The module with only the data types of the groups before `g`. -/
def Module.before (M : Module) (g : Nat) : Module :=
  { data := fun e => (M.data e).filter fun E => decide (E.group < g) }

/-- The data types of the group `g`. -/
def Module.group (M : Module) (g : Nat) : Nat → Option Data := fun e => (M.data e).filter fun E => decide (E.group = g)

/-- A variable that no type may mention: total code cannot read it. -/
def Entry.hidden : Entry := ⟨.erased, base .void, none, true, false⟩

/-- A variable for a parameter or a field that types may mention. -/
def Entry.plain (π : Count) (A : Term) : Entry := ⟨π, A, none, false, false⟩

/-- What `Δ` says about a parameter of a type that claims to be safe: it is safe too, or it is `Any`. -/
def Entry.param (P : Term) (exact : Bool) : Entry :=
  if exact then ⟨.erased, P, some (base .any), false, false⟩ else ⟨.erased, P, none, false, true⟩

/-- The same for a parameter that no type of a parameter mentions. -/
def Entry.hiddenParam (exact : Bool) : Entry := ⟨.erased, base .void, if exact then some (base .any) else none, true, false⟩

/-- What `Recursive` is about: a type, the type of a program or of a total function, or arguments for a data type. `K` is the type of the data type after the
earlier arguments. -/
inductive Nested where
  | type (A : Term)
  | calls (T : Term)
  | total (T : Term)
  | args (K : Term) (positive exact : List Bool) (ps : Term)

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

def Term.Closed (t : Term) : Prop := ∀ i, ¬ Free i t

/-! ### Parameters that may get wider -/

/-- What `Covariant` is about: a type, or arguments for a data type whose parameters have these flags. -/
inductive Covariance where
  | type (A : Term)
  | args (covariant : List Bool) (ps : Term)

/-- `Covariant look uses (.type A)`: `A` gets wider with the parameters that `uses` names. `look` finds the data types. -/
inductive Covariant (look : Nat → Option Data) (uses : List Bool) : Covariance → Prop where
  | plain {A} : (∀ i, uses[i]? = some true → ¬ Free i A) → Covariant look uses (.type A)
  | var {i} : uses[i]? = some true → Covariant look uses (.type (var i))
  | nullable {A} : Covariant look uses (.type A) → Covariant look uses (.type (nullable A))
  | data {e ps} {E : Data} : look e = some E → E.covariant.any id = true → Covariant look uses (.args E.covariant ps) →
      Covariant look uses (.type (dataType e ps))
  | done {covariant} : Covariant look uses (.args covariant done)
  | same {covariant p ps} : (∀ i, uses[i]? = some true → ¬ Free i p) → Covariant look uses (.args covariant.tail ps) →
      Covariant look uses (.args covariant (arg .erased p ps))
  | wide {covariant p ps} : covariant.headD false = true → Covariant look uses (.type p) → Covariant look uses (.args covariant.tail ps) →
      Covariant look uses (.args covariant (arg .erased p ps))

/-- No type mentions an earlier field, since the term of the field changes. A mutable field can be written, so its type stays the same. -/
inductive CovariantFields (look : Nat → Option Data) (uses : List Bool) : Term → List Bool → Prop where
  | done {ε B} : CovariantFields look uses (ret ε B) []
  | field {π A cells} {T : Term} : Covariant look uses (.type A) → CovariantFields look uses T cells →
      CovariantFields look uses (pi π A (T.shift 1)) (false :: cells)
  | cell {A cells} {T : Term} : (∀ i, uses[i]? = some true → ¬ Free i A) → CovariantFields look uses T cells →
      CovariantFields look uses (pi .many A (T.shift 1)) (true :: cells)

inductive CovariantCtor (look : Nat → Option Data) : List Bool → Term → List Bool → Term → List Bool → Prop where
  | fields {uses ε B covariant T cells} : CovariantFields look uses T cells → CovariantCtor look uses (ret ε B) covariant T cells
  | param {uses P P' K covariant T cells} : CovariantCtor look (covariant.headD false :: uses) K covariant.tail T cells →
      CovariantCtor look uses (pi .erased P K) covariant (pi .erased P' T) (false :: cells)

/-- **Every declaration is accepted.** `Modules.lean` has the definitions. -/
def Module.Good (M : Module) : Prop := ∀ d D, M.data d = some D → D.ty.Closed ∧
  (D.covariant.any id = true → ∀ C ∈ D.ctors, CovariantCtor (M.before (D.group + 1)).data [] D.ty D.covariant C.ty C.cells) ∧
  ∃ l, ParamsOk (M.before D.group) l [] D.positive D.ty ∧
  ∀ C ∈ D.ctors, C.ty.Closed ∧ CtorOk (M.before D.group) (M.group D.group) d D l 0 [] [] [] D.ty D.positive C.ty C.cells

end Typekernel
