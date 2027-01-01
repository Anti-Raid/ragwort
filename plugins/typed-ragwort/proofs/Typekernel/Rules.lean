import Typekernel.Arithmetic

/-!
# What the typing rules use

Variables in scope, data types and their declarations, fields, and the parts of the types of recursive functions. `TypedEquality.lean` has the rules.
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
  | arith op row => pi .many (base row.base) (pi .many (base row.base) (ret (if op.total row then .total else .prog) (base (op.gives row))))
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
  | ratio _ => Term.base .number
  | exactComplex _ _ => Term.base .number
  | complex _ _ => Term.base .number
  | other kind _ => Term.base (.other kind)

/-- `Computes f args r`: a primitive that types can evaluate, applied to values. -/
inductive Computes : Prim → Term → Term → Prop where
  | arith {op : NumOp} {row : NumRow} {x y r : Lit} : op.eval row x y = some r →
      Computes (.arith op row) (arg .many (lit x) (arg .many (lit y) done)) (lit r)
  | same (kind m n : Nat) :
      Computes (.same kind) (arg .many (lit (.other kind m)) (arg .many (lit (.other kind n)) done)) (lit (.bool (decide (m = n))))
  | sameBox (A : Term) (m n : Nat) :
      Computes .sameBox (arg .erased A (arg .many (address m) (arg .many (address n) done))) (lit (.bool (decide (m = n))))
  | stringLength (t : String) : Computes .stringLength (arg .many (lit (.string t)) done) (lit (.int t.length))
  | test {f v s b} : v.shape = some s → s.test f = some b → Computes f (arg .many v done) (lit (.bool b))
  | typedTest {f A v s b} : v.shape = some s → s.typedTest f = some b →
      Computes f (arg .erased A (arg .many v done)) (lit (.bool b))

theorem Computes.add (m n : Int) : Computes .add (arg .many (lit (.int m)) (arg .many (lit (.int n)) done)) (lit (.int (m + n))) := .arith rfl

/-- The type of a function whose body has the mode `ε`. -/
inductive FunType (ε : Mode) : Term → Prop where
  | ret (B r) : FunType ε (node (.ret ε) B r)
  | pi {π A T} : FunType ε T → FunType ε (pi π A T)

/-- No value of a basic type counts as false. -/
def _root_.Typekernel.Base.alwaysTrue : Base → Bool
  | .any | .bool | .nil | .none => false
  | _ => true

/-- No value of this type counts as false. -/
inductive AlwaysTrue : Term → Prop where
  | base {b : Base} : b.alwaysTrue = true → AlwaysTrue (base b)
  /-- A function that returns a proof does not exist at run time. -/
  | function {ε T} : FunType ε T → AlwaysTrue T
  | data {d ps} : IsArgs ps → AlwaysTrue (dataType d ps)

/-- `Narrows A B x test v`: if `test` gives `v`, then `x` of type `A` also has the type `B`. The kernel trusts this table. -/
inductive Narrows : (A B x test v : Term) → Prop where
  | anyBase {b} (x) : b ≠ .any → Narrows (base .any) (base b) x (app (prim (.is b)) (arg .many x done)) yes
  /-- For example from `Number` to `Int`. -/
  | base {a b} (x) : a ≠ .any → b ≠ .any → Narrows (base a) (base b) x (app (prim (.is b)) (arg .many (up (base .any) x) done)) yes
  | such (A test x) : Narrows A (such A test) x (test.inst x) yes
  | notNil (A x) : Narrows (nullable A) A x (app (prim .isNil) (arg .erased (nullable A) (arg .many x done))) no
  /-- What `if` learns about a test that is no `Bool`. Only `#nil` has to be ruled out, and it counts as false. -/
  | notFalse (A x) : Narrows (nullable A) A x (app (prim .truthy) (arg .erased (nullable A) (arg .many x done))) yes
  /-- The other branch of that `if`. -/
  | notTrue {A} (x) : AlwaysTrue A → Narrows (nullable A) (base .nil) x (app (prim .truthy) (arg .erased (nullable A) (arg .many x done))) no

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

/-- The statement that `y` is smaller than `x`. -/
def Order.smaller (y x : Term) : Order → Term
  | .parts => part y x
  | .ints =>
    let negative := app (prim .less) (arg .many y (arg .many (lit (.int 0)) done))
    eq (base .bool) (ite negative (eq (base .bool) negative yes) no (eq (base .bool) negative no)
      ((app (prim .less) (arg .many y (arg .many x done))).shift 1)) yes

/-- Leaves the `n` innermost variables alone, and skips `n` others. -/
def skipName (n i : Nat) : Nat := if i < n then i else i + n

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
  | the {Γ B t} : Equal Γ (the B t) t
  | down {Γ B x q} : Equal Γ (down B x q) x
  | proof {Γ q q'} : Equal Γ (proof q) (proof q')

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

end Typekernel
