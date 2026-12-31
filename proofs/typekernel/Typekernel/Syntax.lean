import Typekernel.Count
import Typekernel.Numbers

/-!
# Terms

Programs, types and proofs are one kind of term. A variable is the number of binders between its use and its own binder.

Every form is one of four shapes: a variable, an atom, a node with two parts, or a binder whose second part is in the scope of a new
variable. Facts about renaming and substitution need only these four cases, so a new form does not break their proofs.
-/

namespace Typekernel

/-- What running a term may do. The mode variable of the plan comes with stage 2. -/
inductive Mode where
  | total
  | prog
  deriving DecidableEq, Repr

namespace Mode

def join : Mode → Mode → Mode
  | total, ε => ε
  | prog, _ => prog

/-- `δ.fits ε`: code of mode `δ` may stand where mode `ε` is allowed. -/
def fits : Mode → Mode → Bool
  | prog, total => false
  | _, _ => true

end Mode

inductive Level where
  | type (level : Nat)
  /-- Statements. Their values are proofs. -/
  | prop (level : Nat)
  deriving DecidableEq, Repr

namespace Level

def number : Level → Nat
  | type l => l
  | prop l => l

/-- The sort of a function type with parameters of level `l` and a result of this sort. -/
def above : Level → Nat → Level
  | type m, l => type (max l m)
  | prop m, l => prop (max l m)

end Level

inductive Lit where
  | int (value : Int)
  | string (value : String)
  | bool (value : Bool)
  | void
  /-- `#nil`: an absent entry, and the empty case of `A?`. Like `#none`, it counts as false. -/
  | nil
  /-- `#none` -/
  | none
  /-- An integer that is too large for an `Int`. -/
  | big (value : Int)
  | float (value : Float)
  | ratio (value : Rat)
  | exactComplex (re im : Rat)
  /-- A complex number with a float as the imaginary part. The real part is a float, or an exact zero, which is `none`. -/
  | complex (re : Option Float) (im : Float)
  /-- A value of the basic type `kind`, such as a character. -/
  | other (kind n : Nat)
  deriving DecidableEq, Repr

/-- The types without parts. -/
inductive Base where
  | any | never | int | number | string | bool | void | nil | none | bigInt | float
  /-- Any other type whose values have no typed parts: `Char`, `Symbol`, `Bytes`, `StringBuilder` and so on. -/
  | other (kind : Nat)
  deriving DecidableEq, Repr

/-- Which literals a basic type has. For `any`, this is about literals only. -/
def Base.holds : Base → Lit → Bool
  | .any, _ => true
  | .int, .int _ | .bigInt, .int _ | .bigInt, .big _ | .float, .float _ => true
  | .number, .int _ | .number, .big _ | .number, .float _ | .number, .ratio _ | .number, .exactComplex _ _ | .number, .complex _ _ => true
  | .string, .string _ | .bool, .bool _ | .void, .void | .nil, .nil | .none, .none => true
  | .other k, .other kind _ => k == kind
  | _, _ => false

/-- The basic types that are part of a wider one. -/
def Base.within : Base → Base → Bool
  | .int, .bigInt | .int, .number | .bigInt, .number | .float, .number => true
  | _, _ => false

theorem Base.within_holds {a b : Base} (h : a.within b = true) {l : Lit} (hl : a.holds l = true) : b.holds l = true := by
  cases a <;> cases b <;> cases h <;> cases l <;> first | rfl | cases hl

/-- The numbers that an operation is for. -/
inductive NumRow where
  /-- `Int` to `Int`, or an error if the result needs more than 63 bits. -/
  | fixed
  /-- `BigInt` to `BigInt`, with integers of any size. -/
  | exact
  | float
  /-- All numbers. Untyped code uses only this. -/
  | number
  deriving DecidableEq, Repr

/-- A small selection of primitives, with at least one of each sort: arithmetic, tests, cells and control. -/
inductive Prim where
  /-- `(op x y)` for two numbers -/
  | arith (op : NumOp) (row : NumRow)
  | stringLength
  /-- Whether two values of the basic type `kind`, such as two symbols, are the same. -/
  | same (kind : Nat)
  /-- The test for a basic type, such as `int?` and `string?`. -/
  | is (b : Base)
  | isNil
  /-- Whether `if` takes the first branch for a value. -/
  | truthy
  | box | unbox | setBox
  /-- Whether two boxes are the same one. It stands for `eq?`. -/
  | sameBox
  /-- Makes all fields of a struct read-only for good, also for typed code. It stands for `table-freeze!`. -/
  | freeze
  /-- A struct with the same contents and mutable fields of its own. It stands for `table-copy`. -/
  | copyTable
  /-- Untyped code reads a field of a struct. It stands for `table-ref`. The name of a field is its number here. -/
  | read
  /-- Untyped code writes a field of a struct. It stands for `table-set!`. -/
  | write
  /-- Untyped code uses a value as a box, or as an effect. The runtime checks this in `unbox`, `perform` and `handle`. -/
  | asBox | asEffect
  /-- An operation of the runtime that takes and gives values of basic types, such as `string-append` or `sin`. Its signature is trusted. -/
  | host (name : Nat) (takes : List Base) (gives : Base)
  | raise | callcc
  | makeEffect
  /-- `effect/copy`: another continuation for the same body, which works once as well. -/
  | copy
  /-- `effect/cancel`: ends the body without going on. -/
  | cancel
  deriving DecidableEq, Repr

@[match_pattern] abbrev Prim.add : Prim := .arith .add .fixed
@[match_pattern] abbrev Prim.less : Prim := .arith .less .fixed

inductive Atom where
  | sort (s : Level)
  | base (b : Base)
  | lit (l : Lit)
  | prim (p : Prim)
  /-- The name of a `struct:` or `enum:`. -/
  | data (d : Nat)
  /-- Constructor `c` of type `d`. `cells` tells for each parameter and field whether it is mutable. -/
  | ctor (d c : Nat) (cells : List Bool)
  /-- The test `S?` for a type without parameters. -/
  | isData (d : Nat)
  /-- The statement without a proof. -/
  | false
  /-- The proof of `a = a`. -/
  | refl
  /-- The end of a list of arguments or arms, and the second part of nodes that need only one. -/
  | done
  /-- What erasure leaves in place of types and proofs. The kernel accepts no program that contains it. -/
  | hole
  /-- The box at an address of the heap. It occurs only in proofs about running programs, and the kernel accepts no program that contains
  it. -/
  | address (n : Nat)
  deriving DecidableEq, Repr

inductive Tag where
  /-- `app ε f args`: a call with all its arguments. Types can evaluate only calls whose mode `ε` is `total`. -/
  | app (ε : Mode)
  /-- `appAny f args`: a call of an untyped value, which can fail at run time. Its source form is that of `app`. -/
  | appAny
  /-- `arg π a rest` -/
  | arg (π : Count)
  /-- `ret ε B`: the end of a function type. -/
  | ret (ε : Mode)
  /-- `all B`: the end of a function type whose result is a proof of `B`. It reads "for all". -/
  | all
  /-- `body ε t`: the end of the parameters of a function. -/
  | body (ε : Mode)
  /-- `boxOf A` -/
  | boxOf
  /-- `nullable A`: `A` or `#nil`. -/
  | nullable
  /-- `effect Q F`: requests have the type `Q`, and the answer to the request `r` has the type `F r`. -/
  | effect
  /-- `resumption R B`: the continuation `k` of a handler, which takes an `R` and gives a `B`. Only a handler makes one. -/
  | resumption
  /-- `eq A (sides a b)` -/
  | eq
  | sides
  /-- `part y x`: the value `y` is a part of the value `x`, such as the rest of a list. A function that calls itself uses it. -/
  | part
  /-- `fix n F`: a total function of `n` arguments that calls itself. `F` gets the function as one more argument, the last one. -/
  | fix (params : Nat)
  /-- `again n F` is what `F` gets: `fix n F`, with a last argument that proves that the call is a smaller one. No program contains it. -/
  | again (params : Nat)
  /-- `ite test (branches (branch P t) (branch P u))` -/
  | ite
  | branches
  /-- `mat n v (case arm rest)`: a `match` on a value whose type has `n` parameters, with one arm for each constructor in order.
  An arm is a function of the fields and of a proof that `v` is this constructor with these fields. -/
  | mat (params : Nat)
  | case
  /-- `field i v`: field `i`, where the parameters of the type count as the first fields. -/
  | field (i : Nat)
  /-- `setField i v a` -/
  | setField (i : Nat)
  /-- `letIn π ε value (letVar π A body)`, where `ε` is the mode of the value. -/
  | letIn (π : Count) (ε : Mode)
  /-- `recIn value body`, below the binder of `recVar`. -/
  | recIn
  /-- `declare body`, below the binder of `recVar`: the variable has no value yet. -/
  | declare
  /-- `assign x a` -/
  | assign
  /-- `up B t` -/
  | up
  /-- `the B t`: the term `t`, with its type written on it -/
  | the
  /-- `down B (evidence x p)` -/
  | down
  | evidence
  /-- `proof q`: a proof. All terms of this form are equal, whatever they prove. -/
  | proof
  /-- `absurd A p` -/
  | absurd
  /-- `perform effect request` -/
  | perform
  /-- `handle body arms` -/
  | handle
  /-- `arms arm rest` -/
  | arms
  /-- `arm effect (request Q (resume π K t))` -/
  | arm
  /-- `guard body (caught Any handler)` -/
  | guard
  /-- `assert b t`: a test at run time that `t` has the type `b`. -/
  | assert (b : Base)
  deriving DecidableEq, Repr

inductive Binder where
  /-- `pi π A T`: a parameter of a function type. The type `T` ends in `ret`. -/
  | pi (π : Count)
  /-- `lam π A t`: a parameter of a function. The term `t` ends in `body`. -/
  | lam (π : Count)
  /-- The proof of which branch of a conditional runs. -/
  | branch
  /-- `assigned` tells whether some `set!` names the variable. -/
  | letVar (π : Count) (assigned : Bool)
  | recVar
  /-- A mutable field, in the type of the fields of a constructor. It occurs only in the proofs. -/
  | cell
  /-- `such A test`: the values of type `A` for which `test` gives `#t`. -/
  | such
  | request
  | resume (π : Count)
  | caught
  deriving DecidableEq, Repr

inductive Term where
  | var (i : Nat)
  | atom (a : Atom)
  | node (g : Tag) (a b : Term)
  /-- `b` is in the scope of a new variable. -/
  | bind (g : Binder) (a b : Term)
  deriving DecidableEq, Repr

namespace Term

/-! ## Renaming and substitution -/

def liftName (ξ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => ξ i + 1

def rename (ξ : Nat → Nat) : Term → Term
  | var i => var (ξ i)
  | atom a => atom a
  | node g a b => node g (a.rename ξ) (b.rename ξ)
  | bind g a b => bind g (a.rename ξ) (b.rename (liftName ξ))

/-- Moves a term below `n` more binders. -/
def shift (n : Nat) (t : Term) : Term := t.rename (· + n)

def liftSubst (σ : Nat → Term) : Nat → Term
  | 0 => var 0
  | i + 1 => (σ i).rename (· + 1)

def subst (σ : Nat → Term) : Term → Term
  | var i => σ i
  | atom a => atom a
  | node g a b => node g (a.subst σ) (b.subst σ)
  | bind g a b => bind g (a.subst σ) (b.subst (liftSubst σ))

/-- The substitution that replaces the innermost variable and removes its binder. -/
def single (a : Term) : Nat → Term
  | 0 => a
  | i + 1 => var i

def inst (t a : Term) : Term := t.subst (single a)

theorem liftName_id : liftName (fun i => i) = fun i => i := by
  funext i; cases i <;> rfl

theorem liftName_comp (ξ ζ : Nat → Nat) : liftName (fun i => ζ (ξ i)) = fun i => liftName ζ (liftName ξ i) := by
  funext i; cases i <;> rfl

theorem rename_id (t : Term) : t.rename (fun i => i) = t := by
  induction t with
  | var | atom => rfl
  | node g a b iha ihb => simp [rename, iha, ihb]
  | bind g a b iha ihb => simp [rename, liftName_id, iha, ihb]

theorem rename_rename (t : Term) : ∀ ξ ζ : Nat → Nat, (t.rename ξ).rename ζ = t.rename (fun i => ζ (ξ i)) := by
  induction t with
  | var | atom => intros; rfl
  | node g a b iha ihb => intro ξ ζ; simp [rename, iha, ihb]
  | bind g a b iha ihb => intro ξ ζ; simp [rename, iha, ihb, liftName_comp]

theorem liftSubst_var : liftSubst var = var := by
  funext i; cases i <;> rfl

theorem subst_var (t : Term) : t.subst var = t := by
  induction t with
  | var | atom => rfl
  | node g a b iha ihb => simp [subst, iha, ihb]
  | bind g a b iha ihb => simp [subst, liftSubst_var, iha, ihb]

theorem liftSubst_liftName (ξ : Nat → Nat) (σ : Nat → Term) :
    (fun i => liftSubst σ (liftName ξ i)) = liftSubst (fun i => σ (ξ i)) := by
  funext i; cases i <;> rfl

/-- Renaming and then substituting is one substitution. -/
theorem subst_rename (t : Term) : ∀ (ξ : Nat → Nat) (σ : Nat → Term), (t.rename ξ).subst σ = t.subst (fun i => σ (ξ i)) := by
  induction t with
  | var | atom => intros; rfl
  | node g a b iha ihb => intro ξ σ; simp [rename, subst, iha, ihb]
  | bind g a b iha ihb => intro ξ σ; simp [rename, subst, iha, ihb, liftSubst_liftName]

theorem rename_liftSubst (σ : Nat → Term) (ξ : Nat → Nat) :
    (fun i => (liftSubst σ i).rename (liftName ξ)) = liftSubst (fun i => (σ i).rename ξ) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => simp [liftSubst, rename_rename, liftName]

/-- Substituting and then renaming is one substitution. -/
theorem rename_subst (t : Term) : ∀ (σ : Nat → Term) (ξ : Nat → Nat), (t.subst σ).rename ξ = t.subst (fun i => (σ i).rename ξ) := by
  induction t with
  | var | atom => intros; rfl
  | node g a b iha ihb => intro σ ξ; simp [rename, subst, iha, ihb]
  | bind g a b iha ihb => intro σ ξ; simp [rename, subst, iha, ihb, rename_liftSubst]

theorem subst_liftSubst (σ τ : Nat → Term) :
    (fun i => (liftSubst σ i).subst (liftSubst τ)) = liftSubst (fun i => (σ i).subst τ) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => simp [liftSubst, subst_rename, rename_subst]

/-- Two substitutions, one after the other, are one substitution. -/
theorem subst_subst (t : Term) : ∀ σ τ : Nat → Term, (t.subst σ).subst τ = t.subst (fun i => (σ i).subst τ) := by
  induction t with
  | var | atom => intros; rfl
  | node g a b iha ihb => intro σ τ; simp [subst, iha, ihb]
  | bind g a b iha ihb => intro σ τ; simp [subst, iha, ihb, subst_liftSubst]

/-- A term from outside a binder does not change when the variable of the binder is replaced. -/
theorem shift_inst (t a : Term) : (t.shift 1).inst a = t := by
  simp only [shift, inst, subst_rename]
  exact subst_var t

/-- Replacing a variable commutes with every later substitution. It is the main step of proofs about calls. -/
theorem inst_subst (t a : Term) (σ : Nat → Term) : (t.inst a).subst σ = (t.subst (liftSubst σ)).inst (a.subst σ) := by
  simp only [inst, subst_subst]
  congr
  funext i
  cases i with
  | zero => rfl
  | succ i => simp only [single, subst, liftSubst, subst_rename]; exact (subst_var (σ i)).symm

/-! ## Free variables -/

def Free : Nat → Term → Prop
  | i, var j => i = j
  | _, atom _ => False
  | i, node _ a b => Free i a ∨ Free i b
  | i, bind _ a b => Free i a ∨ Free (i + 1) b

/-! ## Short names for the forms -/

abbrev done : Term := atom .done
abbrev hole : Term := atom .hole
abbrev address (n : Nat) : Term := atom (.address n)
abbrev base (b : Base) : Term := atom (.base b)
abbrev lit (l : Lit) : Term := atom (.lit l)
abbrev prim (p : Prim) : Term := atom (.prim p)
abbrev sort (s : Level) : Term := atom (.sort s)
abbrev yes : Term := lit (.bool true)
abbrev no : Term := lit (.bool false)
abbrev pi (π : Count) (A T : Term) : Term := bind (.pi π) A T
abbrev ret (ε : Mode) (B : Term) : Term := node (.ret ε) B done
abbrev all (B : Term) : Term := node .all B done
abbrev lam (π : Count) (A t : Term) : Term := bind (.lam π) A t
abbrev body (ε : Mode) (t : Term) : Term := node (.body ε) t done
/-- A total call. -/
abbrev app (f args : Term) : Term := node (.app .total) f args
abbrev arg (π : Count) (a rest : Term) : Term := node (.arg π) a rest
abbrev boxOf (A : Term) : Term := node .boxOf A done
abbrev nullable (A : Term) : Term := node .nullable A done
abbrev such (A test : Term) : Term := bind .such A test
abbrev effect (Q F : Term) : Term := node .effect Q F
/-- `(lambda ([r Q]) R)`, where `R` does not mention `r`. -/
abbrev constant (Q R : Term) : Term := lam .many Q (body .total (R.shift 1))
/-- An effect whose answers have the same type for each request. -/
abbrev plainEffect (Q R : Term) : Term := effect Q (constant Q R)
/-- The type of the answer to the request `a`. -/
abbrev answerTo (F a : Term) : Term := app F (arg .many a done)
abbrev resumption (R B : Term) : Term := node .resumption R B
abbrev eq (A a b : Term) : Term := node .eq A (node .sides a b)
abbrev part (y x : Term) : Term := node .part y x
abbrev fix (params : Nat) (F : Term) : Term := node (.fix params) F done
abbrev again (params : Nat) (F : Term) : Term := node (.again params) F done
abbrev up (B t : Term) : Term := node .up B t
abbrev the (B t : Term) : Term := node .the B t
abbrev down (B x p : Term) : Term := node .down B (node .evidence x p)
abbrev ite (test P t Q u : Term) : Term := node .ite test (node .branches (bind .branch P t) (bind .branch Q u))
/-- A `let` with a total value. -/
abbrev letIn (π : Count) (A t u : Term) : Term := node (.letIn π .total) t (bind (.letVar π false) A u)
/-- A `let` whose value is a program, or whose variable is assigned. -/
abbrev letRun (π : Count) (assigned : Bool) (A t u : Term) : Term := node (.letIn π .prog) t (bind (.letVar π assigned) A u)
abbrev letRec (A t u : Term) : Term := bind .recVar A (node .recIn t u)
abbrev declare (A u : Term) : Term := bind .recVar A (node .declare u done)
abbrev proof (q : Term) : Term := node .proof q done
abbrev perform (f a : Term) : Term := node .perform f a
abbrev arm (π : Count) (f Q K t rest : Term) : Term := node .arms (node .arm f (bind .request Q (bind (.resume π) K t))) rest
abbrev guard (t h : Term) : Term := node .guard t (bind .caught (base .any) h)

abbrev dataType (d : Nat) (params : Term) : Term := app (atom (.data d)) params
abbrev mat (params : Nat) (v cases : Term) : Term := node (.mat params) v cases
abbrev case (arm rest : Term) : Term := node .case arm rest
abbrev field (i : Nat) (v : Term) : Term := node (.field i) v done

/-! ## Values

What tests can tell about a term that is already a value. -/

inductive Shape where
  | lit (l : Lit)
  /-- A value of the data type `d`. -/
  | data (d : Nat)
  /-- Any other value that is not a literal. -/
  | function
  deriving DecidableEq, Repr

/-- The shape of a value, or nothing if the term is not a value yet. -/
def shape : Term → Option Shape
  | atom (.lit l) => some (.lit l)
  | atom (.prim _) | atom (.ctor _ _ _) | atom (.isData _) | atom (.data _) => some .function
  | atom (.address _) => some .function
  | node (.app .total) (atom (.ctor d _ _)) _ => some (.data d)
  | bind (.lam _) _ _ => some .function
  | node (.body _) _ _ | node (.fix _) _ _ | node (.again _) _ _ => some .function
  | _ => none

/-- Whether `if` takes the first branch. -/
def Shape.truthy : Shape → Bool
  | .lit (.bool Bool.false) | .lit .nil | .lit .none => Bool.false
  | _ => Bool.true

/-- The result of a test that takes only the value. -/
def Shape.test : Prim → Shape → Option Bool
  | .is b, .lit l => some (b.holds l)
  | .is _, _ => some Bool.false
  | _, _ => none

/-- The result of the test `S?` for the data type `d`. -/
def Shape.isData (d : Nat) : Shape → Bool
  | .data e => d == e
  | _ => Bool.false

/-- The result of a test that takes the type of the value first. -/
def Shape.typedTest : Prim → Shape → Option Bool
  | .isNil, .lit .nil => some Bool.true
  | .isNil, _ => some Bool.false
  | .truthy, s => some s.truthy
  | _, _ => none

/-! ## Lists of arguments -/

/-- Adds an argument at the end. -/
def snoc (last : Count) (a : Term) : Term → Term
  | node (.arg π) b rest => node (.arg π) b (snoc last a rest)
  | _ => arg last a done

/-- A list of arguments that ends properly. -/
inductive IsArgs : Term → Prop where
  | done : IsArgs done
  | arg {π a rest} : IsArgs rest → IsArgs (arg π a rest)

def argCount : Term → Nat
  | node (.arg _) _ rest => rest.argCount + 1
  | _ => 0

def dropArgs : Nat → Term → Term
  | 0, t => t
  | n + 1, node (.arg _) _ rest => rest.dropArgs n
  | _ + 1, t => t

/-- The first `n` arguments. -/
def takeArgs : Nat → Term → Term
  | 0, _ => done
  | n + 1, node (.arg π) a rest => arg π a (rest.takeArgs n)
  | _ + 1, t => t

def nthArg : Nat → Term → Option Term
  | 0, node (.arg _) a _ => some a
  | n + 1, node (.arg _) _ rest => rest.nthArg n
  | _, _ => none

def nthCase : Nat → Term → Option Term
  | 0, node .case arm _ => some arm
  | n + 1, node .case _ rest => rest.nthCase n
  | _, _ => none

/-- The number of parameters of a function type. -/
def pis : Term → Nat
  | bind (.pi _) _ T => T.pis + 1
  | _ => 0

/-- Applies a function type to its first arguments, which are the parameters of a data type. -/
def applyType : Term → Term → Option Term
  | node (.arg .erased) a rest, bind (.pi .erased) _ T => applyType rest (T.inst a)
  | atom .done, T => some T
  | _, _ => none

/-- The statement that `if` learns about a test `b` of type `A`, if that is not `Bool`: `(truthy b) = v`. -/
abbrev tested (A b v : Term) : Term := eq (base .bool) (app (prim .truthy) (arg .erased A (arg .many b done))) v

end Term

end Typekernel
