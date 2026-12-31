import Typekernel.Erase

/-!
# Running a program

A machine for erased programs. It keeps the pending work in a list of frames, so `call/cc` and effects can take parts of the list.

A step has four outcomes. `raised` is an error that ragwort allows, such as an overflow or an effect without a handler. `wrong` means that
a value was not what its type promised, or that something erased was read. The rules must rule out `wrong`.
-/

namespace Typekernel

open Term

mutual

inductive Value where
  | lit (l : Lit)
  | prim (p : Prim)
  /-- A function: the values of its free variables, and its parameters and body. -/
  | closure (env : List Value) (code : Term)
  /-- An assigned variable or a mutable field. It occurs only in the values of variables and in the fields of a `data`. -/
  | cell (address : Nat)
  /-- A total function of `params` arguments that calls itself. `f` takes the function itself as its last argument. -/
  | fix (params : Nat) (f : Value)
  /-- That last argument. It takes a proof as well. -/
  | again (params : Nat) (f : Value)
  /-- A constructor that is not called yet. -/
  | ctor (d c : Nat) (cells : List Bool)
  /-- The test for data of type `d`. -/
  | isData (d : Nat)
  /-- A value of type `d`, made by constructor `c`. `parts` holds the erased parameters and then the fields. -/
  | data (d c : Nat) (parts : List Value)
  | box (address : Nat)
  | effect (id : Nat)
  /-- The rest of a handled body. `used` is the address of its mark, since it can run only once. -/
  | resume (frames : List Frame) (used : Nat)
  /-- A continuation of `call/cc`. -/
  | escape (frames : List Frame)
  /-- What stands for an erased argument. Reading it is `wrong`. -/
  | hole
  /-- A mark in the heap: the fields at these addresses are read-only. No program can get it. -/
  | lock (addresses : List Nat)

/-- Work that waits for a value. -/
inductive Frame where
  | callee (checked : Bool) (env : List Value) (args : Term)
  | argument (checked : Bool) (env : List Value) (callee : Value) (done : List Value) (rest : Term)
  /-- The function that arrives is called with `argument`. -/
  | applied (argument : Value)
  /-- The function that arrives is called with these arguments. -/
  | tied (arguments : List Value)
  /-- The value that arrives becomes a function that calls itself. -/
  | fix (params : Nat)
  | test (env : List Value) (branches : Term)
  | cases (params : Nat) (env : List Value) (arms : Term)
  | field (i : Nat)
  /-- Untyped code reads the field `key` of the value that arrives. -/
  | fetch (key : Value)
  /-- `setField` waits for the struct. -/
  | setField (i : Nat) (env : List Value) (value : Term)
  /-- `setField` waits for the new value. -/
  | store (i : Nat) (target : Value)
  | letIn (assigned : Bool) (env : List Value) (body : Term)
  /-- `address` gets the value of a `letrec`, whose variable is already in `env`. -/
  | recIn (address : Nat) (env : List Value) (body : Term)
  | assign (address : Nat)
  | performed (env : List Value) (request : Term)
  | request (effect : Value)
  /-- The effects of a handler are evaluated before its body. -/
  | arms (env : List Value) (arm rest body : Term) (done : List (Nat × Term))
  | handler (env : List Value) (arms : List (Nat × Term))
  | guard (env : List Value) (handler : Term)
  | assert (b : Base)

end

inductive Control where
  | eval (env : List Value) (t : Term)
  | value (v : Value)

structure State where
  control : Control
  frames : List Frame := []
  /-- The contents of boxes and assigned variables. `hole` marks a variable without a value yet. -/
  heap : List Value := []

inductive Outcome where
  | next (s : State)
  | done (v : Value)
  | raised (error : Value)
  | wrong

namespace State

/-- Finds the nearest `guard`: its variables, its handler, and the frames outside. -/
def findGuard : List Frame → Option (List Value × Term × List Frame)
  | [] => none
  | .guard env h :: rest => some (env, h, rest)
  | _ :: rest => findGuard rest

/-- Leaves the pending work up to the nearest `guard`. -/
def raise (s : State) (error : Value) : Outcome :=
  match findGuard s.frames with
  | none => .raised error
  | some (env, h, rest) => .next { s with control := .eval (error :: env) h, frames := rest }

def fail (s : State) (message : String) : Outcome := s.raise (.lit (.string message))

def give (s : State) (v : Value) : Outcome := .next { s with control := .value v }

/-- A failed check at run time. In a call of an untyped value it is an ordinary error. -/
def mismatch (s : State) (checked : Bool) (message : String) : Outcome :=
  if checked then s.fail message else .wrong

/-- Binds the parameters of a function. -/
def enter : List Value → Term → List Value → Option (List Value × Term)
  | env, .bind (.lam _) _ t, a :: as => enter (a :: env) t as
  | env, .node (.body _) t _, [] => some (env, t)
  | _, _, _ => none

def truthy : Value → Bool
  | .lit (.bool false) | .lit .nil | .lit .none => false
  | _ => true

/-- Moves the mutable parts of a new value to the heap. -/
def allocate (heap : List Value) : List Value → List Bool → List Value × List Value
  | v :: vs, true :: cells =>
    let (parts, after) := allocate (heap ++ [v]) vs cells
    (.cell heap.length :: parts, after)
  | v :: vs, false :: cells =>
    let (parts, after) := allocate heap vs cells
    (v :: parts, after)
  | _, _ => ([], heap)

/-- The current contents of the parts of a value. -/
def contents (heap : List Value) : List Value → List Value
  | [] => []
  | .cell a :: parts => heap.getD a .hole :: contents heap parts
  | v :: parts => v :: contents heap parts

def isCell : Value → Bool
  | .cell _ => true
  | _ => false

/-- Where the mutable fields of a value are. -/
def addresses : List Value → List Nat
  | [] => []
  | .cell a :: parts => a :: addresses parts
  | _ :: parts => addresses parts

/-- The part that untyped code names with `key`. -/
def partAt (parts : List Value) : Value → Option Value
  | .lit (.int i) => if i < 0 then none else parts[i.toNat]?
  | _ => none

def isLocked (heap : List Value) (a : Nat) : Bool :=
  heap.any fun
    | .lock addresses => addresses.contains a
    | _ => false

def hasBase : Base → Value → Bool
  | .any, _ => true
  | b, .lit l => b.holds l
  | _, _ => false

/-- Writes `v` to the address `a` and goes on. Writing to an address that does not exist is wrong, as reading it is. -/
def put (s : State) (a : Nat) (v : Value) (control : Control) : Outcome :=
  if a < s.heap.length then .next { s with control, heap := s.heap.set a v } else .wrong

/-- Whether the arguments of an operation of the runtime have the right types. -/
def fitsAll : List Base → List Value → Bool
  | [], [] => true
  | b :: takes, v :: vs => hasBase b v && fitsAll takes vs
  | _, _ => false

/-- What an operation of the runtime gives, or nothing for an ordinary error. It may depend on everything, as reading a clock does. Nothing
is known about this function, so what is proven holds for all operations. -/
opaque hostResult (name : Nat) (s : State) (vs : List Value) : Option Lit

def callPrim (s : State) (checked : Bool) : Prim → List Value → Outcome
  | .arith op row, [.lit x, .lit y] =>
    if row.base.holds x && row.base.holds y then
      match op.eval row x y with
      -- Only the row `fixed` can give a number without a place, see `NumOp.exact_small`.
      | some r => if r.small then s.give (.lit r) else s.fail "overflow"
      | none => s.fail "no result"
    else s.mismatch checked "wrong arguments"
  | .same _, [.lit (.other _ m), .lit (.other _ n)] => s.give (.lit (.bool (decide (m = n))))
  | .stringLength, [.lit (.string t)] => s.give (.lit (.int t.length))
  | .is b, [v] => s.give (.lit (.bool (match v with | .lit l => b.holds l | _ => false)))
  | .isNil, [_, v] => s.give (.lit (.bool (v matches .lit .nil)))
  | .truthy, [_, v] => s.give (.lit (.bool (truthy v)))
  | .box, [_, v] => .next { s with control := .value (.box s.heap.length), heap := s.heap ++ [v] }
  | .unbox, [_, .box a] =>
    match s.heap[a]? with
    | some v => s.give v
    | none => .wrong
  | .setBox, [_, .box a, v] => s.put a v (.value (.lit .void))
  | .sameBox, [_, .box a, .box b] => s.give (.lit (.bool (decide (a = b))))
  | .freeze, [v] =>
    match v with
    | .data _ _ parts => .next { s with control := .value v, heap := s.heap ++ [.lock (addresses parts)] }
    | _ => s.fail "wrong type"
  | .copyTable, [v] =>
    match v with
    | .data d c parts =>
      let copy := allocate s.heap (contents s.heap parts) (parts.map isCell)
      .next { s with control := .value (.data d c copy.1), heap := copy.2 }
    | _ => s.fail "wrong type"
  | .read, [v, key] => .next { s with control := .value v, frames := .fetch key :: s.frames }
  | .write, [v, key, x] =>
    match v with
    | .data _ _ parts =>
      match partAt parts key with
      | some (.cell a) =>
        if isLocked s.heap a then s.fail "immutable" else .next { s with control := .value x, frames := .assign a :: s.frames }
      | some _ => s.fail "immutable"
      | none => s.fail "sealed"
    | _ => s.fail "wrong type"
  | .asBox, [v] =>
    match v with
    | .box _ => s.give v
    | _ => s.fail "wrong type"
  | .asEffect, [v] =>
    match v with
    | .effect _ => s.give v
    | _ => s.fail "wrong type"
  | .raise, [v] => s.raise v
  | .makeEffect, [_, _] => .next { s with control := .value (.effect s.heap.length), heap := s.heap ++ [.hole] }
  | .copy, [_, _, .resume frames used] =>
    match s.heap[used]? with
    | some (.lit (.bool false)) =>
      .next { s with control := .value (.resume frames s.heap.length), heap := s.heap ++ [.lit (.bool false)] }
    | _ => s.fail "continuation used"
  | .cancel, [_, _, .resume _ used] =>
    match s.heap[used]? with
    | some (.lit (.bool false)) => .next { s with control := .value (.lit .void), heap := s.heap.set used (.lit (.bool true)) }
    | _ => s.fail "continuation used"
  | .host name takes gives, vs =>
    if fitsAll takes vs then
      match hostResult name s vs with
      -- The signature is trusted: the result has the type `gives`.
      | some l => if gives.holds l then s.give (.lit l) else s.fail "host error"
      | none => s.fail "host error"
    else s.mismatch checked "wrong arguments"
  | _, _ => s.mismatch checked "wrong arguments"

def call (s : State) (checked : Bool) (f : Value) (as : List Value) : Outcome :=
  match f, as with
  | .closure env code, as =>
    match enter env code as with
    | some (env, t) => .next { s with control := .eval env t }
    | none => s.mismatch checked "wrong number of arguments"
  | .fix n f, as =>
    if as.length = n then .next { s with control := .value f, frames := .tied (as ++ [.again n f]) :: s.frames }
    else s.mismatch checked "wrong number of arguments"
  | .again n f, as =>
    if as.length = n + 1 then .next { s with control := .value f, frames := .tied (as.take n ++ [.again n f]) :: s.frames }
    else s.mismatch checked "wrong number of arguments"
  | .prim .callcc, [_, f] => .next { s with control := .value f, frames := .applied (.escape s.frames) :: s.frames }
  | .prim p, as => s.callPrim checked p as
  | .ctor d c cells, as =>
    if as.length = cells.length then
      let (parts, heap) := allocate s.heap as cells
      .next { s with control := .value (.data d c parts), heap }
    else s.mismatch checked "wrong number of arguments"
  | .isData d, [v] =>
    match v with
    | .data e _ _ => s.give (.lit (.bool (d == e)))
    | _ => s.give (.lit (.bool false))
  | .resume frames used, [v] =>
    match s.heap[used]? with
    | some (.lit (.bool false)) =>
      .next { control := .value v, frames := frames ++ s.frames, heap := s.heap.set used (.lit (.bool true)) }
    | _ => s.fail "continuation used"
  | .escape frames, [v] => .next { s with control := .value v, frames }
  | _, _ => s.mismatch checked "not a procedure"

/-- Finds the nearest handler of effect `id`: the frames up to it, its variables, its arm, and the frames outside. -/
def findHandler (id : Nat) : List Frame → Option (List Frame × List Value × Term × List Frame)
  | [] => none
  | .handler env arms :: rest =>
    match arms.find? (·.1 == id) with
    | some (_, t) => some ([.handler env arms], env, t, rest)
    | none => (findHandler id rest).map fun (inside, found) => (.handler env arms :: inside, found)
  | frame :: rest => (findHandler id rest).map fun (inside, found) => (frame :: inside, found)

def perform (s : State) (id : Nat) (request : Value) : Outcome :=
  match findHandler id s.frames with
  | none => s.fail "unhandled effect"
  | some (inside, env, t, outside) =>
    let k := .resume inside s.heap.length
    .next { control := .eval (k :: request :: env) t, frames := outside, heap := s.heap ++ [.lit (.bool false)] }

/-- Continues a call after its function or an argument has a value. -/
def nextArgument (s : State) (checked : Bool) (env : List Value) (f : Value) (done : List Value) : Term → Outcome
  | .atom .done => s.call checked f done
  | .node (.arg .erased) _ rest => nextArgument s checked env f (done ++ [.hole]) rest
  | .node (.arg _) a rest => .next { s with control := .eval env a, frames := .argument checked env f done rest :: s.frames }
  | _ => .wrong

def startHandler (s : State) (env : List Value) (body : Term) (done : List (Nat × Term)) : Term → Outcome
  | .atom .done => .next { s with control := .eval env body, frames := .handler env done :: s.frames }
  | .node .arms (.node .arm f (.bind .request _ (.bind (.resume _) _ t))) rest =>
    .next { s with control := .eval env f, frames := .arms env t rest body done :: s.frames }
  | _ => .wrong

def eval (s : State) (env : List Value) : Term → Outcome
  | .var i =>
    match env[i]? with
    | some (.cell a) =>
      match s.heap[a]? with
      | some .hole | none => s.fail "variable used before its definition"
      | some v => s.give v
    | some .hole | none => .wrong
    | some v => s.give v
  | .atom (.lit l) => s.give (.lit l)
  | .atom (.prim p) => s.give (.prim p)
  | .atom (.ctor d c cells) => s.give (.ctor d c cells)
  | .atom (.isData d) => s.give (.isData d)
  | .node (.mat params) v arms => .next { s with control := .eval env v, frames := .cases params env arms :: s.frames }
  | .node (.field i) v _ => .next { s with control := .eval env v, frames := .field i :: s.frames }
  | .node (.fix n) f _ => .next { s with control := .eval env f, frames := .fix n :: s.frames }
  | .node (.setField i) v a => .next { s with control := .eval env v, frames := .setField i env a :: s.frames }
  | .node (.app _) f args => .next { s with control := .eval env f, frames := .callee false env args :: s.frames }
  | .node .appAny f args => .next { s with control := .eval env f, frames := .callee true env args :: s.frames }
  | .node .ite t branches => .next { s with control := .eval env t, frames := .test env branches :: s.frames }
  | .node (.letIn .erased _) _ (.bind _ _ u) => .next { s with control := .eval (.hole :: env) u }
  | .node (.letIn _ _) t (.bind (.letVar _ assigned) _ u) =>
    .next { s with control := .eval env t, frames := .letIn assigned env u :: s.frames }
  | .bind .recVar _ (.node .recIn t u) =>
    let env := .cell s.heap.length :: env
    .next { control := .eval env t, frames := .recIn s.heap.length env u :: s.frames, heap := s.heap ++ [.hole] }
  | .bind .recVar _ (.node .declare u _) => .next { s with control := .eval (.cell s.heap.length :: env) u, heap := s.heap ++ [.hole] }
  | .node .assign (.var i) a =>
    match env[i]? with
    | some (.cell address) => .next { s with control := .eval env a, frames := .assign address :: s.frames }
    | _ => .wrong
  | .node .perform f a => .next { s with control := .eval env f, frames := .performed env a :: s.frames }
  | .node .handle t arms => s.startHandler env t [] arms
  | .node .guard t (.bind .caught _ h) => .next { s with control := .eval env t, frames := .guard env h :: s.frames }
  | .node (.assert b) t _ => .next { s with control := .eval env t, frames := .assert b :: s.frames }
  | .bind (.lam π) A t => s.give (.closure env (.bind (.lam π) A t))
  | .node (.body ε) t rest => s.give (.closure env (.node (.body ε) t rest))
  | _ => .wrong

/-- Gives the value `v` to the first frame. `s` holds the other ones. -/
def resume (s : State) (v : Value) : Frame → Outcome
  | .callee checked env args => s.nextArgument checked env v [] args
  | .argument checked env f done rest => s.nextArgument checked env f (done ++ [v]) rest
  | .applied argument => s.call false v [argument]
  | .tied arguments => s.call false v arguments
  | .fix n => s.give (.fix n v)
  | .test env (.node .branches (.bind .branch _ t) (.bind .branch _ u)) =>
    if truthy v then .next { s with control := .eval (.hole :: env) t } else .next { s with control := .eval (.hole :: env) u }
  | .test _ _ => .wrong
  | .cases params env arms =>
    match v with
    | .data _ c parts =>
      match arms.nthCase c with
      -- The hole stands for the proof that the arm gets.
      | some arm => s.call false (.closure env arm) (contents s.heap (parts.drop params) ++ [.hole])
      | none => .wrong
    | _ => .wrong
  | .field i =>
    match v with
    | .data _ _ parts =>
      match (contents s.heap parts)[i]? with
      | some .hole | none => .wrong
      | some part => s.give part
    | _ => .wrong
  | .fetch key =>
    match v with
    | .data _ _ parts =>
      match partAt (contents s.heap parts) key with
      -- A field that only types know does not exist here, and neither does an unknown one.
      | some .hole | none => s.give (.lit .nil)
      | some part => s.give part
    | _ => s.fail "wrong type"
  | .setField i env a => .next { s with control := .eval env a, frames := .store i v :: s.frames }
  | .store i target =>
    match target with
    | .data _ _ parts =>
      match parts[i]? with
      | some (.cell a) =>
        if isLocked s.heap a then s.fail "immutable" else s.put a v (.value (.lit .void))
      | _ => .wrong
    | _ => .wrong
  | .letIn false env u => .next { s with control := .eval (v :: env) u }
  | .letIn true env u => .next { s with control := .eval (.cell s.heap.length :: env) u, heap := s.heap ++ [v] }
  | .recIn address env u => s.put address v (.eval env u)
  | .assign address => s.put address v (.value (.lit .void))
  | .performed env a => .next { s with control := .eval env a, frames := .request v :: s.frames }
  | .request (.effect id) => s.perform id v
  | .request _ => .wrong
  | .arms env t rest body done =>
    match v with
    | .effect id => s.startHandler env body (done ++ [(id, t)]) rest
    | _ => .wrong
  | .handler _ _ | .guard _ _ => s.give v
  | .assert b => if hasBase b v then s.give v else s.fail "wrong type"

def step (s : State) : Outcome :=
  match s.control, s.frames with
  | .eval env t, _ => s.eval env t
  | .value v, [] => .done v
  | .value v, frame :: rest => { s with frames := rest }.resume v frame

/-- Runs at most `n` steps. -/
def run : Nat → State → Outcome
  | 0, s => .next s
  | n + 1, s =>
    match s.step with
    | .next s => run n s
    | outcome => outcome

end State

/-- Runs a program for at most `n` steps. -/
def Term.run (n : Nat) (t : Term) : Outcome := State.run n { control := .eval [] t.erase }

end Typekernel
