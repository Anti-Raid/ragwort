import Typekernel.Sexpr
import Typekernel.Checker
import Typekernel.SizedLists

/-!
# Proofs as text

A small language for testing the rules. `Script.run` reads definitions and proofs, turns names into variables, and gives everything to `Checker.infer`, which
returns a proof of `Ok`. So mistakes in this file can make it refuse something, or say something else than was meant, but not accept something wrong.

The language has only the data types `List` and `Pair`, and nothing is inferred: `(Cons Int 1 (Nil Int))`. The README lists its forms.
-/

namespace Typekernel.Core.Script

open Term Checker

/-- The names in scope. Definitions are variables with a known value. -/
structure Scope where
  names : List String := []
  ctx : Ctx := []
  ok : Ok containers (.context ctx) := by exact .contextNil

/-- How deep the checker may go -/
def depth : Nat := 1000

def Scope.typing (s : Scope) (p : Place) (t : Term) : Result (Typing containers p s.ctx t) := infer containers depth p s.ctx s.ok t

def Scope.exposed (s : Scope) (A : Term) : Term := bare (eval false comparisonLimit s.ctx A)

/-- The type of a term, evaluated until its form can be seen -/
def Scope.typeOf (s : Scope) (t : Term) : Result Term := do return s.exposed (← s.typing .erased t).ty

def Scope.param (s : Scope) (name : String) (π : Count) (A : Term) : Result Scope := do
  let a ← sortOf containers depth s.ctx s.ok A
  return { names := name :: s.names, ctx := ⟨π, A, none, false, false⟩ :: s.ctx, ok := .contextNew s.ok a.2 rfl }

/-- Adds a definition. -/
def Scope.define (s : Scope) (name : String) (π : Count) (t : Term) : Result Scope := do
  let r ← s.typing .erased t
  let a ← sortOf containers depth s.ctx s.ok r.ty
  let v ← r.checked.erased
  return { names := name :: s.names, ctx := ⟨π, r.ty, some t, false, false⟩ :: s.ctx, ok := .contextKnown s.ok a.2 rfl v.down }

/-- The count of a definition. Types, functions that return types, and proofs do not exist at run time. -/
def Scope.countOf (s : Scope) (t : Term) : Result Count := do
  let A ← s.typeOf t
  match ← sortOf containers depth s.ctx s.ok A with
  | ⟨.prop _, _⟩ => return .erased
  | _ => return if givesType A then .erased else .many
where givesType : Term → Bool
  | .atom (.sort _) => true
  | .bind (.pi _) _ T => givesType T
  | .node (.ret _) B _ => givesType B
  | _ => false

def constant? (name : String) : Option Term :=
  match name with
  | "Int" => some (base .int)
  | "Bool" => some (base .bool)
  | "String" => some (base .string)
  | "Any" => some (base .any)
  | "Type" => some type0
  | "Prop" => some (sort (.prop 0))
  | "False" => some (atom .false)
  | "#t" => some yes
  | "#f" => some no
  | "refl" => some (atom .refl)
  | "List" => some (atom (.data 0))
  | "Pair" => some (atom (.data 1))
  | "Nil" => some (atom (.ctor 0 0 [false]))
  | "Cons" => some (atom (.ctor 0 1 [false, false, false]))
  | "pair" => some (atom (.ctor 1 0 [false, false, false, false]))
  | "+" => some (prim (.arith .add .fixed))
  | "-" => some (prim (.arith .sub .fixed))
  | "*" => some (prim (.arith .mul .fixed))
  | "<" => some (prim (.arith .less .fixed))
  | "=?" => some (prim (.arith .equal .fixed))
  | "int?" => some (prim (.is .int))
  | "string?" => some (prim (.is .string))
  | _ => none

def constructor? : String → Option (Nat × Nat)
  | "Nil" => some (0, 0)
  | "Cons" => some (0, 1)
  | "pair" => some (1, 0)
  | _ => none

/-- A type without the innermost variable, or an error if it mentions that variable -/
def lower (A : Term) : Result Term :=
  if ((A.inst hole).shift 1) = A then .ok (A.inst hole) else .error "this type mentions a variable that is out of scope"

/-- One parameter: a name, a count, a type, and whether it is marked with `#:smaller` -/
structure Param where
  name : String
  count : Count
  type : Sexpr
  smaller : Bool := false

def Param.parse : Sexpr → Result Param
  | .list _ (.word name :: type :: marks) => marks.foldlM (init := ⟨name, .many, type, false⟩) fun p mark =>
    match mark with
    | .word "#:erased" => .ok { p with count := .erased }
    | .word "#:once" => .ok { p with count := .once }
    | .word "#:smaller" => .ok { p with smaller := true }
    | _ => .error s!"unknown mark on the parameter `{name}`"
  | type => .ok ⟨"_", .many, type, false⟩

/-- A name for a proof: `[h test]` or just `test` -/
def named : Sexpr → String × Sexpr
  | .list line [.word name, e] => if (constant? name).isNone && name.startsWith "h" then (name, e) else ("_", .list line [.word name, e])
  | e => ("_", e)

mutual
/-- Turns text into a term. `expected` is its type, if it is known. -/
partial def term (s : Scope) (e : Sexpr) (expected : Option Term := none) : Result Term := do
  match e with
  | .string text => return lit (.string text)
  | .word name =>
    match s.names.idxOf? name with
    | some i => return var i
    | none =>
      match constant? name, name.toInt? with
      | some t, _ => return t
      | none, some n => return lit (.int n)
      | none, none => throw s!"unknown name `{name}`"
  | .list line items =>
    match form s items expected with
    | .ok t => return t
    | .error message => throw (if message.startsWith "line" then message else s!"line {line}: {message}")

partial def form (s : Scope) (items : List Sexpr) (expected : Option Term) : Result Term := do
  match items with
  | [] => throw "an empty list means nothing"
  -- Types
  | [.word "=>", .list _ params, B] => function s params B (ret .total)
  | [.word "->", .list _ params, B] => function s params B (ret .prog)
  | [.word "forall", .list _ params, P] => function s params P all
  | [.word "Where", x, test] => do
    let x ← Param.parse x
    let A ← term s x.type
    return such A (← term (← s.param x.name .many A) test (some (base .bool)))
  | [.word "=", a, b] => do
    let a ← term s a
    let A ← s.typeOf a
    return eq A a (← term s b (some A))
  | [.word "=", A, a, b] => do
    let A ← term s A
    return eq A (← term s a (some A)) (← term s b (some A))
  -- Programs
  | .word "list" :: A :: items => do
    let A ← term s A
    let items ← items.mapM fun e => term s e (some A)
    return items.foldr (consOf A) (nil A)
  | [.word "the", B, e] => do
    let B ← term s B
    return the B (← term s e (some B))
  | [.word "as", B, e] => do return up (← term s B) (← term s e)
  | [.word "as", B, e, q] => do
    let B ← term s B
    match s.exposed B with
    | .bind .such A test =>
      let x ← term s e (some A)
      return down (such A test) x (← term s q (some (eq (base .bool) (test.inst x) yes)))
    | _ => return down B (← term s e) (← term s q)
  | [.word "first", p] => do return field 2 (← term s p)
  | [.word "second", p] => do return field 3 (← term s p)
  | [.word "lambda", .list _ params, e] => lambda s (← params.mapM Param.parse) e expected
  | [.word "let", .list _ [], e] => term s e expected
  | [.word "let", .list l (.list _ (.word name :: value) :: more), e] => do
    let v ← match value with
      | [v] => term s v
      | [A, v] => do
        let A ← term s A
        return the A (← term s v (some A))
      | _ => throw "write `[name value]` or `[name type value]`"
    let π ← s.countOf v
    let inside ← s.define name π v
    let A ← s.typeOf v
    return letIn π A v (← term inside (.list l [.word "let", .list l more, e]) (expected.map (·.shift 1)))
  | [.word "if", test, t, u] => do
    let (h, test) := named test
    let c ← term s test (some (base .bool))
    let P := eq (base .bool) c yes
    let Q := eq (base .bool) c no
    let first ← s.param h .erased P
    let second ← s.param h .erased Q
    let t ← term first t (expected.map (·.shift 1))
    let B ← match expected with
      | some B => pure B
      | none => lower (← first.typeOf t)
    return the B (ite c P t Q (← term second u (some (B.shift 1))))
  | .word "match" :: v :: clauses => do
    let (h, v) := named v
    let some B := expected | throw "write the type of this `match` with `the`"
    let v ← term s v
    match ← s.typeOf v with
    | .node (.app .total) (.atom (.data d)) ps =>
      let some D := containers.data d | throw "unknown data type"
      let mut arms := done
      for (C, c) in D.ctors.zipIdx.reverse do
        let some T := ps.applyType C.ty | throw "wrong type arguments"
        arms := case (← arm s h d c clauses (armType .total T (some v) B (app (atom (.ctor d c C.cells)) ps))) arms
      return the B (mat ps.argCount v arms)
    | _ => throw "`match` needs a value of a data type"
  -- Proofs
  | [.word "by", q] => do return proof (← term s q)
  | [.word "absurd", A, q] => do return node .absurd (← term s A) (← term s q (some (atom .false)))
  | [.word "replace", .list _ [.word x, B], q, e] => do
    let q ← term s q
    match ← s.typeOf q with
    | .node .eq A (.node .sides a b) =>
      let L := lam .many A (body .total (← term (← s.param x .many A) B))
      return down (app L (arg .many b done)) (← term s e (some (app L (arg .many a done)))) q
    | _ => throw "`replace` needs a proof of an equation"
  | [.word "+", a, b, c] => form s [.word "+", .list 0 [.word "+", a, b], c] expected
  | [.word "*", a, b, c] => form s [.word "*", .list 0 [.word "*", a, b], c] expected
  | f :: args => do
    let f ← term s f
    let (as, ε) ← arguments s args (← s.typeOf f)
    return node (.app ε) f as

/-- A function type. `last` makes its end. -/
partial def function (s : Scope) (params : List Sexpr) (B : Sexpr) (last : Term → Term) : Result Term := do
  match params with
  | [] => return last (← term s B)
  | p :: rest => do
    let p ← Param.parse p
    let A ← term s p.type
    return pi p.count A (← function (← s.param p.name p.count A) rest B last)

partial def lambda (s : Scope) (params : List Param) (e : Sexpr) (expected : Option Term) : Result Term := do
  match params with
  | [] =>
    let t ← term s e <| match expected.map s.exposed with
      | some (.node (.ret _) B _) | some (.node .all B _) => some B
      | _ => none
    return body (← s.typing .erased t).mode t
  | p :: rest =>
    let A ← term s p.type
    let T := match expected.map s.exposed with
      | some (.bind (.pi _) _ T) => some T
      | _ => none
    return lam p.count A (← lambda (← s.param p.name p.count A) rest e T)

/-- The arguments of a call, and its mode. `T` is the type of the function. -/
partial def arguments (s : Scope) (args : List Sexpr) (T : Term) : Result (Term × Mode) := do
  match args, s.exposed T with
  | [], .node (.ret ε) _ _ => return (done, ε)
  | [], .node .all _ _ => return (done, .total)
  | [], _ => throw "too few arguments"
  | e :: rest, .bind (.pi π) A T => do
    let a ← term s e (some A)
    let (as, ε) ← arguments s rest (T.inst a)
    if π = .erased then return (arg π a as, ε)
    return (arg π a as, ε.join (← s.typing .erased a).mode)
  | _, _ => throw "too many arguments"

/-- The arm of a `match` for the constructor `c`. `T` is its type. -/
partial def arm (s : Scope) (h : String) (d c : Nat) (clauses : List Sexpr) (T : Term) : Result Term := do
  for clause in clauses do
    if let .list line [.list _ (.word name :: fields), e] := clause then
      if constructor? name = some (d, c) then
        let names ← fields.mapM fun
          | .word x => pure x
          | _ => throw s!"line {line}: a pattern has only names"
        return ← go s names e T
  throw "an arm is missing"
where go (s : Scope) (names : List String) (e : Sexpr) (T : Term) : Result Term := do
  match names, T with
  | x :: names, .bind (.pi .many) A T => return lam .many A (← go (← s.param x .many A) names e T)
  | [], .bind (.pi .erased) A (.node (.ret .total) B _) => return lam .erased A (body .total (← term (← s.param h .erased A) e (some B)))
  | _, _ => throw "this pattern has the wrong number of names"
end

/-- `(name params ...)`: a function that may call itself, if a parameter is marked with `#:smaller` -/
def total (s : Scope) (name : String) (params : List Param) (B e : Sexpr) (last : Term → Term) : Result Term := do
  let mut inside := s
  let mut types : List (Count × Term) := []
  for p in params do
    let A ← term inside p.type
    types := (p.count, A) :: types
    inside ← inside.param p.name p.count A
  let B ← term inside B
  let T := types.foldl (fun T p => pi p.1 p.2 T) (last B)
  match params.reverse.findIdx? (·.smaller) with
  | none => return the T (types.foldl (fun t p => lam p.1 p.2 t) (body .total (← term inside e (some B))))
  | some i =>
    let A ← inside.typeOf (var i)
    let S := selfType (if A = base .int then .ints else .parts) A (var i) T
    let t ← term (← inside.param name .many S) e (some (B.shift 1))
    return the T (fix params.length (types.foldl (fun t p => lam p.1 p.2 t) (lam .many S (body .total t))))

/-- The program that starts with all definitions in scope. It has no variables. -/
def Scope.close (s : Scope) (t : Term) : Term := s.ctx.foldl (fun t e => letIn e.count e.ty (e.val.getD hole) t) t

/-- **What this language accepts and runs never goes wrong.** -/
theorem never_wrong {t : Term} (r : Typing containers .runtime [] t) (n : Nat) : t.run n ≠ .wrong := Live.never_wrong containers_good r.ok n

def place : Count → Place
  | .erased => .erased
  | _ => .runtime

/-- Adds a definition with the count `π`, if the checker accepts it. -/
def Scope.add (s : Scope) (name : String) (t : Term) (π : Count) : Result Scope := do
  let r ← s.typing (place π) t
  for (e, i) in s.ctx.zipIdx do
    if !e.count.allows (r.uses i) then throw "an erased definition is used at run time"
  s.define name π t

/-- Whether the kernel finds two terms equal. Both have to be accepted. -/
def Scope.same (s : Scope) (a b : Sexpr) : Result Bool := do
  let a ← term s a
  let r ← s.typing .erased a
  let b ← term s b (some r.ty)
  let A ← sortOf containers depth s.ctx s.ok r.ty
  let _ ← Checker.check containers depth .erased s.ctx s.ok b r.ty A
  return equalAt containers comparisonLimit s.ctx a b r.ty

partial def command (s : Scope) (c : Sexpr) : Result Scope := do
  match c with
  | .list line items =>
    match run s items with
    | .ok s => return s
    | .error message => throw (if message.startsWith "line" then message else s!"line {line}: {message}")
  | _ => throw "expected a definition or a test"
where run (s : Scope) (items : List Sexpr) : Result Scope := do
  match items with
  | [.word "total:", .list _ (.word name :: params), B, e] => do
    let t ← total s name (← params.mapM Param.parse) B e (ret .total)
    s.add name t (← s.countOf t)
  | [.word "theorem:", .list _ (.word name :: params), P, e] => do
    let params ← params.mapM Param.parse
    -- The function that a recursive proof calls is a parameter, and a parameter that is a statement could not be used in the function itself.
    let last := if params.isEmpty then id else if params.any (·.smaller) then ret .total else all
    match params, ← total s name params P e last with
    | [], .node .the P (.node (.body _) t _) => s.add name (the P t) .erased
    | _, t => s.add name t .erased
  | [.word "theorem:", .word name, P, e] => run s [.word "theorem:", .list 0 [.word name], P, e]
  | [.word "define:", .word name, A, e] => do
    let A ← term s A
    let t := the A (← term s e (some A))
    s.add name t (← s.countOf t)
  | [.word "define-type", .word name, A] => do s.add name (← term s A) .erased
  | [.word "define-type", .list _ (.word name :: params), A] => do s.add name (← total s name (← params.mapM Param.parse) (.word "Type") A (ret .total)) .erased
  | [.word "equal", a, b] => do
    if (← s.same a b) then return s else throw "these are not equal"
  | [.word "not-equal", a, b] => do
    if (← s.same a b) then throw "these are equal" else return s
  | [.word "run", e, v] => do
    let t := s.close (← term s e)
    let _ ← infer containers depth .runtime [] .contextNil t
    match (t.run 100000).show, ← term s v with
    | .value l, .atom (.lit m) => if l = m then return s else throw s!"this gives {repr l}"
    | result, _ => throw s!"this gives {repr result}"
  | [.word "refused", c] => do
    match command s c with
    | .ok _ => throw "this is accepted"
    | .error _ => return s
  | _ => throw "unknown command"
/-- Checks a text, and returns the names that it defines. -/
def run (text : String) : Result (List String) := do
  let s ← (← Sexpr.parse text).foldlM command {}
  return s.names.reverse

def accepts (text : String) : Bool := (run text) matches .ok _

/-- The message, if the text is refused -/
def message (text : String) : String :=
  match run text with
  | .ok _ => "accepted"
  | .error message => message

end Typekernel.Core.Script
