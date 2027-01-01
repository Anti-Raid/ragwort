import Typekernel.InTypes
import Typekernel.Total

/-!
# A checker that runs

`Ok` says which programs are right. The functions here decide it for the total part of the language and return the proof of `Ok` with their answer, so they cannot
accept something that the rules refuse. They may refuse too much: then the message says what they could not find.

This is not the kernel. It leaves out programs with effects, assignments and untyped code, and it checks many types again and again.
-/

namespace Typekernel.Core.Checker

open Term

abbrev Result := Except String

/-- A term and its type -/
structure Typing (M : Module) (p : Place) (Γ : Ctx) (t : Term) where
  ty : Term
  mode : Mode
  uses : Uses
  ok : Ok M (.term p Γ t ty mode uses)

/-- A term of the type `A` -/
structure Checked (M : Module) (p : Place) (Γ : Ctx) (t A : Term) where
  mode : Mode
  uses : Uses
  ok : Ok M (.term p Γ t A mode uses)

/-- A type and its sort -/
abbrev Sorted (M : Module) (Γ : Ctx) (A : Term) := { s : Level // Ok M (typed Γ A (sort s)) }

/-- A term as text, for messages. `v0` is the innermost variable, and `v1` the next one. -/
def shown : Term → String
  | .var i => s!"v{i}"
  | .atom a => match a with
    | .lit (.int n) => toString n
    | .lit (.string s) => reprStr s
    | .lit (.bool b) => if b then "#t" else "#f"
    | .base .int => "Int"
    | .base .bool => "Bool"
    | .base .string => "String"
    | .base .any => "Any"
    | .sort (.type l) => if l = 0 then "Type" else s!"Type{l}"
    | .sort (.prop _) => "Prop"
    | .false => "False"
    | .refl => "refl"
    | .done => ""
    | .data 0 => "List"
    | .data 1 => "Pair"
    | .ctor 0 0 _ => "Nil"
    | .ctor 0 1 _ => "Cons"
    | .ctor 1 0 _ => "pair"
    | .prim (.arith op _) => match op with
      | .add => "+"
      | .sub => "-"
      | .mul => "*"
      | .less => "<"
      | .equal => "=?"
      | _ => "arith"
    | a => reprStr a
  | .node g a b => match g with
    | .app _ => s!"({shown a}{shown b})"
    | .arg _ => s!" {shown a}{shown b}"
    | .appAny => s!"({shown a}{shown b})"
    | .ret .total => s!"=> {shown a}"
    | .ret .prog => s!"-> {shown a}"
    | .all => s!"forall {shown a}"
    | .body _ | .up | .the => match g with
      | .body _ => shown a
      | _ => shown b
    | .eq => s!"(= {shown a} {shown b})"
    | .part => s!"(smaller {shown a} {shown b})"
    | .proof => s!"(by {shown a})"
    | .ite => s!"(if {shown a} {shown b})"
    | .mat _ => s!"(match {shown a}{shown b})"
    | .case => s!" [{shown a}]{shown b}"
    | .field i => s!"(field{i} {shown a})"
    | .fix _ => s!"(recursive {shown a})"
    | .sides | .branches | .evidence => s!"{shown a} {shown b}"
    | .down => shown b
    | _ => s!"(... {shown a} {shown b})"
  | .bind g a b => match g with
    | .pi _ => s!"[{shown a}] {shown b}"
    | .lam _ => s!"(lambda [{shown a}] {shown b})"
    | .such => s!"(Where [{shown a}] {shown b})"
    | .branch => shown b
    | .letVar _ _ => s!"(let [{shown a}] {shown b})"
    | _ => s!"(... {shown a} {shown b})"

/-- How long the comparison and evaluation may take -/
def comparisonLimit : Nat := 100

section
variable {M : Module} {p : Place} {Γ : Ctx} {t A B T : Term}

def Typing.checked (r : Typing M p Γ t) : Checked M p Γ t r.ty := ⟨r.mode, r.uses, r.ok⟩
def Checked.typing (r : Checked M p Γ t A) : Typing M p Γ t := ⟨A, r.mode, r.uses, r.ok⟩

/-- A term in a type has to be total. -/
def Checked.erased (r : Checked M p Γ t A) : Result (PLift (Ok M (typed Γ t A))) :=
  match r with
  | ⟨.total, _, ok⟩ => .ok ⟨ok.inTypes⟩
  | _ => .error "types and proofs can only use total code"

/-- Types and proofs exist only in erased places. -/
def onlyErased {R : Place → Type} (r : R .erased) (p : Place) : Result (R p) :=
  match p with
  | .erased => .ok r
  | .runtime => .error "this is a type or a proof, which does not exist at run time"

def equalTypes (context : Ok M (.context Γ)) (a : Sorted M Γ A) (b : Sorted M Γ B) : Result (PLift (Ok M (.same Γ A B (sort a.1)))) :=
  if same : A = B then .ok ⟨.sameRuns a.2 (same ▸ a.2) (same ▸ .refl)⟩
  else if level : b.1 = a.1 then
    if equal : equalAt M comparisonLimit Γ A B (sort a.1) = true then .ok ⟨.compared context .sort a.2 (level ▸ b.2) equal⟩
    else .error s!"these types are not equal:\n  {shown A}\n  {shown B}"
  else .error "these types have different sorts"

/-- A type of values, and no statement -/
def Sorted.values (a : Sorted M Γ A) : Result { l : Nat // Ok M (typed Γ A (sort (.type l))) } :=
  match a with
  | ⟨.type l, a⟩ => .ok ⟨l, a⟩
  | _ => .error "this has to be a type of values, and not a statement"

def Sorted.runs (s : Sorted M Γ B) (ε : Mode) : Result (PLift (Ok M (.runs Γ B ε))) :=
  match ε, s with
  | .total, s => .ok ⟨.runsTotal s.2⟩
  | .prog, ⟨.type _, s⟩ => .ok ⟨.runsProg s⟩
  | .prog, _ => .error "a proof has to be total"

/-- The end of a function type -/
def Sorted.returned (s : Sorted M Γ B) (ε : Mode) : Result { s : Level // Ok M (Judg.tele Γ (ret ε B) s) } :=
  match ε, s with
  | _, ⟨.type _, s⟩ => .ok ⟨_, .teleRet s⟩
  | .total, ⟨.prop _, s⟩ => .ok ⟨_, .teleRetProof s⟩
  | .prog, _ => .error "a proof has to be total"

/-- The mode of a branch, if the other one is a program -/
def Checked.at (r : Checked M p Γ t A) (ε : Mode) (runs : ε = .prog → Ok M (.runs Γ A .prog)) : Result { U : Uses // Ok M (.term p Γ t A ε U) } :=
  if same : r.mode = ε then .ok ⟨r.uses, same ▸ r.ok⟩
  else match r, ε, runs with
    | ⟨.total, U, ok⟩, .prog, runs => .ok ⟨U, .asProg ok (runs rfl)⟩
    | _, _, _ => .error "this has to be total"

def totalType? : (T : Term) → Option (PLift (TotalType T))
  | .node (.ret .total) _ _ => some ⟨.ret⟩
  | .node .all _ _ => some ⟨.all⟩
  | .bind (.pi _) _ T => (totalType? T).map fun h => ⟨.pi h.down⟩
  | _ => none

def fieldType? (v : Term) (k : Nat) : Nat → (i : Nat) → (T : Term) → Option { r : Count × Term // FieldType v i T k r.1 r.2 }
  | 0, _, _ => none
  | n + 1, i, .bind (.pi π) A T =>
    if here : i = k then some ⟨(π, A), here ▸ .here⟩
    else (fieldType? v k n (i + 1) (T.inst (field i v))).map fun r => ⟨r.1, .later r.2⟩
  | _, _, _ => none

/-- Finds `a` among the fields. -/
def partAt? (a : Term) : (fs T : Term) → Option { B : Term // PartAt T fs B a }
  | .node (.arg π) b rest, .bind (.pi ρ) B T =>
    if here : b = a ∧ π = ρ then some ⟨B, by obtain ⟨rfl, rfl⟩ := here; exact .here⟩
    else if count : π = ρ then (partAt? a rest (T.inst b)).map fun r => ⟨r.1, count ▸ .later r.2⟩
    else none
  | _, _ => none

/-- When a value fits a wider type. This finds only the simple cases. -/
def subtype? (context : Ok M (.context Γ)) (a : Sorted M Γ A) (b : Sorted M Γ B) : Result (PLift (Ok M (.sub Γ A B))) :=
  match A, B, a, b with
  | .atom (.base x), .atom (.base y), a, b =>
    if within : x.within y = true then .ok ⟨.subBase within⟩
    else if any : y = .any then .ok ⟨any ▸ .subAny .base .safeBase⟩
    else (equalTypes context a b).map fun h => ⟨.subSame h.down⟩
  | .bind .such A _, B, a, b =>
    if same : A = B then .ok ⟨same ▸ .subSuch⟩ else (equalTypes context a b).map fun h => ⟨.subSame h.down⟩
  | .atom (.base .nil), .node .nullable _ (.atom .done), _, _ => .ok ⟨.subNil⟩
  | A, .node .nullable B (.atom .done), a, b =>
    if same : A = B then .ok ⟨same ▸ .subSome⟩ else (equalTypes context a b).map fun h => ⟨.subSame h.down⟩
  | _, _, a, b => (equalTypes context a b).map fun h => ⟨.subSame h.down⟩
end

/-- The type of `down`, if it is written as a call of the type `L` for each value -/
def motive? : Term → Option (Term × Term)
  | .node (.app .total) L (.node (.arg .many) b (.atom .done)) => match L with
    | .bind (.lam .many) _ _ => some (L, b)
    | _ => none
  | _ => none

/-- The type of the parameter after the first `k` -/
def lastParameter : Nat → Term → Option (Term × Term)
  | 0, .bind (.lam _) S t => some (S, t)
  | k + 1, .bind (.lam _) _ t => lastParameter k t
  | _, _ => none

/-- The mode of the arms of a `match` -/
def armsMode : Term → Mode
  | .node .case arm _ => go arm
  | _ => .total
where go : Term → Mode
  | .bind (.lam _) _ t => go t
  | .node (.body ε) _ _ => ε
  | _ => .total

def functionType : (T : Term) → Option (PLift (∃ ε, FunType ε T))
  | .node (.ret ε) B r => some ⟨ε, .ret B r⟩
  | .bind (.pi _) _ T => (functionType T).map fun h => ⟨h.down.imp fun _ h => .pi h⟩
  | _ => none

/-- Returns the proof that a type has no value that counts as false, if it finds one. -/
def alwaysTrue : (A : Term) → Option (PLift (AlwaysTrue A))
  | .atom (.base b) => if h : b.alwaysTrue = true then some ⟨.base h⟩ else none
  | .node (.app .total) (.atom (.data _)) ps => if h : isArgs ps = true then some ⟨.data (isArgs_iff h)⟩ else none
  | T => (functionType T).map fun h => ⟨h.down.elim fun _ h => .function h⟩

mutual
/-- Finds the type of a term. -/
def infer (M : Module) (n : Nat) (p : Place) (Γ : Ctx) (context : Ok M (.context Γ)) (t : Term) : Result (Typing M p Γ t) :=
  match n with
  | 0 => .error "the limit is reached"
  | n + 1 =>
  match t with
  | .var i =>
    match found : Γ[i]? with
    | none => .error s!"no variable {i}"
    | some e => if late : e.late = false then .ok ⟨_, _, _, .var found late⟩ else .error "assigned variables are not supported here"
  | .atom (.prim f) => .ok ⟨_, _, _, .prim⟩
  | .atom (.lit l) => .ok ⟨_, _, _, .lit⟩
  | .atom (.sort s) => onlyErased (R := fun p => Typing M p Γ _) ⟨_, _, _, .sort⟩ p
  | .atom (.base b) => onlyErased (R := fun p => Typing M p Γ _) ⟨_, _, _, .base⟩ p
  | .atom .false => onlyErased (R := fun p => Typing M p Γ _) ⟨_, _, _, .falsum⟩ p
  | .atom (.data d) =>
    match found : M.data d with
    | none => .error s!"no type {d}"
    | some D => onlyErased (R := fun p => Typing M p Γ _) ⟨_, _, _, .data found⟩ p
  | .atom (.ctor d c cells) =>
    match found : M.data d with
    | none => .error s!"no type {d}"
    | some D =>
      match ctor : D.ctors[c]? with
      | none => .error s!"no constructor {c}"
      | some C => if same : C.cells = cells then .ok ⟨C.ty, .total, .none, same ▸ .ctor found ctor⟩ else .error "wrong mutable fields"
  | .bind (.lam π) A t => do
    let f ← inferLams M n p Γ context (lam π A t)
    let s ← tele M n Γ context f.1
    return ⟨_, _, _, .lam s.2 f.2.2⟩
  | .bind (.pi π) A T => do
    let s ← tele M n Γ context (pi π A T)
    onlyErased (R := fun p => Typing M p Γ _) ⟨_, _, _, .tele s.2⟩ p
  | .bind .such A test => do
    let ⟨l, a⟩ ← Sorted.values (← sortOf M n Γ context A)
    let b ← check M n .erased _ (.contextNew (e := ⟨.many, A, none, false, false⟩) context a rfl) test (base .bool) ⟨_, .base⟩
    let b ← b.erased
    onlyErased (R := fun p => Typing M p Γ _) ⟨_, _, _, .such a b.down⟩ p
  | .node .nullable A (.atom .done) => do
    let ⟨l, a⟩ ← Sorted.values (← sortOf M n Γ context A)
    onlyErased (R := fun p => Typing M p Γ _) ⟨_, _, _, .nullable a⟩ p
  | .node .eq A (.node .sides a b) => do
    let ⟨l, sA⟩ ← Sorted.values (← sortOf M n Γ context A)
    let a ← (← check M n .erased Γ context a A ⟨_, sA⟩).erased
    let b ← (← check M n .erased Γ context b A ⟨_, sA⟩).erased
    onlyErased (R := fun p => Typing M p Γ _) ⟨_, _, _, .eqType sA a.down b.down⟩ p
  | .node .part (.node .sides A y) (.node .sides B x) => do
    let ⟨l, a⟩ ← Sorted.values (← sortOf M n Γ context A)
    let ⟨m, b⟩ ← Sorted.values (← sortOf M n Γ context B)
    let y ← (← check M n .erased Γ context y A ⟨_, a⟩).erased
    let x ← (← check M n .erased Γ context x B ⟨_, b⟩).erased
    onlyErased (R := fun p => Typing M p Γ _) ⟨_, _, _, .partType a y.down b x.down⟩ p
  | .node (.app ε) f as => do
    let f ← exposed M n p Γ context (← infer M n p Γ context f)
    let as ← args M n p Γ context as f.ty
    if mode : f.mode.join as.2.1 = ε then
      let r ← runs M n Γ context as.1 (f.mode.join as.2.1)
      return ⟨as.1, ε, f.uses.plus as.2.2.1, by subst mode; exact Ok.app f.ok as.2.2.2 r.down⟩
    else .error "this call is marked with the wrong mode"
  | .node (.letIn π .total) t (.bind (.letVar ρ false) A u) => do
    if same : ρ = π then
    let s ← sortOf M n Γ context A
    if erased : π = .erased then
      let t' ← (← check M n .erased Γ context t A s).erased
      let u ← infer M n p _ (.contextKnown (e := ⟨.erased, A, some t, false, false⟩) context s.2 rfl t'.down) u
      if unused : u.uses 0 = .erased then return ⟨u.ty.inst t, u.mode, u.uses.outside, by subst same; subst erased; exact Ok.letErased s.2 t'.down u.ok unused⟩
      else .error "an erased variable is used at run time"
    else
      match s with
      | ⟨.prop _, _⟩ => .error "a proof is erased"
      | ⟨.type l, sA⟩ =>
        match ← check M n p Γ context t A ⟨_, sA⟩ with
        | ⟨.prog, _, _⟩ => .error "the value of this `let` has to be total"
        | ⟨.total, U, ok⟩ =>
          let u ← infer M n p _ (.contextKnown (e := ⟨π, A, some t, false, false⟩) context sA rfl ok.inTypes) u
          if allowed : π.allows (u.uses 0) = true then return ⟨u.ty.inst t, u.mode, (U.times π).plus u.uses.outside, by subst same; exact Ok.letTotal erased sA ok u.ok allowed⟩
          else .error "a variable is used too often"
    else .error "a `let` with two counts"
  | .node (.field i) v (.atom .done) => do
    let v' ← exposed M n p Γ context (← infer M n p Γ context v)
    match v' with
    | ⟨.node (.app .total) (.atom (.data d)) ps, .total, _, ok⟩ =>
      match found : M.data d with
      | none => .error s!"no type {d}"
      | some D =>
        match ctors : D.ctors with
        | [C] =>
          match applied : ps.applyType C.ty with
          | none => .error "wrong type arguments"
          | some T =>
            match fieldType? v i (T.pis + 1) ps.argCount T with
            | none => .error s!"no field {i}"
            | some ⟨(π, A), h⟩ =>
              if cell : C.cells[i]? = some false then
                let r ← sortOf M n Γ context A
                if exists_ : π = .erased → p = .erased then return ⟨A, .total, _, .field found ctors ok applied h exists_ cell r.2⟩
                else .error "this field does not exist at run time"
              else .error "mutable fields are not supported here"
        | _ => .error "only a struct has fields"
    | _ => .error "only a struct has fields"
  | .node .the B t => do
    let s ← sortOf M n Γ context B
    let t ← check M n p Γ context t B s
    return ⟨_, _, _, .the t.ok s.2⟩
  | .node .up B t => do
    let t ← exposed M n p Γ context (← infer M n p Γ context t)
    let s ← sortOf M n Γ context t.ty
    let r ← sortOf M n Γ context B
    let h ← subtype? context s r
    return ⟨_, _, _, .up t.ok h.down r.2⟩
  | .node .absurd A q => do
    let s ← sortOf M n Γ context A
    let q ← (← check M n .erased Γ context q (atom .false) ⟨_, .falsum⟩).erased
    return ⟨_, _, _, .absurd s.2 q.down⟩
  | .node .down B (.node .evidence x q) => do
    match motive? B with
    | some (L, b) =>
      -- A proof of `a = b` turns an `(L a)` into an `(L b)`.
      let q ← exposed M n .erased Γ context (← infer M n .erased Γ context q)
      match q with
      | ⟨.node .eq A (.node .sides a b'), .total, _, ok⟩ =>
        if same : b' = b then
          let s ← sortOf M n Γ context A
          let B' := app (L.shift 1) (arg .many (var 0) done)
          let motive ← sortOf M n _ (.contextNew (e := ⟨.many, A, none, false, false⟩) context s.2 rfl) B'
          let before ← sortOf M n Γ context (B'.inst a)
          let x ← check M n p Γ context x (B'.inst a) before
          let b ← (← check M n .erased Γ context b A s).erased
          if whole : B'.inst b' = B then return ⟨B, x.mode, x.uses, by
            subst same
            have made := Ok.cast x.ok ok.inTypes b.down motive.2
            rwa [whole] at made⟩
          else .error "the type of this `cast` mentions a variable that is out of scope"
        else .error "this `cast` is for another value"
      | _ => .error "`cast` needs a proof of an equation"
    | none =>
      let s ← sortOf M n Γ context B
      let x' ← infer M n p Γ context x
      match x' with
      | ⟨_, .prog, _, _⟩ => .error "only a total value can be tested"
      | ⟨A, .total, _, ok⟩ =>
        let test (test v : Term) (narrows : Narrows A B x test v) : Result (Typing M p Γ (down B x q)) := do
          let statement ← sortOf M n Γ context (eq (base .bool) test v)
          let q ← (← check M n .erased Γ context q (eq (base .bool) test v) statement).erased
          return ⟨_, _, _, .down ok narrows q.down s.2⟩
        match shape : B with
        | .bind .such A' t => if same : A' = A then test (t.inst x) yes (by subst same; exact shape ▸ .such _ _ _) else .error "this value has another type than the one that is tested"
        | .atom (.base b) =>
          match from_ : A with
          | .atom (.base a) =>
            if any : b = .any then .error "use `up` for `Any`"
            else if start : a = .any then test (app (prim (.is b)) (arg .many x done)) yes (by subst start; subst from_; subst shape; exact .anyBase x any)
            else test (app (prim (.is b)) (arg .many (up (base .any) x) done)) yes (by subst from_; subst shape; exact .base x start any)
          | .node .nullable A' (.atom .done) =>
            match nil : b, alwaysTrue A' with
            | .nil, some always => test (app (prim .truthy) (arg .erased (nullable A') (arg .many x done))) no (by subst from_; subst nil; subst shape; exact .notTrue x always.down)
            | _, _ => .error "this test says nothing about the type"
          | _ => .error "this test says nothing about the type"
        | _ =>
          if maybe : A = nullable B then
            -- The proof says which of the two tests was made.
            match test (app (prim .isNil) (arg .erased (nullable B) (arg .many x done))) no (by subst maybe; exact .notNil _ _) with
            | .ok found => .ok found
            | .error _ => test (app (prim .truthy) (arg .erased (nullable B) (arg .many x done))) yes (by subst maybe; exact .notFalse _ _)
          else .error "this test says nothing about the type"
  | .node .proof q (.atom .done) => do
    match ← exposed M n .erased Γ context (← infer M n .erased Γ context q) with
    | ⟨.bind .such A test, .total, _, ok⟩ => onlyErased (R := fun p => Typing M p Γ _) ⟨_, _, _, .passes ok.inTypes⟩ p
    | ⟨P, .total, _, ok⟩ =>
      match ← sortOf M n Γ context P with
      | ⟨.prop _, s⟩ => onlyErased (R := fun p => Typing M p Γ _) ⟨_, _, _, .proof ok.inTypes s⟩ p
      | _ => .error "this proves nothing"
    | _ => .error "a proof has to be total"
  | .node .ite _ _ | .node (.mat _) _ _ | .node (.fix _) _ _ | .atom .refl => .error "write the type of this with `the`"
  | T => do
    let s ← tele M n Γ context T
    onlyErased (R := fun p => Typing M p Γ _) ⟨_, _, _, .tele s.2⟩ p
termination_by structural n

/-- Checks that `t` has the type `A`. -/
def check (M : Module) (n : Nat) (p : Place) (Γ : Ctx) (context : Ok M (.context Γ)) (t A : Term) (s : Sorted M Γ A) : Result (Checked M p Γ t A) :=
  match n with
  | 0 => .error "the limit is reached"
  | n + 1 =>
  let other (t : Term) : Result (Checked M p Γ t A) := do
    let r ← infer M n p Γ context t
    if same : r.ty = A then return ⟨_, _, same ▸ r.ok⟩
    -- This does not look at the types inside. It is needed for `passes`, whose statement uses a value of a narrower type.
    if evaluates : quick comparisonLimit Γ r.ty A = true then return ⟨_, _, .conv r.ok (quick_equal _ evaluates) s.2⟩
    let sB ← sortOf M n Γ context r.ty
    let h ← equalTypes context sB s
    return ⟨_, _, .convSame r.ok h.down⟩
  match t with
  | .bind (.lam π) B t => do
    -- The parameters may be written in another way than in `A`.
    match checkLams M n p Γ context (lam π B t) A, tele M n Γ context A with
    | .ok f, .ok s => return ⟨_, _, .lam s.2 f.2⟩
    | .error e, _ | _, .error e =>
      match other (lam π B t) with
      | .ok r => return r
      | .error _ => .error e
  | .atom .refl => do
    match ← seen M n Γ context A s with
    | ⟨.node .eq T (.node .sides a b), h, r⟩ =>
      let sT ← sortOf M n Γ context T
      let a' ← (← check M n .erased Γ context a T sT).erased
      let b' ← (← check M n .erased Γ context b T sT).erased
      match r with
      | ⟨.prop _, r⟩ =>
        if equal : equalAt M comparisonLimit Γ a b T = true then
          onlyErased (R := fun p => Checked M p Γ _ A) ⟨_, _, .conv (.refl r (.compared context sT.2 a'.down b'.down equal)) h.down.symm s.2⟩ p
        else .error s!"these terms are not equal:\n  {shown a}\n  {shown b}"
      | _ => .error "this is no statement"
    | _ => .error "`refl` proves only equations"
  | .node .ite c (.node .branches (.bind .branch P t) (.bind .branch Q u)) => do
    match ← check M n p Γ context c (base .bool) ⟨_, .base⟩ with
    | ⟨.prog, _, _⟩ => .error "the test of this `if` has to be total"
    | ⟨.total, U, test⟩ =>
      if statements : P = eq (base .bool) c yes ∧ Q = eq (base .bool) c no then
        let first : Ctx := ⟨.erased, eq (base .bool) c yes, none, false, false⟩ :: Γ
        let second : Ctx := ⟨.erased, eq (base .bool) c no, none, false, false⟩ :: Γ
        have ok1 : Ok M (.context first) := .contextNew context (.eqType .base test.inTypes .lit) rfl
        have ok2 : Ok M (.context second) := .contextNew context (.eqType .base test.inTypes .lit) rfl
        let t ← check M n p first ok1 t (A.shift 1) (← sortOf M n first ok1 (A.shift 1))
        let u ← check M n p second ok2 u (A.shift 1) (← sortOf M n second ok2 (A.shift 1))
        let ε := t.mode.join u.mode
        let r1 ← runs M n first ok1 (A.shift 1) ε
        let r2 ← runs M n second ok2 (A.shift 1) ε
        let ⟨V, t⟩ ← t.at ε fun e => e ▸ r1.down
        let ⟨W, u⟩ ← u.at ε fun e => e ▸ r2.down
        let r ← runs M n Γ context A ε
        if unused : V 0 = .erased ∧ W 0 = .erased then
          return ⟨ε, U.plus (V.outside.larger W.outside), by obtain ⟨rfl, rfl⟩ := statements; exact Ok.iteTotal test rfl rfl t unused.1 u unused.2 r.down⟩
        else .error "the proof of a branch is used at run time"
      else .error "the branches of an `if` need the statements about its test"
  | .node (.mat k) v arms => do
    match ← exposed M n p Γ context (← infer M n p Γ context v) with
    | ⟨.node (.app .total) (.atom (.data d)) ps, .total, U, ok⟩ =>
      match found : M.data d with
      | none => .error s!"no type {d}"
      | some D =>
        if frozen : D.frozen = true ∧ ps.argCount = k then
          let r ← cases M n p Γ context d ps (some v) 0 D.ctors arms A (armsMode arms)
          let h ← runs M n Γ context A (armsMode arms)
          return ⟨armsMode arms, U.plus r.1, by obtain ⟨frozen, rfl⟩ := frozen; exact Ok.matchTotal found frozen ok r.2 s.2 h.down⟩
        else .error "a `match` needs a value without mutable fields here"
    | _ => .error "a `match` needs a total value of a data type"
  | .node (.fix k) F (.atom .done) => do
    let sT ← tele M n Γ context A
    let some total := totalType? A | .error "a function that calls itself here has to be total"
    let inside := scope A Γ
    -- The type of the last parameter of `F` shows what gets smaller.
    let some ⟨S, _⟩ := lastParameter k F | .error "the function does not get itself"
    let some (o, i) := (List.range k).findSome? (fun i => [Order.ints, .parts].findSome? fun o =>
      match inside[i]? with
      | some e => if selfType o (e.ty.shift (i + 1)) (var i) A = S then some (o, i) else none
      | none => none) | .error "no parameter gets smaller"
    match found : inside[i]? with
    | none => .error s!"no variable {i}"
    | some e =>
      if fine : e.late = false ∧ A.pis = k then
        let F ← check M n p Γ context F (addLast .many (selfType o (e.ty.shift (i + 1)) (var i) A) A) (← sortOf M n Γ context _)
        match F with
        | ⟨.prog, _, _⟩ => .error "a function is a value"
        | ⟨.total, U, ok⟩ =>
          match o, ok with
          | .parts, ok => return ⟨.total, U.times .many, by obtain ⟨late, rfl⟩ := fine; exact Ok.fix (o := .parts) sT.2 total.down trivial (.var (p := .erased) found late) ok⟩
          | .ints, ok =>
            if int : e.ty.shift (i + 1) = base .int then return ⟨.total, U.times .many, by obtain ⟨late, rfl⟩ := fine; exact Ok.fix (o := .ints) sT.2 total.down int (.var (p := .erased) found late) ok⟩
            else .error "only an `Int` or a part of a value can get smaller"
      else .error "this function has another number of parameters"
  | .node .proof q (.atom .done) => do
    match other (proof q) with
    | .ok r => return r
    | .error message =>
      -- If the special rules do not fit either, the first message is the useful one.
      tryCatch (do
      let ⟨B, h, r⟩ ← seen M n Γ context A s
      let to {P : Term} (same : P = B) (ok : Ok M (typed Γ (proof q) P)) : Result (Checked M p Γ (proof q) A) :=
        onlyErased (R := fun p => Checked M p Γ _ A) ⟨_, _, .conv ok (same ▸ h.down.symm) s.2⟩ p
      match shape : B with
      | .node .eq (.atom (.base .int)) (.node .sides a b) =>
        let a' ← (← check M n .erased Γ context a (base .int) ⟨_, .base⟩).erased
        let b' ← (← check M n .erased Γ context b (base .int) ⟨_, .base⟩).erased
        let P := eq (base .bool) (sameInt a b) yes
        let q ← (← check M n .erased Γ context q P (← sortOf M n Γ context P)).erased
        to shape.symm (.equalOfTest a'.down b'.down q.down)
      | .node .eq (.atom (.base .bool)) (.node .sides (.node (.app .total) (.atom (.prim (.arith .equal .fixed))) (.node (.arg .many) a (.node (.arg .many) b (.atom .done)))) (.atom (.lit (.bool true)))) =>
        let a' ← (← check M n .erased Γ context a (base .int) ⟨_, .base⟩).erased
        let b' ← (← check M n .erased Γ context b (base .int) ⟨_, .base⟩).erased
        let P := eq (base .int) a b
        let q ← (← check M n .erased Γ context q P (← sortOf M n Γ context P)).erased
        to shape.symm (.testOfEqual a'.down b'.down q.down)
      | .node .part (.node .sides T a) (.node .sides (.node (.app .total) (.atom (.data d)) ps) x) =>
        match ← exposed M n .erased Γ context (← infer M n .erased Γ context q) with
        | ⟨.node .eq (.node (.app .total) (.atom (.data d')) ps') (.node .sides x' (.node (.app .total) (.atom (.ctor e c cells)) as)), .total, _, ok⟩ =>
          match found : M.data d with
          | none => .error s!"no type {d}"
          | some D =>
            match ctor : D.ctors[c]? with
            | none => .error s!"no constructor {c}"
            | some C =>
              match applied : ps.applyType C.ty, partAt? a (as.dropArgs ps.argCount) with
              | some T', find =>
                match find T' with
                | some ⟨T'', at_⟩ =>
                  if same : (D.frozen = true ∧ d' = d ∧ ps' = ps ∧ x' = x ∧ e = d ∧ C.cells = cells) ∧ append ps (as.dropArgs ps.argCount) = as ∧ T'' = T then
                    to shape.symm (by
                      obtain ⟨sort, statement⟩ := r
                      rw [shape] at statement
                      obtain ⟨⟨frozen, rfl, rfl, rfl, rfl, rfl⟩, whole, rfl⟩ := same
                      exact Ok.partField found frozen ctor (whole.symm ▸ ok.inTypes) applied at_ statement)
                  else .error "this value is not a part of the other one"
                | none => .error "this value is not a part of the other one"
              | none, _ => .error "wrong type arguments"
        | _ => .error message
      | _ => .error message) fun _ => .error message
  | t => other t
termination_by structural n

/-- The type of a term, evaluated until its form can be seen -/
def exposed (M : Module) (n : Nat) (p : Place) (Γ : Ctx) (context : Ok M (.context Γ)) {t : Term} (r : Typing M p Γ t) : Result (Typing M p Γ t) :=
  match n with
  | 0 => .error "the limit is reached"
  | n + 1 => do
    let A := bare (eval false comparisonLimit Γ r.ty)
    if A = r.ty then return r
    let s ← sortOf M n Γ context A
    return ⟨A, _, _, .conv r.ok ((eval_equal false comparisonLimit Γ r.ty).trans (bare_equal _)) s.2⟩
termination_by structural n

/-- The same for a type that is expected -/
def seen (M : Module) (n : Nat) (Γ : Ctx) (context : Ok M (.context Γ)) (A : Term) (s : Sorted M Γ A) : Result ((B : Term) × PLift (Equal Γ A B) × Sorted M Γ B) :=
  match n with
  | 0 => .error "the limit is reached"
  | n + 1 => do
    let B := bare (eval false comparisonLimit Γ A)
    if same : B = A then return ⟨B, ⟨same ▸ .refl⟩, same ▸ s⟩
    return ⟨B, ⟨(eval_equal false comparisonLimit Γ A).trans (bare_equal _)⟩, ← sortOf M n Γ context B⟩
termination_by structural n

/-- The sort of a type -/
def sortOf (M : Module) (n : Nat) (Γ : Ctx) (context : Ok M (.context Γ)) (A : Term) : Result (Sorted M Γ A) :=
  match n with
  | 0 => .error "the limit is reached"
  | n + 1 => do
    match ← infer M n .erased Γ context A with
    | ⟨.atom (.sort s), .total, _, ok⟩ => return ⟨s, ok.inTypes⟩
    | r => match ← exposed M n .erased Γ context r with
      | ⟨.atom (.sort s), .total, _, ok⟩ => return ⟨s, ok.inTypes⟩
      | _ => .error s!"this is not a type: {shown A}"
termination_by structural n

def runs (M : Module) (n : Nat) (Γ : Ctx) (context : Ok M (.context Γ)) (B : Term) (ε : Mode) : Result (PLift (Ok M (.runs Γ B ε))) :=
  match n with
  | 0 => .error "the limit is reached"
  | n + 1 => do
    Sorted.runs (← sortOf M n Γ context B) ε
termination_by structural n

/-- A function type -/
def tele (M : Module) (n : Nat) (Γ : Ctx) (context : Ok M (.context Γ)) (T : Term) : Result { s : Level // Ok M (Judg.tele Γ T s) } :=
  match n with
  | 0 => .error "the limit is reached"
  | n + 1 =>
  match T with
  | .node (.ret ε) B (.atom .done) => do
    Sorted.returned (← sortOf M n Γ context B) ε
  | .node .all B (.atom .done) => do
    match ← sortOf M n Γ context B with
    | ⟨.prop _, s⟩ => return ⟨_, .teleAll s⟩
    | _ => .error "`forall` needs a statement"
  | .bind (.pi π) A T => do
    match ← sortOf M n Γ context A with
    | ⟨.type _, a⟩ =>
      let s ← tele M n _ (.contextNew (e := ⟨π, A, none, false, false⟩) context a rfl) T
      return ⟨_, .telePi a s.2⟩
    | ⟨.prop _, a⟩ =>
      if erased : .erased = π then
        let s ← tele M n _ (.contextNew (e := ⟨.erased, A, none, false, false⟩) context a rfl) T
        return erased ▸ ⟨_, .telePiProof a s.2⟩
      else .error "a parameter that is a proof has to be `#:erased`"
  | _ => .error s!"this is not a type: {shown T}"
termination_by structural n

/-- A function without a type to compare with -/
def inferLams (M : Module) (n : Nat) (p : Place) (Γ : Ctx) (context : Ok M (.context Γ)) (t : Term) : Result ((T : Term) × { U : Uses // Ok M (.lams p Γ t T U) }) :=
  match n with
  | 0 => .error "the limit is reached"
  | n + 1 =>
  match t with
  | .bind (.lam π) A t => do
    let a ← sortOf M n Γ context A
    let ⟨_, U, ok⟩ ← inferLams M n p _ (.contextNew (e := ⟨π, A, none, false, false⟩) context a.2 rfl) t
    if allowed : π.allows (U 0) = true then return ⟨_, _, .lamsLam ok allowed⟩ else .error "a parameter is used too often"
  | .node (.body ε) t (.atom .done) => do
    let r ← infer M n p Γ context t
    if fits : r.mode.fits ε = true then return ⟨ret ε r.ty, _, .lamsBody r.ok fits⟩ else .error "the body of a total function has to be total"
  | _ => .error "this is no function"
termination_by structural n

def checkLams (M : Module) (n : Nat) (p : Place) (Γ : Ctx) (context : Ok M (.context Γ)) (t T : Term) : Result { U : Uses // Ok M (.lams p Γ t T U) } :=
  match n with
  | 0 => .error "the limit is reached"
  | n + 1 =>
  match t, T with
  | .bind (.lam π) A t, .bind (.pi ρ) B T => do
    if same : ρ = π ∧ B = A then
      let a ← sortOf M n Γ context A
      let ⟨U, ok⟩ ← checkLams M n p _ (.contextNew (e := ⟨π, A, none, false, false⟩) context a.2 rfl) t T
      if allowed : π.allows (U 0) = true then return ⟨U.outside, by obtain ⟨rfl, rfl⟩ := same; exact Ok.lamsLam ok allowed⟩ else .error "a parameter is used too often"
    else .error "a parameter has another type or count than expected"
  | .node (.body δ) t (.atom .done), .node (.ret ε) B (.atom .done) => do
    let r ← check M n p Γ context t B (← sortOf M n Γ context B)
    if fits : r.mode.fits ε = true ∧ δ = ε then return ⟨r.uses, by obtain ⟨fits, rfl⟩ := fits; exact Ok.lamsBody r.ok fits⟩
    else .error "the body of a total function has to be total"
  | .node (.body .total) t (.atom .done), .node .all B (.atom .done) => do
    match ← check M n p Γ context t B (← sortOf M n Γ context B) with
    | ⟨.total, _, ok⟩ => return ⟨_, .lamsProof ok⟩
    | _ => .error "a proof has to be total"
  | _, _ => .error "wrong number of parameters"
termination_by structural n

def args (M : Module) (n : Nat) (p : Place) (Γ : Ctx) (context : Ok M (.context Γ)) (as T : Term) :
    Result ((B : Term) × (ε : Mode) × { U : Uses // Ok M (.args p Γ as T B ε U) }) :=
  match n with
  | 0 => .error "the limit is reached"
  | n + 1 =>
  match as, T with
  | .atom .done, .node (.ret ε) B (.atom .done) => return ⟨B, ε, _, .argsDone⟩
  | .atom .done, .node .all B (.atom .done) => return ⟨B, _, _, .argsProof⟩
  | .node (.arg π) a as, .bind (.pi ρ) A T => do
    if same : ρ = π then
      let s ← sortOf M n Γ context A
      if erased : π = .erased then
        let a' ← (← check M n .erased Γ context a A s).erased
        let ⟨B, ε, V, rest⟩ ← args M n p Γ context as (T.inst a)
        return ⟨B, ε, V, by subst same; subst erased; exact Ok.argsErased a'.down rest⟩
      else
        match ← check M n p Γ context a A s with
        | ⟨.total, U, ok⟩ =>
          let ⟨B, ε, V, rest⟩ ← args M n p Γ context as (T.inst a)
          return ⟨B, ε, (U.times π).plus V, by subst same; exact Ok.argsTotal erased ok rest⟩
        | ⟨.prog, U, ok⟩ =>
          if closed : (T.inst hole).shift 1 = T then
            let ⟨B, _, V, rest⟩ ← args M n p Γ context as (T.inst hole)
            return ⟨B, .prog, (U.times π).plus V, by subst same; have made := Ok.argsProg (π := ρ) erased ok rest; rwa [closed] at made⟩
          else .error "a type mentions this argument, so it has to be total"
    else .error "an argument is marked with another count than its parameter"
  | .atom .done, _ => .error "too few arguments"
  | _, _ => .error "too many arguments"
termination_by structural n

/-- The arms of a `match` -/
def cases (M : Module) (n : Nat) (p : Place) (Γ : Ctx) (context : Ok M (.context Γ)) (d : Nat) (ps : Term) (v : Option Term) (c : Nat) (cs : List Ctor) (arms B : Term) (ε : Mode) :
    Result { U : Uses // Ok M (.cases p Γ d ps v c cs arms B ε U) } :=
  match n with
  | 0 => .error "the limit is reached"
  | n + 1 =>
  match cs, arms with
  | [], .atom .done => return ⟨_, .casesDone⟩
  | C :: cs, .node .case arm rest => do
    match applied : ps.applyType C.ty with
    | none => .error "wrong type arguments"
    | some T =>
      let expected := armType ε T v B (app (atom (.ctor d c C.cells)) ps)
      let s ← tele M n Γ context expected
      let a ← checkLams M n p Γ context arm expected
      let r ← cases M n p Γ context d ps v (c + 1) cs rest B ε
      return ⟨_, .casesCase applied s.2 a.2 r.2⟩
  | _, _ => .error "a `match` needs one arm for each constructor"
termination_by structural n
end

end Typekernel.Core.Checker
