import Typekernel.Model

/-!
# How the kernel compares

The rules say when two terms are equal, but not how to find out. `compare` is a function that does. It takes a limit, and may give up. It works in
two stages:

1. `quick` evaluates and compares the forms, and does not look at types. Almost all comparisons end here.
2. If that fails, `compare` looks at the type. It compares functions by a call with new variables, and structs field by field.

A `true` can be trusted (`equalAt_right` in `CompareRight.lean`). A `false` only means that no equality was found.

The limit is on the depth, which is enough for the proof. The Rust kernel must also limit the total number of steps and remember pairs that it compared:
without that, two different terms can take a time that doubles with each level.
-/

namespace Typekernel.Core

open Term

/-! ## Evaluation -/

/-- A call of a function that is written out, with all arguments at once. -/
def enter (ε : Mode) : Term → Term → Option Term
  | .bind (.lam π) _ t, .node (.arg ρ) a as => if π = ρ then enter ε (t.inst a) as else none
  | .node (.body δ) t (.atom .done), .atom .done => if δ = ε then some t else none
  | _, _ => none
termination_by structural _ as => as

/-- The result of a primitive that types can evaluate, for values. -/
def compute : Prim → Term → Option Term
  | .add, .node (.arg .many) (.atom (.lit (.int m))) (.node (.arg .many) (.atom (.lit (.int n))) (.atom .done)) => some (lit (.int (m + n)))
  | .less, .node (.arg .many) (.atom (.lit (.int m))) (.node (.arg .many) (.atom (.lit (.int n))) (.atom .done)) => some (lit (.bool (decide (m < n))))
  | .same kind, .node (.arg .many) (.atom (.lit (.other i m))) (.node (.arg .many) (.atom (.lit (.other j n))) (.atom .done)) =>
    if i = kind ∧ j = kind then some (lit (.bool (decide (m = n)))) else none
  | .stringLength, .node (.arg .many) (.atom (.lit (.string t))) (.atom .done) => some (lit (.int t.length))
  | f, .node (.arg .many) v (.atom .done) => v.shape.bind fun s => (s.test f).map fun b => lit (.bool b)
  | f, .node (.arg .erased) _ (.node (.arg .many) v (.atom .done)) => v.shape.bind fun s => (s.typedTest f).map fun b => lit (.bool b)
  | _, _ => none

def mapArgs (e : Term → Term) : Term → Term
  | .node (.arg π) a rest => arg π (e a) (mapArgs e rest)
  | t => t

def isArgs : Term → Bool
  | .atom .done => true
  | .node (.arg _) _ rest => isArgs rest
  | _ => false

/-- An `if` or a `match` that waits for a value. -/
def waits : Term → Bool
  | .node .ite _ _ | .node (.mat _) _ _ => true
  | _ => false

/-- A call of something that is not a written-out function. A function that calls itself is entered only if it does not get stuck at once. -/
def evalCall (e : Term → Term) (f as : Term) : Term :=
  match f with
  | .atom (.prim p) => (compute p (mapArgs e as)).getD (app f as)
  | .atom (.isData d) =>
    match mapArgs e as with
    | .node (.arg .many) v (.atom .done) => (v.shape.map fun s => lit (.bool (s.isData d))).getD (app f as)
    | _ => app f as
  | .node (.fix n) F (.atom .done) =>
    if isArgs as then
      let r := e (app F (snoc .many (again n F) as))
      if waits r then app f as else r
    else app f as
  | .node (.again n) F (.atom .done) => if isArgs as then e (app (fix n F) (as.takeArgs n)) else app f as
  | _ => app f as

def evalCase (e : Term → Term) (n : Nat) (v arms : Term) : Term :=
  match v with
  | .node (.app .total) (.atom (.ctor _ c _)) as =>
    match arms.nthCase c with
    | some arm => if isArgs as then e (app arm (snoc .erased (proof (atom .refl)) (as.dropArgs n))) else mat n v arms
    | none => mat n v arms
  | _ => mat n v arms

def evalField (e : Term → Term) (i : Nat) (v : Term) : Term :=
  match v with
  | .node (.app .total) (.atom (.ctor _ _ cells)) as =>
    match as.nthArg i, cells[i]? with
    | some a, some false => e a
    | _, _ => field i v
  | _ => field i v

/-- Evaluates until the form of the result is known. If `deep` is false, it only unfolds definitions and enters functions. These steps keep the types
of all arguments, which the second stage needs. -/
def eval (deep : Bool) : Nat → Ctx → Term → Term
  | 0, _, t => t
  | n + 1, Γ, t =>
    match t with
    | .var i =>
      match Γ[i]? with
      | some ⟨_, _, some v, _, _⟩ => eval deep n Γ (v.shift (i + 1))
      | _ => t
    | .node (.app .total) f as =>
      let f := eval deep n Γ f
      match enter .total f as with
      | some r => eval deep n Γ r
      | none => if deep then evalCall (eval deep n Γ) f as else app f as
    | .node (.letIn π .total) v (.bind (.letVar ρ false) _ u) => if deep && π = ρ then eval deep n Γ (u.inst v) else t
    | .node .ite v (.node .branches (.bind .branch P a) (.bind .branch Q b)) =>
      if deep then
        let v := eval deep n Γ v
        match v.shape with
        | some s => if s.truthy then eval deep n Γ (a.inst (proof (atom .refl))) else eval deep n Γ (b.inst (proof (atom .refl)))
        | none => ite v P a Q b
      else t
    | .node (.mat k) v arms => if deep then evalCase (eval deep n Γ) k (eval deep n Γ v) arms else t
    | .node (.field i) v (.atom .done) => if deep then evalField (eval deep n Γ) i (eval deep n Γ v) else t
    | .node .up _ v => if deep then eval deep n Γ v else t
    | .node .down _ (.node .evidence x _) => if deep then eval deep n Γ x else t
    | t => t

/-! ## The first stage -/

/-- A new variable. -/
abbrev plain (π : Count) (A : Term) : Entry := ⟨π, A, none, false, false⟩

/-- Compares the parts of two terms with `q`. All proofs are equal. -/
def sameParts (q : Ctx → Term → Term → Bool) (Γ : Ctx) : Term → Term → Bool
  | .node .proof _ (.atom .done), .node .proof _ (.atom .done) => true
  | .node g a b, .node h a' b' => decide (g = h) && q Γ a a' && q Γ b b'
  | .bind g a b, .bind h a' b' => decide (g = h) && q Γ a a' && q (plain .erased a :: Γ) b b'
  | _, _ => false

def quick : Nat → Ctx → Term → Term → Bool
  | 0, _, a, b => decide (a = b)
  | n + 1, Γ, a, b =>
    decide (a = b) || sameParts (quick n) Γ a b ||
      let a' := eval true n Γ a
      let b' := eval true n Γ b
      (decide (a' ≠ a) || decide (b' ≠ b)) && (decide (a' = b') || sameParts (quick n) Γ a' b')

/-! ## The second stage -/

/-- The type of a constant. The proof of `a = a` has none, since it does not say what `a` is. -/
def atomType (M : Module) : Atom → Option Term
  | .lit l => some l.ty
  | .prim f => some f.ty
  | .base _ => some type0
  | .sort s => some (sort (.type (s.number + 1)))
  | .false => some (sort (.prop 0))
  | .isData d => (M.data d).map fun _ => pi .many (base .any) (ret .total (base .bool))
  | .data d => (M.data d).map (·.ty)
  | .ctor d c cells => (M.data d).bind fun D => D.ctors[c]?.bind fun C => if C.cells = cells then some C.ty else none
  | _ => none

/-- The type of field `j + k` of `v`, where `T` is the type of the constructor from field `j` on. -/
def fieldAt (v : Term) : (k j : Nat) → Term → Option Term
  | 0, _, .bind (.pi _) A _ => some A
  | k + 1, j, .bind (.pi _) _ T => fieldAt v k (j + 1) (T.inst (field j v))
  | _, _, _ => none

/-- The type that is written on a term. -/
def written : Term → Option Term
  | .node .up B _ | .node .down B (.node .evidence _ _) => some B
  | _ => none

/-- A statement whose proofs need no comparison. -/
def isStatement : Term → Bool
  | .atom .false | .node .eq _ (.node .sides _ _) | .node .part (.node .sides _ _) (.node .sides _ _) => true
  | _ => false

def isMade : Term → Bool
  | .node (.app .total) (.atom (.ctor _ _ _)) _ => true
  | _ => false

/-- The body of a program for these arguments, or the call. -/
def callProgram (f as : Term) : Term := (enter .prog f as).getD (node (.app .prog) f as)

/-- What `compare` can be asked. -/
inductive Ask where
  /-- Are `a` and `b` equal at the type `A`? -/
  | same (Γ : Ctx) (a b A : Term)
  /-- Are the calls of `a` and `b` with `as` equal, where `T` is the type that is left after `as`? -/
  | calls (Γ : Ctx) (a b as T : Term)
  /-- Do the structs `a` and `b` have equal fields from field `i` on, where `T` is the rest of the type of the constructor? -/
  | fields (Γ : Ctx) (a b : Term) (i : Nat) (T : Term)
  /-- Are `A` and `B` the same type? -/
  | types (Γ : Ctx) (A B : Term)
  | teles (Γ : Ctx) (T S : Term)
  /-- Are `a` and `b`, which cannot be evaluated further, equal? The answer is their type. -/
  | heads (Γ : Ctx) (a b : Term)
  /-- Are these arguments for a function of type `T` equal? The answer is the type of the call. -/
  | args (Γ : Ctx) (as bs T : Term)

/-- The answer is nothing if no equality was found. For a question without a type as its answer, it is `done`. -/
def compare (M : Module) : Nat → Ask → Option Term
  | 0, _ => none
  | n + 1, ask =>
    let holds (ask : Ask) : Bool := (compare M n ask).isSome
    let when (b : Bool) : Option Term := if b then some done else none
    match ask with
    | .same Γ a b A =>
      let A' := eval true n Γ A
      when (quick n Γ a b || isStatement A' ||
        match A' with
        | .atom (.sort _) => holds (.types Γ a b)
        | _ =>
          if A'.ending.isSome then holds (.calls Γ a b done A')
          -- First with the names of functions, and then with their definitions.
          else holds (.heads Γ a b) || (let a' := eval false n Γ a; let b' := eval false n Γ b
              (decide (a' ≠ a) || decide (b' ≠ b)) && holds (.heads Γ a' b')) ||
            match A' with
            | .node (.app .total) (.atom (.data d)) ps =>
              match M.data d with
              | some D =>
                match D.ctors, D.ctors.head?.bind fun C => ps.applyType C.ty with
                | [C], some T => D.frozen && (isMade (eval true n Γ a) || isMade (eval true n Γ b) || decide (C.ty.pis = ps.argCount)) &&
                    holds (.fields Γ a b ps.argCount T)
                | _, _ => false
              | none => false
            | _ => false)
    | .calls Γ a b as T =>
      match T with
      | .bind (.pi π) A T => compare M n (.calls (plain π A :: Γ) (a.shift 1) (b.shift 1) (snoc π (var 0) (as.shift 1)) T)
      | .node (.ret .prog) _ _ => when (quick n Γ (callProgram a as) (callProgram b as))
      | .node (.ret .total) B _ | .node .all B _ => compare M n (.same Γ (app a as) (app b as) B)
      | _ => none
    | .fields Γ a b i T =>
      match T with
      | .bind (.pi _) A T => when (holds (.same Γ (field i a) (field i b) A) && holds (.fields Γ a b (i + 1) (T.inst (field i a))))
      | .node (.ret _) _ _ => some done
      | _ => none
    | .types Γ A B =>
      let A' := eval false n Γ A
      let B' := eval false n Γ B
      when (quick n Γ A B || (A'.ending.isSome && B'.ending.isSome && holds (.teles Γ A' B')) ||
        match A', B' with
        | .node .nullable A _, .node .nullable B _ | .node .boxOf A _, .node .boxOf B _ => holds (.types Γ A B)
        | .node .resumption R A, .node .resumption S B => holds (.types Γ R S) && holds (.types Γ A B)
        | .node .effect Q F, .node .effect R G => holds (.types Γ Q R) && holds (.same Γ F G (pi .many Q (ret .total type0)))
        | .node .eq A (.node .sides a b), .node .eq B (.node .sides c d) => holds (.types Γ A B) && holds (.same Γ a c A) && holds (.same Γ b d A)
        | .bind .such A t, .bind .such B u => holds (.types Γ A B) && holds (.same (plain .many A :: Γ) t u (base .bool))
        | A, B =>
          match compare M n (.heads Γ A B) with
          | some S => match eval true n Γ S with
            | .atom (.sort _) => true
            | _ => false
          | none => false)
    | .teles Γ T S =>
      match T, S with
      | .bind (.pi π) A T, .bind (.pi ρ) B S => when (decide (π = ρ) && holds (.types Γ A B) && holds (.teles (plain π A :: Γ) T S))
      | .node (.ret ε) A _, .node (.ret δ) B _ => when (decide (ε = δ) && holds (.types Γ A B))
      | .node .all A _, .node .all B _ => compare M n (.types Γ A B)
      | _, _ => none
    | .heads Γ a b =>
      match a, b with
      | .var i, .var j => if i = j then Γ[i]?.map fun e => e.ty.shift (i + 1) else none
      | .atom a, .atom b => if a = b then atomType M a else none
      | .node (.app .total) f as, .node (.app .total) g bs =>
        (compare M n (.heads Γ f g)).bind fun T => compare M n (.args Γ as bs (eval true n Γ T))
      | .node (.field i) v (.atom .done), .node (.field j) w (.atom .done) =>
        if i = j then
          (compare M n (.heads Γ (eval false n Γ v) (eval false n Γ w))).bind fun S =>
            match eval true n Γ S with
            | .node (.app .total) (.atom (.data d)) ps =>
              match M.data d with
              | some D =>
                match D.ctors, D.ctors.head?.bind fun C => ps.applyType C.ty with
                | [_], some T => if D.frozen && decide (ps.argCount ≤ i) then fieldAt v (i - ps.argCount) ps.argCount T else none
                | _, _ => none
              | none => none
            | _ => none
        else none
      | a, b => (written a).bind fun A => (written b).bind fun B => if quick n Γ a b && quick n Γ A B then some A else none
    | .args Γ as bs T =>
      match as, bs, T with
      | .node (.arg π) a as, .node (.arg ρ) b bs, .bind (.pi μ) A T =>
        if decide (π = μ) && decide (ρ = μ) && holds (.same Γ a b A) then compare M n (.args Γ as bs (T.inst a)) else none
      | .atom .done, .atom .done, .node (.ret .total) B _ | .atom .done, .atom .done, .node .all B _ => some B
      | _, _, _ => none

/-- Whether `a` and `b` are found equal at the type `A`, with the limit `n`. -/
def equalAt (M : Module) (n : Nat) (Γ : Ctx) (a b A : Term) : Bool := (compare M n (.same Γ a b A)).isSome

end Typekernel.Core
