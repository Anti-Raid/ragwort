import Typekernel.Examples

/-!
# Constructors for untyped code

Untyped code must not get the raw constructor of a `struct:` or the type that `make-typed-table` takes: it could build a value with wrong fields
(`forged` in `Examples.lean`). A typed module exports a constructor that checks each field instead:

```text
(define: (new-user [name Any] [age Any]) Any
  (User (assert-type name String) (assert-type age Int)))
```

This is an ordinary program, so it needs no rule of its own. `constructors_never_wrong` says that no untyped code goes wrong with such constructors. It
also says what the runtime has to do if `make-typed-table` itself shall accept the type of a `struct:`: check all fields first, as `FieldCheck` does.

No test can tell whether a function returns an `Int` for each `Int`, so functions are checked at each call. A struct that untyped code may see stores a field
of the type `(-> (Int) Int)` as a `(-> (Any) Any)`. Typed code reads it through `toTyped`, which checks each result, and stores a typed function through
`toStored`, which checks each argument. Untyped code may then put any function into the field, and may call what it finds there.

This is only for `->`. A field with a total function (`=>`) stays closed to untyped code: no check at run time can show that a function always returns.
-/

namespace Typekernel.Core

open Term

/-- How a value of the type `Any` is checked at run time. -/
inductive FieldCheck where
  /-- A type without parts, such as `Int` or `String`. For `Any`, the check always succeeds. -/
  | base (b : Base)
  /-- The test `S?`. `ps` are the parameters of `S`, which are all `Any`. -/
  | data (d : Nat) (ps : Term)
  /-- The value is `#nil`, or passes the check `c`. -/
  | nullable (c : FieldCheck)
  /-- A function with `n` parameters, whose arguments and results are `Any`. The check never fails. A call fails if the value cannot be called like this. -/
  | callable (n : Nat)

/-- The type of a value that passed. -/
def FieldCheck.type : FieldCheck → Term
  | base b => Term.base b
  | data d ps => dataType d ps
  | nullable c => Term.nullable c.type
  | callable n => anyFn n

/-- Raises an error. The program may stand where a value of the type `A` is needed. -/
abbrev refuse (A : Term) : Term := up A (callProg (prim .raise) (one (toAny (lit (.string "wrong type")))))

/-- The last `n` variables as arguments. -/
def ownArgs : Nat → Codes
  | 0 => .nil
  | n + 1 => .cons (.var n) (ownArgs n)

/-- The value of the variable `i` if it passes, and otherwise an error. -/
def FieldCheck.run : FieldCheck → Nat → Term
  | base b, i => check b (var i)
  | data d ps, i =>
    let test := app (atom (.isData d)) (one (var i))
    ite test (eq (Term.base .bool) test yes) (down (dataType d ps) (var (i + 1)) (var 0)) (eq (Term.base .bool) test no) (refuse (dataType d ps))
  | nullable c, i =>
    let test := app (prim (.is .nil)) (one (var i))
    ite test (eq (Term.base .bool) test yes) (up (Term.nullable c.type) (lit .nil)) (eq (Term.base .bool) test no) (up (Term.nullable c.type) (c.run (i + 1)))
  | callable n, i => lams n ((Code.call (.var n) (ownArgs n)).embed (liftBy n fun _ => i))

/-- `c` tests for a type that exists in `M`. -/
def FieldCheck.Known (M : Module) : FieldCheck → Prop
  | base _ => True
  | data d ps => (∃ D, M.data d = some D ∧ D.safe = true ∧ anyArgs D.ty D.covariant D.exact = some ps) ∧ ∀ Γ, Ok M (.term .erased Γ (dataType d ps) type0 .total Uses.none)
  | nullable c => c.Known M
  | callable _ => True

/-- A function type with these parameters and the result `R`. For a constructor, `ε` is `prog` if the struct has mutable fields. -/
def fieldsType (ε : Mode) (R : Term) : List FieldCheck → Term
  | [] => ret ε R
  | c :: cs => pi .many c.type (fieldsType ε R cs)

/-- The checked arguments. The last one is variable 0. -/
def checkedArgs : List FieldCheck → Term
  | [] => done
  | c :: cs => arg .many (c.run cs.length) (checkedArgs cs)

def makeMode (ε : Mode) : List FieldCheck → Mode
  | [] => ε
  | _ :: _ => .prog

/-- **The constructor number `c` of the type `d`, with a check for each field.** -/
def checkedConstructor (ε : Mode) (d c : Nat) (cells : List Bool) (cs : List FieldCheck) : Term :=
  lams cs.length (toAny (node (.app (makeMode ε cs)) (atom (.ctor d c cells)) (checkedArgs cs)))

/-- A function with parameters of the types that `cs` checks. -/
def typedLams : List FieldCheck → Term → Term
  | [], t => body .prog t
  | c :: cs, t => lam .many c.type (typedLams cs t)

/-- The parameters of such a function as arguments of the type `Any`. -/
def passedArgs : List FieldCheck → Term
  | [] => done
  | _ :: cs => arg .many (toAny (var cs.length)) (passedArgs cs)

/-- **An untyped function as a typed one**: the variable `i`, a `(-> (Any ...) Any)`, with the parameters `cs`. Each call checks the result with `result`. -/
def toTyped (i : Nat) (cs : List FieldCheck) (result : FieldCheck) : Term :=
  typedLams cs (letRun .many false any (callProg (var (i + cs.length)) (passedArgs cs)) (result.run 0))

/-- **A typed function for untyped code**: the variable `i`, whose parameters have the types of `cs`. Each call checks the arguments. -/
def toStored (i : Nat) (cs : List FieldCheck) : Term := lams cs.length (toAny (callProg (var (i + cs.length)) (checkedArgs cs)))

/-! ## The rules accept it -/

section
variable {M : Module}

theorem anyArgs_closed {K : Term} : ∀ {covariant exact : List Bool} {ps : Term}, anyArgs K covariant exact = some ps → ∀ ξ : Nat → Nat, ps.rename ξ = ps := by
  induction K with
  | bind g A T _ ih =>
    intro covariant exact ps h ξ
    unfold anyArgs at h
    split at h
    · rename_i e
      cases e
      split at h
      · obtain ⟨qs, hq, rfl⟩ := Option.map_eq_some_iff.mp h
        exact congrArg (arg .erased (base .any)) (ih hq ξ)
      · cases h
    · rename_i e; cases e
    · cases h
  | node g a b _ _ =>
    intro covariant exact ps h ξ
    unfold anyArgs at h
    split at h
    · rename_i e; cases e
    · cases h; rfl
    · cases h
  | _ => intro covariant exact ps h; cases h

theorem anyFn_rename (n : Nat) : ∀ ξ : Nat → Nat, (anyFn n).rename ξ = anyFn n := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih => exact fun ξ => congrArg (pi .many any) (ih _)

theorem FieldCheck.type_closed {c : FieldCheck} (h : c.Known M) : ∀ ξ : Nat → Nat, c.type.rename ξ = c.type := by
  induction c with
  | base => exact fun _ => rfl
  | data d ps => obtain ⟨⟨D, _, _, hp⟩, _⟩ := h; exact fun ξ => congrArg (dataType d) (anyArgs_closed hp ξ)
  | nullable c ih => exact fun ξ => congrArg Term.nullable (ih h ξ)
  | callable n => exact anyFn_rename n

theorem FieldCheck.type_ok {c : FieldCheck} (h : c.Known M) : ∀ Γ, Ok M (.term .erased Γ c.type type0 .total Uses.none) := by
  induction c with
  | base => exact fun _ => .base
  | data => exact h.2
  | nullable _ ih => exact fun Γ => .nullable (l := 0) (ih h Γ)
  | callable n => exact fun Γ => .tele (anyFn_type n Γ)

/-- Each value that passed may enter `Any` again. -/
theorem FieldCheck.type_safe {c : FieldCheck} (h : c.Known M) : ∀ Γ, Ok M (.sub Γ c.type any) := by
  intro Γ
  refine .subAny (c.type_ok h Γ) ?_
  induction c with
  | base => exact .safeBase
  | nullable _ ih => exact .safeNullable (ih h)
  | callable n => exact anyFn_safe n Γ
  | data d ps =>
    obtain ⟨⟨D, hD, safe, hp⟩, _⟩ := h
    refine .safeData hD safe ?_
    -- All parameters are `Any`.
    have all {K : Term} : ∀ {covariant exact : List Bool} {ps : Term}, anyArgs K covariant exact = some ps → Ok M (.safeArgs Γ exact ps) := by
      induction K with
      | bind g A T _ ih =>
        intro covariant exact ps h
        unfold anyArgs at h
        split at h
        · rename_i e
          cases e
          split at h
          · obtain ⟨qs, hq, rfl⟩ := Option.map_eq_some_iff.mp h
            exact .safeArgsArg .safeBase (fun _ => .refl) (ih hq)
          · cases h
        · rename_i e; cases e
        · cases h
      | node g a b _ _ =>
        intro covariant exact ps h
        unfold anyArgs at h
        split at h
        · rename_i e; cases e
        · cases h; exact .safeArgsDone
        · cases h
      | _ => intro covariant exact ps h; cases h
    exact all hp

theorem fieldsType_closed (ε : Mode) {R : Term} (hR : ∀ ξ : Nat → Nat, R.rename ξ = R) {cs : List FieldCheck} (h : ∀ c ∈ cs, c.Known M) :
    ∀ ξ : Nat → Nat, (fieldsType ε R cs).rename ξ = fieldsType ε R cs := by
  induction cs with
  | nil => intro ξ; show ret ε (R.rename ξ) = _; rw [hR]; rfl
  | cons c cs ih =>
    intro ξ
    show pi .many (c.type.rename ξ) ((fieldsType ε R cs).rename _) = _
    rw [c.type_closed (h c (.head _)), ih fun c hc => h c (.tail _ hc)]
    rfl

theorem refuse_ok {Γ : Ctx} {A : Term} (hA : Ok M (.term .erased Γ A type0 .total Uses.none)) :
    ∃ U, Ok M (.term .runtime Γ (refuse A) A .prog U) ∧ ∀ j, U j = .erased := by
  have text := Ok.up (M := M) (p := .runtime) (Γ := Γ) (.lit (l := .string "wrong type")) (.subAny .base .safeBase) (s := .type 0) .base
  have raised := Ok.app (M := M) (p := .runtime) (Γ := Γ) (f := prim .raise) (B := Term.base .never) .prim
    (.argsTotal (π := .many) (by decide) text .argsDone) (.runsProg (l := 0) .base)
  exact ⟨_, .up raised .subNever (s := .type 0) hA, fun j => by simp [Uses.plus, Uses.times, Uses.none, Count.plus, Count.times]⟩

theorem anyFn_closed (n : Nat) : (anyFn n).Closed := by
  have free : ∀ i, ¬ Free i (anyFn n) := by
    induction n with
    | zero => intro i h; simp [anyFn, Free] at h
    | succ n ih => intro i h; simp [anyFn, Free, ih] at h
  exact free

/-- A check gives a value of its type, and uses only the variable that it checks. -/
theorem FieldCheck.run_ok {c : FieldCheck} (h : c.Known M) : ∀ {Γ : Ctx} {i : Nat}, Γ[i]? = some ⟨.many, any, none, false, false⟩ →
    ∃ U, Ok M (.term .runtime Γ (c.run i) c.type .prog U) ∧ ∀ j, j ≠ i → U j = .erased := by
  have only {i j : Nat} (h : j ≠ i) : Uses.one i j = .erased := by simp [Uses.one, h]
  induction c with
  | base b =>
    intro Γ i hi
    exact ⟨_, .assert (.var (p := .runtime) hi rfl) (.subEqual .refl), fun j hj => only hj⟩
  | data d ps =>
    obtain ⟨⟨D, hD, _, hp⟩, hA⟩ := h
    intro Γ i hi
    have closed : (dataType d ps).shift 1 = dataType d ps := congrArg (dataType d) (anyArgs_closed hp _)
    have test := Ok.app (M := M) (p := .runtime) (Γ := Γ) (B := Term.base .bool) (.isData (d := d) hD)
      (.argsTotal (π := .many) (by decide) (.var (i := i) hi rfl) .argsDone) (.runsTotal (s := .type 0) .base)
    have good := Ok.downData (M := M) (p := .runtime) (x := var (i + 1)) (q := var 0)
      (Γ := ⟨.erased, eq (Term.base .bool) (app (atom (.isData d)) (one (var i))) yes, none, false, false⟩ :: Γ) hD hp (.var (i := i + 1) (e := ⟨.many, any, none, false, false⟩) hi rfl)
      (var_checked (i := 0) (e := ⟨.erased, eq (Term.base .bool) (app (atom (.isData d)) (one (var i))) yes, none, false, false⟩) rfl rfl rfl) (.runsProg (l := 0) (hA _))
    obtain ⟨_, bad, unused⟩ := refuse_ok (M := M) (Γ := ⟨.erased, eq (Term.base .bool) (app (atom (.isData d)) (one (var i))) no, none, false, false⟩ :: Γ) (hA _)
    have all := Ok.iteTotal (B := dataType d ps) test rfl rfl (by rw [closed]; exact good) rfl (by rw [closed]; exact bad) (unused 0) (.runsProg (l := 0) (hA _))
    refine ⟨_, all, fun j hj => ?_⟩
    have := only hj
    have next : Uses.one (i + 1) (j + 1) = .erased := only (by omega)
    simp [Uses.plus, Uses.times, Uses.larger, Uses.outside, Uses.none, Place.use, Count.plus, Count.times, Count.larger, this, next, unused]
  | nullable c ih =>
    intro Γ i hi
    have hA := c.type_ok h
    have closed : (Term.nullable c.type).shift 1 = Term.nullable c.type := congrArg Term.nullable (c.type_closed h _)
    have test := Ok.app (M := M) (p := .runtime) (Γ := Γ) (f := prim (.is .nil)) (B := Term.base .bool) .prim
      (.argsTotal (π := .many) (by decide) (.var (i := i) hi rfl) .argsDone) (.runsTotal (s := .type 0) .base)
    have type (Γ : Ctx) : Ok M (.term .erased Γ (Term.nullable c.type) type0 .total Uses.none) := .nullable (l := 0) (hA Γ)
    have isNil := Ok.up (M := M) (p := .runtime) (Γ := ⟨.erased, eq (Term.base .bool) (app (prim (.is .nil)) (one (var i))) yes, none, false, false⟩ :: Γ)
      (.lit (l := .nil)) (.subNil (A := c.type)) (type _)
    obtain ⟨V, inner, less⟩ := ih h (Γ := ⟨.erased, eq (Term.base .bool) (app (prim (.is .nil)) (one (var i))) no, none, false, false⟩ :: Γ) (i := i + 1) hi
    have other := Ok.up inner .subSome (type _)
    have all := Ok.iteTotal (B := Term.nullable c.type) test rfl rfl (by rw [closed]; exact .asProg isNil (.runsProg (l := 0) (type _))) rfl
      (by rw [closed]; exact other) (less 0 (by omega)) (.runsProg (l := 0) (type _))
    refine ⟨_, all, fun j hj => ?_⟩
    have := only hj
    have next := less (j + 1) (by omega)
    simp [Uses.plus, Uses.times, Uses.larger, Uses.outside, Uses.none, Place.use, Count.plus, Count.times, Count.larger, this, next]
  | callable n =>
    intro Γ i hi
    have seen : Visible M Γ (fun _ => i) [.plain] := fun j kind hj => by
      cases j with
      | zero => cases hj; exact ⟨_, hi, .any, fun h => (by cases h), fun h => by cases h⟩
      | succ j => simp at hj
    have allNamed : ∀ k, k ≤ n → (ownArgs k).Scoped M (List.replicate n .plain ++ [.plain]) := by
      intro k
      induction k with
      | zero => exact fun _ => trivial
      | succ k ih => exact fun hk => ⟨by simp [Code.Scoped]; omega, ih (by omega)⟩
    obtain ⟨_, called⟩ := embed_ok (.call (.var n) (ownArgs n)) (seen.params n) ⟨by simp [Code.Scoped], allNamed n (Nat.le_refl n)⟩
    obtain ⟨_, all⟩ := lams_ok n called
    have fn := Ok.lam (anyFn_type n Γ) all
    refine ⟨_, .asProg fn (.runsProg (l := 0) (.tele (anyFn_type n Γ))), fun j hj => ?_⟩
    exact (counted_of_ok fn rfl j).trans (uses_lams n (fun _ e => hj e.symm) fun avoids => embed_avoids _ avoids)

/-- What a module has to know about a constructor to export it with checks: its fields have checks, and values of its type may enter `Any`. -/
structure Buildable (M : Module) (ε : Mode) (d c : Nat) (cells : List Bool) (cs : List FieldCheck) : Prop where
  ctor : ∃ D C, M.data d = some D ∧ D.ctors[c]? = some C ∧ C.cells = cells ∧ C.ty = fieldsType ε (dataType d done) cs ∧ D.safe = true
  type : ∀ Γ, Ok M (.term .erased Γ (dataType d done) type0 .total Uses.none)
  checks : ∀ x ∈ cs, x.Known M

theorem checkedArgs_ok {ε : Mode} {R : Term} (hR : ∀ ξ : Nat → Nat, R.rename ξ = R) {cs : List FieldCheck} (h : ∀ c ∈ cs, c.Known M) : ∀ {Γ : Ctx},
    (∀ i, i < cs.length → Γ[i]? = some ⟨.many, any, none, false, false⟩) →
    ∃ U, Ok M (.args .runtime Γ (checkedArgs cs) (fieldsType ε R cs) R (makeMode ε cs) U) := by
  induction cs with
  | nil => exact fun _ => ⟨_, .argsDone⟩
  | cons c cs ih =>
    intro Γ hΓ
    have rest := fun x hx => h x (.tail _ hx)
    obtain ⟨V, hargs⟩ := ih rest (Γ := Γ) fun i hi => hΓ i (Nat.lt_succ_of_lt hi)
    obtain ⟨U, hc, _⟩ := c.run_ok (h c (.head _)) (hΓ cs.length (Nat.lt_succ_self _))
    have all := Ok.argsProg (π := .many) (by decide) hc hargs
    rw [show (fieldsType ε R cs).shift 1 = fieldsType ε R cs from fieldsType_closed ε hR rest _] at all
    exact ⟨_, all⟩

/-- **The checked constructor is an accepted definition**, with the type `(-> (Any ...) Any)`. -/
theorem checkedConstructor_ok {ε : Mode} {d c : Nat} {cells : List Bool} {cs : List FieldCheck} (h : Buildable M ε d c cells cs) (Γ : Ctx) :
    ∃ U, Ok M (.term .runtime Γ (checkedConstructor ε d c cells cs) (anyFn cs.length) .total U) := by
  obtain ⟨D, C, hD, hC, rfl, ty, safe⟩ := h.ctor
  obtain ⟨V, hargs⟩ := checkedArgs_ok (ε := ε) (R := dataType d done) (fun _ => rfl) h.checks (Γ := List.replicate cs.length ⟨.many, any, none, false, false⟩ ++ Γ) fun i hi => by
    rw [List.getElem?_append_left (by simpa using hi)]
    simp [hi]
  have hf := Ok.ctor (M := M) (p := .runtime) (Γ := List.replicate cs.length ⟨.many, any, none, false, false⟩ ++ Γ) hD hC
  rw [ty] at hf
  have runs : Ok M (.runs (List.replicate cs.length ⟨.many, any, none, false, false⟩ ++ Γ) (dataType d done) (makeMode ε cs)) := by
    cases makeMode ε cs with
    | total => exact .runsTotal (h.type _)
    | prog => exact .runsProg (l := 0) (h.type _)
  obtain ⟨_, made⟩ := toAny_ok (.app hf hargs (by simpa [Mode.join] using runs)) (.subAny (h.type _) (.safeData hD safe .safeArgsDone))
  obtain ⟨_, all⟩ := lams_ok cs.length made
  exact ⟨_, .lam (anyFn_type _ _) all⟩

/-! ## Functions in fields -/

abbrev FieldCheck.entry (c : FieldCheck) : Entry := ⟨.many, c.type, none, false, false⟩

theorem anyFn_ok (n : Nat) (Γ : Ctx) : Ok M (.term .erased Γ (anyFn n) type0 .total Uses.none) := .tele (anyFn_type n Γ)

theorem fieldsType_ok {R : Term} (hR : ∀ Γ, Ok M (.term .erased Γ R type0 .total Uses.none)) {cs : List FieldCheck} (h : ∀ c ∈ cs, c.Known M) :
    ∀ Γ, Ok M (.tele Γ (fieldsType .prog R cs) (.type 0)) := by
  induction cs with
  | nil => exact fun Γ => .teleRet (hR Γ)
  | cons c cs ih => exact fun Γ => .telePi (l := 0) (c.type_ok (h c (.head _)) Γ) (ih (fun c hc => h c (.tail _ hc)) _)

theorem typedLams_ok {R t : Term} {cs : List FieldCheck} : ∀ {Γ : Ctx} {U : Uses}, Ok M (.term .runtime ((cs.map (·.entry)).reverse ++ Γ) t R .prog U) →
    ∃ V, Ok M (.lams .runtime Γ (typedLams cs t) (fieldsType .prog R cs) V) := by
  induction cs with
  | nil => exact fun h => ⟨_, .lamsBody h rfl⟩
  | cons c cs ih =>
    intro Γ U h
    rw [List.map_cons, List.reverse_cons, List.append_assoc] at h
    obtain ⟨V, h⟩ := ih h
    exact ⟨_, .lamsLam h rfl⟩

/-- The last variables of the context are the parameters `cs`. -/
def Params (Γ : Ctx) : List FieldCheck → Prop
  | [] => True
  | c :: cs => Γ[cs.length]? = some c.entry ∧ Params Γ cs

theorem params_own (cs : List FieldCheck) : ∀ Γ : Ctx, Params ((cs.map (·.entry)).reverse ++ Γ) cs := by
  induction cs with
  | nil => exact fun _ => trivial
  | cons c cs ih =>
    intro Γ
    rw [List.map_cons, List.reverse_cons, List.append_assoc]
    exact ⟨by rw [List.getElem?_append_right (by simp)]; simp, ih _⟩

theorem passedArgs_ok {cs : List FieldCheck} (h : ∀ c ∈ cs, c.Known M) : ∀ {Γ : Ctx}, Params Γ cs →
    ∃ U, Ok M (.args .runtime Γ (passedArgs cs) (anyFn cs.length) any .prog U) := by
  induction cs with
  | nil => exact fun _ => ⟨_, .argsDone⟩
  | cons c cs ih =>
    intro Γ hp
    have known := h c (.head _)
    obtain ⟨V, rest⟩ := ih (fun c hc => h c (.tail _ hc)) hp.2
    have own := Ok.var (M := M) (p := .runtime) hp.1 rfl
    rw [show c.entry.ty.shift (cs.length + 1) = c.type from c.type_closed known _] at own
    have all := Ok.argsProg (π := .many) (by decide) (.asProg (.up own (c.type_safe known Γ) (s := .type 0) .base) runsAny) rest
    rw [anyFn_shift] at all
    exact ⟨_, all⟩

/-- **An untyped function can be used as a typed one**, since each call checks the result. -/
theorem toTyped_ok {Γ : Ctx} {i : Nat} {cs : List FieldCheck} {result : FieldCheck} (h : ∀ c ∈ cs, c.Known M) (hr : result.Known M)
    (hi : Γ[i]? = some ⟨.many, anyFn cs.length, none, false, false⟩) :
    ∃ U, Ok M (.term .runtime Γ (toTyped i cs result) (fieldsType .prog result.type cs) .total U) := by
  obtain ⟨_, hargs⟩ := passedArgs_ok h (params_own cs Γ)
  have hf := Ok.var (M := M) (p := .runtime) (Γ := (cs.map (·.entry)).reverse ++ Γ) (i := i + cs.length) (e := ⟨.many, anyFn cs.length, none, false, false⟩)
    (by rw [List.getElem?_append_right (by simp)]; simpa using hi) rfl
  rw [show (anyFn cs.length).shift (i + cs.length + 1) = anyFn cs.length from anyFn_rename _ _] at hf
  have called := Ok.app hf hargs runsAny
  obtain ⟨_, checked, _⟩ := result.run_ok hr (Γ := ⟨.many, any, none, false, false⟩ :: ((cs.map (·.entry)).reverse ++ Γ)) (i := 0) rfl
  have whole := Ok.letProg (π := .many) (l := 0) (B := result.type) (by decide) .base called (by rw [show result.type.shift 1 = result.type from result.type_closed hr _]; exact checked) rfl
    (.runsProg (l := 0) (result.type_ok hr _))
  obtain ⟨_, all⟩ := typedLams_ok whole
  exact ⟨_, .lam (fieldsType_ok (result.type_ok hr) h Γ) all⟩

/-- **A typed function can be given to untyped code**, since each call checks the arguments. -/
theorem toStored_ok {Γ : Ctx} {i : Nat} {cs : List FieldCheck} {result : FieldCheck} (h : ∀ c ∈ cs, c.Known M) (hr : result.Known M)
    (hi : Γ[i]? = some ⟨.many, fieldsType .prog result.type cs, none, false, false⟩) :
    ∃ U, Ok M (.term .runtime Γ (toStored i cs) (anyFn cs.length) .total U) := by
  have closed := result.type_closed hr
  obtain ⟨_, hargs⟩ := checkedArgs_ok (ε := .prog) closed h (Γ := List.replicate cs.length ⟨.many, any, none, false, false⟩ ++ Γ) fun j hj => by
    rw [List.getElem?_append_left (by simpa using hj)]
    simp [hj]
  rw [show makeMode .prog cs = .prog by cases cs <;> rfl] at hargs
  have hf := Ok.var (M := M) (p := .runtime) (Γ := List.replicate cs.length ⟨.many, any, none, false, false⟩ ++ Γ) (i := i + cs.length)
    (e := ⟨.many, fieldsType .prog result.type cs, none, false, false⟩) (by rw [List.getElem?_append_right (by simp)]; simpa using hi) rfl
  rw [show (fieldsType .prog result.type cs).shift (i + cs.length + 1) = _ from fieldsType_closed _ closed h _] at hf
  obtain ⟨_, called⟩ := toAny_ok (.app hf hargs (.runsProg (l := 0) (result.type_ok hr _))) (result.type_safe hr _)
  obtain ⟨_, all⟩ := lams_ok cs.length called
  exact ⟨_, .lam (anyFn_type _ _) all⟩

/-! ## Any untyped code may use it -/

/-- Functions that a module exports, whose parameters and results are `Any`. Checked constructors are such functions. -/
inductive Exports (M : Module) : List Item → Nat → Prop where
  | nil : Exports M [] 0
  | cons {k t items n} : (∀ Γ, ∃ U, Ok M (.term .runtime Γ t (anyFn k) .total U)) → Exports M items n → Exports M (.known (anyFn k) t :: items) (n + 1)

/-- More exports for a module whose other exports are `Γ`. -/
theorem Exports.ok {items : List Item} {n : Nat} (h : Exports M items n) : ∀ {Γ : Ctx} {Δ : List CodeKind}, Visible M Γ id Δ →
    (∀ (i : Nat) (e : Entry), Γ[i]? = some e → e.count ≠ .erased) →
    ∃ Γ', ItemsOk M Γ items Γ' ∧ Visible M Γ' id (List.replicate n .plain ++ Δ) ∧ ∀ (i : Nat) (e : Entry), Γ'[i]? = some e → e.count ≠ .erased := by
  induction h with
  | nil => exact fun v used => ⟨_, .nil, v, used⟩
  | @cons k t items n ht _ ih =>
    intro Γ Δ v used
    obtain ⟨_, made⟩ := ht Γ
    have fn : Exported M (anyFn k) := ⟨anyFn_closed _, fun Γ => .subAny (.tele (anyFn_type _ _)) (anyFn_safe _ _)⟩
    have v' := v.plain (e := (Item.known (anyFn k) t).entry) fn
    rw [show liftName id = id from by funext i; cases i <;> rfl] at v'
    obtain ⟨Γ', h1, h2, h3⟩ := ih v' fun i e hi => by
      cases i with
      | zero => cases hi; exact fun h => by cases h
      | succ i => exact used i e hi
    refine ⟨Γ', .cons (.known (l := 0) (.tele (anyFn_type _ _)) made) (fun i e hi he => absurd he (used i e hi)) h1, ?_, h3⟩
    rw [List.replicate_succ', List.append_assoc]
    exact h2

/-- **No untyped code goes wrong with checked constructors** and other functions of this kind, whatever it passes to them. -/
theorem constructors_never_wrong (hM : Accepted M) {items : List Item} {k : Nat} (h : Exports M items k) {code : Code}
    (hs : code.Scoped M (List.replicate k .plain)) (n : Nat) : (program items (code.embed id)).run n ≠ .wrong := by
  obtain ⟨Γ, hi, v, used⟩ := h.ok (Γ := []) (Δ := []) (fun _ _ h => by cases h) fun _ _ h => by simp at h
  rw [List.append_nil] at v
  exact untyped_never_wrong hM hi v (fun i e hi he => absurd he (used i e hi)) hs n
end

/-! ## Example

The module `shapes` with the exports `areaAny` and `new-square`. The attack `forged` calls the raw constructor with a string and goes wrong. The same call
of `new-square` is an ordinary error. -/

section

theorem square_buildable : Buildable shapes .total 0 0 [false] [.base .int] :=
  ⟨⟨Shape, ⟨pi .many (base .int) (ret .total shape), [false]⟩, rfl, rfl, rfl, rfl, rfl⟩, fun _ => shape_ok rfl, fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; exact trivial⟩

/-- `(-> (Any) Any)`: makes a square from its side -/
abbrev newSquare : Term := checkedConstructor .total 0 0 [false] [.base .int]

abbrev shapeExports : List Item := [.known (pi .many (base .any) (ret .prog (base .int))) areaAny, .known (anyFn 1) newSquare]

#guard forged.shown = .wrong
#guard (program shapeExports ((Code.call1 (.var 1) (.call1 (.var 0) (.num 4))).embed id)).shown = .value (.int 4)
#guard (program shapeExports ((Code.call1 (.var 1) (.call1 (.var 0) (.text "a"))).embed id)).shown = .error "wrong type"
#guard (program shapeExports ((Code.call1 (.var 0) (.fn 1 (.var 0))).embed id)).shown = .error "wrong type"

/-- Runs the check `c` on `v`. -/
abbrev checking (c : FieldCheck) (v : Term) : Term := callProg (lam .many any (body .prog (c.run 0))) (one (toAny v))

-- A field of the type `Shape`, or `Shape` or `#nil`.
#guard (checking (.data 0 done) (square (int 4))).shown = .other
#guard (checking (.data 0 done) (int 4)).shown = .error "wrong type"
#guard (checking (.data 0 done) (lit .nil)).shown = .error "wrong type"
#guard (checking (.nullable (.data 0 done)) (lit .nil)).shown = .value .nil
#guard (checking (.nullable (.data 0 done)) (square (int 4))).shown = .other
#guard (checking (.nullable (.data 0 done)) (int 4)).shown = .error "wrong type"

/-- **No untyped code** that has `areaAny` and `newSquare` makes the typed code go wrong. -/
theorem shapeExports_never_wrong {c : Code} (h : c.Scoped shapes [.plain, .plain]) (n : Nat) : (program shapeExports (c.embed id)).run n ≠ .wrong := by
  obtain ⟨_, area⟩ := areaAny_accepted
  have type {Γ : Ctx} : Ok shapes (.term .erased Γ (pi .many (base .any) (ret .prog (base .int))) type0 .total Uses.none) :=
    .tele (.telePi (l := 0) .base (.teleRet .base))
  let areaEntry := (Item.known (pi .many (base .any) (ret .prog (base .int))) areaAny).entry
  have fn : Exported shapes areaEntry.ty := ⟨fun _ h => by simp [areaEntry, Item.entry, Free] at h, fun _ => .subAny type (.safePi (.safeRet .safeBase))⟩
  have start : Visible shapes [areaEntry] id [.plain] := fun i kind hi => by
    match i with
    | 0 => cases hi; exact ⟨_, rfl, fn, fun h => (by cases h), fun h => by cases h⟩
    | i + 1 => simp at hi
  obtain ⟨Γ, hi, v, used⟩ := (Exports.cons (checkedConstructor_ok square_buildable) .nil).ok start fun i e hi => by
    match i with
    | 0 => cases hi; exact fun h => by cases h
    | i + 1 => simp at hi
  exact untyped_never_wrong shapes_good (.cons (.known (l := 0) type area) (fun i e hi => by simp at hi) hi) v (fun i e hi he => absurd he (used i e hi)) h n
end

/-! ## Example: a callback

`(struct: Handler ([run (-> (Int) Int)]))` stores its function as a `(-> (Any) Any)`. Untyped code makes a handler with a function of its own, and typed code
calls it as a `(-> (Int) Int)`. -/

abbrev handler : Term := dataType 0 done

def Handler : Data where
  ty := ret .total type0
  ctors := [⟨pi .many (anyFn 1) (ret .total handler), [false]⟩]
  safe := true

def handlers : Module := { data := fun | 0 => some Handler | _ => none }

theorem handler_ok (Γ : Ctx) : Ok handlers (.term .erased Γ handler type0 .total Uses.none) :=
  .app (.data (M := handlers) (d := 0) (D := Handler) rfl) .argsDone (.runsTotal (by types))

theorem handlers_good : Accepted handlers := by
  intro d D h
  match d with
  | 0 =>
    cases h
    refine ⟨fun i h => by simp [Handler, Free] at h, (fun h => by cases h), 0, .done, ?_⟩
    intro C hC
    simp only [Handler, List.mem_cons, List.not_mem_nil, or_false] at hC
    subst hC
    exact ⟨fun i h => by simp [Free, anyFn] at h, .fields (.field (anyFn_ok 1 _) (Nat.le_refl 0) (fun _ => anyFn_safe 1 _) (.done rfl))⟩
  | n + 1 => cases h

theorem handler_buildable : Buildable handlers .total 0 0 [false] [.callable 1] :=
  ⟨⟨Handler, ⟨pi .many (anyFn 1) (ret .total handler), [false]⟩, rfl, rfl, rfl, rfl, rfl⟩, handler_ok, fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; exact trivial⟩

abbrev newHandler : Term := checkedConstructor .total 0 0 [false] [.callable 1]

theorem handler_known : (FieldCheck.data 0 done).Known handlers := ⟨⟨Handler, rfl, rfl, rfl⟩, handler_ok⟩

/-- `(define: (run-handler [h Any]) Any (+ (h.run 2) 1))`, where `h` has to be a `Handler` and `h.run` is used as a `(-> (Int) Int)`. -/
def runHandler : Term :=
  lams 1 (letRun .many false handler ((FieldCheck.data 0 done).run 0) (letRun .many false (anyFn 1) (field 0 (var 0))
    (toAny (callProg (prim .add) (arg .many (callProg (toTyped 0 [.base .int] (.base .int)) (one (int 2))) (one (int 1)))))))

theorem runHandler_ok (Γ : Ctx) : ∃ U, Ok handlers (.term .runtime Γ runHandler (anyFn 1) .total U) := by
  let h : Entry := ⟨.many, handler, none, false, false⟩
  let f : Entry := ⟨.many, anyFn 1, none, false, false⟩
  let x : Entry := ⟨.many, any, none, false, false⟩
  have runsInt {Γ : Ctx} : Ok handlers (.runs Γ (base .int) .prog) := .runsProg (l := 0) .base
  obtain ⟨_, checked, _⟩ := (FieldCheck.data 0 done).run_ok handler_known (Γ := x :: Γ) (i := 0) rfl
  have read := Ok.field (M := handlers) (p := .runtime) (Γ := h :: x :: Γ) (v := var 0) (i := 0) (D := Handler) rfl rfl (.var (i := 0) (e := h) rfl rfl) rfl .here
    (fun h => by cases h) rfl (anyFn_ok 1 _)
  obtain ⟨_, typed⟩ := toTyped_ok (M := handlers) (Γ := f :: h :: x :: Γ) (i := 0) (cs := [.base .int]) (result := .base .int)
    (fun c hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact trivial) trivial rfl
  have called := Ok.app typed (B := base .int) (ε := .prog) (.argsTotal (π := .many) (by decide) (.lit (l := .int 2)) .argsDone) runsInt
  have sum := Ok.app (M := handlers) (p := .runtime) (Γ := f :: h :: x :: Γ) (f := prim .add) (T := Prim.ty .add) (B := base .int) .prim
    (.argsProg (π := .many) (T := pi .many (base .int) (ret .total (base .int))) (by decide) called
      (.argsTotal (π := .many) (by decide) (.lit (l := .int 1)) .argsDone)) runsInt
  obtain ⟨_, result⟩ := toAny_ok sum ((Exported.base _).safe _)
  have inner := Ok.letProg (π := .many) (l := 0) (B := any) (by decide) (anyFn_ok 1 _) (.asProg read (.runsProg (l := 0) (anyFn_ok 1 _))) result rfl runsAny
  have outer := Ok.letProg (π := .many) (l := 0) (B := any) (by decide) (handler_ok _) checked inner rfl runsAny
  obtain ⟨_, all⟩ := lams_ok 1 outer
  exact ⟨_, .lam (anyFn_type _ _) all⟩

abbrev handlerExports : List Item := [.known (anyFn 1) runHandler, .known (anyFn 1) newHandler]

/-- `(run-handler (new-handler f))` in untyped code -/
abbrev runWith (f : Code) : Shown := (program handlerExports ((Code.call1 (.var 1) (.call1 (.var 0) f)).embed id)).shown

#guard runWith (.fn 1 (.op2 .add (.var 0) (.num 10))) = .value (.int 13)
-- The result is no `Int`.
#guard runWith (.fn 1 (.text "a")) = .error "wrong type"
-- The function takes two arguments, or it is no function.
#guard runWith (.fn 2 (.var 0)) = .error "wrong number of arguments"
#guard runWith (.num 5) = .error "not a procedure"
-- The function itself goes wrong: it calls its argument, which is a number.
#guard runWith (.fn 1 (.call1 (.var 0) (.num 1))) = .error "not a procedure"

/-- **No untyped code** makes the typed code go wrong with a callback, whatever the callback does. -/
theorem handlers_never_wrong {c : Code} (h : c.Scoped handlers [.plain, .plain]) (n : Nat) : (program handlerExports (c.embed id)).run n ≠ .wrong :=
  constructors_never_wrong handlers_good (.cons runHandler_ok (.cons (checkedConstructor_ok handler_buildable) .nil)) h n

/-- `((to-stored double) x)` for the typed function `(define: (double [n Int]) Int (+ n n))` -/
abbrev storedDouble (x : Term) : Term :=
  letRun .many false (fieldsType .prog (base .int) [.base .int]) (lam .many (base .int) (body .prog (call2 (prim .add) (var 0) (var 0))))
    (callProg (toStored 0 [.base .int]) (one (toAny x)))

#guard (storedDouble (int 4)).shown = .value (.int 8)
#guard (storedDouble (lit (.string "a"))).shown = .error "wrong type"

end Typekernel.Core
