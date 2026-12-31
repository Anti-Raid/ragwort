import Typekernel.Modules

/-!
# Untyped code

`Code` is a small untyped language with functions, `set!`, boxes, reading and writing the fields of a `struct:`, errors, `call/cc` and
effects. `embed` turns a program of it into a program of the rules, in which everything has the type `Any`.

**Every untyped program is accepted** (`embed_ok`). So whatever untyped code does with these operations, also with values and functions
that it gets from typed code, typed code never sees a value of a wrong type. A function of the host is one such program, since it can do no
more with a value than untyped code can. Coroutines are a program of this language too, see `Examples.lean`.
-/

namespace Typekernel.Core

open Term

/-! ## The language -/

/-- Operations with one argument, and the check that the runtime does. -/
inductive Op1 where
  | stringLength | is (b : Base) | freeze | copyTable | raise

inductive Op2 where
  /-- An operation on any two numbers -/
  | arith (op : NumOp)
  | same (kind : Nat) | read

@[match_pattern] abbrev Op2.add : Op2 := .arith .add
@[match_pattern] abbrev Op2.less : Op2 := .arith .less

mutual

inductive Code where
  | var (i : Nat)
  | lit (l : Lit)
  /-- A function with this many parameters. The last one is variable 0. -/
  | fn (params : Nat) (body : Code)
  | call (f : Code) (args : Codes)
  | ite (test t u : Code)
  /-- `u` is in the scope of the variable, which `set!` can assign. -/
  | letIn (value u : Code)
  /-- Both parts are in the scope of the variable. -/
  | letRec (value u : Code)
  | assign (i : Nat) (value : Code)
  | op1 (o : Op1) (a : Code)
  | op2 (o : Op2) (a b : Code)
  /-- `table-set!` on a `struct:` -/
  | write (table key value : Code)
  /-- The test `S?` of a type that typed code exports. -/
  | isData (d : Nat) (a : Code)
  | box (a : Code)
  | unbox (a : Code)
  | setBox (a b : Code)
  | callcc (f : Code)
  /-- `h` is in the scope of the error. -/
  | guard (t h : Code)
  | makeEffect
  | perform (effect request : Code)
  /-- `arm` is in the scope of the request, which is variable 1, and of the continuation, which is variable 0. -/
  | handle (effect t arm : Code)
  /-- `effect/copy` and `effect/cancel` of the continuation `i` of an arm. The copy is an ordinary function for untyped code. -/
  | copy (i : Nat)
  | cancel (i : Nat)

inductive Codes where
  | nil
  | cons (a : Code) (rest : Codes)

end

def Codes.length : Codes → Nat
  | .nil => 0
  | .cons _ rest => rest.length + 1

/-- What a variable of untyped code is. -/
inductive CodeKind where
  | plain
  | assignable
  /-- The continuation of an arm. -/
  | continuation
  deriving DecidableEq

mutual

/-- All variables exist, and `set!` names only variables of a `let` or `letrec`. -/
def Code.Scoped (M : Module) : List CodeKind → Code → Prop
  | Δ, .var i => i < Δ.length
  | _, .lit _ | _, .makeEffect => True
  | Δ, .fn n t => t.Scoped M (List.replicate n .plain ++ Δ)
  | Δ, .call f as => f.Scoped M Δ ∧ as.Scoped M Δ
  | Δ, .ite a t u => a.Scoped M Δ ∧ t.Scoped M Δ ∧ u.Scoped M Δ
  | Δ, .letIn a u => a.Scoped M Δ ∧ u.Scoped M (.assignable :: Δ)
  | Δ, .letRec a u => a.Scoped M (.assignable :: Δ) ∧ u.Scoped M (.assignable :: Δ)
  | Δ, .assign i a => Δ[i]? = some .assignable ∧ a.Scoped M Δ
  | Δ, .op1 _ a | Δ, .box a | Δ, .unbox a | Δ, .callcc a => a.Scoped M Δ
  | Δ, .op2 _ a b | Δ, .setBox a b | Δ, .perform a b => a.Scoped M Δ ∧ b.Scoped M Δ
  | Δ, .write a b c => a.Scoped M Δ ∧ b.Scoped M Δ ∧ c.Scoped M Δ
  | Δ, .isData d a => (∃ D, M.data d = some D) ∧ a.Scoped M Δ
  | Δ, .guard t h => t.Scoped M Δ ∧ h.Scoped M (.plain :: Δ)
  | Δ, .handle f t arm => f.Scoped M Δ ∧ t.Scoped M Δ ∧ arm.Scoped M (.continuation :: .plain :: Δ)
  | Δ, .copy i | Δ, .cancel i => Δ[i]? = some .continuation

def Codes.Scoped (M : Module) : List CodeKind → Codes → Prop
  | _, .nil => True
  | Δ, .cons a rest => a.Scoped M Δ ∧ rest.Scoped M Δ

end

/-! ## As a program of the rules -/

abbrev any : Term := base .any
abbrev anyEffect : Term := plainEffect any any
abbrev anyResume : Term := resumption any any
/-- A call of a function that is a program. -/
abbrev callProg (f args : Term) : Term := node (.app .prog) f args
abbrev one (a : Term) : Term := arg .many a done
abbrev toAny (t : Term) : Term := up any t
/-- The check at run time that a value has a type without parts. -/
abbrev check (b : Base) (t : Term) : Term := node (.assert b) t done

/-- The type of a function with `n` parameters. -/
def anyFn : Nat → Term
  | 0 => ret .prog any
  | n + 1 => pi .many any (anyFn n)

def lams : Nat → Term → Term
  | 0, t => body .prog t
  | n + 1, t => lam .many any (lams n t)

/-- Where the variables are after `n` more parameters. -/
def liftBy : Nat → (Nat → Nat) → Nat → Nat
  | 0, ρ => ρ
  | n + 1, ρ => liftBy n (liftName ρ)

/-- Below a variable that untyped code does not see. -/
def skip (ρ : Nat → Nat) : Nat → Nat := fun i => ρ i + 1

def Op1.prim : Op1 → Prim
  | .stringLength => .stringLength | .is b => .is b | .freeze => .freeze | .copyTable => .copyTable | .raise => .raise
def Op1.takes : Op1 → Base
  | .stringLength => .string | _ => .any
def Op1.gives : Op1 → Base
  | .stringLength => .int | .is _ => .bool | .freeze | .copyTable => .any | .raise => .never
def Op1.mode : Op1 → Mode
  | .freeze | .copyTable | .raise => .prog | _ => .total
theorem Op1.ty (o : Op1) : o.prim.ty = pi .many (base o.takes) (ret o.mode (base o.gives)) := by cases o <;> rfl
def Op2.prim : Op2 → Prim
  | .arith op => .arith op .number | .same kind => .same kind | .read => .read
def Op2.takes : Op2 → Base
  | .read => .any | .same kind => .other kind | .arith _ => .number
def Op2.gives : Op2 → Base
  | .arith op => op.gives .number | .same _ => .bool | .read => .any
def Op2.mode : Op2 → Mode
  | .read => .prog | .same _ => .total | .arith op => if op.total .number then .total else .prog

theorem Op2.ty (o : Op2) : o.prim.ty = pi .many (base o.takes) (pi .many (base o.takes) (ret o.mode (base o.gives))) := by cases o <;> rfl

mutual

/-- The program with the type `Any` everywhere. `ρ` tells which variable of the result stands for a variable of the code. -/
def Code.embed : (Nat → Nat) → Code → Term
  | ρ, .var i => toAny (Term.var (ρ i))
  | _, .lit l => toAny (Term.lit l)
  | ρ, .fn n t => toAny (lams n (t.embed (liftBy n ρ)))
  | ρ, .call f as => node .appAny (f.embed ρ) (as.embed ρ)
  | ρ, .ite a t u => Term.ite (a.embed ρ) (eq (base .bool) yes yes) (t.embed (skip ρ)) (eq (base .bool) yes yes) (u.embed (skip ρ))
  | ρ, .letIn a u => letRun .many true any (a.embed ρ) (u.embed (liftName ρ))
  | ρ, .letRec a u => Term.letRec any (a.embed (liftName ρ)) (u.embed (liftName ρ))
  | ρ, .assign i a => toAny (node .assign (Term.var (ρ i)) (a.embed ρ))
  | ρ, .op1 o a => toAny (callProg (prim o.prim) (one (check o.takes (a.embed ρ))))
  | ρ, .op2 o a b => toAny (callProg (prim o.prim) (arg .many (check o.takes (a.embed ρ)) (one (check o.takes (b.embed ρ)))))
  | ρ, .write a b c => toAny (callProg (prim .write) (arg .many (a.embed ρ) (arg .many (b.embed ρ) (one (c.embed ρ)))))
  | ρ, .isData d a => toAny (callProg (atom (.isData d)) (one (a.embed ρ)))
  | ρ, .box a => toAny (callProg (prim .box) (arg .erased any (one (a.embed ρ))))
  | ρ, .unbox a => callProg (prim .unbox) (arg .erased any (one (callProg (prim .asBox) (one (a.embed ρ)))))
  | ρ, .setBox a b =>
    toAny (callProg (prim .setBox) (arg .erased any (arg .many (callProg (prim .asBox) (one (a.embed ρ))) (one (b.embed ρ)))))
  | ρ, .callcc f =>
    letRun .many false any (f.embed ρ) (callProg (prim .callcc) (arg .erased any (one
      (lam .many (pi .many any (ret .prog (base .never))) (body .prog (node .appAny (Term.var 1) (one (toAny (Term.var 0)))))))))
  | ρ, .guard t h => Term.guard (t.embed ρ) (h.embed (liftName ρ))
  | _, .makeEffect => toAny (callProg (prim .makeEffect) (arg .erased any (arg .erased (constant any any) done)))
  | ρ, .perform f a => Term.perform (callProg (prim .asEffect) (one (f.embed ρ))) (a.embed ρ)
  | ρ, .handle f t e =>
    letRun .many false anyEffect (callProg (prim .asEffect) (one (f.embed ρ)))
      (node .handle (t.embed (skip ρ)) (arm .many (Term.var 0) any anyResume (e.embed (liftName (liftName (skip ρ)))) done))
  | ρ, .copy i => toAny (callProg (prim .copy) (arg .erased any (arg .erased any (one (Term.var (ρ i))))))
  | ρ, .cancel i => toAny (callProg (prim .cancel) (arg .erased any (arg .erased any (one (Term.var (ρ i))))))

def Codes.embed : (Nat → Nat) → Codes → Term
  | _, .nil => done
  | ρ, .cons a rest => arg .many (a.embed ρ) (rest.embed ρ)

end

/-! ## What the result does not mention -/

/-- The variable `j` stands for no variable of the code. -/
def Avoids (ρ : Nat → Nat) (j : Nat) : Prop := ∀ i, ρ i ≠ j

theorem Avoids.lift {ρ : Nat → Nat} {j : Nat} (h : Avoids ρ j) : Avoids (liftName ρ) (j + 1) := by
  intro i
  cases i with
  | zero => exact fun h => by cases h
  | succ i => exact fun e => h i (Nat.succ.inj e)

theorem Avoids.skip {ρ : Nat → Nat} {j : Nat} (h : Avoids ρ j) : Avoids (skip ρ) (j + 1) := fun i e => h i (Nat.succ.inj e)

theorem skip_avoids (ρ : Nat → Nat) : Avoids (skip ρ) 0 := fun _ h => by cases h

theorem uses_lams (n : Nat) {t : Term} : ∀ {ρ : Nat → Nat} {j : Nat}, Avoids ρ j →
    (∀ {i}, Avoids (liftBy n ρ) i → uses i t.erase = .erased) → uses j (lams n t).erase = .erased := by
  induction n with
  | zero => intro ρ j h ht; simp [lams, erase, uses, ht h, Count.plus]
  | succ n ih => intro ρ j h ht; simp [lams, erase, uses, ih h.lift ht, Count.plus]

mutual

/-- Untyped code uses only the variables that it can name. -/
theorem embed_avoids : ∀ (c : Code) {ρ : Nat → Nat} {j : Nat}, Avoids ρ j → uses j (c.embed ρ).erase = .erased
  | .var i, _, _, h => by simp [Code.embed, erase, uses, (h i).symm]
  | .lit _, _, _, _ | .makeEffect, _, _, _ => by simp [Code.embed, erase, uses, Count.plus, Count.times]
  | .fn n t, _, _, h => by simpa [Code.embed, erase] using uses_lams n h (embed_avoids t)
  | .call f as, _, _, h => by simp [Code.embed, erase, uses, embed_avoids f h, embeds_avoids as h, Count.plus]
  | .ite a t u, _, _, h => by
    simp [Code.embed, erase, uses, embed_avoids a h, embed_avoids t h.skip, embed_avoids u h.skip, Count.plus, Count.larger]
  | .letIn a u, _, _, h | .letRec a u, _, _, h => by
    simp [Code.embed, erase, uses, embed_avoids a h, embed_avoids a h.lift, embed_avoids u h.lift, Count.plus, Count.times]
  | .assign i a, _, _, h => by simp [Code.embed, erase, uses, (h i).symm, embed_avoids a h, Count.plus]
  | .op1 o a, _, _, h => by simp [Code.embed, erase, uses, embed_avoids a h, Count.plus, Count.times]
  | .isData _ a, _, _, h | .box a, _, _, h | .unbox a, _, _, h => by simp [Code.embed, erase, uses, embed_avoids a h, Count.plus, Count.times]
  | .op2 _ a b, _, _, h | .setBox a b, _, _, h | .perform a b, _, _, h => by
    simp [Code.embed, erase, uses, embed_avoids a h, embed_avoids b h, Count.plus, Count.times]
  | .write a b c, _, _, h => by simp [Code.embed, erase, uses, embed_avoids a h, embed_avoids b h, embed_avoids c h, Count.plus, Count.times]
  | .callcc f, _, _, h => by simp [Code.embed, erase, uses, embed_avoids f h, Count.plus, Count.times]
  | .guard t e, _, _, h => by simp [Code.embed, erase, uses, embed_avoids t h, embed_avoids e h.lift, Count.plus]
  | .handle f t e, _, _, h => by
    simp [Code.embed, erase, uses, embed_avoids f h, embed_avoids t h.skip, embed_avoids e h.skip.lift.lift, Count.plus, Count.times]
  | .copy i, _, _, h | .cancel i, _, _, h => by simp [Code.embed, erase, uses, (h i).symm, Count.plus, Count.times]

theorem embeds_avoids : ∀ (cs : Codes) {ρ : Nat → Nat} {j : Nat}, Avoids ρ j → uses j (cs.embed ρ).erase = .erased
  | .nil, _, _, _ => rfl
  | .cons a rest, _, _, h => by simp [Codes.embed, erase, uses, embed_avoids a h, embeds_avoids rest h, Count.plus, Count.times]

end

/-! ## Every program is accepted -/

section
variable {M : Module}

/-- Values of this type may be used by untyped code, whatever other variables there are. -/
structure Exported (M : Module) (A : Term) : Prop where
  closed : A.Closed
  safe : ∀ Γ, Ok M (.sub Γ A any)

/-- The variables of untyped code are in the context, with types that it may use. -/
def Visible (M : Module) (Γ : Ctx) (ρ : Nat → Nat) (Δ : List CodeKind) : Prop := ∀ i kind, Δ[i]? = some kind → ∃ e : Entry, Γ[ρ i]? = some e ∧
  Exported M e.ty ∧ (kind = .assignable → e.late = true ∧ e.ty = any) ∧ (kind = .continuation → e.late = false ∧ e.ty = anyResume)

theorem anyType {Γ : Ctx} : Ok M (.term .erased Γ any type0 .total Uses.none) := .base
theorem runsAny {Γ : Ctx} : Ok M (.runs Γ any .prog) := .runsProg (l := 0) .base

theorem Exported.any : Exported M any := ⟨fun _ h => h, fun _ => .subEqual .refl⟩

theorem Exported.base (b : Base) : Exported M (base b) := ⟨fun _ h => h, fun _ => .subAny .base .safeBase⟩

theorem Exported.resume : Exported M anyResume := by
  refine ⟨fun _ h => by simp [Free] at h, fun Γ => ?_⟩
  have type : Ok M (.term .erased Γ (pi .many Typekernel.Core.any (ret .prog Typekernel.Core.any)) type0 .total Uses.none) :=
    .tele (.telePi (l := 0) .base (.teleRet .base))
  exact .subTrans (s := .type 0) type .subResumption (.subAny type (.safePi (.safeRet .safeBase)))

/-- One more variable that untyped code sees. -/
theorem Visible.next {Γ : Ctx} {ρ : Nat → Nat} {Δ : List CodeKind} (h : Visible M Γ ρ Δ) {e : Entry} {kind : CodeKind} (he : Exported M e.ty)
    (assignable : kind = .assignable → e.late = true ∧ e.ty = any) (cont : kind = .continuation → e.late = false ∧ e.ty = anyResume) :
    Visible M (e :: Γ) (liftName ρ) (kind :: Δ) := by
  intro i kind' hi
  cases i with
  | zero => cases hi; exact ⟨e, rfl, he, assignable, cont⟩
  | succ i => exact h i kind' hi

theorem Visible.skip {Γ : Ctx} {ρ : Nat → Nat} {Δ : List CodeKind} (h : Visible M Γ ρ Δ) (e : Entry) : Visible M (e :: Γ) (skip ρ) Δ :=
  fun i kind hi => h i kind hi

theorem Visible.plain {Γ : Ctx} {ρ : Nat → Nat} {Δ : List CodeKind} (h : Visible M Γ ρ Δ) {e : Entry} (he : Exported M e.ty) :
    Visible M (e :: Γ) (liftName ρ) (.plain :: Δ) := h.next he (fun h => by cases h) fun h => by cases h

theorem Visible.params (n : Nat) : ∀ {Γ : Ctx} {ρ : Nat → Nat} {Δ : List CodeKind}, Visible M Γ ρ Δ →
    Visible M (List.replicate n ⟨.many, any, none, false, false⟩ ++ Γ) (liftBy n ρ) (List.replicate n .plain ++ Δ) := by
  induction n with
  | zero => exact fun h => h
  | succ n ih =>
    intro Γ ρ Δ h
    have := ih (h.plain (e := ⟨.many, Typekernel.Core.any, none, false, false⟩) .any)
    rw [List.replicate_succ', List.replicate_succ', List.append_assoc, List.append_assoc]
    exact this

theorem anyFn_shift (n : Nat) : (anyFn n).shift 1 = anyFn n := by
  have : ∀ ξ : Nat → Nat, (anyFn n).rename ξ = anyFn n := by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih => exact fun ξ => congrArg (pi .many any) (ih _)
  exact this _

theorem anyFn_tele (n : Nat) : AnyTele (anyFn n) := by
  induction n with
  | zero => exact .ret
  | succ n ih => exact .pi ih

theorem anyFn_type (n : Nat) : ∀ Γ, Ok M (.tele Γ (anyFn n) (.type 0)) := by
  induction n with
  | zero => exact fun _ => .teleRet .base
  | succ n ih => exact fun _ => .telePi (l := 0) .base (ih _)

theorem anyFn_safe (n : Nat) : ∀ Γ, Ok M (.anySafe Γ (anyFn n)) := by
  induction n with
  | zero => exact fun _ => .safeRet .safeBase
  | succ n ih => exact fun _ => .safePi (ih _)

theorem lams_ok (n : Nat) {t : Term} : ∀ {Γ : Ctx} {U : Uses},
    Ok M (.term .runtime (List.replicate n ⟨.many, any, none, false, false⟩ ++ Γ) t any .prog U) → ∃ V, Ok M (.lams .runtime Γ (lams n t) (anyFn n) V) := by
  induction n with
  | zero => exact fun h => ⟨_, .lamsBody h rfl⟩
  | succ n ih =>
    intro Γ U h
    rw [List.replicate_succ', List.append_assoc] at h
    obtain ⟨V, h⟩ := ih h
    exact ⟨_, .lamsLam h rfl⟩

variable {Γ : Ctx}

/-- An argument that is a program, for a parameter that later types do not mention. -/
theorem argAny {a as A T B : Term} {U V : Uses} (ha : Ok M (.term .runtime Γ a A .prog U)) (hT : T.shift 1 = T)
    (h : Ok M (.args .runtime Γ as T B .prog V)) : ∃ W, Ok M (.args .runtime Γ (arg .many a as) (pi .many A T) B .prog W) := by
  have := Ok.argsProg (π := .many) (by decide) ha h
  rw [hT] at this
  exact ⟨_, this⟩

theorem toAny_ok {t A : Term} {ε : Mode} {U : Uses} (h : Ok M (.term .runtime Γ t A ε U)) (hA : Ok M (.sub Γ A any)) :
    ∃ V, Ok M (.term .runtime Γ (toAny t) any .prog V) := by
  have := Ok.up h hA (s := .type 0) anyType
  cases ε with
  | prog => exact ⟨_, this⟩
  | total => exact ⟨_, .asProg this runsAny⟩

theorem fn_ok (n : Nat) {t : Term} {U : Uses} (h : Ok M (.term .runtime (List.replicate n ⟨.many, any, none, false, false⟩ ++ Γ) t any .prog U)) :
    ∃ V, Ok M (.term .runtime Γ (toAny (lams n t)) any .prog V) := by
  obtain ⟨_, h⟩ := lams_ok n h
  exact toAny_ok (.lam (anyFn_type n _) h) (.subAny (.tele (anyFn_type n _)) (anyFn_safe n _))

theorem check_ok {t : Term} {U : Uses} (b : Base) (h : Ok M (.term .runtime Γ t any .prog U)) :
    ∃ V, Ok M (.term .runtime Γ (check b t) (base b) .prog V) := ⟨_, .assert h (.subEqual .refl)⟩

/-- A call of a primitive whose arguments are programs. -/
theorem primCall {f : Prim} {as B : Term} {l : Nat} {V : Uses} (h : Ok M (.args .runtime Γ as f.ty B .prog V))
    (hB : Ok M (.term .erased Γ B (sort (.type l)) .total Uses.none)) : ∃ W, Ok M (.term .runtime Γ (callProg (prim f) as) B .prog W) :=
  ⟨_, .app (δ := .total) (ε := .prog) .prim h (.runsProg hB)⟩

theorem done_ok {B : Term} (ε : Mode) : ∃ V, Ok M (.args .runtime Γ done (ret ε B) B ε V) := ⟨_, .argsDone⟩

/-- One argument is enough to make a call of a total function a program. -/
theorem lastArg {a A B : Term} {ε : Mode} {U : Uses} (ha : Ok M (.term .runtime Γ a A .prog U)) (hB : B.shift 1 = B) :
    ∃ W, Ok M (.args .runtime Γ (one a) (pi .many A (ret ε B)) B .prog W) := by
  have := Ok.argsProg (M := M) (π := .many) (T := ret ε B) (by decide) ha .argsDone
  rw [show (ret ε B).shift 1 = ret ε (B.shift 1) from rfl, hB] at this
  exact ⟨_, this⟩

theorem asBox_ok {a : Term} {U : Uses} (h : Ok M (.term .runtime Γ a any .prog U)) :
    ∃ V, Ok M (.term .runtime Γ (callProg (prim .asBox) (one a)) (boxOf any) .prog V) := by
  obtain ⟨_, args⟩ := lastArg (ε := .prog) (B := boxOf any) h rfl
  exact primCall (f := .asBox) args (.boxOf (l := 0) .base)

theorem constant_ok : Ok M (.term .erased Γ (constant any any) (pi .many any (ret .total type0)) .total Uses.none) :=
  .lam (.telePi (l := 0) .base (.teleRet .sort)) (.lamsLam (.lamsBody (ε := .total) .base rfl) rfl)

theorem asEffect_ok {a : Term} {U : Uses} (h : Ok M (.term .runtime Γ a any .prog U)) :
    ∃ V, Ok M (.term .runtime Γ (callProg (prim .asEffect) (one a)) anyEffect .prog V) := by
  obtain ⟨_, args⟩ := lastArg (ε := .prog) (B := anyEffect) h rfl
  exact primCall (f := .asEffect) args (l := 0) (.effect .base constant_ok)

theorem visible_var {ρ : Nat → Nat} {Δ : List CodeKind} (v : Visible M Γ ρ Δ) {i : Nat} (h : i < Δ.length) :
    ∃ V, Ok M (.term .runtime Γ (toAny (var (ρ i))) any .prog V) := by
  obtain ⟨e, he, ⟨closed, safe⟩, _⟩ := v i _ (List.getElem?_eq_getElem h)
  let _ : Decls := ⟨fun _ => none⟩
  cases late : e.late with
  | false => exact toAny_ok (.var he late) (by rw [closed.shift_eq]; exact safe Γ)
  | true => exact toAny_ok (.late he late) (by rw [closed.shift_eq]; exact safe Γ)

mutual

/-- **Every untyped program is accepted**, and it may use the typed values that `Visible` allows. -/
theorem embed_ok : ∀ (c : Code) {Γ : Ctx} {ρ : Nat → Nat} {Δ : List CodeKind}, Visible M Γ ρ Δ → c.Scoped M Δ →
    ∃ U, Ok M (.term .runtime Γ (c.embed ρ) any .prog U)
  | .var i, _, _, _, v, h => visible_var v h
  | .lit l, _, _, _, _, _ => toAny_ok .lit (by cases l <;> exact (Exported.base _).safe _)
  | .fn n t, _, _, _, v, h => by
    obtain ⟨_, ht⟩ := embed_ok t (v.params n) h
    exact fn_ok n ht
  | .call f as, _, _, _, v, h => by
    obtain ⟨_, hf⟩ := embed_ok f v h.1
    obtain ⟨_, has⟩ := embeds_ok as v h.2
    exact ⟨_, .appAny hf (anyFn_tele _) has⟩
  | .ite a t u, _, _, _, v, h => by
    let nothing : Entry := ⟨.erased, eq (base .bool) yes yes, none, false, false⟩
    obtain ⟨_, ha⟩ := embed_ok a v h.1
    obtain ⟨_, ht⟩ := embed_ok t (v.skip nothing) h.2.1
    obtain ⟨_, hu⟩ := embed_ok u (v.skip nothing) h.2.2
    exact ⟨_, .iteProg ha rfl ht ((counted_of_ok ht rfl 0).trans (embed_avoids t (skip_avoids _))) hu
      ((counted_of_ok hu rfl 0).trans (embed_avoids u (skip_avoids _))) runsAny⟩
  | .letIn a u, _, _, _, v, h => by
    obtain ⟨_, ha⟩ := embed_ok a v h.1
    obtain ⟨_, hu⟩ := embed_ok u (v.next (e := ⟨.many, any, none, true, false⟩) (kind := .assignable) .any (fun _ => ⟨rfl, rfl⟩) (fun h => by cases h)) h.2
    exact ⟨_, .letAssigned (l := 0) .base ha hu runsAny⟩
  | .letRec a u, _, _, _, v, h => by
    have v := v.next (e := ⟨.many, any, none, true, false⟩) (kind := .assignable) .any (fun _ => ⟨rfl, rfl⟩) (fun h => by cases h)
    obtain ⟨_, ha⟩ := embed_ok a v h.1
    obtain ⟨_, hu⟩ := embed_ok u v h.2
    exact ⟨_, .letRec (l := 0) .base ha hu runsAny⟩
  | .assign i a, _, _, _, v, h => by
    obtain ⟨_, ha⟩ := embed_ok a v h.2
    obtain ⟨e, he, _, assignable, _⟩ := v i _ h.1
    obtain ⟨late, ty⟩ := assignable rfl
    exact toAny_ok (.assign he late (by rw [ty]; exact ha)) ((Exported.base .void).safe _)
  | .op1 o a, _, _, _, v, h => by
    obtain ⟨_, ha⟩ := embed_ok a v h
    obtain ⟨_, ha⟩ := check_ok o.takes ha
    obtain ⟨_, args⟩ := lastArg (ε := o.mode) (B := base o.gives) ha rfl
    obtain ⟨_, hc⟩ := primCall (f := o.prim) (B := base o.gives) (l := 0) (by rw [o.ty]; exact args) .base
    exact toAny_ok hc ((Exported.base _).safe _)
  | .op2 o a b, _, _, _, v, h => by
    obtain ⟨_, ha⟩ := embed_ok a v h.1
    obtain ⟨_, ha⟩ := check_ok o.takes ha
    obtain ⟨_, hb⟩ := embed_ok b v h.2
    obtain ⟨_, hb⟩ := check_ok o.takes hb
    obtain ⟨_, args⟩ := lastArg (ε := o.mode) (B := base o.gives) hb rfl
    obtain ⟨_, args⟩ := argAny ha rfl args
    obtain ⟨_, hc⟩ := primCall (f := o.prim) (B := base o.gives) (l := 0) (by rw [o.ty]; exact args) .base
    exact toAny_ok hc ((Exported.base _).safe _)
  | .write a b c, _, _, _, v, h => by
    obtain ⟨_, ha⟩ := embed_ok a v h.1
    obtain ⟨_, hb⟩ := embed_ok b v h.2.1
    obtain ⟨_, hc⟩ := embed_ok c v h.2.2
    obtain ⟨_, args⟩ := lastArg (ε := .prog) (B := base .void) hc rfl
    obtain ⟨_, args⟩ := argAny hb rfl args
    obtain ⟨_, args⟩ := argAny ha rfl args
    obtain ⟨_, hc⟩ := primCall (f := .write) (l := 0) args .base
    exact toAny_ok hc ((Exported.base _).safe _)
  | .isData d a, _, _, _, v, h => by
    obtain ⟨⟨D, hD⟩, h⟩ := h
    obtain ⟨_, ha⟩ := embed_ok a v h
    obtain ⟨_, args⟩ := lastArg (ε := .total) (B := base .bool) ha rfl
    exact toAny_ok (.app (δ := .total) (ε := .prog) (.isData hD) args (.runsProg (l := 0) .base)) ((Exported.base _).safe _)
  | .box a, _, _, _, v, h => by
    obtain ⟨_, ha⟩ := embed_ok a v h
    obtain ⟨_, args⟩ := lastArg (ε := .prog) (B := boxOf any) ha rfl
    obtain ⟨_, hc⟩ := primCall (f := .box) (.argsErased .base args) (.boxOf (l := 0) .base)
    exact toAny_ok hc (.subAny (.boxOf (l := 0) .base) .safeBox)
  | .unbox a, _, _, _, v, h => by
    obtain ⟨_, ha⟩ := embed_ok a v h
    obtain ⟨_, ha⟩ := asBox_ok ha
    obtain ⟨_, args⟩ := lastArg (ε := .prog) (B := any) ha rfl
    exact primCall (f := .unbox) (l := 0) (.argsErased .base args) .base
  | .setBox a b, _, _, _, v, h => by
    obtain ⟨_, ha⟩ := embed_ok a v h.1
    obtain ⟨_, ha⟩ := asBox_ok ha
    obtain ⟨_, hb⟩ := embed_ok b v h.2
    obtain ⟨_, args⟩ := lastArg (ε := .prog) (B := base .void) hb rfl
    obtain ⟨_, args⟩ := argAny ha rfl args
    obtain ⟨_, hc⟩ := primCall (f := .setBox) (l := 0) (.argsErased .base args) .base
    exact toAny_ok hc ((Exported.base _).safe _)
  | .callcc f, _, _, _, v, h => by
    obtain ⟨_, hf⟩ := embed_ok f v h
    let escape : Term := pi .many any (ret .prog (base .never))
    have escapeType {Γ : Ctx} : Ok M (.term .erased Γ escape type0 .total Uses.none) := .tele (.telePi (l := 0) .base (.teleRet .base))
    let f : Entry := ⟨.many, any, none, false, false⟩
    let k : Entry := ⟨.many, escape, none, false, false⟩
    have safe {Γ : Ctx} : Ok M (.sub Γ escape any) := .subAny escapeType (.safePi (.safeRet .safeBase))
    obtain ⟨_, hk⟩ := toAny_ok (.var (M := M) (p := .runtime) (Γ := k :: f :: _) (i := 0) (e := k) rfl rfl) safe
    obtain ⟨_, args⟩ := lastArg (ε := .prog) (B := any) hk rfl
    have call := Ok.appAny (.var (M := M) (p := .runtime) (Γ := k :: f :: _) (i := 1) (e := f) rfl rfl) (.pi .ret) args
    have fn := Ok.lam (M := M) (p := .runtime) (T := pi .many escape (ret .prog any)) (s := .type 0) (.telePi (l := 0) escapeType (.teleRet .base))
      (.lamsLam (.lamsBody call rfl) rfl)
    have args := Ok.argsErased (M := M) (p := .runtime) (a := any) (A := type0) (T := pi .many (pi .many (pi .many (var 0) (ret .prog (base .never)))
      (ret .prog (var 1))) (ret .prog (var 1))) .base (.argsTotal (π := .many) (B := any) (ε := .prog) (by decide) fn .argsDone)
    obtain ⟨_, hc⟩ := primCall (f := .callcc) (l := 0) args .base
    exact ⟨_, .letProg (π := .many) (l := 0) (by decide) .base hf hc rfl runsAny⟩
  | .guard t h, _, _, _, v, s => by
    obtain ⟨_, ht⟩ := embed_ok t v s.1
    obtain ⟨_, hh⟩ := embed_ok h (v.plain (e := ⟨.many, any, none, false, false⟩) .any) s.2
    exact ⟨_, .guard ht hh runsAny⟩
  | .makeEffect, Γ, _, _, _, _ => by
    have type : Ok M (.term .erased Γ anyEffect type0 .total Uses.none) := .effect .base constant_ok
    obtain ⟨_, hc⟩ := primCall (M := M) (Γ := Γ) (f := .makeEffect) (l := 0) (.argsErased .base (.argsErased constant_ok .argsDone)) type
    exact toAny_ok hc (.subAny type .safeEffect)
  | .perform f a, _, _, _, v, h => by
    obtain ⟨_, hf⟩ := embed_ok f v h.1
    obtain ⟨_, hf⟩ := asEffect_ok hf
    obtain ⟨_, ha⟩ := embed_ok a v h.2
    exact ⟨_, .perform hf ha runsAny⟩
  | .handle f t e, _, _, _, v, h => by
    obtain ⟨_, hf⟩ := embed_ok f v h.1
    obtain ⟨_, hf⟩ := asEffect_ok hf
    let tag : Entry := ⟨.many, anyEffect, none, false, false⟩
    let request : Entry := ⟨.many, any, none, false, false⟩
    let k : Entry := ⟨.many, anyResume, none, false, false⟩
    have v := v.skip tag
    obtain ⟨_, ht⟩ := embed_ok t v h.2.1
    obtain ⟨_, he⟩ := embed_ok e ((v.plain (e := request) .any).next (e := k) .resume (fun h => by cases h) (fun _ => ⟨rfl, rfl⟩)) h.2.2
    have arms := Ok.armsArm (M := M) (p := .runtime) (π := .many) (l := 0) (Q := any) (F := constant any any) (S := any) (B := any)
      (.var (i := 0) (e := tag) rfl rfl) (.symm (.trans .param .body)) rfl (.resumption .base .base) he rfl .armsDone
    exact ⟨_, .letProg (π := .many) (l := 0) (by decide) (.effect .base constant_ok) hf (.handle ht arms runsAny) rfl runsAny⟩
  | .copy i, _, _, _, v, h => by
    obtain ⟨e, he, _, _, cont⟩ := v i _ h
    obtain ⟨late, ty⟩ := cont rfl
    have hk := Ok.var (M := M) (p := .runtime) he late
    rw [ty] at hk
    have args := Ok.argsTotal (M := M) (π := .many) (T := ret .prog anyResume) (by decide) hk .argsDone
    obtain ⟨_, hc⟩ := primCall (f := .copy) (l := 0) (.argsErased .base (.argsErased .base args)) (.resumption .base .base)
    exact toAny_ok hc (Exported.resume.safe _)
  | .cancel i, _, _, _, v, h => by
    obtain ⟨e, he, _, _, cont⟩ := v i _ h
    obtain ⟨late, ty⟩ := cont rfl
    have hk := Ok.var (M := M) (p := .runtime) he late
    rw [ty] at hk
    have args := Ok.argsTotal (M := M) (π := .many) (T := ret .prog (base .void)) (by decide) hk .argsDone
    obtain ⟨_, hc⟩ := primCall (f := .cancel) (l := 0) (.argsErased .base (.argsErased .base args)) .base
    exact toAny_ok hc ((Exported.base _).safe _)

theorem embeds_ok : ∀ (cs : Codes) {Γ : Ctx} {ρ : Nat → Nat} {Δ : List CodeKind}, Visible M Γ ρ Δ → cs.Scoped M Δ →
    ∃ U, Ok M (.args .runtime Γ (cs.embed ρ) (anyFn cs.length) any .prog U)
  | .nil, _, _, _, _, _ => ⟨_, .argsDone⟩
  | .cons a rest, _, _, _, v, h => by
    obtain ⟨_, ha⟩ := embed_ok a v h.1
    obtain ⟨_, hr⟩ := embeds_ok rest v h.2
    exact argAny ha (anyFn_shift _) hr

end

/-! ## Typed and untyped code together -/

/-- **Untyped code cannot break typed code.** A typed module is accepted, and untyped code uses the definitions of it that `Visible` allows.
Then no value is used against its type, whatever the untyped code does. It cannot name erased definitions. -/
theorem untyped_never_wrong (hM : Accepted M) {items : List Item} {Γ : Ctx} (h : ItemsOk M [] items Γ) {ρ : Nat → Nat} {Δ : List CodeKind}
    (v : Visible M Γ ρ Δ) (hidden : ∀ i (e : Entry), Γ[i]? = some e → e.count = .erased → Avoids ρ i) {c : Code} (hs : c.Scoped M Δ)
    (n : Nat) : (program items (c.embed ρ)).run n ≠ .wrong := by
  obtain ⟨_, hc⟩ := embed_ok c v hs
  exact never_wrong_module hM h hc (fun i e hi he => (counted_of_ok hc rfl i).trans (embed_avoids c (hidden i e hi he))) n

end

end Typekernel.Core
