import Typekernel.RelationRecursion
import Typekernel.Compared

/-!
# How the kernel compares: types that survive evaluation

Evaluation removes `up` and `down`, so its results need not have a type by the rules. `Tracked` is weaker than the rules and stays true: it says for
each call inside of a term which type the function has, and that the arguments belong to it. Two types count as the same here if they have the same
meaning and the same structure.
-/

namespace Typekernel.Core

set_option linter.unusedSectionVars false

variable [Decls]

open Term
open Typekernel.Interp (IsTele)

section
variable {Γ : Ctx} {σ τ ρ : Nat → Term}

theorem Suits.right (h : Suits Γ σ τ) : Suits Γ τ τ := h.symm.left

/-- The variables outside the innermost one. -/
theorem Suits.tail {e : Entry} (h : Suits (e :: Γ) σ τ) : Suits Γ (fun i => σ (i + 1)) fun i => τ (i + 1) := by
  have move (A : Term) (n : Nat) (σ : Nat → Term) : (A.shift (n + 2)).subst σ = (A.shift (n + 1)).subst fun i => σ (i + 1) := by
    simp only [shift, subst_rename]; congr
  refine ⟨⟨fun i e' hi => ?_, fun i e' v hi hv => ?_, fun i e' v hi hv => ?_⟩, fun i e' hi => ?_⟩
  · have := h.fits.typed (i + 1) e' hi; rwa [move, move] at this
  · have := h.fits.fills (i + 1) e' v hi hv; rwa [move] at this
  · have := h.fits.fills' (i + 1) e' v hi hv; rwa [move] at this
  · have := h.same (i + 1) e' hi; rwa [move, move] at this

/-- The innermost variable. -/
theorem Suits.head {π : Count} {A : Term} (h : Suits (plain π A :: Γ) σ τ) : ∃ P, Means (A.subst fun i => σ (i + 1)) P ∧
    Means (A.subst fun i => τ (i + 1)) P ∧ P (σ 0) (τ 0) ∧ Same (A.subst fun i => σ (i + 1)) (A.subst fun i => τ (i + 1)) := by
  have move (σ : Nat → Term) : (A.shift 1).subst σ = A.subst fun i => σ (i + 1) := by simp only [shift, subst_rename]
  obtain ⟨P, h1, h2, h3⟩ := h.fits.typed 0 _ rfl
  have h4 := h.same 0 _ rfl
  rw [show (plain π A).ty.shift (0 + 1) = A.shift 1 from rfl, move] at h1 h2 h4
  rw [move] at h4
  exact ⟨P, h1, h2, h3 rfl, h4⟩

theorem split_env (σ : Nat → Term) : σ = Typekernel.cons (σ 0) fun i => σ (i + 1) := by funext i; cases i <;> rfl
end

/-! ## Equality in a context -/

/-- `A` and `B` are the same type for all values of the variables. -/
def SameIn (Γ : Ctx) (A B : Term) : Prop := ∀ σ τ, Suits Γ σ τ → Same (A.subst σ) (B.subst τ)

/-- `a` and `b` are equal at the type `A` for all values of the variables. -/
def EqualIn (Γ : Ctx) (a b A : Term) : Prop := ∀ σ τ, Suits Γ σ τ → Related σ τ a b A

section
variable {Γ : Ctx} {A B C a b c : Term}

theorem SameIn.symm (h : SameIn Γ A B) : SameIn Γ B A := fun σ τ f => (h τ σ f.symm).symm
theorem SameIn.trans (h : SameIn Γ A B) (h' : SameIn Γ B C) : SameIn Γ A C := fun σ τ f => (h σ σ f.left).trans (h' σ τ f)
theorem SameIn.left (h : SameIn Γ A B) : SameIn Γ A A := h.trans h.symm
theorem SameIn.right (h : SameIn Γ A B) : SameIn Γ B B := h.symm.left

theorem SameIn.equal (h : SameIn Γ A B) (e : Equal Γ B C) : SameIn Γ A C := fun σ τ f => (h σ τ f).join (.refl _) (e.join f.fits.fills')

theorem EqualIn.conv (h : EqualIn Γ a b A) (s : SameIn Γ A B) : EqualIn Γ a b B := by
  intro σ τ f
  obtain ⟨P, h1, _, h3⟩ := h σ τ f
  obtain ⟨P1, h4, h5⟩ := (s σ σ f.left).means
  obtain ⟨P2, h6, h7⟩ := (s σ τ f).means
  cases h1.unique h4
  cases h1.unique h6
  exact ⟨P, h5, h7, h3⟩

theorem EqualIn.symm (h : EqualIn Γ a b A) : EqualIn Γ b a A := by
  intro σ τ f
  obtain ⟨P, h1, h2, h3⟩ := h τ σ f.symm
  exact ⟨P, h2, h1, h1.good.1 _ _ h3⟩

theorem EqualIn.trans (h : EqualIn Γ a b A) (h' : EqualIn Γ b c A) : EqualIn Γ a c A := by
  intro σ τ f
  obtain ⟨P, h1, h2, h3⟩ := h σ τ f
  obtain ⟨Q, h4, _, h6⟩ := h' τ τ f.right
  cases h2.unique h4
  exact ⟨P, h1, h2, h1.good.2.1 _ _ _ h3 h6⟩

theorem EqualIn.left (h : EqualIn Γ a b A) : EqualIn Γ a a A := h.trans h.symm

theorem EqualIn.equal (h : EqualIn Γ a b A) (e : Equal Γ b c) : EqualIn Γ a c A := fun σ τ f => (h σ τ f).join (.refl _) (e.join f.fits.fills')
theorem EqualIn.equalLeft (h : EqualIn Γ a b A) (e : Equal Γ a c) : EqualIn Γ c b A := (h.symm.equal e).symm

end

/-! ## Terms whose calls are typed -/

/-- Forms that `compare` does not look into. They are only known to belong to their type. -/
def closedForm : Term → Bool
  | .var _ => false
  | .atom a => match a with
    | .refl => true
    | _ => false
  | .node g _ _ => match g with
    | .app .total | .field _ | .letIn _ .total | .ite | .mat _ | .fix _ | .again _ | .body _ | .up | .the | .down | .nullable | .boxOf | .resumption | .effect | .eq | .all | .ret _ => false
    | _ => true
  | .bind g _ _ => match g with
    | .lam _ | .pi _ | .such => false
    | _ => true

/-- `S` is the type of a total function without parameters whose result has the type `B`. -/
inductive Gives : Term → Term → Prop where
  | ret (B r) : Gives (node (.ret .total) B r) B
  | all (B r) : Gives (node .all B r) B

/-- What `Tracked` can say. -/
inductive Seen where
  | term (Γ : Ctx) (t A : Term)
  /-- A function below some of its parameters. -/
  | fn (Γ : Ctx) (t T : Term)
  /-- A function of type `T` can take the arguments `as`, and then has the type `S`. -/
  | args (Γ : Ctx) (as T S : Term)
  | type (Γ : Ctx) (A : Term)
  | tele (Γ : Ctx) (T : Term)

/-- The proof that an equation holds which can be seen by evaluation. -/
abbrev shown : Term := proof (atom .refl)

/-- The statement `P` is true. -/
def Holds (P : Term) : Prop := ∃ R, Means P R ∧ R shown shown

/-- The test `v` has a result. If it counts as true then `P` holds, and otherwise `Q`. -/
def Decides (Γ : Ctx) (v P Q : Term) : Prop := ∀ σ τ, Suits Γ σ τ → ∃ w w' s, Steps (v.subst σ) w ∧ Steps (v.subst τ) w' ∧ w.shape = some s ∧
  w'.shape = some s ∧ (s.truthy = true ↔ Holds (P.subst σ)) ∧ (s.truthy = false ↔ Holds (Q.subst σ))

/-- Terms that are equal at `A` are equal at `B`. -/
def Wider (Γ : Ctx) (A B : Term) : Prop := ∀ σ τ, Suits Γ σ τ → ∀ P Q, Means (A.subst σ) P → Means (B.subst σ) Q → ∀ x y, P x y → Q x y

/-- The type of the arm for the constructor `C`, which has the number `i`, in a `match` on `v`. `T` is the type of `C` after the parameters `ps`. -/
abbrev armFor (d i : Nat) (C : Ctor) (T v B ps : Term) : Term := armType .total T (some v) B (app (atom (.ctor d i C.cells)) ps)

inductive Tracked (M : Module) : Seen → Prop where
  | conv {Γ t A B} : Tracked M (.term Γ t A) → SameIn Γ A B → Tracked M (.term Γ t B)
  | var {Γ i} {e : Entry} : Γ[i]? = some e → e.late = false → Tracked M (.term Γ (var i) (e.ty.shift (i + 1)))
  | atom {Γ a T} : atomType M a = some T → (∀ σ, T.subst σ = T) → (∃ P, Means T P ∧ P (atom a) (atom a)) → Same T T → Tracked M (.term Γ (atom a) T)
  | fn {Γ t T e} : Tracked M (.fn Γ t T) → T.ending = some e → EqualIn Γ t t T → SameIn Γ T T → Tracked M (.term Γ t T)
  | app {Γ f as T S B} : Tracked M (.term Γ f T) → IsTele T → Tracked M (.args Γ as T S) → Gives S B → EqualIn Γ (app f as) (app f as) B → SameIn Γ B B →
      Tracked M (.term Γ (app f as) B)
  | field {Γ v d ps T A i} {D : Data} {C : Ctor} : Tracked M (.term Γ v (dataType d ps)) → M.data d = some D → D.ctors = [C] → (∀ σ, C.ty.subst σ = C.ty) →
      ps.applyType C.ty = some T → ps.argCount ≤ i → fieldAt v (i - ps.argCount) ps.argCount T = some A → EqualIn Γ (field i v) (field i v) A → SameIn Γ A A →
      Tracked M (.term Γ (Term.field i v) A)
  | up {Γ v A B} : Tracked M (.term Γ v A) → Wider Γ A B → SameIn Γ B B → Tracked M (.term Γ (Term.up B v) B)
  | the {Γ v B} : Tracked M (.term Γ v B) → Tracked M (.type Γ B) → SameIn Γ B B → Tracked M (.term Γ (Term.the B v) B)
  | letIn {Γ π A v u B} : Tracked M (.term Γ (u.inst v) B) → Tracked M (.term Γ (Term.letIn π A v u) B)
  | ite {Γ v P t Q u B} : Tracked M (.type Γ P) → Tracked M (.type Γ Q) → Decides Γ v P Q → Tracked M (.term (plain .erased P :: Γ) t (B.shift 1)) →
      Tracked M (.term (plain .erased Q :: Γ) u (B.shift 1)) → EqualIn Γ (Term.ite v P t Q u) (Term.ite v P t Q u) B → SameIn Γ B B →
      Tracked M (.term Γ (Term.ite v P t Q u) B)
  | mat {Γ k v d ps arms B} {D : Data} : Tracked M (.term Γ v (dataType d ps)) → M.data d = some D → D.frozen = true →
      (∀ (i : Nat) (C : Ctor), D.ctors[i]? = some C → ∃ T arm, (∀ σ, C.ty.subst σ = C.ty) ∧ ps.applyType C.ty = some T ∧ Telescope T ∧ IsArgs ps ∧
        k = ps.argCount ∧ arms.nthCase i = some arm) →
      (∀ (i : Nat) (C : Ctor) (T arm : Term), D.ctors[i]? = some C → ps.applyType C.ty = some T → arms.nthCase i = some arm → Tracked M (.term Γ arm (armFor d i C T v B ps))) →
      EqualIn Γ (Term.mat k v arms) (Term.mat k v arms) B → SameIn Γ B B → Tracked M (.term Γ (Term.mat k v arms) B)
  /-- The body gets the function itself as its last argument, which takes one more argument, a proof of the type `Y`. -/
  | fix {Γ F T Y} : Tracked M (.term Γ F (addLast .many (addLast .erased Y (T.shift T.pis)) T)) → TotalType T → EqualIn Γ (Term.fix T.pis F) (Term.fix T.pis F) T → SameIn Γ T T →
      Tracked M (.term Γ (Term.fix T.pis F) T)
  | again {Γ F T Y} : Tracked M (.term Γ (Term.fix T.pis F) T) → TotalType T → EqualIn Γ (Term.again T.pis F) (Term.again T.pis F) (addLast .erased Y T) →
      SameIn Γ (addLast .erased Y T) (addLast .erased Y T) → Tracked M (.term Γ (Term.again T.pis F) (addLast .erased Y T))
  | written {Γ t B} : written t = some B → EqualIn Γ t t B → SameIn Γ B B → Tracked M (.term Γ t B)
  | other {Γ t A} : closedForm t = true → EqualIn Γ t t A → SameIn Γ A A → Tracked M (.term Γ t A)
  -- Types
  | function {Γ T e s} : Tracked M (.tele Γ T) → T.ending = some e → EqualIn Γ T T (Term.sort s) → Tracked M (.term Γ T (Term.sort s))
  | nullable {Γ A r s} : Tracked M (.type Γ A) → EqualIn Γ (node .nullable A r) (node .nullable A r) (Term.sort s) → Tracked M (.term Γ (node .nullable A r) (Term.sort s))
  | boxOf {Γ A r s} : Tracked M (.type Γ A) → EqualIn Γ (node .boxOf A r) (node .boxOf A r) (Term.sort s) → Tracked M (.term Γ (node .boxOf A r) (Term.sort s))
  | resumption {Γ R B s} : Tracked M (.type Γ R) → Tracked M (.type Γ B) → EqualIn Γ (resumption R B) (resumption R B) (Term.sort s) →
      Tracked M (.term Γ (resumption R B) (Term.sort s))
  | effect {Γ Q F s} : Tracked M (.type Γ Q) → Tracked M (.term Γ F (pi .many Q (ret .total type0))) → EqualIn Γ (effect Q F) (effect Q F) (Term.sort s) →
      Tracked M (.term Γ (effect Q F) (Term.sort s))
  | eq {Γ A a b s} : Tracked M (.type Γ A) → Tracked M (.term Γ a A) → Tracked M (.term Γ b A) → EqualIn Γ (eq A a b) (eq A a b) (Term.sort s) →
      Tracked M (.term Γ (eq A a b) (Term.sort s))
  | such {Γ A test s} : Tracked M (.type Γ A) → Tracked M (.term (plain .many A :: Γ) test (base .bool)) → EqualIn Γ (such A test) (such A test) (Term.sort s) →
      Tracked M (.term Γ (such A test) (Term.sort s))
  -- Functions
  | lam {Γ π A t T} : Tracked M (.type Γ A) → Tracked M (.fn (plain π A :: Γ) t T) → Tracked M (.fn Γ (lam π A t) (pi π A T))
  | body {Γ t r S B} : Tracked M (.term Γ t B) → Gives S B → Tracked M (.fn Γ (node (.body .total) t r) S)
  | program {Γ t r B r'} : Tracked M (.fn Γ (node (.body .prog) t r) (node (.ret .prog) B r'))
  | done {Γ T} : Tracked M (.args Γ done T T)
  | arg {Γ π a as A T S} : Tracked M (.term Γ a A) → Tracked M (.args Γ as (T.inst a) S) → Tracked M (.args Γ (arg π a as) (pi π A T) S)
  | type {Γ A s} : Tracked M (.term Γ A (Term.sort s)) → Tracked M (.type Γ A)
  | pi {Γ π A T} : Tracked M (.type Γ A) → Tracked M (.tele (plain π A :: Γ) T) → Tracked M (.tele Γ (pi π A T))
  | ret {Γ ε B r} : Tracked M (.type Γ B) → Tracked M (.tele Γ (node (.ret ε) B r))
  | all {Γ B r l} : Tracked M (.term Γ B (Term.sort (.prop l))) → Tracked M (.tele Γ (node .all B r))

section
variable {M : Module} {Γ Δ : Ctx} {t a A B T : Term}

/-- A tracked term belongs to its type. -/
theorem Tracked.equal (h : Tracked M (.term Γ t A)) : EqualIn Γ t t A := by
  generalize hj : Seen.term Γ t A = j at h
  induction h generalizing t A with
  | conv _ s ih => cases hj; exact (ih rfl).conv s
  | var hi hl => cases hj; intro σ τ f; obtain ⟨P, h1, h2, h3⟩ := f.fits.typed _ _ hi; exact ⟨P, h1, h2, h3 hl⟩
  | atom _ closed h _ =>
    cases hj
    intro σ τ _
    obtain ⟨P, hP, h⟩ := h
    exact ⟨P, by rwa [closed], by rwa [closed], h⟩
  | fn _ _ h _ | app _ _ _ _ h _ | field _ _ _ _ _ _ _ h _ | written _ h _ | other _ h _ | ite _ _ _ _ _ h _ | mat _ _ _ _ _ h _ | fix _ _ h _ | again _ _ h _ | function _ _ h | nullable _ h | boxOf _ h | resumption _ _ h | effect _ _ h | eq _ _ _ h | such _ _ h =>
    cases hj; exact h
  | @letIn _ π T v u _ _ ih =>
    cases hj
    have step : Equal Γ (u.inst v) (Term.letIn π T v u) := .symm .letIn
    exact ((ih rfl).equal step).equalLeft step
  | @the _ v B _ _ _ ih _ =>
    cases hj
    have step : Equal Γ v (Term.the B v) := .symm .the
    exact ((ih rfl).equal step).equalLeft step
  | up _ wide s ih =>
    cases hj
    intro σ τ f
    obtain ⟨P, h1, _, h3⟩ := ih rfl σ τ f
    obtain ⟨Q, h4, h5⟩ := (s σ τ f).means
    exact ⟨Q, h4, h5, h4.good.join (wide σ τ f P Q h1 h4 _ _ h3) (Join.one (.up (.refl _))).symm (Join.one (.up (.refl _))).symm⟩
  | _ => cases hj

/-- The type of a tracked term is the same as itself. -/
theorem Tracked.sameType (h : Tracked M (.term Γ t A)) : SameIn Γ A A := by
  generalize hj : Seen.term Γ t A = j at h
  induction h generalizing t A with
  | conv _ s => cases hj; exact s.right
  | var hi => cases hj; exact fun σ τ f => f.same _ _ hi
  | atom _ closed _ same => cases hj; intro σ τ _; rw [closed, closed]; exact same
  | fn _ _ _ s | app _ _ _ _ _ s | field _ _ _ _ _ _ _ _ s | up _ _ s | the _ _ s | ite _ _ _ _ _ _ s | mat _ _ _ _ _ _ s | fix _ _ _ s | again _ _ _ s | written _ _ s | other _ _ s =>
    cases hj; exact s
  | letIn _ ih => cases hj; exact ih rfl
  | function | nullable | boxOf | resumption | effect | eq | such => cases hj; exact fun _ _ _ => Same.sort _
  | _ => cases hj

/-! ### Changing the variables -/

/-- `θ` gives each variable of `Δ` a value that is right in `Γ`. -/
structure Moves (M : Module) (Γ : Ctx) (θ : Nat → Term) (Δ : Ctx) : Prop where
  suits : ∀ σ τ, Suits Γ σ τ → Suits Δ (fun i => (θ i).subst σ) fun i => (θ i).subst τ
  vars : ∀ (i : Nat) (e : Entry), Δ[i]? = some e → e.late = false → Tracked M (.term Γ (θ i) ((e.ty.shift (i + 1)).subst θ))

theorem SameIn.move {θ : Nat → Term} (h : SameIn Δ A B) (m : ∀ σ τ, Suits Γ σ τ → Suits Δ (fun i => (θ i).subst σ) fun i => (θ i).subst τ) :
    SameIn Γ (A.subst θ) (B.subst θ) := fun σ τ f => by rw [subst_subst, subst_subst]; exact h _ _ (m σ τ f)

theorem EqualIn.move {θ : Nat → Term} {a b : Term} (h : EqualIn Δ a b A) (m : ∀ σ τ, Suits Γ σ τ → Suits Δ (fun i => (θ i).subst σ) fun i => (θ i).subst τ) :
    EqualIn Γ (a.subst θ) (b.subst θ) (A.subst θ) := fun σ τ f => by
  unfold Related
  rw [subst_subst, subst_subst, subst_subst, subst_subst]
  exact h _ _ (m σ τ f)

theorem suits_lift {θ : Nat → Term} {π : Count} (m : ∀ σ τ, Suits Γ σ τ → Suits Δ (fun i => (θ i).subst σ) fun i => (θ i).subst τ) :
    ∀ σ τ, Suits (plain π (A.subst θ) :: Γ) σ τ → Suits (plain π A :: Δ) (fun i => (liftSubst θ i).subst σ) fun i => (liftSubst θ i).subst τ := by
  intro σ τ f
  have form (σ : Nat → Term) : (fun i => (liftSubst θ i).subst σ) = Typekernel.cons (σ 0) fun i => (θ i).subst fun j => σ (j + 1) := by
    funext i
    cases i with
    | zero => rfl
    | succ i => simp only [liftSubst, subst_rename, Typekernel.cons]
  obtain ⟨P, h1, h2, h3, h4⟩ := f.head
  rw [subst_subst] at h1 h2
  rw [subst_subst, subst_subst] at h4
  rw [form, form]
  exact (m _ _ f.tail).cons h1 h2 h4 h3

theorem closedForm_subst (θ : Nat → Term) (h : closedForm t = true) : closedForm (t.subst θ) = true := by
  cases t with
  | var => cases h
  | atom => exact h
  | node g a b => exact h
  | bind g a b => exact h

theorem written_subst (θ : Nat → Term) (h : Core.written t = some B) : Core.written (t.subst θ) = some (B.subst θ) := by
  unfold Core.written at h
  split at h <;> cases h <;> rfl

theorem Gives.subst {S : Term} (h : Gives S B) (θ : Nat → Term) : Gives (S.subst θ) (B.subst θ) := by cases h <;> constructor

theorem applyType_subst (θ : Nat → Term) {ps : Term} : ∀ {T0 T : Term}, ps.applyType T0 = some T → (ps.subst θ).applyType (T0.subst θ) = some (T.subst θ) ∧
    (ps.subst θ).argCount = ps.argCount := by
  induction ps with
  | node g a rest _ ih =>
    intro T0 T h
    unfold applyType at h
    split at h
    · rename_i e; cases e
      have h := ih h
      rw [inst_subst] at h
      exact ⟨h.1, congrArg (· + 1) h.2⟩
    · rename_i e; cases e
    · cases h
  | atom a =>
    intro T0 T h
    unfold applyType at h
    split at h
    · rename_i e; cases e
    · rename_i e; cases e; cases h; exact ⟨rfl, rfl⟩
    · cases h
  | _ => intro T0 T h; cases h

theorem fieldAt_zero {v T A : Term} {j : Nat} (h : fieldAt v 0 j T = some A) : ∃ π S, T = Term.pi π A S := by
  cases T with
  | bind g B S =>
    cases g with
    | pi π => simp only [fieldAt, Option.some.injEq] at h; exact ⟨π, S, by rw [h]⟩
    | _ => simp only [fieldAt, reduceCtorEq] at h
  | _ => simp only [fieldAt, reduceCtorEq] at h

theorem fieldAt_succ {v T A : Term} {k j : Nat} (h : fieldAt v (k + 1) j T = some A) :
    ∃ π B S, T = Term.pi π B S ∧ fieldAt v k (j + 1) (S.inst (Term.field j v)) = some A := by
  cases T with
  | bind g B S =>
    cases g with
    | pi π => simp only [fieldAt] at h; exact ⟨π, B, S, rfl, h⟩
    | _ => simp only [fieldAt, reduceCtorEq] at h
  | _ => simp only [fieldAt, reduceCtorEq] at h

theorem fieldAt_subst (θ : Nat → Term) {v : Term} : ∀ {k j : Nat} {T A : Term}, fieldAt v k j T = some A → fieldAt (v.subst θ) k j (T.subst θ) = some (A.subst θ) := by
  intro k
  induction k with
  | zero => intro j T A h; obtain ⟨π, S, rfl⟩ := fieldAt_zero h; rfl
  | succ k ih =>
    intro j T A h
    obtain ⟨π, B, S, rfl, h⟩ := fieldAt_succ h
    have := ih h
    rw [inst_subst] at this
    exact this

theorem pis_subst_total {T : Term} (h : TotalType T) : ∀ θ, (T.subst θ).pis = T.pis ∧ TotalType (T.subst θ) := by
  induction h with
  | ret => exact fun _ => ⟨rfl, .ret⟩
  | all => exact fun _ => ⟨rfl, .all⟩
  | pi _ ih => exact fun _ => ⟨congrArg (· + 1) (ih _).1, .pi (ih _).2⟩

/-- Goes below `n` binders. -/
def liftMany : Nat → (Nat → Term) → Nat → Term
  | 0, θ => θ
  | n + 1, θ => liftMany n (liftSubst θ)

theorem addLast_lift {T : Term} (h : TotalType T) (π : Count) : ∀ (S : Term) (θ : Nat → Term),
    (addLast π S T).subst θ = addLast π (S.subst (liftMany T.pis θ)) (T.subst θ) := by
  induction h with
  | ret | all => intro S θ; simp only [addLast, Term.subst, shift_subst, Term.pis, liftMany]
  | pi _ ih => intro S θ; simp only [addLast, Term.subst, ih, Term.pis, liftMany]

theorem liftMany_shift (t : Term) : ∀ (n : Nat) (θ : Nat → Term), (t.shift n).subst (liftMany n θ) = (t.subst θ).shift n := by
  intro n
  induction n generalizing t with
  | zero => intro θ; rw [shift_zero, shift_zero]; rfl
  | succ n ih =>
    intro θ
    have split (t : Term) : t.shift (n + 1) = (t.shift 1).shift n := by simp only [shift, rename_rename]; congr; funext i; omega
    rw [split, split, show liftMany (n + 1) θ = liftMany n (liftSubst θ) from rfl, ih, shift_subst]

theorem addLast_subst {T : Term} (h : TotalType T) (π : Count) : ∀ (S : Term) (θ : Nat → Term), ∃ S', (addLast π S T).subst θ = addLast π S' (T.subst θ) := by
  induction h with
  | ret =>
    intro S θ
    exact ⟨S.subst θ, by simp only [addLast, Term.subst, shift_subst]⟩
  | all =>
    intro S θ
    exact ⟨S.subst θ, by simp only [addLast, Term.subst, shift_subst]⟩
  | pi _ ih => intro S θ; obtain ⟨S', h⟩ := ih S (liftSubst θ); exact ⟨S', by simp only [addLast, Term.subst, h]⟩

/-- What it means to change the variables of a statement, for some class of changes. -/
def Moved (M : Module) (K : Ctx → (Nat → Term) → Ctx → Prop) : Seen → Prop
  | .term Δ t A => ∀ Γ θ, K Γ θ Δ → Tracked M (.term Γ (t.subst θ) (A.subst θ))
  | .fn Δ t T => ∀ Γ θ, K Γ θ Δ → Tracked M (.fn Γ (t.subst θ) (T.subst θ))
  | .args Δ as T S => ∀ Γ θ, K Γ θ Δ → Tracked M (.args Γ (as.subst θ) (T.subst θ) (S.subst θ))
  | .type Δ A => ∀ Γ θ, K Γ θ Δ → Tracked M (.type Γ (A.subst θ))
  | .tele Δ T => ∀ Γ θ, K Γ θ Δ → Tracked M (.tele Γ (T.subst θ))

theorem Tracked.moved {K : Ctx → (Nat → Term) → Ctx → Prop} (lift : ∀ {Γ θ Δ π A}, K Γ θ Δ → K (plain π (A.subst θ) :: Γ) (liftSubst θ) (plain π A :: Δ))
    (ok : ∀ {Γ θ Δ}, K Γ θ Δ → Moves M Γ θ Δ) {j : Seen} (h : Tracked M j) : Moved M K j := by
  induction h with
  | conv _ s ih => exact fun Γ θ k => .conv (ih Γ θ k) (s.move (ok k).suits)
  | var hi hl => exact fun Γ θ k => (ok k).vars _ _ hi hl
  | atom h closed typed same => intro Γ θ k; rw [closed]; exact .atom h closed typed same
  | fn _ hb h s ih => exact fun Γ θ k => .fn (ih Γ θ k) (ending_subst hb) (h.move (ok k).suits) (s.move (ok k).suits)
  | app _ hb _ gives h s ihf ihas => exact fun Γ θ k => .app (ihf Γ θ k) (isTele_subst hb θ) (ihas Γ θ k) (gives.subst θ) (h.move (ok k).suits) (s.move (ok k).suits)
  | field _ hD hC closed hT le hA h s ih =>
    intro Γ θ k
    have applied := applyType_subst θ hT
    rw [closed] at applied
    refine .field (ih Γ θ k) hD hC closed applied.1 (applied.2 ▸ le) ?_ (h.move (ok k).suits) (s.move (ok k).suits)
    rw [applied.2]
    exact fieldAt_subst θ hA
  | the _ _ s ih ihB => exact fun Γ θ k => .the (ih Γ θ k) (ihB Γ θ k) (s.move (ok k).suits)
  | up _ wide s ih => exact fun Γ θ k => .up (ih Γ θ k) (fun σ τ f => by rw [subst_subst, subst_subst]; exact wide _ _ ((ok k).suits σ τ f)) (s.move (ok k).suits)
  | @letIn Γ' π A v u B _ ih =>
    intro Γ θ k
    have := ih Γ θ k
    rw [inst_subst] at this
    exact .letIn this
  | ite _ _ decides _ _ h s ihP ihQ iht ihu =>
    intro Γ θ k
    have ht := iht _ _ (lift k)
    have hu := ihu _ _ (lift k)
    rw [shift_subst] at ht hu
    refine .ite (ihP Γ θ k) (ihQ Γ θ k) (fun σ τ f => ?_) ht hu (h.move (ok k).suits) (s.move (ok k).suits)
    rw [subst_subst, subst_subst, subst_subst, subst_subst]
    exact decides _ _ ((ok k).suits σ τ f)
  | mat _ hD frozen exist _ h s ihv iharms =>
    intro Γ θ k
    refine .mat (ihv Γ θ k) hD frozen (fun i C hC => ?_) (fun i C T' arm' hC hT' harm' => ?_) (h.move (ok k).suits) (s.move (ok k).suits)
    · obtain ⟨T, arm, closed, hT, ht, hps, count, harm⟩ := exist i C hC
      have applied := (applyType_subst θ hT).1
      rw [closed] at applied
      exact ⟨_, _, closed, applied, ht.subst θ, hps.subst θ, count.trans (argCount_subst hps θ).symm, nthCase_subst θ harm⟩
    · obtain ⟨T, arm, closed, hT, ht, hps, _, harm⟩ := exist i C hC
      have applied := (applyType_subst θ hT).1
      rw [closed] at applied
      cases applied.symm.trans hT'
      cases (nthCase_subst θ harm).symm.trans harm'
      have := iharms i C T arm hC hT harm Γ θ k
      rw [armType_subst ht _ _ _ _ _ _ hps] at this
      exact this
  | @fix _ F T Y _ total h s ih =>
    intro Γ θ k
    have := ih Γ θ k
    rw [addLast_lift total] at this
    have shifted : TotalType (T.shift T.pis) := total.rename _
    obtain ⟨Y', y⟩ := addLast_subst shifted .erased Y (liftMany T.pis θ)
    rw [y, liftMany_shift] at this
    have h := h.move (ok k).suits
    have form := (pis_subst_total total θ).1
    show Tracked M (.term Γ (Term.fix _ (_ : Term)) _)
    rw [← form]
    rw [← form] at this
    refine .fix this (pis_subst_total total θ).2 ?_ (s.move (ok k).suits)
    rw [form]
    exact h
  | again _ total h s ih =>
    intro Γ θ k
    have this := ih Γ θ k
    have h := h.move (ok k).suits
    have s := s.move (ok k).suits
    obtain ⟨Y', y⟩ := addLast_subst total .erased _ θ
    rw [y] at h s
    have form := (pis_subst_total total θ).1
    show Tracked M (.term Γ (Term.again _ (_ : Term)) _)
    rw [y]
    change Tracked M (.term Γ (Term.fix _ _) _) at this
    change EqualIn Γ (Term.again _ _) (Term.again _ _) _ at h
    rw [← form] at this h ⊢
    exact .again this (pis_subst_total total θ).2 h s
  | written hw h s => exact fun Γ θ k => .written (written_subst θ hw) (h.move (ok k).suits) (s.move (ok k).suits)
  | other hc h s => exact fun Γ θ k => .other (closedForm_subst θ hc) (h.move (ok k).suits) (s.move (ok k).suits)
  | function _ hb h ih => exact fun Γ θ k => .function (ih Γ θ k) (ending_subst hb) (h.move (ok k).suits)
  | nullable _ h ih => exact fun Γ θ k => .nullable (ih Γ θ k) (h.move (ok k).suits)
  | boxOf _ h ih => exact fun Γ θ k => .boxOf (ih Γ θ k) (h.move (ok k).suits)
  | resumption _ _ h ih1 ih2 => exact fun Γ θ k => .resumption (ih1 Γ θ k) (ih2 Γ θ k) (h.move (ok k).suits)
  | effect _ _ h ih1 ih2 => exact fun Γ θ k => .effect (ih1 Γ θ k) (ih2 Γ θ k) (h.move (ok k).suits)
  | eq _ _ _ h ih1 ih2 ih3 => exact fun Γ θ k => .eq (ih1 Γ θ k) (ih2 Γ θ k) (ih3 Γ θ k) (h.move (ok k).suits)
  | such _ _ h ih1 ih2 => exact fun Γ θ k => .such (ih1 Γ θ k) (ih2 _ _ (lift k)) (h.move (ok k).suits)
  | lam _ _ ih1 ih2 => exact fun Γ θ k => .lam (ih1 Γ θ k) (ih2 _ _ (lift k))
  | body _ gives ih => exact fun Γ θ k => .body (ih Γ θ k) (gives.subst θ)
  | program => exact fun Γ θ k => .program
  | done => exact fun Γ θ k => .done
  | arg _ _ ih1 ih2 =>
    intro Γ θ k
    have := ih2 Γ θ k
    rw [inst_subst] at this
    exact .arg (ih1 Γ θ k) this
  | type _ ih => exact fun Γ θ k => .type (ih Γ θ k)
  | pi _ _ ih1 ih2 => exact fun Γ θ k => .pi (ih1 Γ θ k) (ih2 _ _ (lift k))
  | ret _ ih => exact fun Γ θ k => .ret (ih Γ θ k)
  | all _ ih => exact fun Γ θ k => .all (ih Γ θ k)

theorem shift_liftSubst (A : Term) (n : Nat) (θ : Nat → Term) : (A.shift (n + 2)).subst (liftSubst θ) = ((A.shift (n + 1)).subst θ).shift 1 := by
  simp only [shift, subst_rename, rename_subst]
  congr

theorem shift_one_liftSubst (A : Term) (θ : Nat → Term) : (A.shift 1).subst (liftSubst θ) = (A.subst θ).shift 1 := by
  simp only [shift, subst_rename, rename_subst]
  congr

/-- A change that only renames variables. -/
def Renames (Γ : Ctx) (θ : Nat → Term) (Δ : Ctx) : Prop := (∀ σ τ, Suits Γ σ τ → Suits Δ (fun i => (θ i).subst σ) fun i => (θ i).subst τ) ∧
  ∀ (i : Nat) (e : Entry), Δ[i]? = some e → e.late = false → ∃ (j : Nat) (e' : Entry), θ i = var j ∧ Γ[j]? = some e' ∧ e'.late = false ∧
    e'.ty.shift (j + 1) = (e.ty.shift (i + 1)).subst θ

theorem Renames.moves {θ : Nat → Term} (h : Renames Γ θ Δ) : Moves M Γ θ Δ :=
  ⟨h.1, fun i e hi hl => by obtain ⟨j, e', h1, h2, h3, h4⟩ := h.2 i e hi hl; rw [h1, ← h4]; exact .var h2 h3⟩

theorem Renames.lift {θ : Nat → Term} {π : Count} (h : Renames Γ θ Δ) : Renames (plain π (A.subst θ) :: Γ) (liftSubst θ) (plain π A :: Δ) := by
  refine ⟨suits_lift h.1, fun i e hi hl => ?_⟩
  cases i with
  | zero => cases hi; exact ⟨0, _, rfl, rfl, rfl, (shift_one_liftSubst A θ).symm⟩
  | succ i =>
    obtain ⟨j, e', h1, h2, h3, h4⟩ := h.2 i e hi hl
    refine ⟨j + 1, e', by simp only [liftSubst, h1, rename], h2, h3, ?_⟩
    rw [shift_liftSubst, ← h4]
    simp only [shift, rename_rename]
    congr

/-- One more variable. -/
theorem weakens (e : Entry) : Renames (e :: Γ) (fun i => var (i + 1)) Γ := by
  refine ⟨fun σ τ f => f.tail, fun i e' hi hl => ⟨i + 1, e', rfl, hi, hl, ?_⟩⟩
  rw [← rename_eq_subst]
  simp only [shift, rename_rename]
  congr

theorem shift_eq_subst (t : Term) (n : Nat) : t.shift n = t.subst fun i => var (i + n) := rename_eq_subst t _

theorem Tracked.weaken (h : Tracked M (.term Γ t A)) (e : Entry) : Tracked M (.term (e :: Γ) (t.shift 1) (A.shift 1)) := by
  rw [shift_eq_subst, shift_eq_subst]
  exact h.moved (K := Renames) Renames.lift Renames.moves _ _ (weakens e)

theorem SameIn.weaken (h : SameIn Γ A B) (e : Entry) : SameIn (e :: Γ) (A.shift 1) (B.shift 1) := by
  rw [shift_eq_subst, shift_eq_subst]; exact h.move (weakens e).1

theorem Moves.lift {θ : Nat → Term} {π : Count} (h : Moves M Γ θ Δ) : Moves M (plain π (A.subst θ) :: Γ) (liftSubst θ) (plain π A :: Δ) := by
  refine ⟨suits_lift h.suits, fun i e hi hl => ?_⟩
  cases i with
  | zero =>
    cases hi
    rw [show (plain π A).ty.shift (0 + 1) = A.shift 1 from rfl, shift_one_liftSubst]
    exact .var (i := 0) (e := plain π (A.subst θ)) rfl rfl
  | succ i => rw [shift_liftSubst]; exact (h.vars i e hi hl).weaken _

/-- **Tracked terms stay tracked when their variables get values.** -/
theorem Tracked.move {j : Seen} (h : Tracked M j) : Moved M (Moves M) j := h.moved Moves.lift id

/-- One value for the innermost variable. -/
theorem Tracked.single {π : Count} (h : Tracked M (.term Γ a A)) (s : SameIn Γ A A) : Moves M Γ (Term.single a) (plain π A :: Γ) := by
  have form (σ : Nat → Term) : (fun i => (Term.single a i).subst σ) = Typekernel.cons (a.subst σ) σ := by funext i; cases i <;> rfl
  refine ⟨fun σ τ f => ?_, fun i e hi hl => ?_⟩
  · obtain ⟨P, h1, h2, h3⟩ := h.equal σ τ f
    rw [form, form]
    exact f.cons h1 h2 (s σ τ f) h3
  · have back (A : Term) (n : Nat) : (A.shift (n + 1)).subst (Term.single a) = A.shift n := by
      simp only [shift, subst_rename]; exact (rename_eq_subst A _).symm
    cases i with
    | zero => cases hi; rw [show (plain π A).ty.shift (0 + 1) = A.shift (0 + 1) from rfl, back, shift_zero]; exact h
    | succ i => rw [back]; exact .var hi hl

/-- A variable may get another type that is the same. -/
theorem SameIn.moves {π ρ : Count} (h : SameIn Γ A B) : Moves M (plain π A :: Γ) var (plain ρ B :: Γ) := by
  refine ⟨fun σ τ f => ?_, fun i e hi hl => ?_⟩
  · obtain ⟨P, h1, h2, h3, h4⟩ := f.head
    have f' := f.tail
    obtain ⟨P1, p1, p2⟩ := (h _ _ f'.left).means
    obtain ⟨P2, p3, p4⟩ := (h _ _ f').means
    cases h1.unique p1
    cases h1.unique p3
    show Suits _ σ τ
    rw [split_env σ, split_env τ]
    exact f'.cons p2 p4 (h.right _ _ f') h3
  · rw [subst_var]
    cases i with
    | zero => cases hi; exact .conv (.var (i := 0) (e := plain π A) rfl rfl) (h.weaken _)
    | succ i => exact .var hi hl
end

end Typekernel.Core
