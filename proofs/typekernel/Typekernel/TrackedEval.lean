import Typekernel.Tracked

/-!
# How the kernel compares: evaluation and tracked terms

The steps that `eval` takes without `deep` keep a term tracked, with the same type.
-/

namespace Typekernel.Core

set_option linter.unusedSectionVars false

variable [Decls]

open Term
open Typekernel.Interp (IsTele)

/-! ## Function types that are the same, parameter by parameter -/

def SameCalling (T T' : Term) : Prop := ∃ l, TwinAt l (.calls T T')

theorem Same.calling {T T' : Term} {e : Bool × Nat} (h : Same T T') (he : T.ending = some e) : SameCalling T T' := by
  obtain ⟨l, h⟩ := h
  obtain ⟨_, k, V, V', j, j', i⟩ := h.look
  cases (HasKind.function he).join (i.kinds (univ_good _)).1 j
  cases i with
  | function _ _ hT => exact ⟨l, hT.joinCalls j.symm j'.symm⟩

theorem SameCalling.pi {π ρ : Count} {A A' T T' : Term} (h : SameCalling (pi π A T) (pi ρ A' T')) :
    Same A A' ∧ ∀ P a b, Means A P → P a b → SameCalling (T.inst a) (T'.inst b) := by
  obtain ⟨l, h⟩ := h
  obtain ⟨V, V', j, j', i⟩ := h.look
  cases i with
  | ret => exact absurd j Join.pi_ret
  | all => exact absurd j (Join.bind_node rfl)
  | pi hA hT =>
    obtain ⟨rfl, a, u⟩ := j.pi_inv
    obtain ⟨_, a', u'⟩ := j'.pi_inv
    have hA := hA.join (univ_good _) a.symm a'.symm
    refine ⟨⟨l, hA⟩, fun P x y hP hxy => ⟨l, ?_⟩⟩
    obtain ⟨Q, hQ, _⟩ := hA.means
    cases hP.unique ⟨l, hQ⟩
    exact (hT P x y (hQ.join (univ_good _) a) hxy).joinCalls (u.symm.inst x) (u'.symm.inst y)

theorem SameCalling.gives {S S' B B' : Term} (h : SameCalling S S') (g : Gives S B) (g' : Gives S' B') : Same B B' := by
  obtain ⟨l, h⟩ := h
  obtain ⟨V, V', j, j', i⟩ := h.look
  cases g <;> cases g' <;> cases i with
  | pi => first | exact absurd j.symm Join.pi_ret | exact absurd j.symm (Join.bind_node rfl)
  | ret hB =>
    first
    | exact ⟨l, hB.join (univ_good _) (j.node_inv rfl rfl).2.1.symm (j'.node_inv rfl rfl).2.1.symm⟩
    | cases (j.node_inv rfl rfl).1
    | cases (j'.node_inv rfl rfl).1
  | all hB =>
    first
    | exact ⟨l, hB.join (univ_good _) (j.node_inv rfl rfl).2.1.symm (j'.node_inv rfl rfl).2.1.symm⟩
    | cases (j.node_inv rfl rfl).1
    | cases (j'.node_inv rfl rfl).1

/-- The same for all values of the variables. -/
def CallsIn (Γ : Ctx) (T T' : Term) : Prop := ∀ σ τ, Suits Γ σ τ → SameCalling (T.subst σ) (T'.subst τ)

section
variable {M : Module} {Γ : Ctx} {A A' B B' T T' S S' a b f t : Term}

theorem SameIn.calls {e : Bool × Nat} (h : SameIn Γ T T') (he : T.ending = some e) : CallsIn Γ T T' := fun σ τ f => (h σ τ f).calling (ending_subst he)

/-- A function type with a meaning can be evaluated until its end is seen. -/
theorem Means.ending {T : Term} {P : Meaning} (h : Means T P) (t : IsTele T) : ∃ T' e, Steps T T' ∧ T'.ending = some e := by
  obtain ⟨l, h⟩ := h
  generalize hS : Sense.type P = S at h
  induction h with
  | step s _ ih => obtain ⟨T', e, h1, h2⟩ := ih (t.par s) hS; exact ⟨T', e, .head s h1, h2⟩
  | function h _ => exact ⟨_, _, .refl _, h⟩
  | retProg | retTotal | all | pi | fieldsEnd | fieldsPi | fieldsCell => cases hS
  | _ => exact t.elim

theorem SameIn.calls' (h : SameIn Γ T T') (t : IsTele T) : CallsIn Γ T T' := by
  intro σ τ f
  have h := h σ τ f
  obtain ⟨P, h1, _⟩ := h.means
  obtain ⟨V, e, s, he⟩ := h1.ending (isTele_subst t σ)
  obtain ⟨l, h⟩ := (h.join ⟨_, s, .refl _⟩ (.refl _)).calling he
  exact ⟨l, h.joinCalls (Join.symm ⟨_, s, .refl _⟩) (.refl _)⟩

theorem isTele_of {T : Term} {e : Bool × Nat} (h : T.ending = some e) : IsTele T := by
  unfold Term.ending at h
  split at h <;> first | exact trivial | cases h

theorem CallsIn.symm (h : CallsIn Γ T T') : CallsIn Γ T' T := fun σ τ f => let ⟨l, h⟩ := h τ σ f.symm; ⟨l, Twin.symm (univ_good _) h⟩

theorem CallsIn.param {π ρ : Count} (h : CallsIn Γ (pi π A T) (pi ρ A' T')) : SameIn Γ A A' := fun σ τ f => (h σ τ f).pi.1

theorem CallsIn.inst {π ρ : Count} (h : CallsIn Γ (pi π A T) (pi ρ A' T')) (e : EqualIn Γ a b A) : CallsIn Γ (T.inst a) (T'.inst b) := by
  intro σ τ f
  obtain ⟨P, h1, _, h3⟩ := e σ τ f
  rw [inst_subst, inst_subst]
  exact (h σ τ f).pi.2 P _ _ h1 h3

theorem CallsIn.gives (h : CallsIn Γ S S') (g : Gives S B) (g' : Gives S' B') : SameIn Γ B B' := fun σ τ f => (h σ τ f).gives (g.subst σ) (g'.subst τ)

/-! ## Reading off what is tracked -/

theorem Tracked.fn_inv (h : Tracked M (.term Γ t T)) {r : Term} {as : Term} {ε : Mode} (hr : enter ε t as = some r) :
    ∃ T0 e, Tracked M (.fn Γ t T0) ∧ T0.ending = some e ∧ SameIn Γ T0 T := by
  have form : (∃ π A u, t = Term.lam π A u) ∨ ∃ δ u r, t = Term.node (.body δ) u r := by
    unfold enter at hr
    split at hr
    · exact .inl ⟨_, _, _, rfl⟩
    · exact .inr ⟨_, _, _, rfl⟩
    · cases hr
  generalize hj : Seen.term Γ t T = j at h
  induction h generalizing T with
  | conv _ s ih => cases hj; obtain ⟨T0, e, h1, h2, h3⟩ := ih rfl; exact ⟨T0, e, h1, h2, h3.trans s⟩
  | fn h he _ s => cases hj; exact ⟨_, _, h, he, s⟩
  | written h => cases hj; rcases form with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> cases h
  | other h => cases hj; rcases form with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> cases h
  | function _ h => cases hj; rcases form with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> cases h
  | var | atom | app | field | nullable | boxOf | resumption | effect | eq | such => cases hj; rcases form with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h
  | _ => cases hj

theorem Tracked.var_inv {i : Nat} (h : Tracked M (.term Γ (Term.var i) A)) :
    ∃ e : Entry, Γ[i]? = some e ∧ e.late = false ∧ SameIn Γ (e.ty.shift (i + 1)) A := by
  generalize hj : Seen.term Γ (Term.var i) A = j at h
  induction h generalizing A with
  | conv _ s ih => cases hj; obtain ⟨e, h1, h2, h3⟩ := ih rfl; exact ⟨e, h1, h2, h3.trans s⟩
  | var h hl => cases hj; exact ⟨_, h, hl, fun σ τ f => f.same _ _ h⟩
  | fn h => cases hj; cases h
  | written h | other h | function _ h => cases hj; cases h
  | _ => cases hj

theorem Tracked.atom_inv {a : Atom} (h : Tracked M (.term Γ (Term.atom a) A)) {T : Term} (ha : atomType M a = some T) :
    Tracked M (.term Γ (Term.atom a) T) ∧ SameIn Γ T A := by
  generalize hj : Seen.term Γ (Term.atom a) A = j at h
  induction h generalizing A with
  | conv _ s ih => cases hj; obtain ⟨h1, h2⟩ := ih rfl; exact ⟨h1, h2.trans s⟩
  | atom h closed typed same =>
    cases hj
    rw [ha] at h
    cases h
    exact ⟨.atom ha closed typed same, fun σ τ _ => by rw [closed, closed]; exact same⟩
  | fn h => cases hj; cases h
  | written h | function _ h => cases hj; cases h
  | other h => cases hj; cases a <;> first | (cases ha; done) | (cases h; done)
  | _ => cases hj

theorem Tracked.app_inv {as : Term} (h : Tracked M (.term Γ (Term.app f as) A)) :
    ∃ T S B, Tracked M (.term Γ f T) ∧ IsTele T ∧ Tracked M (.args Γ as T S) ∧ Gives S B ∧ EqualIn Γ (Term.app f as) (Term.app f as) B ∧ SameIn Γ B A := by
  generalize hj : Seen.term Γ (Term.app f as) A = j at h
  induction h generalizing A with
  | conv _ s ih => cases hj; obtain ⟨T, S, B, h1, h2, h3, h4, h5, h6⟩ := ih rfl; exact ⟨T, S, B, h1, h2, h3, h4, h5, h6.trans s⟩
  | app h1 h2 h3 h4 h5 h6 => cases hj; exact ⟨_, _, _, h1, h2, h3, h4, h5, h6⟩
  | fn h => cases hj; cases h
  | written h | other h | function _ h => cases hj; cases h
  | _ => cases hj

theorem Tracked.written_inv {W : Term} (h : Tracked M (.term Γ t A)) (hw : Core.written t = some W) : EqualIn Γ t t W ∧ SameIn Γ W A := by
  have form : (∃ u, t = node .up W u) ∨ ∃ u v, t = node .down W (node .evidence u v) := by
    unfold Core.written at hw
    split at hw <;> cases hw
    · exact .inl ⟨_, rfl⟩
    · exact .inr ⟨_, _, rfl⟩
  generalize hj : Seen.term Γ t A = j at h
  induction h generalizing A with
  | conv _ s ih => cases hj; obtain ⟨h1, h2⟩ := ih rfl; exact ⟨h1, h2.trans s⟩
  | written h e s => cases hj; rw [hw] at h; cases h; exact ⟨e, s⟩
  | fn h => cases hj; rcases form with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> cases h
  | other h | function _ h => cases hj; rcases form with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> cases h
  | var | atom | app | field | nullable | boxOf | resumption | effect | eq | such => cases hj; rcases form with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
  | _ => cases hj

theorem Tracked.field_inv {i : Nat} {v : Term} (h : Tracked M (.term Γ (Term.field i v) A)) :
    ∃ (d : Nat) (ps T B : Term) (D : Data) (C : Ctor), Tracked M (.term Γ v (dataType d ps)) ∧ M.data d = some D ∧ D.ctors = [C] ∧ ps.applyType C.ty = some T ∧
      ps.argCount ≤ i ∧ fieldAt v (i - ps.argCount) ps.argCount T = some B ∧ SameIn Γ B A := by
  generalize hj : Seen.term Γ (Term.field i v) A = j at h
  induction h generalizing A with
  | conv _ s ih => cases hj; obtain ⟨d, ps, T, B, D, C, h1, h2, h3, h4, h5, h6, h7⟩ := ih rfl; exact ⟨d, ps, T, B, D, C, h1, h2, h3, h4, h5, h6, h7.trans s⟩
  | field h1 h2 h3 _ h4 h5 h6 _ s => cases hj; exact ⟨_, _, _, _, _, _, h1, h2, h3, h4, h5, h6, s⟩
  | fn h => cases hj; cases h
  | written h | other h | function _ h => cases hj; cases h
  | _ => cases hj

/-! ## Entering a function -/

theorem enter_tracked {as : Term} : ∀ {t T0 T S B r : Term}, Tracked M (.fn Γ t T0) → Tracked M (.args Γ as T S) → Gives S B → CallsIn Γ T0 T →
    enter .total t as = some r → ∃ B0, Tracked M (.term Γ r B0) ∧ SameIn Γ B0 B := by
  induction as with
  | node g a rest _ ih =>
    intro t T0 T S B r ht has g s h
    unfold enter at h
    split at h
    · rename_i e
      split at h
      · subst_vars
        cases e
        cases ht with
        | lam hA hu =>
          cases has with
          | arg ha hrest =>
            have sA := s.param
            have ha := ha.conv sA.symm
            exact ih (hu.move _ _ (ha.single sA.left)) hrest g (s.inst ha.equal) h
      · cases h
    · rename_i e; cases e
    · cases h
  | atom =>
    intro t T0 T S B r ht has g s h
    unfold enter at h
    split at h
    · rename_i e; cases e
    · rename_i e
      cases e
      split at h
      · subst_vars
        cases h
        cases has
        cases ht with
        | body hu g0 => exact ⟨_, hu, s.gives g0 g⟩
      · cases h
    · cases h
  | _ =>
    intro t T0 T S B r ht has g s h
    unfold enter at h
    split at h
    · rename_i e; cases e
    · rename_i e; cases e
    · cases h

/-! ## Evaluation -/

/-- The known values of the variables are tracked. -/
def KnownValues (M : Module) (Γ : Ctx) : Prop :=
  ∀ (i : Nat) (e : Entry) (v : Term), Γ[i]? = some e → e.val = some v → Tracked M (.term Γ (v.shift (i + 1)) (e.ty.shift (i + 1)))

theorem KnownValues.add {π : Count} (h : KnownValues M Γ) : KnownValues M (plain π A :: Γ) := by
  intro i e v hi hv
  cases i with
  | zero => cases hi; cases hv
  | succ i =>
    have := (h i e v hi hv).weaken (plain π A)
    have twice (t : Term) : (t.shift (i + 1)).shift 1 = t.shift (i + 1 + 1) := by simp only [shift, rename_rename]; congr
    rwa [twice, twice] at this

theorem eval_tracked (k : KnownValues M Γ) (n : Nat) : ∀ {t A : Term}, Tracked M (.term Γ t A) → Tracked M (.term Γ (eval false n Γ t) A) := by
  induction n with
  | zero => exact fun h => h
  | succ n ih =>
    intro t A h
    unfold eval
    split
    · split
      · rename_i i _ _ _ v _ _ hi
        obtain ⟨e, h1, _, s⟩ := h.var_inv
        rw [hi] at h1
        cases h1
        exact ih ((k _ _ v hi rfl).conv s)
      · exact h
    · rename_i f as
      obtain ⟨T, S, B, hf, he, has, g, equal, s⟩ := h.app_inv
      have hf := ih hf
      simp only [Bool.false_eq_true, ite_false]
      split
      · rename_i r hr
        obtain ⟨T0, e0, h1, h2, h3⟩ := hf.fn_inv hr
        obtain ⟨B0, h4, h5⟩ := enter_tracked h1 has g (h3.calls h2) hr
        exact ih (h4.conv (h5.trans s))
      · have step : Equal Γ (app f as) (app (eval false n Γ f) as) := .node (eval_equal false n Γ f) .refl
        exact .conv (.app hf he has g ((equal.equal step).equalLeft step) s.left) s
    all_goals first | exact h | (simp only [Bool.false_and, Bool.false_eq_true, ite_false]; exact h)
end

end Typekernel.Core
