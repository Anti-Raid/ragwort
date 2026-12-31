import Typekernel.CompareSound

/-!
# How the kernel compares: steps that keep types

`eval_tracked` shows that `eval false` keeps the type of a term, and what is known about the types inside. It goes through definitions, functions, `let`,
branches of an `if`, arms of a `match`, fields of a known struct, and total functions that call themselves.

The kernel compares forms of types that are only known to be the same, so some facts need values for the variables: `Possible Γ`. If there are none, then
nothing has to be shown about `Γ`.
-/

namespace Typekernel.Core

set_option linter.unusedSectionVars false

variable [Decls]

open Term
open Typekernel.Interp (IsTele)

/-- The variables of `Γ` have values. A context with a false statement has none. -/
def Possible (Γ : Ctx) : Prop := ∃ σ τ, Suits Γ σ τ

theorem Telescope.isTele {T : Term} (h : Telescope T) : IsTele T := by cases h <;> exact trivial

theorem TotalType.telescope {T : Term} (h : TotalType T) : (∃ B r, T = node .all B r) ∨ (∃ B r, T = node (.ret .total) B r) ∨ ∃ π A T', T = Term.pi π A T' ∧ TotalType T' := by
  cases h with
  | ret => exact .inr (.inl ⟨_, _, rfl⟩)
  | all => exact .inl ⟨_, _, rfl⟩
  | pi h => exact .inr (.inr ⟨_, _, _, rfl, h⟩)

/-! ## Lists of arguments -/

theorem SameCalling.count {π ρ : Count} {A A' T T' : Term} (h : SameCalling (Term.pi π A T) (Term.pi ρ A' T')) : π = ρ := by
  obtain ⟨l, h⟩ := h
  obtain ⟨V, V', j, j', i⟩ := h.look
  cases i with
  | ret => exact absurd j Join.pi_ret
  | all => exact absurd j (Join.bind_node rfl)
  | pi => exact j.pi_inv.1.trans j'.pi_inv.1.symm

section
variable {M : Module} {Γ : Ctx} {as S T A B g : Term}

/-- Arguments that were checked with the type `T1` fit each type `T` that is the same. `Fun` is a class of function types. -/
theorem Tracked.retype_args {Fun : Term → Prop} (inst : ∀ {π A T} (a : Term), Fun (Term.pi π A T) → Fun (T.inst a)) (form : ∀ {T}, Fun T → T.pis ≠ 0 → ∃ π A T', T = Term.pi π A T')
    (pis : ∀ {π A T} (a : Term), Fun (Term.pi π A T) → (T.inst a).pis = T.pis) (possible : Possible Γ) {T1 S1 : Term} (h : Tracked M (.args Γ as T1 S1)) :
    ∀ {T : Term}, Fun T → CallsIn Γ T T1 → T.pis = as.argCount → ∃ S, Tracked M (.args Γ as T S) ∧ CallsIn Γ S S1 ∧ Fun S ∧ S.pis = 0 := by
  obtain ⟨σ, τ, f⟩ := possible
  generalize hj : Seen.args Γ as T1 S1 = j at h
  induction h generalizing as T1 with
  | done => cases hj; exact fun hT s count => ⟨_, .done, s, hT, count⟩
  | @arg _ π a as A1 T1 _ ha _ _ ih =>
    cases hj
    intro T hT s count
    obtain ⟨ρ, A, T, rfl⟩ := form hT (by rw [count]; exact Nat.succ_ne_zero _)
    cases (s σ τ f).count
    have ha := ha.conv s.param.symm
    obtain ⟨S, h1, h2⟩ := ih rfl (inst a hT) (s.inst ha.equal) ((pis a hT).trans (Nat.succ.inj count))
    exact ⟨S, .arg ha h1, h2⟩
  | _ => cases hj

theorem Tracked.retype_total (possible : Possible Γ) {T1 S1 : Term} (h : Tracked M (.args Γ as T1 S1)) (hT : TotalType T) (s : CallsIn Γ T T1) (count : T.pis = as.argCount) :
    ∃ S B, Tracked M (.args Γ as T S) ∧ CallsIn Γ S S1 ∧ Gives S B := by
  obtain ⟨S, h1, h2, h3, h4⟩ := h.retype_args (Fun := TotalType) (fun a h => by cases h with | pi h => exact (pis_subst_total h _).2)
    (fun h n => by cases h with | ret | all => exact absurd rfl n | pi => exact ⟨_, _, _, rfl⟩) (fun a h => by cases h with | pi h => exact (pis_subst_total h _).1) possible hT s count
  cases h3 with
  | ret => exact ⟨_, _, h1, h2, .ret _ _⟩
  | all => exact ⟨_, _, h1, h2, .all _ _⟩
  | pi => cases h4

theorem Tracked.retype_telescope (possible : Possible Γ) {T1 S1 : Term} (h : Tracked M (.args Γ as T1 S1)) (hT : Telescope T) (s : CallsIn Γ T T1)
    (count : T.pis = as.argCount) : ∃ S, Tracked M (.args Γ as T S) ∧ CallsIn Γ S S1 := by
  obtain ⟨S, h1, h2, _⟩ := h.retype_args (Fun := Telescope) (fun a h => by cases h with | pi h => exact h.subst _)
    (fun h n => by cases h with | ret => exact absurd rfl n | pi => exact ⟨_, _, _, rfl⟩) (fun a h => by cases h with | pi h => exact pis_subst h _) possible hT s count
  exact ⟨S, h1, h2⟩

/-- One more argument for a type with one more parameter. -/
theorem Tracked.add_last (hT : TotalType T) {π : Count} {X : Term} : ∀ {ρ : Nat → Term} {as : Term}, Tracked M (.args Γ as (T.subst ρ) S) → as.argCount = T.pis →
    Tracked M (.term Γ g (X.subst (argsSubst as ρ))) → Tracked M (.args Γ (Term.snoc π g as) ((addLast π X T).subst ρ) S) := by
  induction hT generalizing X with
  | ret | all =>
    intro ρ as h count hg
    cases h with
    | done => exact .arg hg (by simp only [Term.subst, Term.inst, shift_subst]; rw [← Term.inst, ← Term.inst, shift_inst, shift_inst]; exact .done)
  | @pi _ A T _ ih =>
    intro ρ as h count hg
    generalize hU : (Term.pi _ A T).subst ρ = U at h
    cases h with
    | done => subst hU; cases count
    | arg ha has =>
      cases hU
      rw [subst_cons] at has
      refine .arg ha ?_
      show Tracked M (.args Γ _ (((addLast π X T).subst (liftSubst ρ)).inst _) S)
      rw [subst_cons]
      exact ih has (Nat.succ.inj count) hg

theorem Tracked.drop_last (hT : TotalType T) {π : Count} {X : Term} : ∀ {ρ : Nat → Term} {as : Term}, Tracked M (.args Γ as ((addLast π X T).subst ρ) S) →
    as.argCount = T.pis + 1 → Tracked M (.args Γ (as.takeArgs T.pis) (T.subst ρ) S) := by
  induction hT generalizing X with
  | ret | all =>
    intro ρ as h count
    cases h with
    | done => cases count
    | arg hg h =>
      simp only [Term.subst, Term.inst, shift_subst] at h
      rw [← Term.inst, ← Term.inst, shift_inst, shift_inst] at h
      cases h with
      | done => exact .done
  | @pi _ A T _ ih =>
    intro ρ as h count
    generalize hU : (addLast π X (Term.pi _ A T)).subst ρ = U at h
    cases h with
    | done => subst hU; cases count
    | arg ha has =>
      cases hU
      rw [subst_cons] at has
      refine .arg ha ?_
      rw [subst_cons]
      exact ih has (Nat.succ.inj count)

/-! ## Functions that call themselves -/

/-- The type of the function inside of its own body is the same as itself, for each list of arguments. -/
theorem last_same (hT : TotalType T) {π : Count} {X : Term} : ∀ {ρ ρ' : Nat → Term} {as : Term}, Tracked M (.args Γ as (T.subst ρ) S) → as.argCount = T.pis →
    CallsIn Γ ((addLast π X T).subst ρ) ((addLast π X T).subst ρ') → ρ = ρ' → SameIn Γ (X.subst (argsSubst as ρ)) (X.subst (argsSubst as ρ')) := by
  induction hT generalizing X with
  | ret | all =>
    intro ρ ρ' as h _ s e
    cases h with
    | done => exact CallsIn.param s
  | @pi _ A T _ ih =>
    intro ρ ρ' as h count s e
    subst e
    generalize hU : (Term.pi _ A T).subst ρ = U at h
    cases h with
    | done => subst hU; cases count
    | arg ha has =>
      cases hU
      rw [subst_cons] at has
      have s := CallsIn.inst (A := A.subst ρ) (T := (addLast π X T).subst (liftSubst ρ)) s ha.equal
      rw [subst_cons] at s
      have := ih has (Nat.succ.inj count) s rfl
      exact this

/-- The function inside of its own body, with the proof as one more argument. -/
theorem again_equal {F Y : Term} (hT : TotalType T) (h : EqualIn Γ (Term.fix T.pis F) (Term.fix T.pis F) T) (s : SameIn Γ (addLast .erased Y T) (addLast .erased Y T)) :
    EqualIn Γ (Term.again T.pis F) (Term.again T.pis F) (addLast .erased Y T) := by
  intro σ τ f
  obtain ⟨P, h1, h2⟩ := (s σ τ f).means
  obtain ⟨_, hb⟩ := (hT.addLast .erased Y).ending
  obtain ⟨R, hR, rfl⟩ := h1.function_inv (ending_subst hb)
  obtain ⟨Q, q1, _, q3⟩ := h σ τ f
  obtain ⟨_, hc⟩ := hT.ending
  obtain ⟨RT, hRT, rfl⟩ := q1.function_inv (ending_subst hc)
  refine ⟨_, h1, h2, flat_iff.mpr ⟨fun _ => ⟨⟨_, .refl _, rfl⟩, ⟨_, .refl _, rfl⟩⟩, calls_intro (τ := τ) (hT.addLast _ _) hR fun cs ds σ' τ' B hcs P hP => ?_⟩⟩
  obtain ⟨as, bs, σ1, τ1, q, q', B1, _, rfl, rfl, rfl, rfl, hi, _, _⟩ := Inputs.added hT hcs
  rw [shift_cons, shift_zero] at hP
  obtain ⟨P', hP', mem⟩ := calls_elim hi hT hRT (flat_iff.mp q3).2
  cases hP.unique hP'
  have step {F as q : Term} (h : IsArgs as) (count : as.argCount = T.pis) : Join (app (Term.fix T.pis F) as) (app (Term.again T.pis F) (snoc .erased q as)) := by
    have step := Par.again (n := T.pis) (h.snoc .erased q) (.refl F) (.refl _)
    rw [← count, takeArgs_snoc h] at step
    rw [← count]
    exact (Join.one step).symm
  exact hP'.good.join mem (step hi.isArgs.1 hi.count.1) (step hi.isArgs.2 hi.count.2)

/-- A call of a function that calls itself is a call of its body. -/
theorem fix_step (possible : Possible Γ) {n : Nat} {F A : Term} (h : Tracked M (.term Γ (Term.app (Term.fix n F) as) A)) (count : as.argCount = n) :
    Tracked M (.term Γ (Term.app F (Term.snoc Count.many (Term.again n F) as)) A) := by
  obtain ⟨T1, S1, B1, hf, he, has, g1, _, s1⟩ := h.app_inv
  obtain ⟨T, Y, rfl, hF, hT, eq, sT⟩ := hf.fix_inv
  obtain ⟨_, hb⟩ := hT.ending
  obtain ⟨S, B, has, sS, g⟩ := has.retype_total possible hT (sT.calls hb) count.symm
  have sB := sS.gives g g1
  have shifted : TotalType (T.shift T.pis) := hT.rename _
  have args : IsArgs as := has.isArgs
  have back : (T.shift T.pis).subst (argsSubst as var) = T := by
    simp only [shift, subst_rename]
    rw [← count, show (fun i => argsSubst as var (i + as.argCount)) = var from funext fun i => argsSubst_outer args var i, subst_var]
  have has' : Tracked M (.args Γ as (T.subst var) S) := by rw [subst_var]; exact has
  have own := last_same (π := .many) (X := addLast .erased Y (T.shift T.pis)) hT has' count (ρ' := var)
    (by rw [subst_var]; obtain ⟨_, hb⟩ := (hT.addLast .many (addLast .erased Y (T.shift T.pis))).ending; exact hF.sameType.calls hb) rfl
  obtain ⟨Y', y⟩ := addLast_subst shifted .erased Y (argsSubst as var)
  rw [y, back] at own
  have again := Tracked.again (Y := Y') ((Tracked.fix hF hT eq sT.left)) hT (again_equal hT eq own) own
  have all := Tracked.add_last (π := .many) (X := addLast .erased Y (T.shift T.pis)) hT has' count (by rw [y, back]; exact again)
  rw [subst_var] at all
  obtain ⟨_, hb⟩ := (hT.addLast .many (addLast .erased Y (T.shift T.pis))).ending
  exact (Tracked.app hF (isTele_of hb) all g ((all.applied g).call (isTele_of hb) hF.equal sB.left) sB.left).conv (sB.trans s1)

/-- A call of the function inside of its own body is a call of the function. -/
theorem again_step (possible : Possible Γ) {n : Nat} {F A : Term} (h : Tracked M (.term Γ (Term.app (Term.again n F) as) A)) (count : as.argCount = n + 1) :
    Tracked M (.term Γ (Term.app (Term.fix n F) (as.takeArgs n)) A) := by
  obtain ⟨T1, S1, B1, hf, he, has, g1, _, s1⟩ := h.app_inv
  obtain ⟨T, Y, rfl, hF, hT, sT⟩ := hf.again_inv
  obtain ⟨_, hb⟩ := (hT.addLast .erased Y).ending
  obtain ⟨S, B, has, sS, g⟩ := has.retype_total possible (hT.addLast _ _) (sT.calls hb) ((hT.pis_addLast _ _).trans count.symm)
  have sB := sS.gives g g1
  have has : Tracked M (.args Γ as ((addLast .erased Y T).subst var) S) := by rw [subst_var]; exact has
  have less := has.drop_last hT count
  rw [subst_var] at less
  obtain ⟨_, hc⟩ := hT.ending
  exact (Tracked.app hF (isTele_of hc) less g ((less.applied g).call (isTele_of hc) hF.equal sB.left) sB.left).conv (sB.trans s1)
end

/-! ## Values of a data type -/

section
variable {M : Module} {Γ : Ctx} {as S T A B : Term}

theorem Tracked.atom_typed {a : Atom} (h : Tracked M (.term Γ (Term.atom a) A)) (ha : a ≠ .refl) : ∃ T, atomType M a = some T := by
  generalize hj : Seen.term Γ (Term.atom a) A = j at h
  induction h generalizing A with
  | conv _ _ ih => cases hj; exact ih rfl
  | atom h => cases hj; exact ⟨_, h⟩
  | fn h => cases hj; cases h
  | written h | function _ h => cases hj; cases h
  | other h => cases hj; cases a <;> first | exact absurd rfl ha | (cases h; done)
  | _ => cases hj

/-- The type that a list of arguments leads to does not depend on the mode of the function. -/
theorem SameCalling.result {ε : Mode} {r S' B' : Term} (h : SameCalling (node (.ret ε) B r) S') (g : Gives S' B') : Same B B' := by
  obtain ⟨l, h⟩ := h
  obtain ⟨V, V', j, j', i⟩ := h.look
  cases i with
  | pi => exact absurd j.symm Join.pi_ret
  | ret hB =>
    cases g with
    | ret => exact ⟨l, hB.join (univ_good _) (j.node_inv rfl rfl).2.1.symm (j'.node_inv rfl rfl).2.1.symm⟩
    | all => cases (j'.node_inv rfl rfl).1
  | all => cases (j.node_inv rfl rfl).1

/-- The arguments of a constructor are parameters and then fields. `ps` are parameters that fit. -/
theorem Tracked.split {ps : Term} : ∀ {T0 T as : Term} {ρ ρ' : Nat → Term}, Telescope T0 → ps.applyType (T0.subst ρ') = some T → Tracked M (.args Γ as (T0.subst ρ) S) →
    as.argCount = T0.pis → ∃ qs fs Tq, as = append qs fs ∧ IsArgs qs ∧ qs.argCount = ps.argCount ∧ qs.applyType (T0.subst ρ) = some Tq ∧ Tracked M (.args Γ fs Tq S) ∧
      fs.argCount = Tq.pis := by
  induction ps with
  | node g p rest _ ih =>
    intro T0 T as ρ ρ' ht h has count
    cases ht with
    | ret => cases g <;> try cases h
             rename_i π; cases π <;> cases h
    | @pi π A T0 ht =>
      have shape : g = .arg .erased ∧ π = .erased := by
        cases g <;> try cases h
        rename_i π'; cases π' <;> cases π <;> first | exact ⟨rfl, rfl⟩ | cases h
      obtain ⟨rfl, rfl⟩ := shape
      have h : rest.applyType ((T0.subst (liftSubst ρ')).inst p) = some T := h
      rw [subst_cons] at h
      generalize hU : (Term.pi .erased A T0).subst ρ = U at has
      cases has with
      | done => cases count
      | arg ha has =>
        cases hU
        rw [subst_cons] at has
        obtain ⟨qs, fs, Tq, rfl, h1, h2, h3, h4, h5⟩ := ih ht h has (Nat.succ.inj count)
        exact ⟨_, fs, Tq, rfl, h1.arg, congrArg (· + 1) h2, by show Term.applyType _ ((T0.subst (liftSubst ρ)).inst _) = _; rw [subst_cons]; exact h3, h4, h5⟩
  | atom a =>
    intro T0 T as ρ ρ' ht h has count
    cases a <;> try cases h
    exact ⟨Term.done, as, _, rfl, .done, rfl, rfl, has, by rw [pis_subst ht]; exact count⟩
  | _ => intro T0 T as ρ ρ' _ h; cases h

theorem ends_args {d n i : Nat} {T : Term} (h : EndsIn d n i T) : ∀ {ρ : Nat → Term} {fs : Term}, Tracked M (.args Γ fs (T.subst ρ) S) → fs.argCount = T.pis →
    ∃ ε r, S = node (.ret ε) (dataType d ((ownParams n i).subst ρ)) r := by
  induction h with
  | done =>
    intro ρ fs h _
    cases h with
    | done => exact ⟨_, _, rfl⟩
  | @pi i π A T _ ih =>
    intro ρ fs h count
    generalize hU : (Term.pi π A T).subst ρ = U at h
    cases h with
    | done => subst hU; cases count
    | arg ha has =>
      cases hU
      rw [subst_cons] at has
      have := ih has (Nat.succ.inj count)
      rwa [ownParams_shift] at this

/-- The types of the fields, seen with two lists of parameters that make the same data type. -/
theorem DataFacts.twins {d c : Nat} {D : Data} {C : Ctor} (facts : DataFacts d D) (hC : D.ctors[c]? = some C) (cells : Frozen C.cells) {qs ps Tq : Term}
    (hq : qs.applyType C.ty = some Tq) (hp : ps.applyType C.ty = some T) (s : SameIn Γ (dataType d qs) (dataType d ps)) :
    ∀ σ τ, Suits Γ σ τ → ∃ l, TwinAt l (.fields (Tq.subst σ) (T.subst τ)) := by
  intro σ τ f
  have cf := facts.ctors c C hC
  obtain ⟨hqs, ht, fields⟩ := cf.fields hq
  obtain ⟨hps, ht', fields'⟩ := cf.fields hp
  obtain ⟨l, twin⟩ := s σ τ f
  have := twin_fields facts.declared (hqs.subst σ) (hps.subst τ) twin hC
  rw [fields, fields', mark_frozen (ht.subst σ) (cells.drop _), mark_frozen (ht'.subst τ) (cells.drop _)] at this
  exact ⟨l, this⟩

/-- What is known about a constructor with its arguments that belongs to a data type. -/
theorem made_value (hM : Facts M) (possible : Possible Γ) {d d1 c : Nat} {cells : List Bool} {ps : Term} {D : Data}
    (h : Tracked M (.term Γ (app (atom (.ctor d c cells)) as) (dataType d1 ps))) (hD : M.data d1 = some D) (count : as.argCount = cells.length)
    (known : ∀ (i : Nat) (C : Ctor), D.ctors[i]? = some C → ∃ T, ps.applyType C.ty = some T) :
    d = d1 ∧ ∃ C qs fs Tq T S, D.ctors[c]? = some C ∧ C.cells = cells ∧ as = append qs fs ∧ IsArgs qs ∧ qs.argCount = ps.argCount ∧ ps.applyType C.ty = some T ∧
      qs.applyType C.ty = some Tq ∧ Tracked M (.args Γ fs Tq S) ∧ fs.argCount = Tq.pis ∧ SameIn Γ (dataType d1 qs) (dataType d1 ps) := by
  have facts := hM d1 D hD
  obtain ⟨T1, S1, B1, hf, he, has, g1, _, s1⟩ := h.app_inv
  obtain ⟨_, ha⟩ := hf.atom_typed (by intro h; cases h)
  obtain ⟨D', hD', inner⟩ := Option.bind_eq_some_iff.mp ha
  obtain ⟨C, hC, chosen⟩ := Option.bind_eq_some_iff.mp inner
  -- The value is made by a constructor of its type.
  obtain ⟨σ, τ, f⟩ := possible
  obtain ⟨P, hP, _, n, hv⟩ := h.equal σ τ f
  obtain ⟨q0, hq0, j⟩ := Means.data_args (d := d1) (ps := ps.subst σ) hP
  obtain ⟨l, R, _, _, mem⟩ := data_value facts.declared hq0 (Means.join hP j)
  obtain ⟨c', C', _, _, _, _, _, _, hC', _, _, _, _, ja, _⟩ := (mem _ _ _).mp hv
  obtain ⟨rfl, rfl, _⟩ := ctor_join ja
  rw [hD] at hD'
  cases hD'
  rw [hC] at hC'
  cases hC'
  by_cases hc : C.cells = cells
  case neg => rw [ite_eq_right hc] at chosen; cases chosen
  subst hc
  rw [ite_eq_left rfl] at chosen
  cases chosen
  obtain ⟨T, hT⟩ := known c C hC
  have cf := facts.ctors c C hC
  obtain ⟨hps, _, _⟩ := cf.fields hT
  obtain ⟨_, _, own, _, _⟩ := data_value facts.declared (hps.subst σ) hP
  rw [argCount_subst hps] at own
  obtain ⟨S, has, sS⟩ := has.retype_telescope ⟨σ, τ, f⟩ cf.telescope ((hf.atom_inv ha).2.symm.calls' he).symm (by rw [count, cf.length])
  have has : Tracked M (.args Γ as (C.ty.subst var) S) := by rw [subst_var]; exact has
  obtain ⟨qs, fs, Tq, e, h1, h2, h3, h4, h5⟩ := has.split (ρ' := var) cf.telescope (by rw [subst_var]; exact hT) (by rw [count, cf.length])
  have h3' := h3
  obtain ⟨happ, rfl⟩ := applyType_eq cf.telescope h3
  rw [subst_var] at h3'
  have ends := cf.ends
  rw [own, ← h2] at ends
  obtain ⟨ε, r, rfl⟩ := ends_args ends h4 (by rw [h5, pis_subst (cf.telescope.peel _)])
  rw [ownParams_apply happ] at sS
  exact ⟨rfl, C, qs, fs, _, T, _, hC, rfl, e, h1, h2, hT, h3', h4, h5, SameIn.trans (fun σ τ f => (sS σ τ f).result (g1.subst τ)) s1⟩

/-- The value, made again with other parameters of the same data type. -/
theorem remade (hM : Facts M) {d c : Nat} {D : Data} {C : Ctor} (hD : M.data d = some D) (hC : D.ctors[c]? = some C) {ps qs fs v : Term} (hps : IsArgs ps) (hqs : IsArgs qs)
    (count : qs.argCount = ps.argCount) (h : EqualIn Γ v (app (atom (.ctor d c C.cells)) (append qs fs)) (dataType d ps)) :
    EqualIn Γ v (app (atom (.ctor d c C.cells)) (append ps fs)) (dataType d ps) := by
  intro σ τ f
  obtain ⟨P, h1, h2, n, hv⟩ := h σ τ f
  obtain ⟨_, _, _, _, mem⟩ := data_value (hM d D hD).declared (hps.subst σ) h1
  obtain ⟨c', C', q1, q2, f1, f2, m, e, hC', i1, i2, n1, n2, ja, jb, hr⟩ := (mem _ _ _).mp hv
  have jb : Join (app (atom (.ctor d c C.cells)) ((append qs fs).subst τ)) _ := jb
  rw [append_subst hqs] at jb
  obtain ⟨_, rfl, args⟩ := ctor_join jb
  rw [hC] at hC'
  cases hC'
  rw [argCount_subst hps] at n1 n2
  obtain ⟨_, jf⟩ := append_join (hqs.subst τ) i2 (by rw [argCount_subst hqs, n2, count]) args
  have again {ps a b : Term} (hps : IsArgs ps) (j : Join a b) : Join (append ps a) (append ps b) := by
    induction hps with
    | done => exact j
    | arg _ ih => exact Join.node (.refl _) ih
  refine ⟨P, h1, h2, n, (mem _ _ _).mpr ⟨c, C, q1, ps.subst τ, f1, f2, m, e, hC, i1, hps.subst τ, by rw [argCount_subst hps]; exact n1, by rw [argCount_subst hps, argCount_subst hps], ja, ?_, hr⟩⟩
  show Join (app (atom (.ctor d c C.cells)) ((append ps fs).subst τ)) _
  rw [append_subst hps]
  exact Join.node (.refl _) (again (hps.subst τ) jf)

/-- A statement about two equal terms is true. -/
theorem equation_true {v w D : Term} (h : EqualIn Γ v w D) : EqualIn Γ shown shown (eq D v w) ∧ SameIn Γ (eq D v w) (eq D v w) := by
  have both (σ τ : Nat → Term) (f : Suits Γ σ τ) : ∃ R, Means ((eq D v w).subst σ) R ∧ Means ((eq D v w).subst τ) R ∧ R shown shown := by
    obtain ⟨P, h1, h2, _⟩ := h σ τ f
    obtain ⟨P1, h3, _, l⟩ := h σ σ f.left
    obtain ⟨P2, h4, _, r⟩ := h τ τ f.right
    cases h1.unique h3
    cases h2.unique h4
    obtain ⟨n, h1⟩ := h1
    obtain ⟨m, h2⟩ := h2
    have right : At m ((eq D v w).subst τ) (.type (flat fun _ _ => P (v.subst τ) (w.subst τ))) := .eq _ _ h2
    rw [show P (v.subst τ) (w.subst τ) = P (v.subst σ) (w.subst σ) from propext ⟨fun _ => l, fun _ => r⟩] at right
    exact ⟨_, ⟨n, .eq _ _ h1⟩, ⟨m, right⟩, flat_iff.mpr l⟩
  refine ⟨fun σ τ f => both σ τ f, fun σ τ f => ?_⟩
  obtain ⟨_, h1, h2, _⟩ := both σ τ f
  exact .silent h1 h2 (.eq _ _) (.eq _ _)

/-- The fields of a value and a proof are arguments for the arm of its constructor. `made` are the parameters and the fields so far. -/
theorem arm_args {d n i : Nat} {k : Atom} {T : Term} (h : EndsIn d n i T) : ∀ {ρ ρ' : Nat → Term} {made fs v B S : Term}, IsArgs made → Tracked M (.args Γ fs (T.subst ρ) S) →
    fs.argCount = T.pis → (∀ σ τ, Suits Γ σ τ → ∃ l, TwinAt l (.fields ((T.subst ρ).subst σ) ((T.subst ρ').subst τ))) →
    EqualIn Γ v (app (atom k) (append made fs)) (dataType d ((ownParams n i).subst ρ')) →
    Tracked M (.args Γ (snoc .erased shown fs) (armType .total (T.subst ρ') (some v) B (app (atom k) made)) (ret .total B)) := by
  induction h with
  | @done i ε =>
    intro ρ ρ' made fs v B S hs h _ _ eq
    cases h with
    | done =>
      rw [append_done hs] at eq
      obtain ⟨h1, h2⟩ := equation_true eq
      refine .arg (.other rfl h1 h2) ?_
      show Tracked M (.args Γ _ (ret .total ((B.shift 1).inst _)) _)
      rw [shift_inst]
      exact .done
  | @pi i π A T ht ih =>
    intro ρ ρ' made fs v B S hs h count twins eq
    generalize hU : (Term.pi π A T).subst ρ = U at h
    cases h with
    | done => subst hU; cases count
    | @arg _ _ a _ _ _ _ ha has =>
      cases hU
      rw [subst_cons] at has
      have sA : SameIn Γ (A.subst ρ) (A.subst ρ') := fun σ τ f => by
        obtain ⟨l, h⟩ := twins σ τ f
        exact ⟨l, (fields_pi (A := (A.subst ρ).subst σ) (A' := (A.subst ρ').subst τ) h).1⟩
      refine .arg (ha.conv sA) ?_
      show Tracked M (.args Γ _ ((armType .total (T.subst (liftSubst ρ')) ((some v).map (·.shift 1)) (B.shift 1) (addField π (app (atom k) made))).inst a) _)
      rw [armType_inst ht.telescope .total (some v) B made k π ρ' a hs]
      refine ih (hs.snoc π a) has (Nat.succ.inj count) (fun σ τ f => ?_) (by rw [append_snoc hs, ownParams_shift]; exact eq)
      obtain ⟨l, h⟩ := twins σ τ f
      obtain ⟨P, h1, _, h3⟩ := ha.equal σ τ f
      have := (fields_pi (A := (A.subst ρ).subst σ) (A' := (A.subst ρ').subst τ) h).2 P _ _ h1 h3
      have move (ρ σ : Nat → Term) : ((T.subst (liftSubst ρ)).subst (liftSubst σ)).inst (a.subst σ) = (T.subst (Typekernel.cons a ρ)).subst σ := by
        rw [← inst_subst, subst_cons]
      exact ⟨l, by rw [← move, ← move]; exact this⟩

theorem arm_isTele (d c : Nat) (C : Ctor) (v B ps : Term) {T : Term} (h : Telescope T) : IsTele (armFor d c C T v B ps) := by cases h <;> exact trivial

/-- A `match` on a value that is known takes one arm. -/
theorem match_step (hM : Facts M) (possible : Possible Γ) {k d c : Nat} {cells : List Bool} {v arms arm : Term} (h : Tracked M (.term Γ (mat k v arms) A))
    (value : ∀ {X}, Tracked M (.term Γ v X) → Tracked M (.term Γ (app (atom (.ctor d c cells)) as) X)) (step : Equal Γ v (app (atom (.ctor d c cells)) as))
    (harm : arms.nthCase c = some arm) (count : as.argCount = cells.length) : Tracked M (.term Γ (app arm (snoc .erased shown (as.dropArgs k))) A) := by
  obtain ⟨d1, ps, B, D, hv, hD, frozen, harms, _, s⟩ := h.mat_inv
  obtain ⟨rfl, C, qs, fs, Tq, T, S, hC, rfl, rfl, hqs, counts, hT, hTq, has, hfs, sD⟩ :=
    made_value hM possible (value hv) hD count fun i C hC => let ⟨T, _, h, _⟩ := harms i C hC; ⟨T, h⟩
  obtain ⟨T', arm', hT', ht, hps, rfl, harm', ha⟩ := harms c C hC
  cases hT.symm.trans hT'
  cases harm.symm.trans harm'
  have facts := hM d D hD
  have cf := facts.ctors c C hC
  have eq := remade hM hD hC hps hqs counts (hv.equal.equal step)
  have twins := facts.twins hC (frozen_cells frozen hC) hTq hT sD
  rw [← counts, append_drop hqs]
  obtain ⟨σ, τ, f⟩ := possible
  obtain ⟨P, hP, _⟩ := hv.equal σ τ f
  obtain ⟨_, _, own, _⟩ := data_value facts.declared (hps.subst σ) hP
  rw [argCount_subst hps] at own
  have ends := cf.ends
  rw [own] at ends
  have hT0 := hT
  rw [← subst_var C.ty] at hT hTq
  obtain ⟨happ, rfl⟩ := applyType_eq cf.telescope hT
  obtain ⟨happ', rfl⟩ := applyType_eq cf.telescope hTq
  rw [counts] at has hfs twins
  have all := arm_args (k := .ctor d c C.cells) (B := B) ends hps has (by rw [hfs, pis_subst (cf.telescope.peel _)]) twins (by rw [ownParams_apply happ]; exact eq)
  have tele := arm_isTele d c C v B ps ht
  exact (Tracked.app ha tele all (.ret _ _) ((all.applied (.ret _ _)).call tele ha.equal s.left) s.left).conv s

/-- The type of a field, where the earlier fields are the arguments of the constructor. -/
theorem field_arg {v : Term} : ∀ {k j : Nat} {T fs a A S : Term} {ρ ρ' : Nat → Term}, Telescope T → Tracked M (.args Γ fs (T.subst ρ) S) →
    (∀ σ τ, Suits Γ σ τ → ∃ l, TwinAt l (.fields ((T.subst ρ).subst σ) ((T.subst ρ').subst τ))) → fieldAt v k j (T.subst ρ') = some A → fs.nthArg k = some a →
    (∀ m x, fs.nthArg m = some x → Equal Γ (Term.field (j + m) v) x) → Tracked M (.term Γ a A) := by
  intro k
  induction k with
  | zero =>
    intro j T fs a A S ρ ρ' ht has twins hA ha _
    obtain ⟨π, U, e⟩ := fieldAt_zero hA
    cases ht with
    | ret => cases e
    | @pi _ A0 T ht =>
      cases e
      generalize hU : (Term.pi π A0 T).subst ρ = U at has
      cases has with
      | done => cases ha
      | arg h _ =>
        cases hU
        cases ha
        refine h.conv fun σ τ f => ?_
        obtain ⟨l, h⟩ := twins σ τ f
        exact ⟨l, (fields_pi (A := (A0.subst ρ).subst σ) (A' := (A0.subst ρ').subst τ) h).1⟩
  | succ k ih =>
    intro j T fs a A S ρ ρ' ht has twins hA ha earlier
    obtain ⟨π, B, U, e, hA⟩ := fieldAt_succ hA
    cases ht with
    | ret => cases e
    | @pi _ A0 T ht =>
      cases e
      generalize hU : (Term.pi π A0 T).subst ρ = U at has
      cases has with
      | done => cases ha
      | @arg _ _ x _ _ _ _ hx has =>
        cases hU
        rw [subst_cons] at has hA
        refine ih ht has (fun σ τ f => ?_) hA ha fun m y hy => ?_
        · obtain ⟨l, h⟩ := twins σ τ f
          obtain ⟨P, h1, _, h3⟩ := (hx.equal.equal (.symm (earlier 0 x rfl))) σ τ f
          have := (fields_pi (A := (A0.subst ρ).subst σ) (A' := (A0.subst ρ').subst τ) h).2 P _ _ h1 h3
          have move (ρ σ : Nat → Term) (a : Term) : ((T.subst (liftSubst ρ)).subst (liftSubst σ)).inst (a.subst σ) = (T.subst (Typekernel.cons a ρ)).subst σ := by
            rw [← inst_subst, subst_cons]
          exact ⟨l, by rw [← move, ← move]; exact this⟩
        · have := earlier (m + 1) y hy
          rwa [show j + (m + 1) = j + 1 + m by omega] at this

/-- A field of a value that is known. -/
theorem field_step (hM : Facts M) (possible : Possible Γ) {i d c : Nat} {cells : List Bool} {v a : Term} (h : Tracked M (.term Γ (Term.field i v) A))
    (value : ∀ {X}, Tracked M (.term Γ v X) → Tracked M (.term Γ (app (atom (.ctor d c cells)) as) X)) (step : Equal Γ v (app (atom (.ctor d c cells)) as))
    (ha : as.nthArg i = some a) (count : as.argCount = cells.length) (frozen : Frozen cells) : Tracked M (.term Γ a A) := by
  obtain ⟨d1, ps, T, B, D, C, hv, hD, hC, hT, le, hB, s⟩ := h.field_inv
  obtain ⟨rfl, C', qs, fs, Tq, T', S, hC', rfl, rfl, hqs, counts, hT', hTq, has, hfs, sD⟩ :=
    made_value hM possible (value hv) hD count fun i C' hC' => by obtain ⟨rfl, rfl⟩ := only_ctor hC hC'; exact ⟨T, hT⟩
  obtain ⟨rfl, rfl⟩ := only_ctor hC hC'
  cases hT.symm.trans hT'
  have facts := hM d D hD
  have cf := facts.ctors 0 C' hC'
  have twins := facts.twins hC' frozen hTq hT sD
  rw [← subst_var C'.ty] at hT hTq
  obtain ⟨happ, rfl⟩ := applyType_eq cf.telescope hT
  obtain ⟨happ', rfl⟩ := applyType_eq cf.telescope hTq
  rw [counts] at has twins
  have place (m : Nat) : (append qs fs).nthArg (ps.argCount + m) = fs.nthArg m := by rw [← counts]; exact append_nth hqs fs m
  refine (field_arg (cf.telescope.peel _) has twins hB (by rw [← place, Nat.add_sub_cancel' le]; exact ha) fun m x hx => ?_).conv s
  have inside := nthArg_inside ((place m).trans hx)
  rw [count] at inside
  have cell : C'.cells[ps.argCount + m]? = some false := by
    rw [List.getElem?_eq_getElem inside]
    exact congrArg some (frozen _ _ (List.getElem?_eq_getElem inside))
  exact .trans (.node step .refl) (.field ((place m).trans hx) cell)
theorem bare_tracked {t A : Term} (h : Tracked M (.term Γ t A)) : Tracked M (.term Γ (bare t) A) := by
  unfold bare
  split
  · obtain ⟨h, _, s⟩ := h.the_inv; exact h.conv s
  · exact h

/-- **Evaluation keeps the type of a term**, and what is known about the types inside. -/
theorem eval_tracked (hM : Facts M) (possible : Possible Γ) (k : KnownValues M Γ) (n : Nat) : ∀ {t A : Term}, Tracked M (.term Γ t A) → Tracked M (.term Γ (eval false n Γ t) A) := by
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
        have whole : Tracked M (.term Γ (app (eval false n Γ f) as) A) := .conv (.app hf he has g ((equal.equal step).equalLeft step) s.left) s
        -- The same call, without the type that is written on the function.
        have plain : Tracked M (.term Γ (app (bare (eval false n Γ f)) as) A) := by
          have step := step.trans (.node (bare_equal _) .refl)
          exact .conv (.app (bare_tracked hf) he has g ((equal.equal step).equalLeft step) s.left) s
        unfold stepCall
        split
        · rename_i e
          rw [e] at plain
          split
          · rename_i c
            simp only [Bool.and_eq_true, decide_eq_true_eq] at c
            simp only
            split
            · exact whole
            · exact ih (fix_step possible plain c.2)
          · exact whole
        · rename_i e
          rw [e] at plain
          split
          · rename_i c
            simp only [Bool.and_eq_true, decide_eq_true_eq] at c
            exact ih (again_step possible plain c.2)
          · exact whole
        · exact whole
    · split
      · subst_vars; exact ih h.letIn_inv
      · exact h
    · rename_i v P a Q b
      obtain ⟨hP, hQ, decides, B, ha, hb, s⟩ := h.ite_inv
      simp only
      split
      · rename_i w hw
        -- The branch is taken with the proof that the test had this result.
        have result (σ τ : Nat → Term) (f : Suits Γ σ τ) : (w.truthy = true ↔ Holds (P.subst σ)) ∧ (w.truthy = false ↔ Holds (Q.subst σ)) := by
          obtain ⟨x, _, s, h1, _, h3, _, h4⟩ := decides σ τ f
          have step := (eval_equal true n Γ v).join f.fits.fills
          obtain ⟨y, h5, h6⟩ := step.symm.shape (.refl _) (Par.shape_subst hw σ)
          cases shape_unique h5 h1 h6 h3
          exact h4
        split
        · rename_i ht
          have := ha.move _ _ (hP.learn fun σ τ f => (result σ τ f).1.mp ht)
          rw [show (B.shift 1).subst (Term.single shown) = B from shift_inst B _] at this
          exact ih (this.conv s)
        · rename_i ht
          have := hb.move _ _ (hQ.learn fun σ τ f => (result σ τ f).2.mp (by simpa using ht))
          rw [show (B.shift 1).subst (Term.single shown) = B from shift_inst B _] at this
          exact ih (this.conv s)
      · simp only [Bool.false_eq_true, ite_false]; exact h
    · rename_i k v arms
      simp only [Bool.false_eq_true, ite_false]
      unfold stepCase
      split
      · rename_i e
        split
        · rename_i harm
          split
          · rename_i c
            simp only [Bool.and_eq_true, decide_eq_true_eq] at c
            exact ih (match_step hM possible h (fun hv => e ▸ ih hv) (by have step := eval_equal false n Γ v; rw [e] at step; exact step) harm c.2)
          · exact h
        · exact h
      · exact h
    · rename_i i v
      simp only [Bool.false_eq_true, ite_false]
      unfold stepField
      split
      · rename_i e
        split
        · rename_i ha
          split
          · rename_i c
            simp only [Bool.and_eq_true, decide_eq_true_eq] at c
            refine ih (field_step hM possible h (fun hv => e ▸ ih hv) (by have step := eval_equal false n Γ v; rw [e] at step; exact step) ha c.1.2 fun j b hj => ?_)
            have := List.all_eq_true.mp c.2 b (List.mem_of_getElem? hj)
            simpa using this
          · exact h
        · exact h
      · exact h
    · rename_i B v
      obtain ⟨hv, hB, s⟩ := h.the_inv
      have hv := bare_tracked (ih hv)
      simp only
      split
      · exact (Tracked.the hv hB hv.sameType).conv s
      · exact hv.conv s
    all_goals first | exact h | (simp only [Bool.false_and, Bool.false_eq_true, ite_false]; exact h)
end

end Typekernel.Core
