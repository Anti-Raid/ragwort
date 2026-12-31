import Typekernel.RelationSound

/-!
# Equality that knows types: accepted declarations are right

A data type can contain itself, so its meaning cannot be built from the meanings of its fields one after the other. `UsableAt` describes two equal types whose
parts are known or usable themselves, and `UsableAt.means` shows that they have the same meaning.
-/

namespace Typekernel.Core

set_option linter.unusedSectionVars false

variable [Decls]

open Term

/-- `UsableAt N l (.type A A')`: the types `A` and `A'` have one meaning at level `l`, or they have the same form and are made of usable types. In the
clauses for functions, both types are also compared with themselves. So the relation is symmetric, and each side is usable alone. -/
inductive UsableAt (N : Module) (l : Nat) : Covering → Prop where
  | known {A A' P} : At l A (.type P) → At l A' (.type P) → TwinAt l (.type A A') → UsableAt N l (.type A A')
  | nullable {A A'} : UsableAt N l (.type A A') → UsableAt N l (.type (nullable A) (nullable A'))
  | box {A A'} : UsableAt N l (.type A A') → UsableAt N l (.type (boxOf A) (boxOf A'))
  | data {e E as bs Γ uses m rest} : N.data e = some E → Opened E.ty E.positive as Γ uses (ret .total (sort (.type m))) rest →
      Opened E.ty E.positive bs Γ uses (ret .total (sort (.type m))) rest → m ≤ l → Fits Γ (envOf as var) (envOf bs var) →
      (∀ i, uses[i]? = some true → UsableAt N l (.type (envOf as var i) (envOf bs var i))) →
      UsableAt N l (.type (dataType e (argsOf as done)) (dataType e (argsOf bs done)))
  | program {T T' e} : FunType .prog T → FunType .prog T' → T.ending = some e → T'.ending = some e → UsableAt N l (.calls T T') → UsableAt N l (.type T T')
  | gives {B B'} : UsableAt N l (.type B B') → UsableAt N l (.calls (ret .prog B) (ret .prog B'))
  | takes {π A A' T T'} : UsableAt N l (.type A A') → (∀ a b, UsableAt N l (.calls (T.inst a) (T'.inst b))) →
      (∀ a b, UsableAt N l (.calls (T.inst a) (T.inst b))) → (∀ a b, UsableAt N l (.calls (T'.inst a) (T'.inst b))) →
      (∀ a b, UsableAt N l (.calls (T'.inst a) (T.inst b))) → UsableAt N l (.calls (pi π A T) (pi π A' T'))
  | takesKnown {π A A' T T' P} : At l A (.type P) → At l A' (.type P) → TwinAt l (.type A A') → (∀ a b, P a b → UsableAt N l (.calls (T.inst a) (T'.inst b))) →
      (∀ a b, P a b → UsableAt N l (.calls (T.inst a) (T.inst b))) → (∀ a b, P a b → UsableAt N l (.calls (T'.inst a) (T'.inst b))) →
      (∀ a b, P a b → UsableAt N l (.calls (T'.inst a) (T.inst b))) → UsableAt N l (.calls (pi π A T) (pi π A' T'))
  | function {T T' e} : FunType .total T → FunType .total T' → T.ending = some e → T'.ending = some e → UsableAt N l (.total T T') → UsableAt N l (.type T T')
  | returns {B B'} : UsableAt N l (.type B B') → UsableAt N l (.total (ret .total B) (ret .total B'))
  | needs {π A A' T T' P} : At l A (.type P) → At l A' (.type P) → TwinAt l (.type A A') → (∀ a b, P a b → UsableAt N l (.total (T.inst a) (T'.inst b))) →
      (∀ a b, P a b → UsableAt N l (.total (T.inst a) (T.inst b))) → (∀ a b, P a b → UsableAt N l (.total (T'.inst a) (T'.inst b))) →
      (∀ a b, P a b → UsableAt N l (.total (T'.inst a) (T.inst b))) → UsableAt N l (.total (pi π A T) (pi π A' T'))
  | fieldsEnd {ε B B' r r'} : UsableAt N l (.fields (node (.ret ε) B r) (node (.ret ε) B' r'))
  | fieldsPi {π A A' T T'} : UsableAt N l (.type A A') → (∀ a b, UsableAt N l (.fields (T.inst a) (T'.inst b))) →
      (∀ a b, UsableAt N l (.fields (T.inst a) (T.inst b))) → (∀ a b, UsableAt N l (.fields (T'.inst a) (T'.inst b))) →
      (∀ a b, UsableAt N l (.fields (T'.inst a) (T.inst b))) → UsableAt N l (.fields (pi π A T) (pi π A' T'))
  | fieldsKnown {π A A' T T' P} : At l A (.type P) → At l A' (.type P) → TwinAt l (.type A A') →
      (∀ a b, P a b → UsableAt N l (.fields (T.inst a) (T'.inst b))) → (∀ a b, P a b → UsableAt N l (.fields (T.inst a) (T.inst b))) →
      (∀ a b, P a b → UsableAt N l (.fields (T'.inst a) (T'.inst b))) → (∀ a b, P a b → UsableAt N l (.fields (T'.inst a) (T.inst b))) →
      UsableAt N l (.fields (pi π A T) (pi π A' T'))
  | fieldsCell {A A' T T' V V'} : UsableAt N l (.type A A') → (∀ a, Join (T.inst a) V) → (∀ a, Join (T'.inst a) V') → UsableAt N l (.fields V V') →
      UsableAt N l (.fields (bind .cell A T) (bind .cell A' T'))

abbrev Usable (N : Module) (l : Nat) (A A' : Term) : Prop := UsableAt N l (.type A A')

section
variable {N : Module} {l : Nat}

theorem UsableAt.symm {g : Covering} (h : UsableAt N l g) : UsableAt N l g.swap := by
  induction h with
  | known h h' t => exact .known h' h (t.symm (univ_good _))
  | nullable _ ih => exact .nullable ih
  | box _ ih => exact .box ih
  | data hE ho ho' hm f _ ih => exact .data hE ho' ho hm f.symm ih
  | program h h' e e' _ ih => exact .program h' h e' e ih
  | gives _ ih => exact .gives ih
  | takes _ h1 h2 h3 h4 ih _ _ _ _ => exact .takes ih h4 h3 h2 h1
  | takesKnown h h' t h1 h2 h3 h4 _ _ _ _ => exact .takesKnown h' h (t.symm (univ_good _)) h4 h3 h2 h1
  | function h h' e e' _ ih => exact .function h' h e' e ih
  | returns _ ih => exact .returns ih
  | needs h h' t h1 h2 h3 h4 _ _ _ _ => exact .needs h' h (t.symm (univ_good _)) h4 h3 h2 h1
  | fieldsEnd => exact .fieldsEnd
  | fieldsPi _ h1 h2 h3 h4 ih _ _ _ _ => exact .fieldsPi ih h4 h3 h2 h1
  | fieldsKnown h h' t h1 h2 h3 h4 _ _ _ _ => exact .fieldsKnown h' h (t.symm (univ_good _)) h4 h3 h2 h1
  | fieldsCell _ j j' _ ih ih' => exact .fieldsCell ih j' j ih'

/-- The first of two types, compared with itself. -/
def _root_.Typekernel.Core.Covering.alone : Covering → Covering
  | .type A _ => .type A A
  | .calls T _ => .calls T T
  | .fields T _ => .fields T T
  | .total T _ => .total T T

theorem UsableAt.left {g : Covering} (h : UsableAt N l g) : UsableAt N l g.alone := by
  induction h with
  | known h _ t => exact .known h h t.left
  | nullable _ ih => exact .nullable ih
  | box _ ih => exact .box ih
  | data hE ho _ hm f _ ih => exact .data hE ho ho hm f.left ih
  | program h _ e _ _ ih => exact .program h h e e ih
  | gives _ ih => exact .gives ih
  | takes _ _ h2 _ _ ih _ _ _ _ => exact .takes ih h2 h2 h2 h2
  | takesKnown h _ t _ h2 _ _ _ _ _ _ => exact .takesKnown h h t.left h2 h2 h2 h2
  | function h _ e _ _ ih => exact .function h h e e ih
  | returns _ ih => exact .returns ih
  | needs h _ t _ h2 _ _ _ _ _ _ => exact .needs h h t.left h2 h2 h2 h2
  | fieldsEnd => exact .fieldsEnd
  | fieldsPi _ _ h2 _ _ ih _ _ _ _ => exact .fieldsPi ih h2 h2 h2 h2
  | fieldsKnown h _ t _ h2 _ _ _ _ _ _ => exact .fieldsKnown h h t.left h2 h2 h2 h2
  | fieldsCell _ j _ _ ih ih' => exact .fieldsCell ih j j ih'
end

/-- Equal values for the variables of a declaration. -/
structure Fitting (N : Module) (l : Nat) (Γ : Ctx) (uses : List Bool) (σ τ : Nat → Term) : Prop where
  fits : Fits Γ σ τ
  usable : ∀ i, uses[i]? = some true → Usable N l (σ i) (τ i)

section
variable {N : Module} {l : Nat} {Γ : Ctx} {uses : List Bool} {σ τ : Nat → Term}

theorem Fitting.nil : Fitting N l [] [] σ τ := ⟨.nil _ _, fun i h => by simp at h⟩
theorem Fitting.symm (f : Fitting N l Γ uses σ τ) : Fitting N l Γ uses τ σ := ⟨f.fits.symm, fun i h => (f.usable i h).symm⟩
theorem Fitting.left (f : Fitting N l Γ uses σ τ) : Fitting N l Γ uses σ σ := ⟨f.fits.left, fun i h => (f.usable i h).left⟩
theorem Fitting.right (f : Fitting N l Γ uses σ τ) : Fitting N l Γ uses τ τ := f.symm.left

theorem Fitting.plain (f : Fitting N l Γ uses σ τ) {π : Count} {A a b : Term} {P : Meaning} (hA : Means (A.subst σ) P) (hA' : Means (A.subst τ) P) (hab : P a b) :
    Fitting N l (.plain π A :: Γ) (false :: uses) (cons a σ) (cons b τ) := by
  refine ⟨f.fits.cons hA hA' hab, fun i h => ?_⟩
  cases i with
  | zero => cases h
  | succ i => exact f.usable i h

theorem hidden_fits {Γ : Ctx} {σ τ : Nat → Term} (f : Fits Γ σ τ) (a b : Term) : Fits (.hidden :: Γ) (cons a σ) (cons b τ) :=
  f.add (e := .hidden) (Means.base .void) (Means.base .void) (fun h => by cases h) (fun _ h => by cases h) fun _ h => by cases h

theorem Fitting.hidden (f : Fitting N l Γ uses σ τ) (a b : Term) : Fitting N l (.hidden :: Γ) (false :: uses) (cons a σ) (cons b τ) := by
  refine ⟨hidden_fits f.fits a b, fun i h => ?_⟩
  cases i with
  | zero => cases h
  | succ i => exact f.usable i h

theorem Fitting.positive (f : Fitting N l Γ uses σ τ) {a b : Term} (hab : Usable N l a b) :
    Fitting N l (.hidden :: Γ) (true :: uses) (cons a σ) (cons b τ) := by
  refine ⟨hidden_fits f.fits a b, fun i h => ?_⟩
  cases i with
  | zero => exact hab
  | succ i => exact f.usable i h
end

/-! ### Usable types have a meaning -/

section
variable (N : Module) (l : Nat)

/-- The leaves are all types that have a meaning. -/
def Known : Leaves := fun A P => At l A (.type P)

/-- Two data types whose parameters are equal. -/
def Explained (A A' : Term) : Prop := ∃ e E as bs Γ uses m rest, Join A (dataType e (argsOf as done)) ∧ Join A' (dataType e (argsOf bs done)) ∧ N.data e = some E ∧
  Opened E.ty E.positive as Γ uses (ret .total (sort (.type m))) rest ∧ Opened E.ty E.positive bs Γ uses (ret .total (sort (.type m))) rest ∧ m ≤ l ∧
  Fitting N l Γ uses (envOf as var) (envOf bs var)
end

/-- What is known about the module that the declarations of `N` were checked in. -/
structure Sound (N : Module) : Prop where
  declared : ∀ e E, N.data e = some E → Decls.data e = some E
  good : Accepted N
  sound : ∀ e E, N.data e = some E → ∀ j, Ok (N.before E.group) j → Sem j

theorem known_rel {l : Nat} {A A' a b : Term} {n : Nat} {P : Meaning} (h : At l A (.type P)) (h' : At l A' (.type P))
    (hab : Within (Known l) (.term n A a b) ∨ Within (Known l) (.term n A' b a)) : P a b :=
  hab.elim (fun hw => ⟨n, Interp.consistent (univ_good _) (fun _ _ h => h) hw P h⟩)
    fun hw => ⟨n, (h.exact (univ_good _)).symm (Interp.consistent (univ_good _) (fun _ _ h => h) hw P h')⟩

theorem UsableAt.covered {N : Module} {l : Nat} {g : Covering} (h : UsableAt N l g) : Covered (Known l) (Explained N l) g := by
  induction h with
  | known h h' _ => exact .leaf h h'
  | nullable _ ih => exact .nullable (.refl _) (.refl _) ih
  | box => exact .leaf (.boxOf _ _) (.boxOf _ _)
  | data hE ho ho' hm f hu _ => exact .data ⟨_, _, _, _, _, _, _, _, .refl _, .refl _, hE, ho, ho', hm, f, hu⟩
  | program h h' _ _ _ ih => exact .function (.refl _) (.refl _) h h' ih
  | gives _ ih => exact .callsEnd (.refl _) (.refl _) ih
  | takes _ _ _ _ _ ih ih1 => exact .callsPi (.refl _) (.refl _) ih fun _ a b _ => ih1 a b
  | takesKnown h h' _ _ _ _ _ ih1 => exact .callsPi (.refl _) (.refl _) (.leaf h h') fun _ a b hab => ih1 a b (known_rel h h' hab)
  | function h h' _ _ _ ih => exact .total (.refl _) (.refl _) h h' ih
  | returns _ ih => exact .totalEnd (.refl _) (.refl _) ih
  | needs h h' _ _ _ _ _ ih1 => exact .totalPi (.refl _) (.refl _) h h' ih1
  | fieldsEnd => exact .fieldsEnd (.refl _) (.refl _)
  | fieldsPi _ _ _ _ _ ih ih1 => exact .fieldsPi (.refl _) (.refl _) ih fun _ a b _ => ih1 a b
  | fieldsKnown h h' _ _ _ _ _ ih1 => exact .fieldsPi (.refl _) (.refl _) (.leaf h h') fun _ a b hab => ih1 a b (known_rel h h' hab)
  | fieldsCell _ j j' _ ih ih' => exact .fieldsCell (.refl _) (.refl _) j j' ih ih'

omit [Decls] in
theorem recursive_prog {M : Module} {G : Nat → Option Data} {m : Nat} {D : Data} {uses : List Bool} {Γ Δ : Ctx} {T : Term}
    (h : Recursive M G D m uses Γ Δ (.calls T)) : FunType .prog T := by
  generalize hg : Nested.calls T = g at h
  induction h generalizing T with
  | gives => cases hg; exact .ret _ _
  | takes _ _ _ ih => cases hg; exact .pi (ih rfl)
  | takesPlain _ _ _ ih => cases hg; exact .pi (ih rfl)
  | _ => cases hg

omit [Decls] in
theorem recursive_function {M : Module} {G : Nat → Option Data} {m : Nat} {D : Data} {uses : List Bool} {Γ Δ : Ctx} {T : Term}
    (h : Recursive M G D m uses Γ Δ (.total T)) : FunType .total T := by
  generalize hg : Nested.total T = g at h
  induction h generalizing T with
  | returns => cases hg; exact .ret _ _
  | needs _ _ _ ih => cases hg; exact .pi (ih rfl)
  | _ => cases hg

/-- What equal arguments for a data type have to give: two lists that fit its parameters. -/
def ArgsFit (N : Module) (l : Nat) (σ τ : Nat → Term) (K : Term) (positive : List Bool) (ps : Term) : Prop :=
  ∀ {M : Module} {n : Nat} {E : Data} {as bs : List Term} {Γ : Ctx} {uses : List Bool} {K' : Term}, ParamsOk M n Γ positive K' →
    Opened E.ty E.positive as Γ uses K' positive → Opened E.ty E.positive bs Γ uses K' positive → K.subst σ = K'.subst (envOf as var) →
    K.subst τ = K'.subst (envOf bs var) → Fitting N l Γ uses (envOf as var) (envOf bs var) →
    ∃ as' bs' Γ' uses' m rest, Opened E.ty E.positive as' Γ' uses' (ret .total (sort (.type m))) rest ∧
      Opened E.ty E.positive bs' Γ' uses' (ret .total (sort (.type m))) rest ∧ m ≤ l ∧ Fitting N l Γ' uses' (envOf as' var) (envOf bs' var) ∧
      argsOf as' done = argsOf as (ps.subst σ) ∧ argsOf bs' done = argsOf bs (ps.subst τ)

section
variable {N : Module} (hN : Sound N) {l : Nat}
include hN

/-- The types that `Recursive` allows are usable. -/
theorem usable_of_recursive {d m : Nat} {D : Data} (hD : N.data d = some D) (hm : m ≤ l) {uses : List Bool} {Γ Δ : Ctx} {g : Nested}
    (h : Recursive (N.before D.group) (N.group D.group) D m uses Γ Δ g) : ∀ {σ τ : Nat → Term}, Fitting N l Γ uses σ τ →
    match g with
    | .type A => Usable N l (A.subst σ) (A.subst τ)
    | .calls T => UsableAt N l (.calls (T.subst σ) (T.subst τ))
    | .total T => UsableAt N l (.total (T.subst σ) (T.subst τ))
    | .args K positive _ ps => ArgsFit N l σ τ K positive ps := by
  have sem := hN.sound d D hD
  have start {σ τ : Nat → Term} {e : Nat} {E : Data} {ps : Term} (hE : N.data e = some E) (ih : ArgsFit N l σ τ E.ty E.positive ps) :
      Usable N l (dataType e (ps.subst σ)) (dataType e (ps.subst τ)) := by
    obtain ⟨closed, _, n, params, _⟩ := hN.good e E hE
    obtain ⟨as, bs, Γ', uses', m', rest, ho, ho', hm', f', e1, e2⟩ := ih params .start .start ((closed.subst_eq _).trans (closed.subst_eq _).symm)
      ((closed.subst_eq _).trans (closed.subst_eq _).symm) .nil
    rw [show ps.subst σ = argsOf as done from e1.symm, show ps.subst τ = argsOf bs done from e2.symm]
    exact .data hE ho ho' hm' f'.fits f'.usable
  -- The type of a parameter that has nothing to do with the group.
  have typed {uses : List Bool} {Γ : Ctx} {A : Term} {s : Level} {σ τ : Nat → Term} (f : Fitting N l Γ uses σ τ)
      (hA : Ok (N.before D.group) (.term .erased Γ A (sort s) .total Uses.none)) (hn : s.number ≤ m) :
      ∃ P, At l (A.subst σ) (.type P) ∧ At l (A.subst τ) (.type P) ∧ TwinAt l (.type (A.subst σ) (A.subst τ)) := by
    obtain ⟨P, h1, h2, _, twin⟩ := (sem _ hA rfl σ τ f.fits).sort
    exact ⟨P, h1.mono (Nat.le_trans hn hm), h2.mono (Nat.le_trans hn hm), twin.mono (Nat.le_trans hn hm)⟩
  induction h with
  | plain hA hn _ => intro σ τ f; obtain ⟨P, h1, h2, twin⟩ := typed f hA hn; exact .known h1 h2 twin
  | var hu => exact fun f => f.usable _ hu
  | nullable _ ih => exact fun f => .nullable (ih f)
  | boxOf _ _ ih => exact fun f => .box (ih f)
  | group hE _ _ ih => exact fun f => start (group_data hE).2 (ih f)
  | data hE _ _ ih => exact fun f => start (before_data hE).2 (ih f)
  | program _ h ih => exact fun f => .program ((recursive_prog h).subst _) ((recursive_prog h).subst _) (ending_subst (recursive_prog h).ending.choose_spec) (ending_subst (recursive_prog h).ending.choose_spec) (ih f)
  | gives _ ih => exact fun f => .gives (ih f)
  | @takes uses Γ Δ π A T _ _ ihA ihT =>
    intro σ τ f
    have go {σ τ : Nat → Term} (f : Fitting N l Γ uses σ τ) (a b : Term) : UsableAt N l (.calls ((T.subst (liftSubst σ)).inst a) ((T.subst (liftSubst τ)).inst b)) := by
      rw [subst_cons, subst_cons]; exact ihT (f.hidden a b)
    exact .takes (ihA f) (go f) (go f.left) (go f.right) (go f.symm)
  | @takesPlain uses Γ Δ π A T s hA hn _ ihT =>
    intro σ τ f
    obtain ⟨P, h1, h2, twin⟩ := typed f hA hn
    have go {σ τ : Nat → Term} (f : Fitting N l Γ uses σ τ) (h1 : At l (A.subst σ) (.type P)) (h2 : At l (A.subst τ) (.type P)) (a b : Term) (hab : P a b) :
        UsableAt N l (.calls ((T.subst (liftSubst σ)).inst a) ((T.subst (liftSubst τ)).inst b)) := by
      rw [subst_cons, subst_cons]; exact ihT (f.plain ⟨_, h1⟩ ⟨_, h2⟩ hab)
    exact .takesKnown h1 h2 twin (go f h1 h2) (go f.left h1 h1) (go f.right h2 h2) (go f.symm h2 h1)
  | function _ h ih => exact fun f => .function ((recursive_function h).subst _) ((recursive_function h).subst _) (ending_subst (recursive_function h).ending.choose_spec) (ending_subst (recursive_function h).ending.choose_spec) (ih f)
  | returns _ ih => exact fun f => .returns (ih f)
  | @needs uses Γ Δ π A T s hA hn _ ihT =>
    intro σ τ f
    obtain ⟨P, h1, h2, twin⟩ := typed f hA hn
    have go {σ τ : Nat → Term} (f : Fitting N l Γ uses σ τ) (h1 : At l (A.subst σ) (.type P)) (h2 : At l (A.subst τ) (.type P)) (a b : Term) (hab : P a b) :
        UsableAt N l (.total ((T.subst (liftSubst σ)).inst a) ((T.subst (liftSubst τ)).inst b)) := by
      rw [subst_cons, subst_cons]; exact ihT (f.plain ⟨_, h1⟩ ⟨_, h2⟩ hab)
    exact .needs h1 h2 twin (go f h1 h2) (go f.left h1 h1) (go f.right h2 h2) (go f.symm h2 h1)
  | done hn =>
    intro σ τ f M n E as bs Γ' uses' K' hK ho ho' e _ f'
    cases hK with
    | done => cases e; exact ⟨as, bs, _, _, _, _, ho, ho', Nat.le_trans hn hm, f', rfl, rfl⟩
    | fixed | positive => cases e
  | @fixed uses Γ Δ P K positive exact p ps hr hp _ _ ih =>
    intro σ τ f M n E as bs Γ' uses' K' hK ho ho' e e' f'
    cases hK with
    | done => cases e
    | positive hr' => rw [hr] at hr'; cases hr'
    | @fixed _ _ P' K' _ _ _ hK' =>
      obtain ⟨_, eP, eK⟩ := Term.bind.inj e
      obtain ⟨_, eP', eK'⟩ := Term.bind.inj e'
      obtain ⟨Q, hQ, hQ', hp⟩ := sem _ hp rfl σ τ f.fits
      have eP : P.subst σ = P'.subst (envOf as var) := eP
      have eP' : P.subst τ = P'.subst (envOf bs var) := eP'
      rw [eP] at hQ
      rw [eP'] at hQ'
      obtain ⟨as', bs', Γ'', uses'', m', rest, h1, h1', h2, h3, h4, h5⟩ := ih f hK' (.fixed (a := p.subst σ) ho hr) (.fixed (a := p.subst τ) ho' hr)
        (by rw [envOf_add, inst_cons, ← subst_cons, ← subst_cons]; exact congrArg (fun t => Term.inst t (p.subst σ)) eK)
        (by rw [envOf_add, inst_cons, ← subst_cons, ← subst_cons]; exact congrArg (fun t => Term.inst t (p.subst τ)) eK')
        (by rw [envOf_add, envOf_add]; exact f'.plain hQ hQ' hp)
      exact ⟨as', bs', Γ'', uses'', m', rest, h1, h1', h2, h3, h4.trans (argsOf_add _ _ _), h5.trans (argsOf_add _ _ _)⟩
  | @nested uses Γ Δ k K positive exact p ps hr _ _ _ ihp ih =>
    intro σ τ f M n E as bs Γ' uses' K' hK ho ho' e e' f'
    cases hK with
    | done => cases e
    | fixed hr' => rw [hr] at hr'; cases hr'
    | positive _ _ hK' =>
      obtain ⟨_, eP, eK⟩ := Term.bind.inj e
      obtain ⟨_, _, eK'⟩ := Term.bind.inj e'
      cases eP
      obtain ⟨as', bs', Γ'', uses'', m', rest, h1, h1', h2, h3, h4, h5⟩ := ih f hK' (.positive (a := p.subst σ) ho hr) (.positive (a := p.subst τ) ho' hr)
        (by rw [envOf_add, inst_cons, ← subst_cons, ← subst_cons]; exact congrArg (fun t => Term.inst t (p.subst σ)) eK)
        (by rw [envOf_add, inst_cons, ← subst_cons, ← subst_cons]; exact congrArg (fun t => Term.inst t (p.subst τ)) eK')
        (by rw [envOf_add, envOf_add]; exact f'.positive (ihp f))
      exact ⟨as', bs', Γ'', uses'', m', rest, h1, h1', h2, h3, h4.trans (argsOf_add _ _ _), h5.trans (argsOf_add _ _ _)⟩

omit [Decls] hN in
theorem FieldsOk.telescope {M : Module} {G : Nat → Option Data} {d params l k : Nat} {D : Data} {Γ Δ : Ctx} {uses cells : List Bool} {mutable : Bool} {T : Term}
    (h : FieldsOk M G d D params l Γ Δ uses k mutable T cells) : Telescope T := by
  induction h with
  | done => exact .ret _ _ _
  | proof _ _ _ ih | erased _ _ _ ih | recursive _ _ _ ih | cell _ _ _ ih => exact .pi ih
  | field _ _ _ _ ih => exact .pi ih

omit [Decls] hN in
theorem CtorOk.telescope {M : Module} {G : Nat → Option Data} {d l n : Nat} {D : Data} {Γ Δ : Ctx} {uses positive cells : List Bool} {K T : Term}
    (h : CtorOk M G d D l n Γ Δ uses K positive T cells) : Telescope T := by
  induction h with
  | fields h => exact h.telescope
  | fixed _ _ ih | positive _ _ ih => exact .pi ih

/-- The fields of an accepted constructor are usable. -/
theorem fields_usable {d m n : Nat} {D : Data} (hD : N.data d = some D) (hm : m ≤ l) {uses : List Bool} {Γ Δ : Ctx} {k : Nat} {mutable : Bool}
    {T : Term} {cells : List Bool} (h : FieldsOk (N.before D.group) (N.group D.group) d D n m Γ Δ uses k mutable T cells) :
    ∀ {σ τ : Nat → Term}, Fitting N l Γ uses σ τ → UsableAt N l (.fields (markCells cells (T.subst σ)) (markCells cells (T.subst τ))) := by
  have next {Γ : Ctx} {uses cells : List Bool} {σ τ : Nat → Term} {π : Count} {A T : Term} {s : Level} (ht : Telescope T) (f : Fitting N l Γ uses σ τ)
      (hA : Ok (N.before D.group) (.term .erased Γ A (sort s) .total Uses.none)) (hs : s.number ≤ m)
      (ih : ∀ {σ τ}, Fitting N l (.plain π A :: Γ) (false :: uses) σ τ → UsableAt N l (.fields (markCells cells (T.subst σ)) (markCells cells (T.subst τ)))) :
      UsableAt N l (.fields (markCells (false :: cells) ((pi π A T).subst σ)) (markCells (false :: cells) ((pi π A T).subst τ))) := by
    obtain ⟨P, h1, h2, _, twin⟩ := (hN.sound d D hD _ hA rfl σ τ f.fits).sort
    have h1 := h1.mono (Nat.le_trans hs hm)
    have h2 := h2.mono (Nat.le_trans hs hm)
    have go {σ τ : Nat → Term} (f : Fitting N l Γ uses σ τ) (h1 : At l (A.subst σ) (.type P)) (h2 : At l (A.subst τ) (.type P)) (a b : Term) (hab : P a b) :
        UsableAt N l (.fields ((markCells cells (T.subst (liftSubst σ))).inst a) ((markCells cells (T.subst (liftSubst τ))).inst b)) := by
      rw [mark_inst ht, mark_inst ht]
      exact ih (f.plain ⟨_, h1⟩ ⟨_, h2⟩ hab)
    exact .fieldsKnown h1 h2 (twin.mono (Nat.le_trans hs hm)) (go f h1 h2) (go f.left h1 h1) (go f.right h2 h2) (go f.symm h2 h1)
  induction h with
  | done => intro σ τ _; rw [mark_nil, mark_nil]; exact .fieldsEnd
  | proof hA hs hT ih | erased hA hs hT ih => exact fun f => next hT.telescope f hA hs ih
  | field hA hs _ hT ih => exact fun f => next hT.telescope f hA hs ih
  | @recursive Γ Δ uses fields mutable π A T cells _ hA hT ih =>
    intro σ τ f
    have go {σ τ : Nat → Term} (f : Fitting N l Γ uses σ τ) (a b : Term) :
        UsableAt N l (.fields ((markCells cells (T.subst (liftSubst σ))).inst a) ((markCells cells (T.subst (liftSubst τ))).inst b)) := by
      rw [mark_inst hT.telescope, mark_inst hT.telescope]
      exact ih (f.hidden a b)
    exact .fieldsPi (usable_of_recursive hN hD hm hA f) (go f) (go f.left) (go f.right) (go f.symm)
  | @cell Γ Δ uses fields mutable A cells T hA _ hT ih =>
    intro σ τ f
    have same (σ : Nat → Term) (a : Term) : (T.shift 1).subst (cons a σ) = T.subst σ := by rw [shift_cons, shift_zero]
    refine .fieldsCell (V := markCells cells (T.subst σ)) (V' := markCells cells (T.subst τ)) (usable_of_recursive hN hD hm hA f) (fun a => ?_) (fun a => ?_) ?_
    · rw [mark_inst hT.telescope, same]; exact .refl _
    · rw [mark_inst hT.telescope, same]; exact .refl _
    · have := ih (f.hidden hole hole)
      rwa [same, same] at this

theorem ctorOk_opened {M : Module} {G : Nat → Option Data} {d l : Nat} {D : Data} {K K' : Term} {positive rest uses : List Bool} {as : List Term} {Γ : Ctx}
    (h : Opened K positive as Γ uses K' rest) {C : Term} {cells : List Bool} (hC : CtorOk M G d D l 0 [] [] [] K positive C cells) :
    ∃ Δ cells', CtorOk M G d D l as.length Γ Δ uses K' rest (peel as.length C) cells' ∧ cells = List.replicate as.length false ++ cells' := by
  induction h with
  | start => exact ⟨_, _, hC, rfl⟩
  | @fixed as a Γ uses P K' rest _ hr ih =>
    obtain ⟨Δ, cells', ih, hcells⟩ := ih
    generalize hT : peel as.length C = T at ih
    rw [List.length_append, List.length_singleton]
    cases ih with
    | fixed _ h => exact ⟨_, _, by rw [peel_next hT]; exact h, by rw [hcells, List.replicate_succ', List.append_assoc]; rfl⟩
    | positive hr' => rw [hr] at hr'; cases hr'
  | @positive as a Γ uses m K' rest _ hr ih =>
    obtain ⟨Δ, cells', ih, hcells⟩ := ih
    generalize hT : peel as.length C = T at ih
    rw [List.length_append, List.length_singleton]
    cases ih with
    | fixed hr' => rw [hr] at hr'; cases hr'
    | positive _ h => exact ⟨_, _, by rw [peel_next hT]; exact h, by rw [hcells, List.replicate_succ', List.append_assoc]; rfl⟩

theorem fieldsFor_args {C : Ctor} (ht : Telescope C.ty) {as : List Term} {cells : List Bool} (hc : C.cells = List.replicate as.length false ++ cells) :
    C.fieldsFor (argsOf as done) = markCells cells ((peel as.length C.ty).subst (envOf as var)) := by
  rw [fieldsFor_mark ht, argsOf_count, argsOf_subst, hc, List.drop_left' (by simp)]

/-- The fields of two equal data types are usable. -/
theorem data_fields {e m : Nat} {E : Data} {as bs : List Term} {Γ : Ctx} {uses rest : List Bool} (hE : N.data e = some E)
    (ho : Opened E.ty E.positive as Γ uses (ret .total (sort (.type m))) rest) (ho' : Opened E.ty E.positive bs Γ uses (ret .total (sort (.type m))) rest) (hm : m ≤ l)
    (f : Fitting N l Γ uses (envOf as var) (envOf bs var)) (c : Nat) (C : Ctor) (hC : E.ctors[c]? = some C) :
    UsableAt N l (.fields (C.fieldsFor (argsOf as done)) (C.fieldsFor (argsOf bs done))) := by
  obtain ⟨_, _, n, _, ctors⟩ := hN.good e E hE
  have hctor := (ctors C (List.mem_of_getElem? hC)).2
  have len : as.length = bs.length := by have := ho.pis; rw [ho'.pis] at this; omega
  obtain ⟨Δ, cells, hc, hcells⟩ := ctorOk_opened hN ho hctor
  rw [fieldsFor_args hN hctor.telescope hcells, fieldsFor_args hN hctor.telescope (by rw [← len]; exact hcells), ← len]
  cases hc with
  | fields hf => exact fields_usable hN hE hm hf f

theorem closed : Closed (Known l) (Explained N l) where
  leaf h j := Interp.join (univ_good _) h j
  join := fun ⟨e, E, as, bs, Γ, uses, m, rest, i, i', h⟩ j j' => ⟨e, E, as, bs, Γ, uses, m, rest, j.symm.trans i, j'.symm.trans i', h⟩
  symm := fun ⟨e, E, as, bs, Γ, uses, m, rest, i, i', hE, ho, ho', hm, f⟩ => ⟨e, E, bs, as, Γ, uses, m, rest, i', i, hE, ho', ho, hm, f.symm⟩
  left := fun ⟨e, E, as, bs, Γ, uses, m, rest, i, _, hE, ho, _, hm, f⟩ => ⟨e, E, as, as, Γ, uses, m, rest, i, i, hE, ho, ho, hm, f.left⟩
  data := by
    rintro A A' ⟨e, E, as, bs, Γ, uses, m, rest, i, i', hE, ho, ho', hm, f⟩
    exact ⟨e, E, _, _, i, i', argsOf_isArgs as, argsOf_isArgs bs, hN.declared e E hE, by rw [ho.pis, argsOf_count]; rfl, by rw [ho'.pis, argsOf_count]; rfl,
      fun c C hC => (data_fields hN hE ho ho' hm f c C hC).covered⟩

theorem contained : Contained (Known l) (Explained N l) where
  toClosed := closed hN
  consistent hK hw := Interp.consistent (univ_good _) (fun _ _ h => h) hw _ hK
  swap hK hc hab := Interp.moves (univ_good _) (closed hN) hK _ hc _ _ _ hab

/-- **Usable types have a meaning**, also if they contain themselves. -/
theorem UsableAt.means {A A' : Term} (h : Usable N l A A') : ∃ P, At l A (.type P) ∧ At l A' (.type P) :=
  Interp.of_covered (univ_good _) (contained hN) (fun _ _ _ h h' => by cases h.unique (univ_good _) h' trivial; rfl) (fun _ _ h => h.exact (univ_good _))
    (fun _ _ h => h) h.covered

/-- Usable types that are equal have the same structure. -/
theorem UsableAt.twin {A A' : Term} (h : Usable N l A A') : TwinAt l (.type A A') := by
  -- What is still to be looked at: usable types, and the later fields after evaluation.
  let L : Covering → Prop := fun g => UsableAt N l g ∨ (∃ T T', g = .calls T T' ∧ UsableAt N l (.total T T')) ∨
    ∃ V V' T T', g = .fields V V' ∧ Join V T ∧ Join V' T' ∧ UsableAt N l (.fields T T')
  refine Twin.by (L := fun g => L g ∧ ∀ T T', g ≠ .total T T') (fun g ⟨hg, hn⟩ => ?_) ⟨.inl h, fun _ _ e => by cases e⟩
  have more {A A' : Term} (h : UsableAt N l (.type A A')) : (L (.type A A') ∧ ∀ T T', Covering.type A A' ≠ .total T T') ∨ Twin (Univ l) l (.type A A') :=
    .inl ⟨.inl h, fun _ _ e => by cases e⟩
  have calls {A A' : Term} (h : UsableAt N l (.calls A A')) : (L (.calls A A') ∧ ∀ T T', Covering.calls A A' ≠ .total T T') ∨ Twin (Univ l) l (.calls A A') :=
    .inl ⟨.inl h, fun _ _ e => by cases e⟩
  have totals {A A' : Term} (h : UsableAt N l (.total A A')) : (L (.calls A A') ∧ ∀ T T', Covering.calls A A' ≠ .total T T') ∨ Twin (Univ l) l (.calls A A') :=
    .inl ⟨.inr (.inl ⟨_, _, rfl, h⟩), fun _ _ e => by cases e⟩
  have fields {V V' T T' : Term} (h : UsableAt N l (.fields T T')) (j : Join V T) (j' : Join V' T') :
      (L (.fields V V') ∧ ∀ T T', Covering.fields V V' ≠ .total T T') ∨ Twin (Univ l) l (.fields V V') :=
    .inl ⟨.inr (.inr ⟨_, _, _, _, rfl, j, j', h⟩), fun _ _ e => by cases e⟩
  have rel {A : Term} {P Q : Meaning} {a b : Term} (h : At l A (.type P)) (h' : At l A (.type Q)) (hab : Q a b) : P a b := by
    cases h.unique (univ_good _) h' trivial; exact hab
  have looks {V V' T T' : Term} (j : Join V T) (j' : Join V' T') (h : UsableAt N l (.fields T T')) :
      Step (Univ l) l (fun g => (L g ∧ ∀ T T', g ≠ .total T T') ∨ Twin (Univ l) l g) (.fields V V') := by
    refine ⟨_, _, j, j', ?_⟩
    cases h with
    | fieldsEnd => exact .ret
    | fieldsPi hA h1 => exact .pi (more hA) fun _ a b _ _ => fields (h1 a b) (.refl _) (.refl _)
    | fieldsKnown h h' twin h1 => exact .pi (.inr twin) fun _ a b hP hab => fields (h1 a b (rel h hP hab)) (.refl _) (.refl _)
    | fieldsCell hA i i' hV => exact .cell (more hA) fun a b => fields hV (i a) (i' b)
  rcases hg with hg | ⟨T, T', rfl, hg⟩ | ⟨V, V', T, T', rfl, j, j', hg⟩
  · cases g with
    | total T T' => exact absurd rfl (hn T T')
    | fields T T' => exact looks (.refl _) (.refl _) hg
    | calls T T' =>
      refine ⟨_, _, .refl _, .refl _, ?_⟩
      cases hg with
      | gives hB => exact .ret (more hB)
      | takes hA h1 => exact .pi (more hA) fun _ a b _ _ => calls (h1 a b)
      | takesKnown h h' twin h1 => exact .pi (.inr twin) fun _ a b hP hab => calls (h1 a b (rel h hP hab))
    | type A A' =>
      have means := hg.means hN
      cases hg with
      | known _ _ twin => exact twin.look.mono fun _ h => .inr h
      | nullable hA => exact ⟨means, _, _, _, .refl _, .refl _, .nullable (more hA)⟩
      | box hA => exact ⟨means, _, _, _, .refl _, .refl _, .box (more hA)⟩
      | data hE ho ho' hm f hu =>
        have count := ho.pis.symm.trans ho'.pis
        exact ⟨means, _, _, _, .refl _, .refl _, .data (hN.declared _ _ hE) (argsOf_isArgs _) (argsOf_isArgs _) (by rw [argsOf_count, argsOf_count]; omega)
          fun c C hC => fields (data_fields hN hE ho ho' hm ⟨f, hu⟩ c C hC) (.refl _) (.refl _)⟩
      | program _ _ e e' hT => exact ⟨means, _, _, _, .refl _, .refl _, .function e e' (calls hT)⟩
      | function _ _ e e' hT => exact ⟨means, _, _, _, .refl _, .refl _, .function e e' (totals hT)⟩
  · refine ⟨_, _, .refl _, .refl _, ?_⟩
    cases hg with
    | returns hB => exact .ret (more hB)
    | needs h h' twin h1 => exact .pi (.inr twin) fun _ a b hP hab => totals (h1 a b (rel h hP hab))
  · exact looks j j' hg
end

/-! ## Constructors -/

/-- What the rest needs to know about the fields of a constructor: each type has one meaning, for all equal values of the earlier fields. -/
inductive FieldList (d params l : Nat) (ε : Mode) : ((Nat → Term) → (Nat → Term) → Prop) → Nat → Term → List Bool → Prop where
  | done {S fields} : FieldList d params l ε S fields (ret ε (dataType d (ownParams params fields))) []
  | field {S S' : (Nat → Term) → (Nat → Term) → Prop} {fields π A T b cells} :
      (∀ σ τ, S σ τ → ∃ P, At l (A.subst σ) (.type P) ∧ At l (A.subst τ) (.type P) ∧ TwinAt l (.type (A.subst σ) (A.subst τ)) ∧
        ∀ a b, P a b → S' (cons a σ) (cons b τ)) →
      FieldList d params l ε S' (fields + 1) T cells → FieldList d params l ε S fields (pi π A T) (b :: cells)

theorem FieldsOk.list {N : Module} (hN : Sound N) {d l n : Nat} {D : Data} (hD : N.data d = some D) {uses : List Bool} {Γ Δ : Ctx} {k : Nat}
    {mutable : Bool} {T : Term} {cells : List Bool} (h : FieldsOk (N.before D.group) (N.group D.group) d D n l Γ Δ uses k mutable T cells) :
    ∃ ε, FieldList d n l ε (Fitting N l Γ uses) k T cells ∧ (ε = .total → mutable = false ∧ Frozen cells) := by
  have next {Γ : Ctx} {uses : List Bool} {σ τ : Nat → Term} {π : Count} {A : Term} {s : Level} (f : Fitting N l Γ uses σ τ)
      (hA : Ok (N.before D.group) (.term .erased Γ A (sort s) .total Uses.none)) (hs : s.number ≤ l) :
      ∃ P, At l (A.subst σ) (.type P) ∧ At l (A.subst τ) (.type P) ∧ TwinAt l (.type (A.subst σ) (A.subst τ)) ∧
        ∀ a b, P a b → Fitting N l (.plain π A :: Γ) (false :: uses) (cons a σ) (cons b τ) := by
    obtain ⟨P, h1, h2, _, twin⟩ := (hN.sound d D hD _ hA rfl σ τ f.fits).sort
    exact ⟨P, h1.mono hs, h2.mono hs, twin.mono hs, fun a b hab => f.plain ⟨_, h1⟩ ⟨_, h2⟩ hab⟩
  have rest {uses : List Bool} {Γ Δ : Ctx} {A : Term} (hA : Recursive (N.before D.group) (N.group D.group) D l uses Γ Δ (.type A)) (σ τ : Nat → Term)
      (f : Fitting N l Γ uses σ τ) :
      ∃ P, At l (A.subst σ) (.type P) ∧ At l (A.subst τ) (.type P) ∧ TwinAt l (.type (A.subst σ) (A.subst τ)) ∧
        ∀ a b, P a b → Fitting N l (.hidden :: Γ) (false :: uses) (cons a σ) (cons b τ) := by
    have usable := usable_of_recursive hN hD (Nat.le_refl l) hA f
    obtain ⟨P, h1, h2⟩ := usable.means hN
    exact ⟨P, h1, h2, usable.twin hN, fun a b _ => f.hidden a b⟩
  have falses {cells : List Bool} (h : Frozen cells) : Frozen (false :: cells) := by
    intro i b hb
    cases i with
    | zero => cases hb; rfl
    | succ i => exact h i b hb
  induction h with
  | @done _ _ _ _ mutable ε he =>
    refine ⟨ε, .done, fun h => ⟨?_, fun i b h => by simp at h⟩⟩
    cases mutable with
    | false => rfl
    | true => rw [h] at he; cases he
  | proof hA hs _ ih | erased hA hs _ ih =>
    obtain ⟨ε, ih, he⟩ := ih
    exact ⟨ε, .field (fun σ τ f => next f hA hs) ih, fun h => ⟨(he h).1, falses (he h).2⟩⟩
  | field hA hs _ _ ih =>
    obtain ⟨ε, ih, he⟩ := ih
    exact ⟨ε, .field (fun σ τ f => next f hA hs) ih, fun h => ⟨(he h).1, falses (he h).2⟩⟩
  | recursive _ hA _ ih =>
    obtain ⟨ε, ih, he⟩ := ih
    exact ⟨ε, .field (rest hA) ih, fun h => ⟨(he h).1, falses (he h).2⟩⟩
  | cell hA _ _ ih =>
    obtain ⟨ε, ih, he⟩ := ih
    exact ⟨ε, .field (rest hA) ih, fun h => by cases (he h).1⟩

section
variable {d n l : Nat} {ε : Mode} {S : (Nat → Term) → (Nat → Term) → Prop} {k : Nat} {T : Term} {cells : List Bool}

theorem FieldList.shape (h : FieldList d n l ε S k T cells) : FunType ε T ∧ T.ending = some (false, cells.length) ∧ EndsIn d n k T ∧ T.pis = cells.length := by
  induction h with
  | done => exact ⟨.ret _ _, rfl, .done, rfl⟩
  | field _ _ ih => exact ⟨.pi ih.1, ending_pi ih.2.1, .pi ih.2.2.1, congrArg (· + 1) ih.2.2.2⟩

/-- The type of a constructor, after its parameters. -/
theorem FieldList.tele (h : FieldList d n l ε S k T cells) :
    ∀ σ τ, S σ τ → SameType (.type l) (dataType d ((ownParams n k).subst σ)) (dataType d ((ownParams n k).subst τ)) → SameTele (.type l) (T.subst σ) (T.subst τ) := by
  induction h with
  | done => intro σ τ _ ⟨P, h1, h2, _, twin⟩; exact sameRet _ h1 h2 twin
  | @field S S' k π A T b cells hA rest ih =>
    intro σ τ f h
    obtain ⟨P, h1, h2, twin, next⟩ := hA σ τ f
    have := samePi (l := l) (s := .type l) (π := π) h1 h2 ⟨_, ending_subst (σ := liftSubst σ) rest.shape.2.1, ending_subst (σ := liftSubst τ) rest.shape.2.1⟩ twin
      fun a b hab => by
        rw [subst_cons, subst_cons]
        exact ih _ _ (next a b hab) (by rw [ownParams_shift, ownParams_shift]; exact h)
    rwa [show (Level.type l).above l = .type l from congrArg Level.type (Nat.max_self l)] at this

/-- Something that makes equal values of equal fields is equal to itself at the type of the constructor. -/
theorem FieldList.make (h : FieldList d n l .total S k T cells) :
    ∀ {σ τ : Nat → Term} {l' : Nat} {R P : Meaning}, S σ τ → At l' (T.subst σ) (.fields R) → Means (dataType d ((ownParams n k).subst σ)) P →
      ∀ R', Calls (T.subst σ) R' → ∀ q q' : Term → Term, (∀ fs gs, R fs gs → P (q fs) (q' gs)) → R' q q' := by
  induction h with
  | @done S k =>
    intro σ τ l' R P _ hR hP R' hR' q q' hq
    cases Interp.fieldsEnd_inv (ε := .total) (B := (dataType d (ownParams n k)).subst σ) hR
    obtain ⟨P', hP', rfl⟩ := Calls.retTotal (B := dataType d ((ownParams n k).subst σ)) hR'
    cases hP.unique hP'
    exact hq _ _ (flat_iff.mpr ⟨rfl, rfl⟩)
  | @field S S' k π A T b cells hA _ ih =>
    intro σ τ l' R P f hR hP R' hR' q q' hq
    obtain ⟨Q, F, hQ, exist, _, moves, hT, rfl⟩ := Interp.fieldsPi_inv (A := A.subst σ) hR
    refine Calls.pi_intro hR' fun Q' hQ' a b hab R2 hR2 => ?_
    cases Means.unique ⟨_, hQ⟩ hQ'
    obtain ⟨Q', h1, h2, _, next⟩ := hA σ τ f
    cases hQ'.unique ⟨_, h1⟩
    have ha := hQ'.good.left hab
    obtain ⟨R1, hR1⟩ := exist a ha
    have h3 := hT a R1 ha hR1
    rw [subst_cons] at hR2 h3
    refine ih (next a b hab) h3 (by rw [ownParams_shift]; exact hP) R2 hR2 _ _ fun fs gs hfs => ?_
    exact hq _ _ (consRel_iff.mpr ⟨a, b, fs, gs, R1, rfl, rfl, hab, hR1, hfs⟩)
end

omit [Decls] in
theorem CtorOk.ends {M : Module} {G : Nat → Option Data} {d l n : Nat} {D : Data} {Γ Δ : Ctx} {uses positive cells : List Bool} {K T : Term}
    (h : CtorOk M G d D l n Γ Δ uses K positive T cells) : EndsIn d (n + K.pis) 0 (peel K.pis T) ∧ CellsExist T cells ∧ cells.length = T.pis := by
  induction h with
  | @fields params _ _ _ _ T cells hf =>
    suffices h : ∀ {Γ Δ uses k mutable T cells}, FieldsOk M G d D params l Γ Δ uses k mutable T cells → EndsIn d params k T ∧ CellsExist T cells ∧ cells.length = T.pis from
      h hf
    intro Γ Δ uses k mutable T cells hf
    induction hf with
    | done => exact ⟨.done, .done, rfl⟩
    | proof _ _ _ ih | erased _ _ _ ih | recursive _ _ _ ih => exact ⟨.pi ih.1, .plain ih.2.1, congrArg (· + 1) ih.2.2⟩
    | field _ _ _ _ ih => exact ⟨.pi ih.1, .plain ih.2.1, congrArg (· + 1) ih.2.2⟩
    | cell _ _ _ ih => exact ⟨.pi ih.1, .cell ih.2.1, congrArg (· + 1) ih.2.2⟩
  | @fixed params _ _ _ _ _ K T _ _ _ ih | @positive params _ _ _ _ _ K T _ _ _ ih =>
    refine ⟨?_, .plain ih.2.1, congrArg (· + 1) ih.2.2⟩
    have := ih.1
    rwa [show params + 1 + K.pis = params + (K.pis + 1) by omega] at this

section
variable {N : Module} (hN : Sound N) {d l : Nat} {D : Data} (hD : N.data d = some D)
include hN hD

/-- Equal parameters make equal data types. -/
theorem same_data {as bs : List Term} {Γ : Ctx} {uses rest : List Bool} (ho : Opened D.ty D.positive as Γ uses (ret .total (sort (.type l))) rest)
    (ho' : Opened D.ty D.positive bs Γ uses (ret .total (sort (.type l))) rest) (f : Fitting N l Γ uses (envOf as var) (envOf bs var)) :
    SameType (.type l) (dataType d (argsOf as done)) (dataType d (argsOf bs done)) := by
  have usable := UsableAt.data hD ho ho' (Nat.le_refl l) f.fits f.usable
  obtain ⟨P, h1, h2⟩ := usable.means hN
  refine ⟨P, h1, h2, ?_, usable.twin hN⟩
  cases l with
  | succ => trivial
  | zero =>
    rintro a b ⟨n, h⟩
    obtain ⟨_, _, _, _, _, mem⟩ := Interp.data_inv (univ_good _) (argsOf_isArgs as) h1
    obtain ⟨c, C, qs, qs', fs, gs, m, _, _, _, _, _, _, ⟨x, ha, hx⟩, ⟨y, hb, hy⟩, _⟩ := (mem _ _ _).mp h
    obtain ⟨_, rfl, _⟩ := hx.ctor_inv
    obtain ⟨_, rfl, _⟩ := hy.ctor_inv
    exact ⟨_, _, _, ha, hb, rfl, rfl⟩

/-- One more parameter, for the type of the data type and for those of the constructors. -/
theorem param_step {P K : Term} {as bs : List Term} {s : Level} {r : Nat} {PP : Meaning} (hs : s.proofs = false) (hb : ∃ m, K.ending = some (false, m))
    (h1 : At r (P.subst (envOf as var)) (.type PP)) (h2 : At r (P.subst (envOf bs var)) (.type PP))
    (twin : TwinAt r (.type (P.subst (envOf as var)) (P.subst (envOf bs var)))) {g : List Term → Term → Term}
    (hg : ∀ as a rest, g (as ++ [a]) rest = g as (arg .erased a rest))
    (next : ∀ a b, PP a b → SameTele s (K.subst (envOf (as ++ [a]) var)) (K.subst (envOf (bs ++ [b]) var)) ∧
      ∀ R, Calls (K.subst (envOf (as ++ [a]) var)) R → R (g (as ++ [a])) (g (bs ++ [b]))) :
    SameTele (s.above r) ((pi .erased P K).subst (envOf as var)) ((pi .erased P K).subst (envOf bs var)) ∧
      ∀ R, Calls ((pi .erased P K).subst (envOf as var)) R → R (g as) (g bs) := by
  obtain ⟨m, hb⟩ := hb
  constructor
  · refine samePi h1 h2 ⟨m, by rw [hs]; exact ending_subst hb, by rw [hs]; exact ending_subst hb⟩ twin fun a b hab => ?_
    rw [subst_cons, subst_cons, ← envOf_add, ← envOf_add]
    exact (next a b hab).1
  · intro R hR
    refine Calls.pi_intro hR fun Q hQ a b hab R' hR' => ?_
    cases hQ.unique ⟨_, h1⟩
    rw [subst_cons, ← envOf_add] at hR'
    have := (next a b hab).2 R' hR'
    rwa [show g (as ++ [a]) = fun r => g as (arg .erased a r) from funext (hg as a), show g (bs ++ [b]) = fun r => g bs (arg .erased b r) from funext (hg bs b)] at this

theorem params_right {Γ : Ctx} {positive : List Bool} {K : Term} (h : ParamsOk (N.before D.group) l Γ positive K) :
    ∃ s, s.proofs = false ∧ (∃ m, K.ending = some (false, m)) ∧ ∀ (as bs : List Term) (uses : List Bool), Opened D.ty D.positive as Γ uses K positive →
      Opened D.ty D.positive bs Γ uses K positive → Fitting N l Γ uses (envOf as var) (envOf bs var) →
      SameTele s (K.subst (envOf as var)) (K.subst (envOf bs var)) ∧
      ∀ R, Calls (K.subst (envOf as var)) R → R (fun r => app (atom (.data d)) (argsOf as r)) (fun r => app (atom (.data d)) (argsOf bs r)) := by
  induction h with
  | done =>
    refine ⟨.type (l + 1), rfl, ⟨_, rfl⟩, fun as bs uses ho ho' f => ⟨sameRet .total (.sort (Nat.lt_succ_self _)) (.sort (Nat.lt_succ_self _)) (.sort (Nat.lt_succ_self _)), fun R hR => ?_⟩⟩
    obtain ⟨P, hP, rfl⟩ := Calls.retTotal (B := sort (.type l)) hR
    rw [hP.unique (Means.sort _)]
    exact flat_iff.mpr ((univ_iff (Nat.lt_succ_self _)).mpr (same_data hN hD ho ho' f))
  | @fixed Γ positive P K r hr hP _ ih =>
    obtain ⟨s, hs, ⟨m, hb⟩, ih⟩ := ih
    refine ⟨s.above r.number, by rw [above_proofs, hs], ⟨_, ending_pi hb⟩, fun as bs uses ho ho' f => ?_⟩
    obtain ⟨PP, h1, h2, _, twin⟩ := (hN.sound d D hD _ hP rfl _ _ f.fits).sort
    refine param_step (g := fun as r => app (atom (.data d)) (argsOf as r)) hN hD hs ⟨m, hb⟩ h1 h2 twin (fun as a rest => by rw [argsOf_add]) fun a b hab => ?_
    exact ih _ _ _ (.fixed ho hr) (.fixed ho' hr) (by rw [envOf_add, envOf_add]; exact f.plain ⟨_, h1⟩ ⟨_, h2⟩ hab)
  | @positive Γ positive m K hr hm _ ih =>
    obtain ⟨s, hs, ⟨n, hb⟩, ih⟩ := ih
    refine ⟨s.above (m + 1), by rw [above_proofs, hs], ⟨_, ending_pi hb⟩, fun as bs uses ho ho' f => ?_⟩
    refine param_step (P := sort (.type m)) (g := fun as r => app (atom (.data d)) (argsOf as r)) hN hD hs ⟨n, hb⟩ (.sort (s := .type m) (Nat.lt_succ_self m))
      (.sort (s := .type m) (Nat.lt_succ_self m)) (.sort (Nat.lt_succ_self m)) (fun as a rest => by rw [argsOf_add]) fun a b hab => ?_
    obtain ⟨Q, h1, h2, _, twin⟩ := (univ_iff (Nat.lt_succ_self m)).mp (flat_iff.mp hab)
    exact ih _ _ _ (.positive ho hr) (.positive ho' hr) (by rw [envOf_add, envOf_add]; exact f.positive (.known (h1.mono hm) (h2.mono hm) (twin.mono hm)))

theorem ctor_right {c : Nat} {C : Ctor} (hC : D.ctors[c]? = some C) (tele : Telescope C.ty) {Γ : Ctx} {positive : List Bool} {K : Term}
    (h : ParamsOk (N.before D.group) l Γ positive K) : ∀ {n : Nat} {Δ : Ctx} {uses cells : List Bool} {T : Term},
    CtorOk (N.before D.group) (N.group D.group) d D l n Γ Δ uses K positive T cells →
    ∃ s, s.proofs = false ∧ (∃ m, T.ending = some (false, m)) ∧ ∀ as bs : List Term, as.length = n → bs.length = n → peel n C.ty = T →
      C.cells = List.replicate n false ++ cells → Opened D.ty D.positive as Γ uses K positive → Opened D.ty D.positive bs Γ uses K positive →
      Fitting N l Γ uses (envOf as var) (envOf bs var) → SameTele s (T.subst (envOf as var)) (T.subst (envOf bs var)) ∧
      ∀ R, Calls (T.subst (envOf as var)) R → R (fun r => app (atom (.ctor d c C.cells)) (argsOf as r)) (fun r => app (atom (.ctor d c C.cells)) (argsOf bs r)) := by
  induction h with
  | done =>
    intro n Δ uses cells T hc
    cases hc with
    | fields hf =>
      obtain ⟨ε, fl, total⟩ := hf.list hN hD
      refine ⟨.type l, rfl, ⟨_, fl.shape.2.1⟩, fun as bs ha hb hpeel hcells ho ho' f => ?_⟩
      have same := same_data hN hD ho ho' f
      have own {as : List Term} (ha : as.length = n) : (ownParams n 0).subst (envOf as var) = argsOf as done := by rw [← ha]; exact ownParams_env as var
      refine ⟨fl.tele _ _ f (by rw [own ha, own hb]; exact same), fun R' hR' => ?_⟩
      cases ε with
      | prog => obtain ⟨m, hR'⟩ := hR'; exact Interp.prog_all hR' (fl.shape.1.subst _) _ _
      | total =>
        obtain ⟨P, h1, _, _⟩ := same
        obtain ⟨l', R, _, hR, mem⟩ := data_value (hN.declared d D hD) (argsOf_isArgs as) ⟨_, h1⟩
        have hR := hR c C hC
        rw [fieldsFor_args hN tele (by rw [ha]; exact hcells), ha, hpeel, mark_frozen (hf.telescope.subst _) (total rfl).2] at hR
        refine fl.make f hR (P := P) (by rw [own ha]; exact ⟨_, h1⟩) R' hR' _ _ fun fs gs ⟨m, hfs⟩ => ⟨m + 1, (mem _ _ _).mpr ?_⟩
        have split (as : List Term) (fs : Term) : argsOf as fs = append (argsOf as done) fs := by
          induction as with
          | nil => rfl
          | cons _ _ ih => exact congrArg _ ih
        refine ⟨c, C, argsOf as done, argsOf bs done, fs, gs, m, rfl, hC, argsOf_isArgs as, argsOf_isArgs bs, rfl, by rw [argsOf_count, argsOf_count, ha, hb], ?_, ?_, hfs⟩
        · rw [split as fs]; exact .refl _
        · rw [split bs gs]; exact .refl _
  | @fixed Γ positive P K r hr hP _ ih =>
    intro n Δ uses cells T hc
    cases hc with
    | positive hr' => rw [hr] at hr'; cases hr'
    | @fixed _ _ _ _ _ _ _ T cells _ hc =>
      obtain ⟨s, hs, ⟨m, hb⟩, ih⟩ := ih hc
      refine ⟨s.above r.number, by rw [above_proofs, hs], ⟨_, ending_pi hb⟩, fun as bs ha hb1 hpeel hcells ho ho' f => ?_⟩
      obtain ⟨PP, h1, h2, _, twin⟩ := (hN.sound d D hD _ hP rfl _ _ f.fits).sort
      refine param_step (g := fun as r => app (atom (.ctor d c C.cells)) (argsOf as r)) hN hD hs ⟨m, hb⟩ h1 h2 twin (fun as a rest => by rw [argsOf_add]) fun a b hab => ?_
      exact ih _ _ (by simp [ha]) (by simp [hb1]) (peel_next hpeel) (by rw [hcells, List.replicate_succ', List.append_assoc]; rfl) (.fixed ho hr) (.fixed ho' hr)
        (by rw [envOf_add, envOf_add]; exact f.plain ⟨_, h1⟩ ⟨_, h2⟩ hab)
  | @positive Γ positive m K hr hm _ ih =>
    intro n Δ uses cells T hc
    cases hc with
    | fixed hr' => rw [hr] at hr'; cases hr'
    | @positive _ _ _ _ _ _ _ T cells _ hc =>
      obtain ⟨s, hs, ⟨k, hb⟩, ih⟩ := ih hc
      refine ⟨s.above (m + 1), by rw [above_proofs, hs], ⟨_, ending_pi hb⟩, fun as bs ha hb1 hpeel hcells ho ho' f => ?_⟩
      refine param_step (P := sort (.type m)) (g := fun as r => app (atom (.ctor d c C.cells)) (argsOf as r)) hN hD hs ⟨k, hb⟩ (.sort (s := .type m) (Nat.lt_succ_self m))
        (.sort (s := .type m) (Nat.lt_succ_self m)) (.sort (Nat.lt_succ_self m)) (fun as a rest => by rw [argsOf_add]) fun a b hab => ?_
      obtain ⟨Q, h1, h2, _, twin⟩ := (univ_iff (Nat.lt_succ_self m)).mp (flat_iff.mp hab)
      exact ih _ _ (by simp [ha]) (by simp [hb1]) (peel_next hpeel) (by rw [hcells, List.replicate_succ', List.append_assoc]; rfl) (.positive ho hr) (.positive ho' hr)
        (by rw [envOf_add, envOf_add]; exact f.positive (.known (h1.mono hm) (h2.mono hm) (twin.mono hm)))

/-- The facts about a type. -/
theorem data_facts : DataFacts d D := by
  obtain ⟨hclosed, _, l, params, ctors⟩ := hN.good d D hD
  obtain ⟨s, _, ⟨m, hb⟩, type⟩ := params_right (l := l) hN hD params
  obtain ⟨tele, mem⟩ := type [] [] [] .start .start .nil
  have same : Same (D.ty.subst var) (D.ty.subst var) := tele.same
  rw [subst_var] at same
  obtain ⟨_, _, R, hR, _⟩ := tele
  have hR : At s.number (D.ty.subst var) (.call R) := hR
  have isFunction {a : Atom} (h : (atom a).shape = some .function) : IsFunction (atom a) := ⟨_, .refl _, h⟩
  refine ⟨hN.declared d D hD, hclosed, ⟨flat (funRel false R), ?_, flat_iff.mpr ⟨fun _ => ⟨isFunction rfl, isFunction rfl⟩, mem R ⟨_, hR⟩⟩⟩, same, fun c C hC => ?_⟩
  · rw [subst_var] at hR; exact ⟨_, .function hb hR⟩
  · obtain ⟨cclosed, hc⟩ := ctors C (List.mem_of_getElem? hC)
    obtain ⟨ends, exist, length⟩ := hc.ends
    rw [Nat.zero_add] at ends
    obtain ⟨s', _, ⟨m', hb'⟩, h⟩ := ctor_right hN hD hC hc.telescope params hc
    obtain ⟨tele, mem'⟩ := h [] [] rfl rfl rfl rfl .start .start .nil
    have same' : Same (C.ty.subst var) (C.ty.subst var) := tele.same
    rw [subst_var] at same'
    obtain ⟨_, _, R', hR', _⟩ := tele
    have hR' : At s'.number (C.ty.subst var) (.call R') := hR'
    refine ⟨cclosed, hc.telescope, exist, length, ends, ⟨flat (funRel false R'), ?_, flat_iff.mpr ⟨fun _ => ⟨isFunction rfl, isFunction rfl⟩, mem' R' ⟨_, hR'⟩⟩⟩, same'⟩
    rw [subst_var] at hR'
    exact ⟨_, .function hb' hR'⟩
end

/-! ## Modules -/

/-- The earlier groups of an accepted module are accepted. -/
theorem Accepted.before {M : Module} (h : Accepted M) (g : Nat) : Accepted (M.before g) := by
  intro e E hE
  obtain ⟨he, hE⟩ := before_data hE
  rw [M.before_before (Nat.le_of_lt he), M.before_before (Nat.succ_le_of_lt he), M.group_before he]
  exact h e E hE

/-- **Accepted declarations are right.** -/
theorem facts_of_accepted {M : Module} (hM : Accepted M) (all : ∀ d D, M.data d = some D → Decls.data d = some D) : Facts M := by
  have groups : ∀ g d D, M.data d = some D → D.group = g → DataFacts d D := by
    intro g
    induction g using Nat.strongRecOn with
    | _ g ih =>
      intro d D hD hg
      have facts {e : Nat} (he : e ≤ g) : Facts (M.before e) := by
        intro f F hF
        obtain ⟨hf, hF⟩ := before_data hF
        exact ih F.group (Nat.lt_of_lt_of_le hf he) f F hF rfl
      have hN : Sound (M.before (g + 1)) := by
        refine ⟨fun e E hE => all e E (before_data hE).2, hM.before _, fun e E hE => ?_⟩
        obtain ⟨he, hE⟩ := before_data hE
        rw [M.before_before (Nat.le_of_lt he)]
        exact fun j h => sound (M := M.before E.group) (facts (Nat.le_of_lt_succ he)) h
      exact data_facts hN (by simp [Module.before, hD, hg])
  exact fun d D hD => groups _ d D hD rfl

omit [Decls] in
/-- **Nothing proves `False`**, also with typed equality. -/
theorem no_proof_of_false {M : Module} (hM : Accepted M) {p : Place} {q : Term} {U : Uses} : ¬ Ok M (.term p [] q (atom .false) .total U) := by
  let _ : Decls := ⟨M.data⟩
  intro h
  obtain ⟨P, ⟨l, h⟩, _, hq⟩ := sound (facts_of_accepted hM fun _ _ h => h) h rfl var var (.nil _ _)
  rcases h.atom_inv with ⟨_, h, _⟩ | ⟨_, rfl⟩ | ⟨_, h, _⟩
  · cases h
  · exact flat_iff.mp hq
  · cases h

omit [Decls] in
/-- **Equal terms give the same result**: if two terms without variables are equal at a basic type, they evaluate to the same literal. -/
theorem same_result {M : Module} (hM : Accepted M) {a b : Term} {t : Base} (ht : t ≠ .any) (h : Ok M (.same [] a b (base t))) :
    ∃ l, Steps a (lit l) ∧ Steps b (lit l) := by
  let _ : Decls := ⟨M.data⟩
  obtain ⟨P, hP, _, h⟩ := sound (facts_of_accepted hM fun _ _ h => h) h var var (.nil _ _)
  rw [hP.unique (Means.base t), subst_var, subst_var] at h
  obtain ⟨l, _, h⟩ := (baseRel_iff ht).mp (flat_iff.mp h)
  exact ⟨l, h⟩

omit [Decls] in
/-- A module without data types. -/
theorem Accepted.of_none {M : Module} (h : ∀ d, M.data d = none) : Accepted M := fun d D hD => by rw [h d] at hD; cases hD

end Typekernel.Core
