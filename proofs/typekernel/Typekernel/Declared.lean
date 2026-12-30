import Typekernel.Running

/-!
# Accepted declarations

`facts_of_simple` proves the facts about data types that `sound` needs. It goes through the types in the order of their numbers, since a
declaration may use only earlier types.
-/

namespace Typekernel

set_option linter.unusedSectionVars false

variable [Decls]

open Term Stage

/-! ## Lists of parameters -/

/-- The parameters `as` and then `rest`. -/
def argsOf : List Term → Term → Term
  | [], rest => rest
  | a :: as, rest => arg .erased a (argsOf as rest)

/-- The values of the variables after the parameters `as`. -/
def envOf : List Term → (Nat → Term) → Nat → Term
  | [], σ => σ
  | a :: as, σ => envOf as (cons a σ)

theorem argsOf_add (as : List Term) (a rest : Term) : argsOf (as ++ [a]) rest = argsOf as (arg .erased a rest) := by
  induction as with
  | nil => rfl
  | cons _ _ ih => exact congrArg _ ih

theorem envOf_add (as : List Term) (a : Term) : ∀ σ, envOf (as ++ [a]) σ = cons a (envOf as σ) := by
  induction as with
  | nil => exact fun _ => rfl
  | cons _ _ ih => exact fun _ => ih _

theorem argsOf_isArgs (as : List Term) : IsArgs (argsOf as done) := by
  induction as with
  | nil => exact .done
  | cons _ _ ih => exact .arg ih

theorem argsOf_count (as : List Term) : (argsOf as done).argCount = as.length := by
  induction as with
  | nil => rfl
  | cons _ _ ih => exact congrArg (· + 1) ih

theorem argsOf_subst (as : List Term) : ∀ σ, argsSubst (argsOf as done) σ = envOf as σ := by
  induction as with
  | nil => exact fun _ => rfl
  | cons _ _ ih => exact fun _ => ih _

theorem argsOf_splits (as : List Term) (fs : Term) : Splits (argsOf as done) (argsOf as fs) fs := by
  induction as with
  | nil => exact .done _
  | cons _ _ ih => exact .arg (.refl _) ih

theorem envOf_skip (as : List Term) : ∀ σ i, envOf as σ (as.length + i) = σ i := by
  induction as with
  | nil => intro σ i; exact congrArg σ (Nat.zero_add i)
  | cons a as ih =>
    intro σ i
    show envOf as (cons a σ) (as.length + 1 + i) = _
    rw [show as.length + 1 + i = as.length + (i + 1) by omega, ih]
    rfl

theorem ownParams_env (as : List Term) : ∀ σ, (ownParams as.length 0).subst (envOf as σ) = argsOf as done := by
  induction as with
  | nil => exact fun _ => rfl
  | cons a as ih =>
    intro σ
    show arg .erased (envOf as (cons a σ) (0 + as.length)) ((ownParams as.length 0).subst (envOf as (cons a σ))) = _
    rw [ih, Nat.zero_add, show envOf as (cons a σ) as.length = a from envOf_skip as (cons a σ) 0]
    rfl

theorem ownParams_shift (n k : Nat) (a : Term) (σ : Nat → Term) :
    (ownParams n (k + 1)).subst (cons a σ) = (ownParams n k).subst σ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show arg .erased (cons a σ (k + 1 + n)) _ = arg .erased (σ (k + n)) _
    rw [ih, show k + 1 + n = k + n + 1 by omega]
    rfl

theorem peel_next {π : Count} {A T' : Term} : ∀ {n : Nat} {T : Term}, peel n T = pi π A T' → peel (n + 1) T = T' := by
  intro n
  induction n with
  | zero => intro T h; subst h; rfl
  | succ n ih =>
    intro T h
    cases T with
    | bind _ _ T => exact ih (T := T) h
    | _ => cases h

/-! ## Types inside of a declaration -/

/-- `Opened K positive as Γ uses K' positive'`: after the arguments `as` for the type `K`, its parameters are the context `Γ`, and `K'` is
left. -/
inductive Opened (K : Term) (positive : List Bool) : List Term → Ctx → List Bool → Term → List Bool → Prop where
  | start : Opened K positive [] [] [] K positive
  | fixed {as a Γ uses P K' rest} : Opened K positive as Γ uses (pi .erased P K') rest → rest.headD false = false →
      Opened K positive (as ++ [a]) (.plain .erased P :: Γ) (false :: uses) K' rest.tail
  | positive {as a Γ uses m K' rest} : Opened K positive as Γ uses (pi .erased (sort (.type m)) K') rest → rest.headD false = true →
      Opened K positive (as ++ [a]) (.hidden :: Γ) (true :: uses) K' rest.tail

theorem Opened.pis {K K' : Term} {positive rest uses : List Bool} {as : List Term} {Γ : Ctx} (h : Opened K positive as Γ uses K' rest) :
    K.pis = as.length + K'.pis := by
  induction h with
  | start => exact (Nat.zero_add _).symm
  | fixed _ _ ih | positive _ _ ih =>
    rw [ih, List.length_append]
    simp only [Term.pis, List.length_singleton]
    omega

theorem Opened.params {M : Module} {l : Nat} {K K' : Term} {positive rest uses : List Bool} {as : List Term} {Γ : Ctx}
    (h : Opened K positive as Γ uses K' rest) (hK : SimpleParams M l [] positive K) : SimpleParams M l Γ rest K' := by
  induction h with
  | start => exact hK
  | fixed _ hr ih =>
    cases ih with
    | fixed _ _ h => exact h
    | positive hr' => rw [hr] at hr'; cases hr'
  | positive _ hr ih =>
    cases ih with
    | fixed hr' => rw [hr] at hr'; cases hr'
    | positive _ _ h => exact h

theorem Opened.ctor {M : Module} {d l : Nat} {D : Data} {K K' : Term} {positive rest uses : List Bool} {as : List Term} {Γ : Ctx}
    (h : Opened K positive as Γ uses K' rest) {C : Term} {cells : List Bool} (hC : SimpleCtor M d D l 0 [] [] [] K positive C cells) :
    ∃ Δ cells', SimpleCtor M d D l as.length Γ Δ uses K' rest (peel as.length C) cells' ∧ cells = List.replicate as.length false ++ cells' := by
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

theorem telescope_shift {T : Term} (h : Telescope (T.shift 1)) : Telescope T := by
  have := h.subst (single hole)
  have e : (T.shift 1).subst (single hole) = T := by simp only [shift, subst_rename]; exact subst_var T
  rwa [e] at this

theorem SimpleFields.telescope {M : Module} {d params l k : Nat} {D : Data} {Γ Δ : Ctx} {uses cells : List Bool} {mutable : Bool} {T : Term}
    (h : SimpleFields M d D params l Γ Δ uses k mutable T cells) : Telescope T := by
  induction h with
  | done => exact .ret _ _ _
  | proof _ _ _ ih | erased _ _ _ ih | recursive _ _ _ ih | cell _ _ _ ih => exact .pi ih
  | field _ _ _ _ ih => exact .pi ih

theorem SimpleCtor.telescope {M : Module} {d l n : Nat} {D : Data} {Γ Δ : Ctx} {uses positive cells : List Bool} {K T : Term}
    (h : SimpleCtor M d D l n Γ Δ uses K positive T cells) : Telescope T := by
  induction h with
  | fields h => exact h.telescope
  | fixed _ _ ih | positive _ _ ih => exact .pi ih

theorem SimpleFields.cellsExist {M : Module} {d params l k : Nat} {D : Data} {Γ Δ : Ctx} {uses cells : List Bool} {mutable : Bool} {T : Term}
    (h : SimpleFields M d D params l Γ Δ uses k mutable T cells) : CellsExist T cells := by
  induction h with
  | done => exact .done
  | proof _ _ _ ih | erased _ _ _ ih | recursive _ _ _ ih => exact .plain ih
  | field _ _ _ _ ih => exact .plain ih
  | cell _ _ _ ih => exact .cell ih

theorem SimpleCtor.cellsExist {M : Module} {d l n : Nat} {D : Data} {Γ Δ : Ctx} {uses positive cells : List Bool} {K T : Term}
    (h : SimpleCtor M d D l n Γ Δ uses K positive T cells) : CellsExist T cells := by
  induction h with
  | fields h => exact h.cellsExist
  | fixed _ _ ih | positive _ _ ih => exact .plain ih

/-- `UsableAt N l (.type A)`: the type `A` has a meaning at level `l`, or it is made of usable types. A data type is usable if its
parameters fit, whether or not it contains itself. -/
inductive UsableAt (N : Module) (l : Nat) : Covering → Prop where
  | known {A P} : At l A (.type P) → UsableAt N l (.type A)
  | nullable {A} : UsableAt N l (.type A) → UsableAt N l (.type (nullable A))
  | data {e E as Γ uses m rest} : N.data e = some E → Opened E.ty E.positive as Γ uses (ret .total (sort (.type m))) rest → m ≤ l →
      Fits Γ (envOf as var) → (∀ i, uses[i]? = some true → UsableAt N l (.type (envOf as var i))) →
      UsableAt N l (.type (dataType e (argsOf as done)))
  | program {T} : ProgType T → UsableAt N l (.calls T) → UsableAt N l (.type T)
  | gives {B} : UsableAt N l (.type B) → UsableAt N l (.calls (ret .prog B))
  | takes {π A T} : UsableAt N l (.type A) → (∀ a, (∀ P, At l A (.type P) → P a) → UsableAt N l (.calls (T.inst a))) →
      UsableAt N l (.calls (pi π A T))

abbrev Usable (N : Module) (l : Nat) (A : Term) : Prop := UsableAt N l (.type A)

/-- Values for the variables of a declaration. -/
structure Fitting (N : Module) (l : Nat) (Γ : Ctx) (uses : List Bool) (σ : Nat → Term) : Prop where
  fits : Fits Γ σ
  usable : ∀ i, uses[i]? = some true → Usable N l (σ i)

section
variable {N : Module} {l : Nat} {Γ : Ctx} {uses : List Bool} {σ : Nat → Term}

theorem Fitting.nil : Fitting N l [] [] σ := ⟨.nil _, fun i h => by simp at h⟩

theorem Fitting.plain (f : Fitting N l Γ uses σ) {π : Count} {A a : Term} {P : Meaning} (hA : Means (A.subst σ) P) (ha : P a) :
    Fitting N l (.plain π A :: Γ) (false :: uses) (cons a σ) := by
  refine ⟨f.fits.cons ⟨P, hA, fun _ => ha⟩ (fun _ h => by cases h) rfl, fun i h => ?_⟩
  cases i with
  | zero => cases h
  | succ i => exact f.usable i h

theorem hidden_fits {Γ : Ctx} {σ : Nat → Term} (f : Fits Γ σ) (a : Term) : Fits (.hidden :: Γ) (cons a σ) :=
  f.cons ⟨_, ⟨0, .base .void⟩, fun h => (by cases h)⟩ (fun _ h => by cases h) rfl

theorem Fitting.hidden (f : Fitting N l Γ uses σ) (a : Term) : Fitting N l (.hidden :: Γ) (false :: uses) (cons a σ) := by
  refine ⟨hidden_fits f.fits a, fun i h => ?_⟩
  cases i with
  | zero => cases h
  | succ i => exact f.usable i h

theorem Fitting.positive (f : Fitting N l Γ uses σ) {a : Term} (ha : Usable N l a) :
    Fitting N l (.hidden :: Γ) (true :: uses) (cons a σ) := by
  refine ⟨hidden_fits f.fits a, fun i h => ?_⟩
  cases i with
  | zero => exact ha
  | succ i => exact f.usable i h
end

/-! ### Recursive types have a meaning

The leaves are all types that have a meaning, and the data types to explain are the usable ones without one. -/

section
variable (N : Module) (l : Nat)

def Known : Leaves := fun A P => At l A (.type P)

def Unexplained (A : Term) : Prop := (Known l).None A ∧ ∃ e E as Γ uses m rest, Join A (dataType e (argsOf as done)) ∧ N.data e = some E ∧
  Opened E.ty E.positive as Γ uses (ret .total (sort (.type m))) rest ∧ m ≤ l ∧ Fitting N l Γ uses (envOf as var)
end

/-- What is known about the module that the declarations of `N` were checked in. -/
structure Sound (N : Module) : Prop where
  declared : ∀ e E, N.data e = some E → Decls.data e = some E
  simple : N.Simple
  sound : ∀ e E, N.data e = some E → ∀ j, Ok (N.before e) j → Sem j

section
variable {N : Module} (hN : Sound N) {l : Nat}
include hN

theorem known_iff {A a : Term} {P : Meaning} (hP : At l A (.type P)) : Within (Known l) (.term A a) ↔ P a :=
  Interp.leaf_iff (K := Known l) (fun P' hK => by cases Interp.unique hK hP trivial; rfl) hP

theorem UsableAt.covered {g : Covering} (h : UsableAt N l g) : Covered (Known l) (Unexplained N l) g := by
  induction h with
  | @program T hp _ ih =>
    by_cases hl : ∃ P, Known l T P
    · obtain ⟨P, hP⟩ := hl; exact .leaf hP
    · exact .function (fun P hP => hl ⟨P, hP⟩) (.refl _) hp ih
  | gives _ ih => exact .callsEnd (.refl _) ih
  | takes _ _ ihA ihT => exact .callsPi (.refl _) ihA fun a ha => ihT a fun P hP => (known_iff hN hP).mp ha
  | known h => exact .leaf h
  | @nullable A _ ih =>
    by_cases hl : ∃ P, Known l (Term.nullable A) P
    · obtain ⟨P, hP⟩ := hl; exact .leaf hP
    · exact .nullable (fun P hP => hl ⟨P, hP⟩) (.refl _) ih
  | @data e E as Γ uses m rest hE ho hm f hu _ =>
    by_cases hl : ∃ P, Known l (dataType e (argsOf as done)) P
    · obtain ⟨P, hP⟩ := hl; exact .leaf hP
    · exact .data ⟨fun P hP => hl ⟨P, hP⟩, e, E, as, Γ, uses, m, rest, .refl _, hE, ho, hm, f, hu⟩

omit hN in
theorem before_data {d e : Nat} {E : Data} (h : (N.before d).data e = some E) : e < d ∧ N.data e = some E := by
  simp only [Module.before] at h
  split at h
  · rename_i he; exact ⟨he, h⟩
  · cases h

/-- What arguments for a data type have to give: a list that fits its parameters. -/
def ArgsFit (N : Module) (l : Nat) (σ : Nat → Term) (K : Term) (positive : List Bool) (ps : Term) : Prop :=
  ∀ {M : Module} {n : Nat} {E : Data} {as : List Term} {Γ : Ctx} {uses : List Bool} {K' : Term}, SimpleParams M n Γ positive K' →
    Opened E.ty E.positive as Γ uses K' positive → K.subst σ = K'.subst (envOf as var) → Fitting N l Γ uses (envOf as var) →
    ∃ as' Γ' uses' m rest, Opened E.ty E.positive as' Γ' uses' (ret .total (sort (.type m))) rest ∧ m ≤ l ∧
      Fitting N l Γ' uses' (envOf as' var) ∧ argsOf as' done = argsOf as (ps.subst σ)

omit hN in
theorem recursive_prog {M : Module} {d m : Nat} {D : Data} {uses : List Bool} {Γ Δ : Ctx} {T : Term}
    (h : Recursive M d D m uses Γ Δ (.calls T)) : ProgType T := by
  generalize hg : Nested.calls T = g at h
  induction h generalizing T with
  | gives => cases hg; exact .ret _ _
  | takes _ _ _ ih => cases hg; exact .pi (ih rfl)
  | takesPlain _ _ _ ih => cases hg; exact .pi (ih rfl)
  | _ => cases hg

/-- The types that `Recursive` allows are usable. -/
theorem usable_of_recursive {d m : Nat} {D : Data} (hD : N.data d = some D) (hm : m ≤ l) {uses : List Bool} {Γ Δ : Ctx} {g : Nested}
    (h : Recursive (N.before d) d D m uses Γ Δ g) : ∀ {σ : Nat → Term}, Fitting N l Γ uses σ →
    match g with
    | .type A => Usable N l (A.subst σ)
    | .calls T => UsableAt N l (.calls (T.subst σ))
    | .args K positive ps => ArgsFit N l σ K positive ps := by
  have sem := hN.sound d D hD
  have start {σ : Nat → Term} {e : Nat} {E : Data} {ps : Term} (hE : N.data e = some E) (ih : ArgsFit N l σ E.ty E.positive ps) :
      Usable N l (dataType e (ps.subst σ)) := by
    obtain ⟨closed, n, params, _⟩ := hN.simple.2 e E hE
    obtain ⟨as, Γ', uses', m', rest, ho, hm', f', e'⟩ := ih params .start ((closed.subst_eq _).trans (closed.subst_eq _).symm) .nil
    rw [show ps.subst σ = argsOf as done from e'.symm]
    exact .data hE ho hm' f'.fits f'.usable
  induction h with
  | plain hA hn _ =>
    intro σ f
    obtain ⟨P, hP, _⟩ := SemType.of (sem _ hA rfl σ f.fits)
    exact .known (hP.mono (Nat.le_trans hn hm))
  | var hu => exact fun f => f.usable _ hu
  | nullable _ ih => exact fun f => .nullable (ih f)
  | boxOf => exact fun _ => .known (.boxOf _ _)
  | self _ ih => exact fun f => start hD (ih f)
  | data hE _ _ ih => exact fun f => start (before_data hE).2 (ih f)
  | program _ h ih => exact fun f => .program ((recursive_prog h).subst _) (ih f)
  | gives _ ih => exact fun f => .gives (ih f)
  | @takes uses Γ Δ π A T _ _ ihA ihT =>
    intro σ f
    refine .takes (ihA f) fun a _ => ?_
    rw [subst_cons]
    exact ihT (f.hidden a)
  | @takesPlain uses Γ Δ π A T s hA hn _ ihT =>
    intro σ f
    obtain ⟨P, hP, _⟩ := SemType.of (sem _ hA rfl σ f.fits)
    have hP := hP.mono (Nat.le_trans hn hm)
    refine .takes (.known hP) fun a ha => ?_
    rw [subst_cons]
    exact ihT (f.plain ⟨_, hP⟩ (ha P hP))
  | done hn =>
    intro σ f M n E as Γ' uses' K' hK ho e f'
    cases hK with
    | done => cases e; exact ⟨as, _, _, _, _, ho, Nat.le_trans hn hm, f', rfl⟩
    | fixed | positive => cases e
  | @fixed uses Γ Δ P K positive p ps hr hp _ ih =>
    intro σ f M n E as Γ' uses' K' hK ho e f'
    cases hK with
    | done => cases e
    | positive hr' => rw [hr] at hr'; cases hr'
    | @fixed _ _ P' K' _ _ _ hK' =>
      obtain ⟨_, eP, eK⟩ := Term.bind.inj e
      obtain ⟨Q, hQ, hp⟩ := sem _ hp rfl σ f.fits
      have eP : P.subst σ = P'.subst (envOf as var) := eP
      rw [eP] at hQ
      obtain ⟨as', Γ'', uses'', m', rest, h1, h2, h3, h4⟩ := ih f hK' (.fixed (a := p.subst σ) ho hr) (by
        rw [envOf_add, inst_cons, ← subst_cons, ← subst_cons]; exact congrArg (fun t => Term.inst t (p.subst σ)) eK) (by rw [envOf_add]; exact f'.plain hQ hp)
      exact ⟨as', Γ'', uses'', m', rest, h1, h2, h3, h4.trans (argsOf_add _ _ _)⟩
  | @nested uses Γ Δ k K positive p ps hr _ _ ihp ih =>
    intro σ f M n E as Γ' uses' K' hK ho e f'
    cases hK with
    | done => cases e
    | fixed hr' => rw [hr] at hr'; cases hr'
    | positive _ _ hK' =>
      obtain ⟨_, eP, eK⟩ := Term.bind.inj e
      cases eP
      obtain ⟨as', Γ'', uses'', m', rest, h1, h2, h3, h4⟩ := ih f hK' (.positive (a := p.subst σ) ho hr) (by
        rw [envOf_add, inst_cons, ← subst_cons, ← subst_cons]; exact congrArg (fun t => Term.inst t (p.subst σ)) eK) (by
        rw [envOf_add]; exact f'.positive (ihp f))
      exact ⟨as', Γ'', uses'', m', rest, h1, h2, h3, h4.trans (argsOf_add _ _ _)⟩

/-- Everything inside of the fields of an accepted constructor is explained. -/
theorem fields_covered {d m n : Nat} {D : Data} (hD : N.data d = some D) (hm : m ≤ l) {uses : List Bool} {Γ Δ : Ctx} {k : Nat} {mutable : Bool}
    {T : Term} {cells : List Bool} (h : SimpleFields (N.before d) d D n m Γ Δ uses k mutable T cells) :
    ∀ {σ : Nat → Term}, Fitting N l Γ uses σ → Covered (Known l) (Unexplained N l) (.fields (markCells cells (T.subst σ))) := by
  have next {Γ : Ctx} {uses cells : List Bool} {σ : Nat → Term} {π : Count} {A T : Term} {s : Level} (ht : Telescope T) (f : Fitting N l Γ uses σ)
      (hA : Ok (N.before d) (.term .erased Γ A (sort s) .total Uses.none)) (hs : s.number ≤ m)
      (ih : ∀ {σ}, Fitting N l (.plain π A :: Γ) (false :: uses) σ → Covered (Known l) (Unexplained N l) (.fields (markCells cells (T.subst σ)))) :
      Covered (Known l) (Unexplained N l) (.fields (markCells (false :: cells) ((pi π A T).subst σ))) := by
    obtain ⟨P, hP, _⟩ := SemType.of (hN.sound d D hD _ hA rfl σ f.fits)
    have hP := hP.mono (Nat.le_trans hs hm)
    refine .fieldsPi (.refl _) (.leaf hP) fun a ha => ?_
    rw [mark_inst ht]
    exact ih (f.plain ⟨_, hP⟩ ((known_iff hN hP).mp ha))
  induction h with
  | done => intro σ _; rw [mark_nil]; exact .fieldsEnd (.refl _)
  | proof hA hs hT ih | erased hA hs hT ih => exact fun f => next hT.telescope f hA hs ih
  | field hA hs _ hT ih => exact fun f => next hT.telescope f hA hs ih
  | recursive _ hA hT ih =>
    intro σ f
    refine .fieldsPi (.refl _) ((usable_of_recursive hN hD hm hA f).covered hN) fun a _ => ?_
    rw [mark_inst hT.telescope]
    exact ih (f.hidden a)
  | @cell Γ Δ uses fields mutable A cells T hA _ hT ih =>
    intro σ f
    have same (a : Term) : (T.shift 1).subst (cons a σ) = T.subst σ := by rw [shift_cons, shift_zero]
    refine .fieldsCell (V := markCells cells (T.subst σ)) (.refl _) (fun a => ?_) ((usable_of_recursive hN hD hm hA f).covered hN) ?_
    · rw [mark_inst hT.telescope, same]; exact .refl _
    · have := ih (f.hidden hole)
      rwa [same] at this

theorem contained : Contained (Known l) (Unexplained N l) where
  leaf h j := Interp.join h j
  join := fun ⟨hn, e, E, as, Γ, uses, m, rest, j', h⟩ j =>
    ⟨fun P hP => hn P (Interp.join hP j.symm), e, E, as, Γ, uses, m, rest, j.symm.trans j', h⟩
  data := by
    rintro A ⟨hn, e, E, as, Γ, uses, m, rest, j, hE, ho, hm, f⟩
    refine ⟨hn, e, E, _, j, argsOf_isArgs as, hN.declared e E hE, by rw [ho.pis, argsOf_count]; rfl, fun c C hC => ?_⟩
    obtain ⟨_, n, _, ctors⟩ := hN.simple.2 e E hE
    have hctor := (ctors C (List.mem_of_getElem? hC)).2
    obtain ⟨Δ, cells, hc, hcells⟩ := ho.ctor hctor
    rw [fieldsFor_mark hctor.telescope, argsOf_count, argsOf_subst, hcells, List.drop_left' (by simp)]
    cases hc with
    | fields hf => exact fields_covered hN hE hm hf f

/-- **A usable type has a meaning**, also if it contains itself. -/
theorem UsableAt.means {A : Term} (h : Usable N l A) : ∃ P, At l A (.type P) :=
  Interp.of_covered (contained hN) (fun _ _ h => h) (h.covered hN)
end

/-! ## Constructors

`FieldList` says about the fields of a constructor only what the rest needs: each type has a meaning, for all right values of the earlier
fields. -/

inductive FieldList (d params l : Nat) (ε : Mode) : ((Nat → Term) → Prop) → Nat → Term → List Bool → Prop where
  | done {S fields} : FieldList d params l ε S fields (ret ε (dataType d (ownParams params fields))) []
  | field {S S' : (Nat → Term) → Prop} {fields π A T b cells} :
      (∀ σ, S σ → ∃ P, At l (A.subst σ) (.type P) ∧ ∀ a, P a → S' (cons a σ)) → FieldList d params l ε S' (fields + 1) T cells →
      FieldList d params l ε S fields (pi π A T) (b :: cells)

/-- A constructor is total only without mutable fields. -/
theorem SimpleFields.list {N : Module} (hN : Sound N) {d l n : Nat} {D : Data} (hD : N.data d = some D) {uses : List Bool} {Γ Δ : Ctx} {k : Nat}
    {mutable : Bool} {T : Term} {cells : List Bool} (h : SimpleFields (N.before d) d D n l Γ Δ uses k mutable T cells) :
    ∃ ε, FieldList d n l ε (Fitting N l Γ uses) k T cells ∧ (ε = .total → mutable = false ∧ Frozen cells) := by
  have next {Γ : Ctx} {uses : List Bool} {σ : Nat → Term} {π : Count} {A : Term} {s : Level} (f : Fitting N l Γ uses σ)
      (hA : Ok (N.before d) (.term .erased Γ A (sort s) .total Uses.none)) (hs : s.number ≤ l) :
      ∃ P, At l (A.subst σ) (.type P) ∧ ∀ a, P a → Fitting N l (.plain π A :: Γ) (false :: uses) (cons a σ) := by
    obtain ⟨P, hP, _⟩ := SemType.of (hN.sound d D hD _ hA rfl σ f.fits)
    exact ⟨P, hP.mono hs, fun a ha => f.plain ⟨_, hP⟩ ha⟩
  have rest {uses : List Bool} {Γ Δ : Ctx} {A : Term} (hA : Recursive (N.before d) d D l uses Γ Δ (.type A)) (σ : Nat → Term)
      (f : Fitting N l Γ uses σ) : ∃ P, At l (A.subst σ) (.type P) ∧ ∀ a, P a → Fitting N l (.hidden :: Γ) (false :: uses) (cons a σ) := by
    obtain ⟨P, hP⟩ := (usable_of_recursive hN hD (Nat.le_refl l) hA f).means hN
    exact ⟨P, hP, fun a _ => f.hidden a⟩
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
    exact ⟨ε, .field (fun σ f => next f hA hs) ih, fun h => ⟨(he h).1, falses (he h).2⟩⟩
  | field hA hs _ _ ih =>
    obtain ⟨ε, ih, he⟩ := ih
    exact ⟨ε, .field (fun σ f => next f hA hs) ih, fun h => ⟨(he h).1, falses (he h).2⟩⟩
  | recursive _ hA _ ih =>
    obtain ⟨ε, ih, he⟩ := ih
    exact ⟨ε, .field (rest hA) ih, fun h => ⟨(he h).1, falses (he h).2⟩⟩
  | cell hA _ _ ih =>
    obtain ⟨ε, ih, he⟩ := ih
    exact ⟨ε, .field (rest hA) ih, fun h => by cases (he h).1⟩

section
variable {d n l : Nat} {ε : Mode} {S : (Nat → Term) → Prop} {k : Nat} {T : Term} {cells : List Bool}

theorem FieldList.shape (h : FieldList d n l ε S k T cells) : Telescope T ∧ T.ending = some (false, cells.length) := by
  induction h with
  | done => exact ⟨.ret _ _ _, rfl⟩
  | field _ _ ih => exact ⟨.pi ih.1, ending_pi ih.2⟩

/-- The type of a constructor, after its parameters. -/
theorem FieldList.type (h : FieldList d n l ε S k T cells) :
    ∀ σ, S σ → SemType (.type l) (dataType d ((ownParams n k).subst σ)) → SemTele (.type l) (T.subst σ) := by
  induction h with
  | done => intro σ _ ⟨P, hP, _⟩; exact semRet _ hP
  | @field S S' k π A T b cells hA rest ih =>
    intro σ f h
    obtain ⟨P, hP, next⟩ := hA σ f
    have := semPi (l := l) (s := .type l) (π := π) hP ⟨_, ending_subst (σ := liftSubst σ) rest.shape.2⟩ fun a ha => by
      rw [subst_cons]
      exact ih _ (next a ha) (by rw [ownParams_shift]; exact h)
    rwa [show (Level.type l).above l = .type l from congrArg Level.type (Nat.max_self l)] at this

/-- Something that makes a right value of right fields has the type of the constructor. -/
theorem FieldList.make (h : FieldList d n l ε S k T cells) :
    ∀ {σ : Nat → Term} {l' : Nat} {R : FieldMeaning} {P : Meaning}, S σ → At l' (T.subst σ) (.fields R) →
    Means (dataType d ((ownParams n k).subst σ)) P → ∀ R', Calls (T.subst σ) R' → ∀ q : Term → Term, (ε = .total → ∀ fs, R fs → P (q fs)) →
    R' q ∧ ∀ s c, (∀ t, t ≤ s → ∀ fs parts, R fs → t.Later (fun u => R.real u fs parts) → parts.length = cells.length → ∀ frames,
      Accepts t frames (Out ε P (q fs)) → c parts t frames) → R'.real s q c := by
  induction h with
  | done =>
    intro σ l' R P _ hR hP R' hR' q hq
    have hR : At l' (node (.ret ε) _ _) (.fields R) := hR
    cases hR.fieldsEnd_inv
    have ready (s : Stage) (c : Comp) (h : ∀ t, t ≤ s → ∀ fs parts, FieldMeaning.nil fs → t.Later (fun u => FieldMeaning.nil.real u fs parts) →
        parts.length = ([] : List Bool).length → ∀ frames, Accepts t frames (Out ε P (q fs)) → c parts t frames) :
        ∀ t, t ≤ s → ∀ frames, Accepts t frames (Out ε P (q Term.done)) → c [] t frames :=
      fun t ht frames hf => h t ht Term.done [] rfl (fun _ _ => ⟨rfl, rfl⟩) rfl frames hf
    cases ε with
    | total =>
      obtain ⟨P', hP', rfl⟩ := Calls.retTotal hR'
      cases hP.unique hP'
      exact ⟨hq rfl Term.done rfl, ready⟩
    | prog =>
      obtain ⟨P', hP', rfl⟩ := Calls.retProg hR'
      cases hP.unique hP'
      exact ⟨trivial, ready⟩
  | @field S S' k π A T b cells hA _ ih =>
    intro σ l' R P f hR hP R' hR' q hq
    obtain ⟨PS, hPS, step⟩ := hA σ f
    obtain ⟨PA, F, hPA, hF, hT, rfl⟩ := hR.fieldsPi_inv
    have next (a : Term) (ha : PA a) (R2 : CallMeaning) (hR2 : Calls ((T.subst (liftSubst σ)).inst a) R2) :
        ∃ Ra, F a Ra ∧ R2 (fun as => q (arg π a as)) ∧ ∀ (s : Stage) (c : Comp), (∀ t, t ≤ s → ∀ (fs : Term) (parts : List Value), Ra fs →
          t.Later (fun u => Ra.real u fs parts) → parts.length = cells.length → ∀ frames, Accepts t frames (Out ε P (q (arg π a fs))) →
            c parts t frames) → R2.real s (fun as => q (arg π a as)) c := by
      obtain ⟨Ra, hRa⟩ := hF a ha
      have hT' := hT a Ra ha hRa
      rw [subst_cons] at hT' hR2
      exact ⟨Ra, hRa, ih (step a (by cases Means.unique ⟨_, hPA⟩ ⟨_, hPS⟩; exact ha)) hT' (by rw [ownParams_shift]; exact hP) R2 hR2 (fun as => q (arg π a as))
        fun hε fs hfs => hq hε _ ⟨a, fs, Ra, rfl, ha, hRa, hfs⟩⟩
    refine ⟨Calls.pi_intro hR' fun P' hP' a ha R2 hR2 => ?_, fun s c h => Calls.pi_intro_real hR' fun P' hP' a ha R2 hR2 t ht v hv => ?_⟩
    · cases hP'.unique ⟨_, hPA⟩
      obtain ⟨_, _, h, _⟩ := next a ha R2 hR2
      exact h
    · cases hP'.unique ⟨_, hPA⟩
      obtain ⟨Ra, hRa, _, h2⟩ := next a ha R2 hR2
      refine h2 t _ fun t' ht' fs parts hfs later length frames hf => ?_
      refine h t' (le_trans ht' ht) (arg π a fs) (v :: parts) ⟨a, fs, Ra, rfl, ha, hRa, hfs⟩ (fun u hu => ?_) (congrArg (· + 1) length) frames hf
      refine ⟨a, fs, Ra, v, parts, rfl, ha, hRa, rfl, ?_, later u hu⟩
      exact hv.imp id fun hv => ⟨hv.1, (hv.2.mono (Means.good ⟨_, hPA⟩ |>.2.2 a v) ht') u hu⟩

end

/-! ## The type -/

theorem params_type {N : Module} {M : Module} (hs : ∀ j, Ok M j → Sem j) {l : Nat} {Γ : Ctx} {positive : List Bool} {K : Term}
    (h : SimpleParams M l Γ positive K) :
    (∃ m, K.ending = some (false, m)) ∧ ∃ L, ∀ σ uses, Fitting N l Γ uses σ → SemTele (.type L) (K.subst σ) := by
  induction h with
  | done => exact ⟨⟨_, rfl⟩, l + 1, fun σ _ _ => semRet _ (.sort (s := .type l) (Nat.lt_succ_self l))⟩
  | @fixed Γ positive P K s _ hP _ ih =>
    obtain ⟨⟨m, hb⟩, L, ih⟩ := ih
    refine ⟨⟨_, ending_pi hb⟩, max s.number L, fun σ uses f => ?_⟩
    obtain ⟨PP, hPP, _⟩ := SemType.of (hs _ hP rfl σ f.fits)
    refine semPi (l := s.number) (s := .type L) hPP ⟨m, ending_subst hb⟩ fun a ha => ?_
    rw [subst_cons]
    exact ih _ _ (f.plain ⟨_, hPP⟩ ha)
  | @positive Γ positive m K _ hm _ ih =>
    obtain ⟨⟨n, hb⟩, L, ih⟩ := ih
    refine ⟨⟨_, ending_pi hb⟩, max (m + 1) L, fun σ uses f => ?_⟩
    refine semPi (l := m + 1) (s := .type L) (.sort (s := .type m) (Nat.lt_succ_self m)) ⟨n, ending_subst hb⟩ fun a ha => ?_
    rw [subst_cons]
    obtain ⟨Q, hQ, _⟩ := (univ_iff (Nat.lt_succ_self m)).mp ha
    exact ih _ _ (f.positive (.known (hQ.mono hm)))

section
variable {N : Module} (hN : Sound N) {d l : Nat} {D : Data} (hD : N.data d = some D)
include hN hD

theorem canon_of_data {l : Nat} {ps : Term} (hp : IsArgs ps) {P : Meaning} (h : At l (dataType d ps) (.type P)) {v : Term} (hv : P v) : Canon v := by
  obtain ⟨_, _, _, _, _, _, mem⟩ := h.data_inv hp
  obtain ⟨c, C, fs, _, j, _⟩ := (mem v).mp hv
  exact Canon.join ⟨_, _, .refl _, rfl⟩ j.symm

/-- Parameters that fit make a type. -/
theorem type_member {Γ : Ctx} {positive : List Bool} {K : Term} (h : SimpleParams (N.before d) l Γ positive K) :
    ∀ (as : List Term) (uses : List Bool), Opened D.ty D.positive as Γ uses K positive → Fitting N l Γ uses (envOf as var) →
    ∀ R, Calls (K.subst (envOf as var)) R → R fun rest => app (atom (.data d)) (argsOf as rest) := by
  induction h with
  | done =>
    intro as uses ho f R hR
    obtain ⟨P, hP, rfl⟩ := Calls.retTotal (B := sort (.type l)) hR
    obtain ⟨Q, hQ⟩ := (UsableAt.data hD ho (Nat.le_refl l) f.fits f.usable).means hN
    have : SemType (.type l) (dataType d (argsOf as done)) := by
      refine ⟨Q, hQ, ?_⟩
      cases l with
      | zero => exact fun v hv => canon_of_data hN hD (argsOf_isArgs as) hQ hv
      | succ => trivial
    obtain ⟨P', hP', h⟩ := this.member
    cases hP.unique hP'
    exact h
  | @fixed Γ positive P K s hr hP _ ih =>
    intro as uses ho f R hR
    refine Calls.pi_intro hR fun PP hPP a ha R' hR' => ?_
    rw [subst_cons, ← envOf_add] at hR'
    have := ih (as ++ [a]) _ (.fixed ho hr) (by rw [envOf_add]; exact f.plain hPP ha) R' hR'
    simp only [argsOf_add] at this
    exact this
  | @positive Γ positive m K hr hm _ ih =>
    intro as uses ho f R hR
    refine Calls.pi_intro hR fun PP hPP a ha R' hR' => ?_
    rw [subst_cons, ← envOf_add] at hR'
    obtain ⟨Q, hQ, _⟩ := Means.sort_member (s := .type m) hPP ha
    have := ih (as ++ [a]) _ (.positive ho hr) (by rw [envOf_add]; exact f.positive (.known (hQ.mono hm))) R' hR'
    simp only [argsOf_add] at this
    exact this

theorem ctor_type {Γ : Ctx} {positive : List Bool} {K : Term} (h : SimpleParams (N.before d) l Γ positive K) :
    ∀ {n : Nat} {Δ : Ctx} {uses : List Bool} {T : Term} {cells : List Bool}, SimpleCtor (N.before d) d D l n Γ Δ uses K positive T cells →
    T.ending = some (false, cells.length) ∧
    ∃ L, ∀ as : List Term, as.length = n → Fitting N l Γ uses (envOf as var) → ∀ RK, Calls (K.subst (envOf as var)) RK →
      (RK fun rest => app (atom (.data d)) (argsOf as rest)) → SemTele (.type L) (T.subst (envOf as var)) := by
  induction h with
  | done =>
    intro n Δ uses T cells hc
    cases hc with
    | fields hf =>
      obtain ⟨_, hf, _⟩ := hf.list hN hD
      refine ⟨hf.shape.2, l, fun as len f RK hRK mem => ?_⟩
      subst len
      obtain ⟨P, hP, rfl⟩ := Calls.retTotal (B := sort (.type l)) hRK
      refine hf.type _ f ?_
      rw [ownParams_env]
      exact .of ⟨P, hP, mem⟩
  | @fixed Γ positive P K s hr hP _ ih =>
    intro n Δ uses T cells hc
    cases hc with
    | positive hr' => rw [hr] at hr'; cases hr'
    | fixed _ hc =>
      obtain ⟨h2, L, h4⟩ := ih hc
      refine ⟨ending_pi h2, max s.number L, fun as len f RK hRK mem => ?_⟩
      obtain ⟨PP, hPP, _⟩ := SemType.of (hN.sound d D hD _ hP rfl _ f.fits)
      refine semPi (l := s.number) (s := .type L) hPP ⟨_, ending_subst h2⟩ fun a ha => ?_
      obtain ⟨R', hR', mem', _⟩ := Calls.pi_elim hRK ⟨_, hPP⟩ ha
      rw [subst_cons, ← envOf_add] at hR' ⊢
      refine h4 (as ++ [a]) (by simp [len]) (by rw [envOf_add]; exact f.plain ⟨_, hPP⟩ ha) R' hR' ?_
      simp only [argsOf_add]
      exact mem' _ mem
  | @positive Γ positive m K hr hm _ ih =>
    intro n Δ uses T cells hc
    cases hc with
    | fixed hr' => rw [hr] at hr'; cases hr'
    | positive _ hc =>
      obtain ⟨h2, L, h4⟩ := ih hc
      refine ⟨ending_pi h2, max (m + 1) L, fun as len f RK hRK mem => ?_⟩
      have hPP : At (m + 1) (sort (.type m)) _ := .sort (s := .type m) (Nat.lt_succ_self m)
      refine semPi (l := m + 1) (s := .type L) hPP ⟨_, ending_subst h2⟩ fun a ha => ?_
      obtain ⟨Q, hQ, _⟩ := (univ_iff (Nat.lt_succ_self m)).mp ha
      obtain ⟨R', hR', mem', _⟩ := Calls.pi_elim hRK ⟨_, hPP⟩ ha
      rw [subst_cons, ← envOf_add] at hR' ⊢
      refine h4 (as ++ [a]) (by simp [len]) (by rw [envOf_add]; exact f.positive (.known (hQ.mono hm))) R' hR' ?_
      simp only [argsOf_add]
      exact mem' _ mem
end

/-- Without mutable fields, a constructor takes no space in the heap. -/
theorem allocate_frozen (heap : List Value) : ∀ (vs : List Value) (cells : List Bool), vs.length = cells.length →
    (∀ (i : Nat) (b : Bool), cells[i]? = some b → b = false) → State.allocate heap vs cells = (vs, heap) := by
  intro vs
  induction vs with
  | nil => intro cells _ _; simp [State.allocate]
  | cons v vs ih =>
    intro cells len frozen
    cases cells with
    | nil => cases len
    | cons b cells =>
      cases frozen 0 b rfl
      simp only [State.allocate]
      rw [ih cells (Nat.succ.inj len) fun i b h => frozen (i + 1) b h]

theorem allocate_params (n : Nat) (heap vs : List Value) (cells : List Bool) :
    State.allocate heap (List.replicate n .hole ++ vs) (List.replicate n false ++ cells) =
      (List.replicate n .hole ++ (State.allocate heap vs cells).1, (State.allocate heap vs cells).2) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, List.cons_append, State.allocate, ih]

/-- A constructor puts the mutable fields into the heap. After that, the parts are right for the types with addresses. -/
theorem fill_cells {T : Term} (h : Telescope T) : ∀ {cells : List Bool} {σ : Nat → Term} {l l' : Nat} {R Ru : FieldMeaning} {t : Stage}
    {heap : List Value} {fs : Term} {parts : List Value}, CellsExist T cells → t.Good → t.Fine heap → 0 < t.steps → At l (markCells cells (T.subst σ)) (.fields R) →
    At l' (T.subst σ) (.fields Ru) → Ru fs → t.Later (fun u => Ru.real u fs parts) → parts.length = cells.length →
    ∃ t', t' ≤ t ∧ t'.steps = t.steps ∧ t'.Fine (State.allocate heap parts cells).2 ∧
      ∃ fs', R fs' ∧ t'.Later fun u => R.real u fs' (State.allocate heap parts cells).1 := by
  induction h with
  | ret ε D r =>
    intro cells σ l l' R Ru t heap fs parts _ _ hh hs hR hRu _ later length
    have hR : At l (markCells cells (node (.ret ε) (D.subst σ) (r.subst σ))) (.fields R) := hR
    have hRu : At l' (node (.ret ε) (D.subst σ) (r.subst σ)) (.fields Ru) := hRu
    rw [mark_ret] at hR
    cases hR.fieldsEnd_inv
    cases hRu.fieldsEnd_inv
    obtain ⟨_, rfl⟩ := later 0 hs
    refine ⟨t, le_refl t, rfl, ?_, done, rfl, fun _ _ => ⟨rfl, ?_⟩⟩ <;> cases cells <;> first | exact hh | rfl | cases length
  | @pi π A T ht ih =>
    intro cells σ l l' R Ru t heap fs parts hc hg hh hs hR hRu hfs later length
    obtain ⟨Pu, Fu, hPu, _, hTu, rfl⟩ := Interp.fieldsPi_inv (π := π) (A := A.subst σ) (T := T.subst (liftSubst σ)) hRu
    obtain ⟨a, rest, Ra, rfl, ha, hRa, hrest⟩ := hfs
    have hRa' := hTu a Ra ha hRa
    obtain ⟨v, more, rfl, hv, hmore⟩ := cons_later (fun R hR => by cases (hTu a R ha hR).unique hRa' trivial; rfl) hs later
    rw [subst_cons] at hRa'
    match cells with
    | [] => cases length
    | false :: cells =>
      have hc : CellsExist T cells := by cases hc with | plain hc => exact hc
      obtain ⟨P, F, hP, hF, hT, rfl⟩ := Interp.fieldsPi_inv (π := π) (A := A.subst σ) hR
      cases Means.unique ⟨l, hP⟩ ⟨l', hPu⟩
      obtain ⟨Rm, hRm⟩ := hF a ha
      have hRm' := hT a Rm ha hRm
      rw [mark_inst ht] at hRm'
      obtain ⟨t', hle, steps, hh', fs', hfs', later'⟩ := ih hc hg hh hs hRm' hRa' hrest hmore (Nat.succ.inj length)
      refine ⟨t', hle, steps, hh', arg π a fs', ⟨a, fs', Rm, rfl, ha, hRm, hfs'⟩, fun u hu => ?_⟩
      refine ⟨a, fs', Rm, v, _, rfl, ha, hRm, rfl, ?_, later' u hu⟩
      have hu' : u < t.steps := by rw [← steps]; exact hu
      exact (hv u hu').imp id fun hv => ⟨hv.1, (Means.good ⟨l, hP⟩).2.2 a v _ _ hv.2 (upto_mono hle (Nat.le_of_lt hu))⟩
    | true :: cells =>
      cases hc with
      | cell hc =>
      obtain ⟨P, Rm, hP, hT, rfl⟩ := Interp.fieldsCell_inv (A := A.subst σ) hR
      cases Means.unique ⟨l, hP⟩ ⟨l', hPu⟩
      have hRm' := hT a
      rw [mark_inst ht] at hRm'
      have content : Slot.Content (.box (A.subst σ)) t v :=
        .inr ⟨_, a, ⟨l, hP⟩, ha, fun k hk => ((hv k hk).resolve_left fun h => by cases h.1).2⟩
      have hle := t.grow_le (.box (A.subst σ))
      have new := hg.new hh (.box (A.subst σ))
      obtain ⟨t', hle', steps, hh', fs', hfs', later'⟩ := ih hc (hg.mono hle) (hg.add hh content) hs hRm' hRa' hrest
        (hmore.mono ((At.respects hRa').2.2 rest more) hle) (Nat.succ.inj length)
      refine ⟨t', le_trans hle' hle, steps, hh', arg .many (address heap.length) fs', ⟨_, fs', rfl, ⟨_, .refl _⟩, hfs'⟩, fun u hu => ?_⟩
      exact ⟨_, fs', heap.length, _, _, rfl, .refl _, lookup hle' new, .refl _, rfl, later' u hu⟩

section
variable {N : Module} (hN : Sound N) {d l : Nat} {D : Data} (hD : N.data d = some D)
include hN hD

/-- What a constructor needs to be used at its type. -/
theorem ctor_member {c : Nat} {C : Ctor} (hC : D.ctors[c]? = some C) (tele : Telescope C.ty)
    {Γ : Ctx} {positive : List Bool} {K : Term} (h : SimpleParams (N.before d) l Γ positive K) :
    ∀ {Δ : Ctx} {uses cells : List Bool} (as : List Term),
    SimpleCtor (N.before d) d D l as.length Γ Δ uses K positive (peel as.length C.ty) cells →
    C.cells = List.replicate as.length false ++ cells → Fitting N l Γ uses (envOf as var) → ∀ RK, Calls (K.subst (envOf as var)) RK →
    (RK fun rest => app (atom (.data d)) (argsOf as rest)) → ∀ R', Calls ((peel as.length C.ty).subst (envOf as var)) R' →
    (R' fun rest => app (atom (.ctor d c C.cells)) (argsOf as rest)) ∧
      ∀ s, s.Good → R'.real s (fun rest => app (atom (.ctor d c C.cells)) (argsOf as rest))
        fun vs => Meaning.callOf (.ctor d c C.cells) (List.replicate as.length .hole ++ vs) := by
  -- One more parameter, whether or not types may mention it.
  have more {Δ : Ctx} {uses cells : List Bool} {as : List Term} {P K T : Term} {entry : Entry} {use : Bool} {rest : List Bool} {Γ : Ctx}
      {PP : Meaning} (hPP : Means (P.subst (envOf as var)) PP) (hT : peel as.length C.ty = pi .erased P T)
      (len : C.cells = List.replicate as.length false ++ false :: cells)
      (fit : ∀ a, PP a → Fitting N l (entry :: Γ) (use :: uses) (cons a (envOf as var)))
      (hc : SimpleCtor (N.before d) d D l (as.length + 1) (entry :: Γ) Δ (use :: uses) K rest T cells)
      (ih : ∀ {Δ : Ctx} {uses cells : List Bool} (as : List Term),
        SimpleCtor (N.before d) d D l as.length (entry :: Γ) Δ uses K rest (peel as.length C.ty) cells →
        C.cells = List.replicate as.length false ++ cells → Fitting N l (entry :: Γ) uses (envOf as var) → ∀ RK, Calls (K.subst (envOf as var)) RK →
        (RK fun rest => app (atom (.data d)) (argsOf as rest)) → ∀ R', Calls ((peel as.length C.ty).subst (envOf as var)) R' →
        (R' fun rest => app (atom (.ctor d c C.cells)) (argsOf as rest)) ∧
          ∀ s, s.Good → R'.real s (fun rest => app (atom (.ctor d c C.cells)) (argsOf as rest))
            fun vs => Meaning.callOf (.ctor d c C.cells) (List.replicate as.length .hole ++ vs))
      {RK : CallMeaning} (hRK : Calls ((pi .erased P K).subst (envOf as var)) RK)
      (mem : RK fun rest => app (atom (.data d)) (argsOf as rest)) {R' : CallMeaning}
      (hR' : Calls ((pi .erased P T).subst (envOf as var)) R') :
      (R' fun rest => app (atom (.ctor d c C.cells)) (argsOf as rest)) ∧
        ∀ s, s.Good → R'.real s (fun rest => app (atom (.ctor d c C.cells)) (argsOf as rest))
          fun vs => Meaning.callOf (.ctor d c C.cells) (List.replicate as.length .hole ++ vs) := by
    have next (a : Term) (ha : PP a) (R2 : CallMeaning) (hR2 : Calls ((T.subst (liftSubst (envOf as var))).inst a) R2) :
        (R2 fun rest => app (atom (.ctor d c C.cells)) (argsOf as (arg .erased a rest))) ∧
          ∀ s, s.Good → R2.real s (fun rest => app (atom (.ctor d c C.cells)) (argsOf as (arg .erased a rest)))
            fun vs => Meaning.callOf (.ctor d c C.cells) (List.replicate as.length .hole ++ .hole :: vs) := by
      obtain ⟨R3, hR3, mem', _⟩ := Calls.pi_elim hRK hPP ha
      rw [subst_cons, ← envOf_add] at hR3 hR2
      have size : (as ++ [a]).length = as.length + 1 := by simp
      have := ih (as ++ [a]) (by rw [size, peel_next hT]; exact hc) (by rw [len, size, List.replicate_succ', List.append_assoc]; rfl)
        (by rw [envOf_add]; exact fit a ha) R3 hR3 (by simp only [argsOf_add]; exact mem' _ mem) R2 (by rw [size, peel_next hT]; exact hR2)
      simp only [argsOf_add, size, List.replicate_succ', List.append_assoc, List.singleton_append] at this
      exact this
    refine ⟨Calls.pi_intro hR' fun P' hP' a ha R2 hR2 => ?_, fun s hg => Calls.pi_intro_real hR' fun P' hP' a ha R2 hR2 t ht v hv => ?_⟩
    · cases hP'.unique hPP
      exact (next a ha R2 hR2).1
    · cases hP'.unique hPP
      have := (next a ha R2 hR2).2 t (hg.mono ht)
      obtain ⟨_, rfl⟩ := hv.resolve_right fun h => h.1 rfl
      exact this
  induction h with
  | done =>
    intro Δ uses cells as hc len f RK hRK mem R' hR'
    cases hc with
    | fields hf' =>
      obtain ⟨P, hP, rfl⟩ := Calls.retTotal (B := sort (.type l)) hRK
      obtain ⟨Q, hQ, _⟩ := SemType.of ⟨P, hP, mem⟩
      obtain ⟨D', R, hD', _, hR, member, reals⟩ := data_parts (argsOf_isArgs as) hQ
      rw [hN.declared d D hD] at hD'
      cases hD'
      have hR := hR c C hC
      have drop : C.cells.drop as.length = cells := by rw [len, List.drop_left' (by simp)]
      rw [fieldsFor_mark tele, argsOf_count, argsOf_subst, drop] at hR
      have ht : Telescope (peel as.length C.ty) := tele.peel _
      obtain ⟨Ru, hRu⟩ := unmarked ht hR
      obtain ⟨ε, hf, total⟩ := hf'.list hN hD
      have made := hf.make f hRu (P := Q) (by rw [ownParams_env]; exact ⟨_, hQ⟩) R' hR'
        (fun rest => app (atom (.ctor d c C.cells)) (argsOf as rest)) fun hε fs hfs => by
          have hR := hR
          rw [mark_frozen (ht.subst _) (total hε).2] at hR
          have same := hR.unique hRu trivial
          injection same with same
          exact (member _).mpr ⟨c, C, _, fs, hC, .refl _, argsOf_splits as fs, by rw [same]; exact hfs⟩
      refine ⟨made.1, fun s hg => made.2 s _ fun t ht' fs parts hfs later length frames hf => ?_⟩
      intro c' heap checked hh
      have hg := hg.mono ht'
      rcases Nat.eq_zero_or_pos t.steps with hs | hs
      · rw [hs]; trivial
      have size : (List.replicate as.length Value.hole ++ parts).length = C.cells.length := by rw [len]; simp [length]
      have call : State.call ⟨c', frames, heap⟩ checked (.ctor d c C.cells) (List.replicate as.length .hole ++ parts) =
          .next ⟨.value (.data d c (List.replicate as.length .hole ++ (State.allocate heap parts cells).1)), frames,
            (State.allocate heap parts cells).2⟩ := by
        simp only [State.call, size, ite_true]
        rw [len, allocate_params]
      rw [call]
      cases ε with
      | total =>
        have frozen := (total rfl).2
        rw [mark_frozen (ht.subst _) frozen] at hR
        have same := hR.unique hRu trivial
        injection same with same
        rw [allocate_frozen heap _ _ length frozen]
        refine outSafe_next.mpr (hf.value hh fun u hu => (reals _ (hg.mono (upto_le (Nat.le_of_lt hu))) _ _).mpr
          ⟨c, C, _, fs, parts, hC, .refl _, argsOf_splits as fs, by rw [same]; exact hfs, by rw [argsOf_count], ?_⟩)
        rw [same]
        exact later.mono ((At.respects hRu).2.2 fs parts) (upto_le (Nat.le_of_lt hu))
      | prog =>
        obtain ⟨t', hle, steps, hh', fs', hfs', later'⟩ := fill_cells ht hf'.cellsExist hg hh hs hR hRu hfs later length
        have hg' := hg.mono hle
        have := (hf.mono hle).value hh' fun u hu => (⟨_, (member _).mpr ⟨c, C, _, fs', hC, .refl _, argsOf_splits as fs', hfs'⟩,
          (reals _ (hg'.mono (upto_le (Nat.le_of_lt hu))) _ _).mpr ⟨c, C, _, fs', _, hC, .refl _, argsOf_splits as fs', hfs',
            by rw [argsOf_count], later'.mono ((At.respects hR).2.2 fs' _) (upto_le (Nat.le_of_lt hu))⟩⟩ : Q.Prog _ _)
        rw [steps] at this
        exact outSafe_next.mpr this
  | @fixed Γ positive P K s hr hP _ ih =>
    intro Δ uses cells as hc len f RK hRK mem R' hR'
    generalize hT : peel as.length C.ty = T at hc hR'
    cases hc with
    | positive hr' => rw [hr] at hr'; cases hr'
    | fixed _ hc =>
      obtain ⟨PP, hPP, _⟩ := SemType.of (hN.sound d D hD _ hP rfl _ f.fits)
      exact more ⟨_, hPP⟩ hT len (fun a ha => f.plain ⟨_, hPP⟩ ha) hc ih hRK mem hR'
  | @positive Γ positive m K hr hm _ ih =>
    intro Δ uses cells as hc len f RK hRK mem R' hR'
    generalize hT : peel as.length C.ty = T at hc hR'
    cases hc with
    | fixed hr' => rw [hr] at hr'; cases hr'
    | positive _ hc =>
      refine more (P := sort (.type m)) (Means.sort (.type m)) hT len (fun a ha => ?_) hc ih hRK mem hR'
      obtain ⟨Q, hQ, _⟩ := Means.sort_member (s := .type m) (Means.sort _) ha
      exact f.positive (.known (hQ.mono hm))

/-- The facts about a type. -/
theorem data_facts : DataFacts d D := by
  obtain ⟨closed, l, params, ctors⟩ := hN.simple.2 d D hD
  obtain ⟨_, L, type⟩ := params_type (N := N) (hN.sound d D hD) params
  obtain ⟨⟨m, hb⟩, RK, hRK, _⟩ := type var [] .nil
  have mem := type_member hN hD params [] [] .start .nil RK ⟨_, hRK⟩
  refine ⟨hN.declared d D hD, closed, ?_, fun c C hC => ?_⟩
  · refine ⟨_, ⟨L, .function (by rw [closed.subst_eq] at hb; exact hb) (by rw [closed.subst_eq] at hRK; exact hRK)⟩, fun _ => ?_, mem⟩
    exact ⟨_, .refl _, rfl⟩
  · obtain ⟨hclosed, hc⟩ := ctors C (List.mem_of_getElem? hC)
    obtain ⟨hend, L', ctype⟩ := ctor_type hN hD params hc
    obtain ⟨_, R, hR, _⟩ := ctype [] rfl .nil RK ⟨_, hRK⟩ mem
    have made := ctor_member hN hD hC hc.telescope params [] hc rfl .nil RK ⟨_, hRK⟩ mem R ⟨_, hR⟩
    have hR : At L' C.ty (.call R) := by rw [← hclosed.subst_eq (envOf [] var)]; exact hR
    exact ⟨hclosed, hc.telescope, hc.cellsExist, _, ⟨L', .function hend hR⟩, ⟨fun _ => ⟨_, .refl _, rfl⟩, made.1⟩,
      fun s hg => ⟨⟨_, _, .refl _, rfl, rfl⟩, rfl, made.2 s hg⟩⟩
end

/-! ## Modules -/

theorem Module.before_before (M : Module) {e f : Nat} (h : e ≤ f) : (M.before f).before e = M.before e := by
  simp only [Module.before]
  congr 1
  funext g
  by_cases hg : g < e
  · simp [hg, Nat.lt_of_lt_of_le hg h]
  · simp [hg]

/-- The earlier declarations of an accepted module are accepted. -/
theorem Module.Simple.before {M : Module} (h : M.Simple) (d : Nat) : (M.before d).Simple := by
  refine ⟨fun _ => rfl, fun e E hE => ?_⟩
  obtain ⟨he, hE⟩ := before_data hE
  rw [M.before_before (Nat.le_of_lt he)]
  exact h.2 e E hE

/-- **Accepted declarations are right.** -/
theorem facts_of_simple {M : Module} (hM : M.Simple) (all : ∀ d D, M.data d = some D → Decls.data d = some D) :
    M.Facts := by
  refine ⟨hM.1, fun d => ?_⟩
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro D hD
    have facts {e : Nat} (he : e ≤ d) : (M.before e).Facts := by
      refine ⟨fun _ => rfl, fun f F hF => ?_⟩
      obtain ⟨hf, hF⟩ := before_data hF
      exact ih f (Nat.lt_of_lt_of_le hf he) F hF
    have hN : Sound (M.before (d + 1)) := by
      refine ⟨fun e E hE => all e E (before_data hE).2, hM.before _, fun e E hE => ?_⟩
      obtain ⟨he, hE⟩ := before_data hE
      rw [M.before_before (Nat.le_of_lt he)]
      exact fun j h => sound (M := M.before e) (facts (Nat.le_of_lt_succ he)) h
    exact data_facts hN (by simp only [Module.before, Nat.lt_succ_self, ite_true]; exact hD)

end Typekernel

namespace Typekernel

open Term

/-- **S2, for modules with the data types of `Module.Simple`.** No total term proves the statement without a
proof. -/
theorem no_proof_of_false_simple {M : Module} (hM : M.Simple) (t : Term) (U : Uses) :
    ¬ Ok M (.term .erased [] t (atom .false) .total U) := by
  let _ : Decls := ⟨M.data⟩
  intro h
  obtain ⟨P, hP, ht⟩ := sound (facts_of_simple hM fun _ _ h => h) h rfl var (.nil _)
  rw [hP.unique ⟨0, .falsum⟩] at ht
  exact ht

/-- A module without data types. -/
theorem Module.Simple.of_none {M : Module} (h : ∀ d, M.data d = none) (hn : ∀ d, M.names d = none := by exact fun _ => rfl) : M.Simple :=
  ⟨hn, fun d D hD => by rw [h d] at hD; cases hD⟩

end Typekernel
