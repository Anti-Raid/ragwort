import Typekernel.RelationRules

/-!
# Equality that knows types: data types

What `match`, fields and the types of declared data say about equal values.
-/

namespace Typekernel.Core

set_option linter.unusedSectionVars false

variable [Decls]

open Term
open Typekernel.Interp (IsTele)

/-- `EndsIn d n k T`: `T` takes the fields from field `k` on, and gives the data type `d` with its own `n` parameters. -/
inductive EndsIn (d n : Nat) : Nat → Term → Prop where
  | done {k ε} : EndsIn d n k (ret ε (dataType d (ownParams n k)))
  | pi {k π A T} : EndsIn d n (k + 1) T → EndsIn d n k (pi π A T)

/-- What holds for constructor number `c` of the type `d`. -/
structure CtorFacts (d c : Nat) (D : Data) (C : Ctor) : Prop where
  closed : C.ty.Closed
  telescope : Telescope C.ty
  cells : CellsExist C.ty C.cells
  length : C.cells.length = C.ty.pis
  /-- After the parameters and fields comes the data type itself. -/
  ends : EndsIn d D.ty.pis 0 (peel D.ty.pis C.ty)
  typed : ∃ P, Means C.ty P ∧ P (atom (.ctor d c C.cells)) (atom (.ctor d c C.cells))
  same : Same C.ty C.ty

/-- What is known about a data type once its declaration is accepted. -/
structure DataFacts (d : Nat) (D : Data) : Prop where
  declared : Decls.data d = some D
  closed : D.ty.Closed
  typed : ∃ P, Means D.ty P ∧ P (atom (.data d)) (atom (.data d))
  same : Same D.ty D.ty
  ctors : ∀ (c : Nat) (C : Ctor), D.ctors[c]? = some C → CtorFacts d c D C

/-- A module whose data types are all right. -/
def Facts (M : Module) : Prop := ∀ d D, M.data d = some D → DataFacts d D

/-! ### Values -/

/-- The terms `a` and `b` are made by the same constructor from equal fields. `R` has the meaning of the fields of each constructor. -/
def Made (d : Nat) (D : Data) (n : Nat) (R : Nat → Meaning) (k : Nat) (a b : Term) : Prop :=
  ∃ (c : Nat) (C : Ctor) (qs qs' fs gs : Term) (m : Nat), k = m + 1 ∧ D.ctors[c]? = some C ∧ IsArgs qs ∧ IsArgs qs' ∧ qs.argCount = n ∧ qs'.argCount = n ∧
    Join a (app (atom (.ctor d c C.cells)) (append qs fs)) ∧ Join b (app (atom (.ctor d c C.cells)) (append qs' gs)) ∧ (R c).sized m fs gs

theorem data_value {d : Nat} {D : Data} (hD : Decls.data d = some D) {ps : Term} (hps : IsArgs ps) {P : Meaning} (hP : Means (dataType d ps) P) :
    ∃ l R, D.ty.pis = ps.argCount ∧ (∀ c C, D.ctors[c]? = some C → At l (C.fieldsFor ps) (.fields (R c))) ∧ ∀ k a b, P.sized k a b ↔ Made d D ps.argCount R k a b := by
  obtain ⟨l, hP⟩ := hP
  obtain ⟨D', R, hD', count, hR, mem⟩ := Interp.data_inv (univ_good _) hps hP
  rw [hD] at hD'
  cases hD'
  exact ⟨l, R, count, hR, mem⟩

theorem Means.graded {A : Term} {P : Meaning} : Means A P → Graded P := fun ⟨_, h⟩ => h.exact (univ_good _)

theorem frozen_cells {D : Data} (h : D.frozen = true) {c : Nat} {C : Ctor} (hC : D.ctors[c]? = some C) : Frozen C.cells := by
  intro i b hb
  simp only [Data.frozen, List.all_eq_true] at h
  have := h C (List.mem_of_getElem? hC) b (List.mem_of_getElem? hb)
  simpa using this

/-- The types of the fields, for these parameters. -/
theorem CtorFacts.fields {d c : Nat} {D : Data} {C : Ctor} (facts : CtorFacts d c D C) {ps T : Term} (hT : ps.applyType C.ty = some T) :
    IsArgs ps ∧ Telescope T ∧ ∀ σ, C.fieldsFor (ps.subst σ) = markCells (C.cells.drop ps.argCount) (T.subst σ) := by
  have hT' : ps.applyType (C.ty.shift 0) = some T := by rwa [shift_zero]
  obtain ⟨hps, ht, same, _⟩ := fields_of_apply facts.closed facts.telescope hT'
  exact ⟨hps, ht, fun σ => (same σ).symm⟩

theorem args_nth {as : Term} (h : IsArgs as) : ∀ n k, (as.dropArgs n).nthArg k = as.nthArg (n + k) := by
  induction h with
  | done => intro n k; cases n <;> cases k <;> rfl
  | @arg π a rest _ ih =>
    intro n k
    cases n with
    | zero => rw [Nat.zero_add]; rfl
    | succ n => rw [show n + 1 + k = n + k + 1 by omega]; exact ih n k

theorem append_nth {qs : Term} (h : IsArgs qs) (fs : Term) (k : Nat) : (append qs fs).nthArg (qs.argCount + k) = fs.nthArg k := by
  induction h with
  | done => show nthArg (0 + k) _ = _; rw [Nat.zero_add]; rfl
  | @arg π a rest _ ih =>
    show nthArg (rest.argCount + 1 + k) (Term.arg π a (append rest fs)) = _
    rw [Nat.add_right_comm]
    exact ih

theorem append_isArgs {qs fs : Term} (h : IsArgs qs) (hf : IsArgs fs) : IsArgs (append qs fs) := by
  induction h with
  | done => exact hf
  | arg _ ih => exact .arg ih

theorem append_subst {ps fs : Term} {σ : Nat → Term} (h : IsArgs ps) : (append ps fs).subst σ = append (ps.subst σ) (fs.subst σ) := by
  induction h with
  | done => rfl
  | arg _ ih => exact congrArg _ ih

theorem append_drop {qs : Term} (h : IsArgs qs) (fs : Term) : (append qs fs).dropArgs qs.argCount = fs := by
  induction h with
  | done => cases fs <;> rfl
  | arg _ ih => exact ih

/-- Reading a field of a constructor gives the field, if it is not mutable. -/
theorem read_field {d c i : Nat} {cells : List Bool} {v qs fs a : Term} (h : IsArgs qs) (j : Join v (app (atom (.ctor d c cells)) (append qs fs)))
    (ha : fs.nthArg i = some a) (cell : cells[qs.argCount + i]? = some false) : Join (field (qs.argCount + i) v) a :=
  (Join.node (g := .field (qs.argCount + i)) j (.refl done)).trans (.one (.field (by rw [append_nth h]; exact ha) cell (.refl _)))

theorem pis_subst {T : Term} (h : Telescope T) : ∀ σ, (T.subst σ).pis = T.pis := by
  induction h with
  | ret => exact fun _ => rfl
  | pi _ ih => exact fun _ => congrArg (· + 1) (ih _)

theorem _root_.Typekernel.Applies.pis {ps T : Term} (h : Applies ps T) : T.pis = ps.argCount + (peel ps.argCount T).pis := by
  induction h with
  | done => exact (Nat.zero_add _).symm
  | @arg a rest π A T _ ih =>
    show T.pis + 1 = rest.argCount + 1 + (peel rest.argCount T).pis
    omega

theorem Has.first {v a more : Term} {π : Count} {i : Nat} (h : Has v i (arg π a more)) : Join (field i v) a := h 0 a rfl

theorem Has.rest {v a more : Term} {π : Count} {i : Nat} (h : Has v i (arg π a more)) : Has v (i + 1) more := by
  intro k x hx
  have := h (k + 1) x hx
  rwa [show i + (k + 1) = i + 1 + k by omega] at this

theorem fields_args {T : Term} (h : Telescope T) : ∀ {l n : Nat} {cells : List Bool} {σ : Nat → Term} {R : Meaning},
    At l (markCells cells (T.subst σ)) (.fields R) → ∀ fs gs, R.sized n fs gs → IsArgs fs := by
  induction h with
  | ret ε D r =>
    intro l n cells σ R hR fs gs hfs
    have hR : At l (markCells cells (node (.ret ε) (D.subst σ) (r.subst σ))) (.fields R) := hR
    rw [mark_ret] at hR
    cases Interp.fieldsEnd_inv hR
    rw [hfs.2.1]
    exact .done
  | @pi π A T ht ih =>
    intro l n cells σ R hR fs gs hfs
    have plain {cells : List Bool} (hR : At l (pi π (A.subst σ) (markCells cells (T.subst (liftSubst σ)))) (.fields R)) : IsArgs fs := by
      obtain ⟨P, F, hP, _, _, _, hT, rfl⟩ := Interp.fieldsPi_inv hR
      obtain ⟨a, b, m, m', i, j, R', rfl, rfl, _, hab, hR', hr⟩ := hfs
      have hR' := hT a R' ((hP.good (univ_good _)).left ⟨_, hab⟩) hR'
      rw [mark_inst ht] at hR'
      exact .arg (ih hR' _ _ hr)
    match cells with
    | [] => exact plain (cells := []) (by rw [mark_nil]; rw [mark_nil] at hR; exact hR)
    | false :: cells => exact plain hR
    | true :: cells =>
      obtain ⟨_, R', _, hT, rfl⟩ := Interp.fieldsCell_inv hR
      obtain ⟨a, b, m, m', x, rfl, rfl, _, _, hr⟩ := hfs
      have hR' := hT a
      rw [mark_inst ht] at hR'
      exact .arg (ih hR' _ _ hr)

theorem At.inst_join {l : Nat} {T a b : Term} {S : Sense} (h : At l (T.inst a) S) (j : Join a b) : At l (T.inst b) S := by
  obtain ⟨c, h1, h2⟩ := j
  exact h.join (univ_good _) ⟨_, Steps.inst_arg T h1, Steps.inst_arg T h2⟩

/-- The immutable fields of `v` from field `i` on are `fs`. -/
def Reads (v : Term) (i : Nat) (cells : List Bool) (fs : Term) : Prop := ∀ k x, fs.nthArg k = some x → cells[k]? = some false → Join (field (i + k) v) x

theorem Reads.tail {v a more : Term} {π : Count} {i : Nat} {b : Bool} {cells : List Bool} (h : Reads v i (b :: cells) (arg π a more)) :
    Reads v (i + 1) cells more := by
  intro k x hx hc
  have := h (k + 1) x hx hc
  rwa [show i + (k + 1) = i + 1 + k by omega] at this

/-- Equal values have equal fields, and a field is not larger than all fields together. -/
theorem fieldType_rel {v T A : Term} {n i : Nat} {π : Count} (h : FieldType v n T i π A) : Telescope T → n ≤ i ∧
    ∀ {l m : Nat} {cells : List Bool} {σ : Nat → Term} {R : Meaning} {w fs gs : Term}, At l (markCells cells (T.subst σ)) (.fields R) → R.sized m fs gs →
    Reads (v.subst σ) n cells fs → Reads w n cells gs → cells[i - n]? = some false →
    ∃ (Q : Meaning) (k : Nat), At l (A.subst σ) (.type Q) ∧ Q.sized k (field i (v.subst σ)) (field i w) ∧ k ≤ m := by
  induction h with
  | @here n π A T =>
    intro _
    refine ⟨Nat.le_refl _, fun {l m cells σ R w fs gs} hR h hv hw hc => ?_⟩
    rw [Nat.sub_self] at hc
    match cells with
    | [] => cases hc
    | true :: cells => cases hc
    | false :: cells =>
      obtain ⟨P, F, hP, _, _, _, _, rfl⟩ := Interp.fieldsPi_inv (A := A.subst σ) (T := markCells cells (T.subst (liftSubst σ))) hR
      obtain ⟨a, b, _, _, i, j, _, rfl, rfl, rfl, hab, _, _⟩ := h
      exact ⟨P, i, hP, (hP.exact (univ_good _)).join hab (hv 0 a rfl rfl).symm (hw 0 b rfl rfl).symm, Nat.le_max_left _ _⟩
  | @later n i π π' A A' T _ ih =>
    intro ht
    cases ht with
    | pi ht =>
    obtain ⟨hle, ih⟩ := ih (ht.subst _)
    refine ⟨by omega, fun {l m cells σ R w fs gs} hR h hv hw hc => ?_⟩
    rw [show i - n = i - (n + 1) + 1 by omega] at hc
    have e : (T.inst (field n v)).subst σ = T.subst (cons (field n (v.subst σ)) σ) := inst_cons T (field n v) σ
    match cells with
    | [] => cases hc
    | false :: cells =>
      obtain ⟨P, F, hP, _, _, _, hT, rfl⟩ := Interp.fieldsPi_inv (A := A'.subst σ) (T := markCells cells (T.subst (liftSubst σ))) hR
      obtain ⟨a, b, _, _, i, j, R', rfl, rfl, rfl, hab, hR', hr⟩ := h
      have next := At.inst_join (hT a R' ((hP.good (univ_good _)).left ⟨_, hab⟩) hR') (hv 0 a rfl rfl).symm
      rw [mark_inst ht] at next
      obtain ⟨Q, k, hQ, hq, hk⟩ := ih (by rw [e]; exact next) hr hv.tail hw.tail hc
      exact ⟨Q, k, hQ, hq, Nat.le_trans hk (Nat.le_max_right _ _)⟩
    | true :: cells =>
      obtain ⟨P, R', _, hT, rfl⟩ := Interp.fieldsCell_inv (A := A'.subst σ) (T := markCells cells (T.subst (liftSubst σ))) hR
      obtain ⟨a, b, _, _, x, rfl, rfl, _, _, hr⟩ := h
      have next := hT (field n (v.subst σ))
      rw [mark_inst ht] at next
      exact ih (by rw [e]; exact next) hr hv.tail hw.tail hc

theorem only_ctor {D : Data} {C C' : Ctor} {c : Nat} (hC : D.ctors = [C]) (h : D.ctors[c]? = some C') : c = 0 ∧ C' = C := by
  rw [hC] at h
  cases c with
  | zero => cases h; exact ⟨rfl, rfl⟩
  | succ => simp at h

/-- Equal values of a struct have equal fields. Each field is smaller than the struct. -/
theorem DataFacts.field {d i : Nat} {D : Data} {C : Ctor} (facts : DataFacts d D) (hC : D.ctors = [C]) {ps T v A : Term} {π : Count}
    (hT : ps.applyType C.ty = some T) (hA : FieldType v ps.argCount T i π A) (cell : C.cells[i]? = some false) {σ : Nat → Term} {P : Meaning}
    (hP : Means ((dataType d ps).subst σ) P) {n : Nat} {w : Term} (h : P.sized n (v.subst σ) w) :
    ∃ Q k, Means (A.subst σ) Q ∧ Q.sized k (field i (v.subst σ)) (field i w) ∧ k < n := by
  have cf := facts.ctors 0 C (by rw [hC]; rfl)
  obtain ⟨hps, ht, same⟩ := cf.fields hT
  obtain ⟨l, R, _, hR, mem⟩ := data_value facts.declared (hps.subst σ) hP
  obtain ⟨c, C', qs, qs', fs, gs, m, rfl, hC', h1, h2, h3, h4, ha, hb, hr⟩ := (mem _ _ _).mp h
  obtain ⟨rfl, rfl⟩ := only_ctor hC hC'
  have hR := hR 0 C' (by rw [hC]; rfl)
  rw [same] at hR
  rw [argCount_subst hps] at h3 h4
  obtain ⟨hle, typed⟩ := fieldType_rel hA ht
  have reads {x qs fs : Term} (h : IsArgs qs) (count : qs.argCount = ps.argCount) (j : Join x (app (atom (.ctor d 0 C'.cells)) (append qs fs))) :
      Reads x ps.argCount (C'.cells.drop ps.argCount) fs := by
    intro k a hk hc
    rw [List.getElem?_drop] at hc
    rw [← count] at hc ⊢
    exact read_field h j hk hc
  obtain ⟨Q, k, hQ, hq, hk⟩ := typed hR hr (reads h1 h3 ha) (reads h2 h4 hb) (by rw [List.getElem?_drop, show ps.argCount + (i - ps.argCount) = i by omega]; exact cell)
  exact ⟨Q, k, ⟨l, hQ⟩, hq, by omega⟩

/-- One of the fields of a constructor is not larger than all of them together. -/
theorem partAt_size {T fs B a : Term} (h : PartAt T fs B a) : ∀ {l m : Nat} {σ : Nat → Term} {R : Meaning} {gs : Term}, At l (T.subst σ) (.fields R) →
    R.sized m gs gs → Join (fs.subst σ) gs → ∃ (Q : Meaning) (k : Nat), At l (B.subst σ) (.type Q) ∧ Q.sized k (a.subst σ) (a.subst σ) ∧ k ≤ m := by
  induction h with
  | @here π A T a rest =>
    intro l m σ R gs hR h j
    obtain ⟨P, F, hP, _, _, _, _, rfl⟩ := Interp.fieldsPi_inv (A := A.subst σ) hR
    obtain ⟨x, _, _, _, i, _, _, rfl, e, rfl, hx, _, _⟩ := h
    cases e
    obtain ⟨_, jx, _⟩ := Join.arg_inv (a := a.subst σ) (as := rest.subst σ) j
    exact ⟨P, i, hP, (hP.exact (univ_good _)).join hx jx.symm jx.symm, Nat.le_max_left _ _⟩
  | @later π A T a rest B b _ ih =>
    intro l m σ R gs hR h j
    obtain ⟨P, F, hP, _, _, _, hT, rfl⟩ := Interp.fieldsPi_inv (A := A.subst σ) hR
    obtain ⟨x, _, _, _, i, k, R', rfl, e, rfl, hx, hR', hr⟩ := h
    cases e
    obtain ⟨_, jx, jr⟩ := Join.arg_inv (a := a.subst σ) (as := rest.subst σ) j
    have next := At.inst_join (hT x R' ⟨_, hx⟩ hR') jx.symm
    obtain ⟨Q, n, hQ, hq, hn⟩ := ih (by rw [inst_subst]; exact next) hr jr
    exact ⟨Q, n, hQ, hq, Nat.le_trans hn (Nat.le_max_right _ _)⟩

/-- A proof that `x` is a constructor with these fields says that each of them is smaller than `x`. -/
theorem DataFacts.part {d c : Nat} {D : Data} {C : Ctor} (facts : DataFacts d D) (frozen : D.frozen = true) (hC : D.ctors[c]? = some C)
    {ps fs T B a x : Term} (hT : ps.applyType C.ty = some T) (h : PartAt T fs B a) {σ : Nat → Term} {P : Meaning} (hP : Means ((dataType d ps).subst σ) P)
    (e : P (x.subst σ) ((app (atom (.ctor d c C.cells)) (append ps fs)).subst σ)) :
    ∃ Q k n, Means (B.subst σ) Q ∧ Q.sized k (a.subst σ) (a.subst σ) ∧ P.sized n (x.subst σ) (x.subst σ) ∧ k < n := by
  have cf := facts.ctors c C hC
  obtain ⟨hps, ht, same⟩ := cf.fields hT
  have good := hP.graded
  obtain ⟨n, e⟩ := e
  have ex := good.left e
  have er := good.right e
  obtain ⟨l, R, _, hR, mem⟩ := data_value facts.declared (hps.subst σ) hP
  obtain ⟨c', C', qs, _, gs, _, m, rfl, hC', h1, _, h3, _, ha, _, hr⟩ := (mem _ _ _).mp er
  have split : ((append ps fs).subst σ) = append (ps.subst σ) (fs.subst σ) := append_subst hps
  have ha : Join (app (atom (.ctor d c C.cells)) ((append ps fs).subst σ)) _ := ha
  rw [split] at ha
  obtain ⟨_, rfl, args⟩ := ctor_join ha
  rw [hC] at hC'
  cases hC'
  obtain ⟨_, args⟩ := append_join (hps.subst σ) h1 h3.symm args
  have hR := hR c C hC
  rw [same, mark_frozen (ht.subst σ) ((frozen_cells frozen hC).drop _)] at hR
  obtain ⟨Q, k, hQ, hq, hk⟩ := partAt_size h hR (((hR.exact (univ_good _)).2.1 hr ((hR.exact (univ_good _)).1 hr)).2) args
  exact ⟨Q, k, _, ⟨l, hQ⟩, hq, ex, by omega⟩

/-- A list of fields is as long as its type says. -/
theorem fields_length {T : Term} (ht : Telescope T) : ∀ {l : Nat} {σ : Nat → Term} {R : Meaning} {fs gs : Term}, At l (T.subst σ) (.fields R) → R fs gs →
    ∀ k x, fs.nthArg k = some x → k < T.pis := by
  induction ht with
  | ret ε B r =>
    intro l σ R fs gs hR h k x hx
    rw [Interp.fieldsEnd_inv (ε := ε) (B := B.subst σ) (r := r.subst σ) hR] at h
    rw [h.choose_spec.2.1] at hx
    cases k <;> cases hx
  | @pi π A T _ ih =>
    intro l σ R fs gs hR h k x hx
    obtain ⟨P, F, hP, _, _, _, hT, rfl⟩ := Interp.fieldsPi_inv (A := A.subst σ) hR
    obtain ⟨a, b, m, m', R', rfl, rfl, hab, hR', h⟩ := consRel_iff.mp h
    cases k with
    | zero => exact Nat.succ_pos _
    | succ k =>
      have := hT a R' ((hP.good (univ_good _)).left hab) hR'
      rw [subst_cons] at this
      exact Nat.succ_lt_succ (ih this h k x hx)

/-- To show that two structs are equal, show that their fields are. -/
theorem DataFacts.extensional {d : Nat} {D : Data} {C : Ctor} (facts : DataFacts d D) (hC : D.ctors = [C]) (frozen : D.frozen = true) {ps T : Term}
    (hT : ps.applyType C.ty = some T) {σ : Nat → Term} {P : Meaning} (hP : Means ((dataType d ps).subst σ) P) {a b : Term} (ha : P a a) (hb : P b b)
    (h : ∀ l R, At l (T.subst σ) (.fields R) → ∀ fs gs, R fs fs → R gs gs → Has a ps.argCount fs → Has b ps.argCount gs → R fs gs) : P a b := by
  have h0 : D.ctors[0]? = some C := by rw [hC]; rfl
  have cf := facts.ctors 0 C h0
  obtain ⟨hps, ht, same⟩ := cf.fields hT
  obtain ⟨l, R, _, hR, mem⟩ := data_value facts.declared (hps.subst σ) hP
  have hR := hR 0 C h0
  rw [same, mark_frozen (ht.subst σ) ((frozen_cells frozen h0).drop _)] at hR
  have good := hR.exact (univ_good _)
  have pis : C.ty.pis = ps.argCount + T.pis := by
    obtain ⟨happ, rfl⟩ := applyType_eq (τ := var) cf.telescope (by rw [cf.closed.subst_eq]; exact hT)
    rw [happ.pis, pis_subst (cf.telescope.peel _)]
  have parts {x : Term} (hx : P x x) : ∃ qs fs, IsArgs qs ∧ qs.argCount = ps.argCount ∧ Join x (app (atom (.ctor d 0 C.cells)) (append qs fs)) ∧ (R 0) fs fs ∧
      Has x ps.argCount fs := by
    obtain ⟨n, hx⟩ := hx
    obtain ⟨c, C', qs, _, fs, _, m, _, hC', h1, _, h3, _, hx, _, hr⟩ := (mem _ _ _).mp hx
    obtain ⟨rfl, rfl⟩ := only_ctor hC hC'
    rw [argCount_subst hps] at h3
    have hr := (good.2.1 hr (good.1 hr)).2
    refine ⟨qs, fs, h1, h3, hx, ⟨_, hr⟩, fun k y hy => ?_⟩
    have hk := fields_length ht hR ⟨_, hr⟩ k y hy
    rw [← h3]
    refine read_field h1 hx hy ?_
    have inside : qs.argCount + k < C'.cells.length := by rw [cf.length, pis, h3]; omega
    rw [List.getElem?_eq_getElem inside]
    exact congrArg some (frozen_cells frozen h0 _ _ (List.getElem?_eq_getElem inside))
  obtain ⟨qs, fs, h1, h2, h3, h4, h5⟩ := parts ha
  obtain ⟨qs', gs, h1', h2', h3', h4', h5'⟩ := parts hb
  obtain ⟨m, hm⟩ := h l (R 0) hR fs gs h4 h4' h5 h5'
  exact ⟨m + 1, (mem _ _ _).mpr ⟨0, C, qs, qs', fs, gs, m, rfl, h0, h1, h1', by rw [argCount_subst hps, h2], by rw [argCount_subst hps, h2'], h3, h3', hm⟩⟩

/-- The test for a data type gives equal results for equal values. -/
theorem isData_rel (d : Nat) : ∃ P, Means (pi .many (base .any) (ret .total (base .bool))) P ∧ P (atom (.isData d)) (atom (.isData d)) := by
  have tele : SameTele (.type 0) (pi .many (base .any) (ret .total (base .bool))) (pi .many (base .any) (ret .total (base .bool))) :=
    samePi (l := 0) (s := .type 0) (.base .any) (.base .any) ⟨_, rfl, rfl⟩ (.base _ _) fun _ _ _ => sameRet .total (.base .bool) (.base .bool) (.base _ _)
  obtain ⟨_, _, R, hR, _⟩ := tele
  refine ⟨_, ⟨_, .function (b := false) (n := 1) rfl hR⟩, flat_iff.mpr ⟨fun _ => ⟨⟨_, .refl _, rfl⟩, ⟨_, .refl _, rfl⟩⟩, ?_⟩⟩
  refine Calls.pi_intro ⟨_, hR⟩ fun P hP a b hab R h => ?_
  obtain ⟨v, w, s, h1, h2, h3, h4⟩ : Alike a b := (base_inv (b := .any) hP).mp hab
  obtain ⟨Q, hQ, rfl⟩ := Calls.retTotal (B := base .bool) h
  have run {a v : Term} (h : Steps a v) (hs : v.shape = some s) : Steps (app (atom (.isData d)) (arg .many a done)) (lit (.bool (s.isData d))) :=
    (Steps.node (g := .app .total) (.refl (atom (.isData d))) (steps_args h (.refl done))).trans (.one (.isData hs))
  exact (base_inv (b := .bool) hQ).mpr ⟨_, rfl, run h1 h3, run h2 h4⟩

/-! ### `match` -/

theorem EndsIn.telescope {d n k : Nat} {T : Term} (h : EndsIn d n k T) : Telescope T := by
  induction h with
  | done => exact .ret _ _ _
  | pi _ ih => exact .pi ih

section
variable {d : Nat} {k : Atom} {PB : Meaning}

/-- An arm, called with the fields of a value and a proof. `w` is the value if the arm learns what it is, and `as` are the arguments of the constructor
so far. -/
theorem arm_calls {n i : Nat} {T : Term} (h : EndsIn d n i T) : ∀ {l : Nat} {σ : Nat → Term} {R : Meaning} {w : Option Term} {B as fs gs : Term} {R' : CallRel} {q q' : Term → Term},
    IsArgs as → At l (T.subst σ) (.fields R) → R fs gs → Means B PB → Calls (armType .total (T.subst σ) w B (app (atom k) as)) R' → R' q q' →
    (∀ v, w = some v → ∃ P, Means (dataType d ((ownParams n i).subst σ)) P ∧ P v (app (atom k) (append as fs))) →
    PB (q (snoc .erased (proof (atom .refl)) fs)) (q' (snoc .erased (proof (atom .refl)) gs)) := by
  induction h with
  | @done i ε =>
    intro l σ R w B as fs gs R' q q' hs hR hfs hB hR' hq hw
    rw [Interp.fieldsEnd_inv (ε := ε) (B := (dataType d (ownParams n i)).subst σ) hR] at hfs
    obtain ⟨_, _, rfl, rfl⟩ := hfs
    rw [append_done hs] at hw
    have proof_type : ∃ D x y Q, Calls (pi .erased (eq D x y) (ret .total (B.shift 1))) R' ∧ Means D Q ∧ Q x y := by
      cases w with
      | none => exact ⟨_, _, _, _, hR', .base .bool, flat_iff.mpr ⟨.bool true, rfl, .refl _, .refl _⟩⟩
      | some v => obtain ⟨P, hP, hw⟩ := hw v rfl; exact ⟨_, _, _, P, hR', hP, hw⟩
    obtain ⟨_, _, _, Q0, hR', hQ0, hw⟩ := proof_type
    obtain ⟨E, hE, exist, _, elim⟩ := hR'.pi
    obtain ⟨Q, hQ, e⟩ := hE.eq_inv
    cases hQ.unique hQ0
    have proved : E (proof (atom .refl)) (proof (atom .refl)) := e.mpr hw
    obtain ⟨R2, hR2⟩ := exist _ proved
    have := elim _ _ hq _ _ R2 proved hR2
    have hR2 : Calls (ret .total ((B.shift 1).inst _)) R2 := hR2
    rw [shift_inst] at hR2
    obtain ⟨Q', hQ', rfl⟩ := hR2.retTotal
    cases hQ'.unique hB
    exact this
  | @pi i π A T ht ih =>
    intro l σ R w B as fs gs R' q q' hs hR hfs hB hR' hq hw
    obtain ⟨PA, F, hPA, _, _, _, hT, rfl⟩ := Interp.fieldsPi_inv (A := A.subst σ) hR
    obtain ⟨a, b, m, m', Ra, rfl, rfl, hab, hRa, hr⟩ := consRel_iff.mp hfs
    have ha := (hPA.good (univ_good _)).left hab
    have hRa := hT a Ra ha hRa
    rw [subst_cons] at hRa
    have hR' : Calls (Term.pi π (A.subst σ) (armType .total (T.subst (liftSubst σ)) (w.map (·.shift 1)) (B.shift 1) (addField π (app (atom k) as)))) R' := hR'
    obtain ⟨Q, hQ, exist, _, elim⟩ := hR'.pi
    cases Means.unique ⟨_, hPA⟩ hQ
    obtain ⟨R2, hR2⟩ := exist a ha
    have hq := elim _ _ hq a b R2 hab hR2
    rw [armType_inst ht.telescope .total w B as k π σ a hs] at hR2
    exact ih (q := fun as => q (arg π a as)) (q' := fun as => q' (arg π b as)) (hs.snoc π a) hRa hr hB hR2 hq
      (by rw [ownParams_shift, append_snoc hs]; exact hw)
end

/-- A data type that has a meaning is equal to one with a proper list of parameters. -/
theorem Means.data_args {d : Nat} {ps : Term} {P : Meaning} : Means (dataType d ps) P → ∃ qs, IsArgs qs ∧ Join (dataType d ps) (dataType d qs) := by
  rintro ⟨l, h⟩
  generalize hA : dataType d ps = E at h
  generalize hS : Sense.type P = S at h
  induction h generalizing ps with
  | step s _ ih =>
    subst hA
    cases s with
    | node hf hs =>
      cases hf
      obtain ⟨qs, hq, j⟩ := ih rfl hS
      exact ⟨qs, hq, (Join.one (.node (.refl _) hs)).trans j⟩
  | data _ hp => cases hA; exact ⟨_, hp, .refl _⟩
  | function h => subst hA; cases h
  | fieldsEnd | fieldsPi | fieldsCell => cases hS
  | _ => cases hA

theorem ownParams_apply {ps T : Term} (h : Applies ps T) : ∀ σ : Nat → Term, (ownParams ps.argCount 0).subst (argsSubst ps σ) = ps := by
  induction h with
  | done => exact fun _ => rfl
  | @arg a rest π A T h ih =>
    intro σ
    show arg .erased (argsSubst rest (cons a σ) (0 + rest.argCount)) ((ownParams rest.argCount 0).subst (argsSubst rest (cons a σ))) = _
    rw [ih, argsSubst_outer h.isArgs]
    rfl

/-- Equal values take the same arm, with equal fields. -/
theorem DataFacts.arms {d : Nat} {D : Data} (facts : DataFacts d D) (frozen : D.frozen = true) {ps v arms B : Term} {σ τ : Nat → Term} {P PB : Meaning}
    (hP : Means ((dataType d ps).subst σ) P) (hv : P (v.subst σ) (v.subst τ)) (hB : Means (B.subst σ) PB)
    (hs : ∀ (i : Nat) (C : Ctor), D.ctors[i]? = some C → ∃ T arm s, ps.applyType C.ty = some T ∧ arms.nthCase i = some arm ∧
        SameTele s ((armType .total T (some v) B (app (atom (.ctor d i C.cells)) ps)).subst σ) ((armType .total T (some v) B (app (atom (.ctor d i C.cells)) ps)).subst τ) ∧
        ∀ R, Both ((armType .total T (some v) B (app (atom (.ctor d i C.cells)) ps)).subst σ) ((armType .total T (some v) B (app (atom (.ctor d i C.cells)) ps)).subst τ) R →
          R (fun as => app (arm.subst σ) as) (fun as => app (arm.subst τ) as)) :
    PB ((mat ps.argCount v arms).subst σ) ((mat ps.argCount v arms).subst τ) := by
  -- The value has a constructor, and its arm shows that the parameters are a proper list.
  have args : ∃ C ∈ D.ctors, ∃ T, ps.applyType C.ty = some T := by
    obtain ⟨qs, hq, j⟩ := Means.data_args hP
    obtain ⟨_, _, _, _, mem⟩ := data_value facts.declared hq (hP.join j)
    obtain ⟨k, hk⟩ := hv
    obtain ⟨c, C, _, _, _, _, _, _, hC, _⟩ := (mem _ _ _).mp hk
    obtain ⟨T, _, _, hT, _⟩ := hs c C hC
    exact ⟨C, List.mem_of_getElem? hC, T, hT⟩
  obtain ⟨C0, hC0, T0, hT0⟩ := args
  obtain ⟨c0, hc0⟩ := List.getElem?_of_mem hC0
  obtain ⟨hps, _, _⟩ := (facts.ctors c0 C0 hc0).fields hT0
  clear hC0 hT0 hc0
  obtain ⟨l, R, count, hR, mem⟩ := data_value facts.declared (hps.subst σ) hP
  rw [argCount_subst hps] at count
  obtain ⟨k, hk⟩ := hv
  obtain ⟨c, C, qs, qs', fs, gs, m, _, hC, h1, h2, h3, h4, ha, hb, hr⟩ := (mem _ _ _).mp hk
  rw [argCount_subst hps] at h3 h4
  obtain ⟨T, arm, s, hT, harm, same, run⟩ := hs c C hC
  have cf := facts.ctors c C hC
  obtain ⟨_, ht, fields⟩ := cf.fields hT
  have hR := hR c C hC
  rw [fields, mark_frozen (ht.subst σ) ((frozen_cells frozen hC).drop _)] at hR
  obtain ⟨_, _, R', hR', _, both, _⟩ := same
  have hr' := (hR.exact (univ_good _))
  have hfs := fields_args (cells := []) ht (by rw [mark_nil]; exact hR) _ _ hr
  have hgs := fields_args (cells := []) ht (by rw [mark_nil]; exact hR) _ _ (hr'.1 hr)
  have left := (Join.node (g := .mat ps.argCount) ha (.refl (arms.subst σ))).trans
    (.one (.caseOf (n := ps.argCount) (append_isArgs h1 hfs) (nthCase_subst σ harm) (.refl _) (.refl _)))
  have right := (Join.node (g := .mat ps.argCount) hb (.refl (arms.subst τ))).trans
    (.one (.caseOf (n := ps.argCount) (append_isArgs h2 hgs) (nthCase_subst τ harm) (.refl _) (.refl _)))
  have e1 : (append qs fs).dropArgs ps.argCount = fs := by rw [← h3]; exact append_drop h1 fs
  have e2 : (append qs' gs).dropArgs ps.argCount = gs := by rw [← h4]; exact append_drop h2 gs
  rw [e1] at left
  rw [e2] at right
  refine hB.good.join ?_ left.symm right.symm
  -- The type of the fields, seen from the declaration.
  obtain ⟨happ, rfl⟩ := applyType_eq (τ := var) cf.telescope (by rw [cf.closed.subst_eq]; exact hT)
  have ends := cf.ends
  rw [count] at ends
  rw [subst_subst] at hR
  have calls := run R' both
  have hR' : Calls _ R' := ⟨_, hR'⟩
  rw [armType_subst ht _ _ _ _ _ _ hps, subst_subst] at hR'
  have hw : P (v.subst σ) (app (atom (.ctor d c C.cells)) (append (ps.subst σ) fs)) :=
    ⟨m + 1, (mem _ _ _).mpr ⟨c, C, qs, ps.subst σ, fs, fs, m, rfl, hC, h1, hps.subst σ, by rw [argCount_subst hps]; exact h3, by rw [argCount_subst hps], ha, .refl _, (hr'.2.1 hr (hr'.1 hr)).2⟩⟩
  refine arm_calls ends (hps.subst σ) hR ⟨_, hr⟩ hB hR' calls fun v' e => ⟨P, ?_, by cases e; exact hw⟩
  have own := congrArg (·.subst σ) (ownParams_apply happ var)
  simp only [subst_subst] at own
  rw [own]
  exact hP

end Typekernel.Core
