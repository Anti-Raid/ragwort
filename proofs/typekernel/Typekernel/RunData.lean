import Typekernel.Primitives

/-!
# Running programs that use data

The steps of `match`, of a field, of the test `S?`, and what a value of type `Any` tells once it passed that test.
-/

namespace Typekernel

set_option linter.unusedSectionVars false

variable [Decls]

open Term Stage

/-! ## The parts of a value -/

theorem contents_get (heap : List Value) {x : Value} (hx : ∀ a, x ≠ .cell a) : ∀ {parts : List Value} {i : Nat}, parts[i]? = some x →
    (State.contents heap parts)[i]? = some x := by
  intro parts
  induction parts with
  | nil => intro i h; simp at h
  | cons v parts ih =>
    intro i h
    cases i with
    | zero =>
      cases h
      cases x with
      | cell a => exact absurd rfl (hx a)
      | _ => rfl
    | succ i =>
      have := ih (i := i) h
      cases v <;> exact this

theorem contents_holes (heap : List Value) (n : Nat) (parts : List Value) :
    State.contents heap (List.replicate n .hole ++ parts) = List.replicate n .hole ++ State.contents heap parts := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, List.cons_append, State.contents, ih]

theorem contents_plain (heap : List Value) {v : Value} (hv : ∀ a, v ≠ .cell a) (parts : List Value) :
    State.contents heap (v :: parts) = v :: State.contents heap parts := by
  cases v with
  | cell a => exact absurd rfl (hv a)
  | _ => rfl

theorem contents_cell {heap : List Value} {m : Nat} {v : Value} (hv : heap[m]? = some v) (parts : List Value) :
    State.contents heap (.cell m :: parts) = v :: State.contents heap parts := by
  simp only [State.contents, List.getD, hv, Option.getD_some]

theorem contents_get_cell {heap : List Value} {m : Nat} {v : Value} (hv : heap[m]? = some v) : ∀ {parts : List Value} {i : Nat},
    parts[i]? = some (.cell m) → (State.contents heap parts)[i]? = some v := by
  intro parts
  induction parts with
  | nil => intro i h; simp at h
  | cons x parts ih =>
    intro i h
    cases i with
    | zero => cases h; rw [contents_cell hv]; rfl
    | succ i => have := ih (i := i) h; cases x <;> exact this

/-- What the heap holds for a box or a mutable field. -/
theorem read_slot {s : Stage} (hg : s.Good) {heap : List Value} (hh : s.Fine heap) {m : Nat} {A B : Term} (hw : s.world[m]? = some (.box B))
    (j : Join A B) {P : Meaning} (hP : Means A P) : ∃ v, heap[m]? = some v ∧ ∃ x, P x ∧ s.Later fun u => P.real u x v := by
  obtain ⟨v, hv, content⟩ := hg.read hh hw
  obtain ⟨P', x, hP', hx, later⟩ := content.resolve_left id
  cases hP.unique (hP'.join j.symm)
  exact ⟨v, hv, x, hx, later⟩

/-- The current contents of the parts are right for the declared types. -/
theorem read_cells {T : Term} (h : Telescope T) : ∀ {cells : List Bool} {σ : Nat → Term} {l l' : Nat} {R Ru : FieldMeaning} {s : Stage}
    {heap : List Value} {fs : Term} {parts : List Value}, CellsExist T cells → s.Good → s.Fine heap → 0 < s.steps → At l (markCells cells (T.subst σ)) (.fields R) →
    At l' (T.subst σ) (.fields Ru) → R fs → s.Later (fun u => R.real u fs parts) →
    ∃ fs', Ru fs' ∧ s.Later (fun u => Ru.real u fs' (State.contents heap parts)) ∧ (Frozen cells → fs' = fs) := by
  induction h with
  | ret ε D r =>
    intro cells σ l l' R Ru s heap fs parts _ _ _ hs hR hRu _ later
    have hR : At l (markCells cells (node (.ret ε) (D.subst σ) (r.subst σ))) (.fields R) := hR
    have hRu : At l' (node (.ret ε) (D.subst σ) (r.subst σ)) (.fields Ru) := hRu
    rw [mark_ret] at hR
    cases hR.fieldsEnd_inv
    cases hRu.fieldsEnd_inv
    obtain ⟨rfl, rfl⟩ := later 0 hs
    exact ⟨done, rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
  | @pi π A T ht ih =>
    intro cells σ l l' R Ru s heap fs parts hc hg hh hs hR hRu hfs later
    obtain ⟨Pu, Fu, hPu, hFu, hTu, rfl⟩ := Interp.fieldsPi_inv (π := π) (A := A.subst σ) (T := T.subst (liftSubst σ)) hRu
    have plain {cells' : List Bool} (hR : At l (pi π (A.subst σ) (markCells cells' (T.subst (liftSubst σ)))) (.fields R))
        (hce : CellsExist T cells') (hc : Frozen cells → Frozen cells') :
        ∃ fs', FieldMeaning.cons π Pu Fu fs' ∧ s.Later (fun u => (FieldMeaning.cons π Pu Fu).real u fs' (State.contents heap parts)) ∧
          (Frozen cells → fs' = fs) := by
      obtain ⟨P, F, hP, hF, hT, rfl⟩ := hR.fieldsPi_inv
      cases Means.unique ⟨l, hP⟩ ⟨l', hPu⟩
      obtain ⟨a, rest, Ra, rfl, ha, hRa, hrest⟩ := hfs
      have hRa' := hT a Ra ha hRa
      obtain ⟨v, more, rfl, hv, hmore⟩ := cons_later (fun R hR => by cases (hT a R ha hR).unique hRa' trivial; rfl) hs later
      rw [mark_inst ht] at hRa'
      obtain ⟨Rx, hRx⟩ := hFu a ha
      have hRx' := hTu a Rx ha hRx
      rw [subst_cons] at hRx'
      obtain ⟨fs', hfs', later', same⟩ := ih hce hg hh hs hRa' hRx' hrest hmore
      have cell : ∀ m, v ≠ .cell m := by
        intro m
        rcases hv 0 hs with ⟨_, rfl⟩ | ⟨_, hv⟩
        · exact fun h => by cases h
        · exact (Means.agrees ⟨l, hP⟩ hv).not_cell m
      rw [contents_plain heap cell]
      exact ⟨arg π a fs', ⟨a, fs', Rx, rfl, ha, hRx, hfs'⟩, fun u hu => ⟨a, fs', Rx, v, _, rfl, ha, hRx, rfl, hv u hu, later' u hu⟩,
        fun h => by rw [same (hc h)]⟩
    match cells with
    | [] => exact plain (cells' := []) (by rw [mark_nil]; rw [mark_nil] at hR; exact hR) .done id
    | false :: cells => exact plain hR (by cases hc with | plain hc => exact hc) Frozen.tail
    | true :: cells =>
      cases hc with
      | cell hc =>
      obtain ⟨P, Rm, hP, hT, rfl⟩ := Interp.fieldsCell_inv (A := A.subst σ) hR
      cases Means.unique ⟨l, hP⟩ ⟨l', hPu⟩
      obtain ⟨a, rest, rfl, _, hrest⟩ := hfs
      obtain ⟨_, _, m, B, more, e, ha, hw, j, rfl, _⟩ := later 0 hs
      cases e
      obtain ⟨v, hv, x, hx, value⟩ := read_slot hg hh hw j ⟨l, hP⟩
      have hRm := hT x
      rw [mark_inst ht] at hRm
      obtain ⟨Rx, hRx⟩ := hFu x hx
      have hRx' := hTu x Rx hx hRx
      rw [subst_cons] at hRx'
      obtain ⟨fs', hfs', later', _⟩ := ih hc hg hh hs hRm hRx' hrest fun u hu => by
        obtain ⟨_, _, _, _, _, e, _, _, _, e', hr⟩ := later u hu
        cases e
        cases e'
        exact hr
      rw [contents_cell hv]
      exact ⟨arg .many x fs', ⟨x, fs', Rx, rfl, hx, hRx, hfs'⟩,
        fun u hu => ⟨x, fs', Rx, v, _, rfl, hx, hRx, rfl, .inr ⟨by decide, value u hu⟩, later' u hu⟩, fun h => by cases h 0 true rfl⟩

/-! ## Fields -/

theorem read_field {u : Stage} {frames : List Frame} {Q : Stage → Value → Prop} (hf : Accepts u frames Q) {heap : List Value} (hh : u.Fine heap)
    (c : Control) {d n i : Nat} {parts : List Value} (hn : n ≤ i)
    (h : 0 < u.steps → ∃ x, (State.contents heap parts)[i - n]? = some x ∧ x ≠ .hole ∧ u.Later fun t => Q t x) :
    OutSafe u.steps (State.resume ⟨c, frames, heap⟩ (.data d 0 (List.replicate n .hole ++ parts)) (.field i)) := by
  rcases Nat.eq_zero_or_pos u.steps with hs | hs
  · rw [hs]; trivial
  obtain ⟨x, hx, hole, later⟩ := h hs
  have get : (State.contents heap (List.replicate n .hole ++ parts))[i]? = some x := by
    rw [contents_holes, List.getElem?_append_right (by simpa using hn)]
    simpa using hx
  have : State.resume ⟨c, frames, heap⟩ (.data d 0 (List.replicate n .hole ++ parts)) (.field i) = State.give ⟨c, frames, heap⟩ x := by
    simp only [State.resume, get]
  rw [this]
  exact outSafe_next.mpr (hf.value hh later)

/-- What `field` and `setField` need to know about a value that need not be total. -/
theorem plain_field_value {d : Nat} {D : Data} {ps : Term} {P : Meaning} (facts : DataFacts d D) {σ : Nat → Term} {n i : Nat} {C : Ctor}
    {T A : Term} {π : Count} (hC : D.ctors = [C]) (hT : ps.applyType (C.ty.shift n) = some T) (hA : PlainFieldType ps.argCount T i π A)
    (hP : Means (dataType d (ps.subst σ)) P) :
    ps.argCount ≤ i ∧ ∀ s : Stage, s.Good → ∀ w, P.Prog s w → ∃ parts, w = .data d 0 (List.replicate ps.argCount .hole ++ parts) ∧
      (0 < s.steps →
        (C.cells[i]? ≠ some true ∧ ∃ x Q, parts[i - ps.argCount]? = some x ∧ Means (A.subst σ) Q ∧ (π ≠ .erased → s.Later fun u => Q.Prog u x)) ∨
        (C.cells[i]? = some true ∧ ∃ m B, parts[i - ps.argCount]? = some (.cell m) ∧ s.world[m]? = some (.box B) ∧ Join (A.subst σ) B)) := by
  have cf := facts.ctors 0 C (by rw [hC]; rfl)
  obtain ⟨hps, ht, same, _⟩ := fields_of_apply cf.closed cf.telescope hT
  obtain ⟨l, hP⟩ := hP
  obtain ⟨D', R, hD', _, hR, _, reals⟩ := data_parts (hps.subst σ) hP
  rw [facts.declared] at hD'
  cases hD'
  have hR := hR 0 C (by rw [hC]; rfl)
  rw [← same σ] at hR
  obtain ⟨hle, typed⟩ := plainFieldType_holds hA ht
  refine ⟨hle, ?_⟩
  rintro s hs w ⟨b, _, hv⟩
  obtain ⟨c, C', as, fs, parts, hc, h, hf, hr, hw, later⟩ := (reals s hs _ _).mp hv
  have : c = 0 := by
    rw [hC] at hc
    cases c with
    | zero => rfl
    | succ => simp at hc
  subst this
  rw [argCount_subst hps] at hw
  refine ⟨parts, hw, fun hpos => ?_⟩
  have index : (C.cells.drop ps.argCount)[i - ps.argCount]? = C.cells[i]? := by
    rw [List.getElem?_drop, show ps.argCount + (i - ps.argCount) = i by omega]
  rcases typed hR hr with ⟨hcell, Q, hQ, a, _, ha, real⟩ | ⟨hcell, holds⟩
  · rw [index] at hcell
    obtain ⟨x, hx, _⟩ := real _ parts (later 0 hpos)
    refine .inl ⟨hcell, x, Q, hx, ⟨l, hQ⟩, fun hπ u hu => ?_⟩
    obtain ⟨y, hy, hv⟩ := real _ parts (later u hu)
    rw [hx] at hy
    cases hy
    exact ⟨a, ha, (hv.resolve_left fun h => hπ h.1).2⟩
  · rw [index] at hcell
    obtain ⟨m, B, hm, hw, j⟩ := holds _ parts (later 0 hpos)
    exact .inr ⟨hcell, m, B, hm, hw, j⟩

/-! ## `match` -/

/-- Running the body of a function with these arguments. -/
def entered (ρ : List Value) (code : Term) : Comp := fun vs s frames =>
  ∃ env t, State.enter ρ code vs = some (env, t) ∧ ∀ heap, s.Fine heap → Safe s.steps ⟨.eval env t, frames, heap⟩

theorem entered_call {ρ : List Value} {code : Term} {vs : List Value} {s : Stage} {frames : List Frame} (h : entered ρ code vs s frames) :
    Meaning.callOf (.closure ρ code) vs s frames := by
  obtain ⟨env, t, he, h⟩ := h
  intro c heap checked hh
  simp only [State.call, he]
  exact outSafe_next.mpr (h heap hh)

/-- A `match` runs the arm of the constructor that made the value. -/
theorem run_match {d : Nat} {D : Data} {ps : Term} {P PB : Meaning} (facts : DataFacts d D) {σ : Nat → Term} {ρ : List Value} {n : Nat}
    {arms B : Term} {ε : Mode} {w : Option Term} {u : Stage} {b : Term} {x : Value}
    (hP : Means (dataType d (ps.subst σ)) P) (hB : Means (B.subst σ) PB) (hu : u.Good) (hx : P.real u b x)
    (works : ∀ (i : Nat) (C : Ctor), D.ctors[i]? = some C → ∃ T arm, ps.applyType (C.ty.shift n) = some T ∧ arms.nthCase i = some arm ∧
      arms.erase.nthCase i = some arm.erase ∧ ∀ R, Calls ((armType ε T w B (app (atom (.ctor d i C.cells)) ps)).subst σ) R →
        R (fun as => app (arm.subst σ) as) ∧ R.real u (fun as => app (arm.subst σ) as) (entered ρ arm.erase))
    (learns : (∀ made, Learns (w.map (·.subst σ)) made) ∨ (D.frozen = true ∧ ∀ made, Join b made → Learns (w.map (·.subst σ)) made))
    {Q : Stage → Value → Prop} {frames : List Frame} (hf : Accepts u frames Q)
    (result : ∀ (i : Nat) (C : Ctor) (arm as fs : Term), arms.nthCase i = some arm → IsArgs ps → IsArgs as → (D.frozen = true → as.dropArgs ps.argCount = fs) →
      Steps b (app (atom (.ctor d i C.cells)) as) → (ε = .total → PB (app (arm.subst σ) (snoc .erased (proof (atom .refl)) fs))) →
      ∀ t v, Out ε PB (app (arm.subst σ) (snoc .erased (proof (atom .refl)) fs)) t v → Q t v)
    (c : Control) {heap : List Value} (hh : u.Fine heap) :
    OutSafe u.steps (State.resume ⟨c, frames, heap⟩ x (.cases ps.argCount ρ arms.erase)) := by
  rcases Nat.eq_zero_or_pos u.steps with hs | hs
  · rw [hs]; trivial
  have hx' := hx
  obtain ⟨l0, hP0⟩ := hP
  -- The parameters are a proper list, since the value has a constructor.
  have ⟨i, C, hC⟩ := made_by' ⟨l0, hP0⟩ facts.declared hx
  obtain ⟨T, arm, hT, harm, herase, run⟩ := works i C hC
  obtain ⟨hps, _⟩ := fields_of_apply (facts.ctors i C hC).closed (facts.ctors i C hC).telescope hT
  obtain ⟨D', R, hD', _, hR, _, reals⟩ := data_parts (hps.subst σ) hP0
  rw [facts.declared] at hD'
  cases hD'
  obtain ⟨i, C, as, fs, parts, hC, h, split, hr, rfl, later⟩ := (reals u hu _ _).mp hx
  obtain ⟨T, arm, hT, harm, herase, run⟩ := works i C hC
  obtain ⟨_, ht, same, exist⟩ := fields_of_apply (facts.ctors i C hC).closed (facts.ctors i C hC).telescope hT
  have hR := hR i C hC
  rw [← same σ] at hR
  have hfs := fields_isArgs ht hR fs hr
  have step : State.resume ⟨c, frames, heap⟩ (.data d i (List.replicate (ps.subst σ).argCount .hole ++ parts)) (.cases ps.argCount ρ arms.erase) =
      State.call ⟨c, frames, heap⟩ false (.closure ρ arm.erase) (State.contents heap parts ++ [.hole]) := by
    simp only [State.resume, herase]
    rw [argCount_subst hps, List.drop_left' (by simp)]
  rw [step]
  rw [armType_subst ht _ _ _ _ _ _ hps] at run
  obtain ⟨Ru, hRu⟩ := unmarked ht hR
  obtain ⟨fs', hr', later', frozen⟩ := read_cells ht (exist (facts.ctors i C hC).cells) hu hh hs hR hRu hr later
  obtain ⟨l', hB⟩ := hB
  have hRu := At.mono (Nat.le_max_left l0 l') hRu
  have hB := At.mono (Nat.le_max_right l0 l') hB
  obtain ⟨R', hR'⟩ := arm_exists (ε := ε) (k := .ctor d i C.cells) (w := w.map (·.subst σ)) ht (hps.subst σ) hRu hB
  have same (h : D.frozen = true) : fs' = fs := frozen ((frozen_cells h hC).drop _)
  have learned : Learns (w.map (·.subst σ)) (app (atom (.ctor d i C.cells)) (append (ps.subst σ) fs')) := by
    rcases learns with learns | ⟨h, learns⟩
    · exact learns _
    · rw [same h]
      exact learns _ (Join.trans ⟨_, ‹Steps b _›, .refl _⟩ (Join.node (.refl _) split.join.symm))
  obtain ⟨mem, real⟩ := arm_calls (ε := ε) ht (hps.subst σ) hRu hB hR' fs' hr' learned fun as => app (arm.subst σ) as
  obtain ⟨hm, hrun⟩ := run R' ⟨_, hR'⟩
  have drop := split.drop
  rw [argCount_subst hps] at drop
  refine entered_call (real u _ _ hrun later' hs frames ?_) c heap false hh
  have accepts := hf.weaken (result i C arm as fs' harm hps (split.isArgs hfs) (fun h => by rw [same h]; exact drop) h (mem hm))
  cases ε <;> exact accepts

/-! ## The test `S?` -/

theorem isData_real (d : Nat) {R : CallMeaning} (h : Calls (pi .many (base .any) (ret .total (base .bool))) R) (s : Stage) :
    R.real s (fun as => app (atom (.isData d)) as) (Meaning.callOf (.isData d)) := by
  refine h.pi_intro_real fun P hP a ha R h t _ v hv => h.busy (fun vs => callOf_idle _ (v :: vs)) fun hs => ?_
  obtain ⟨w, s, hw, hs, hv⟩ := hP.agrees (hv.real (by decide) hs)
  have result : Steps (app (atom (.isData d)) (arg .many a done)) (lit (.bool (s.isData d))) :=
    (Steps.node (g := .app .total) (.refl (atom (.isData d))) (steps_args hw (.refl done))).trans (.one (.isData hs))
  refine ends_total (b := .bool) (vs := [v]) (by decide) h result ⟨_, result⟩ fun n s' checked give _ => ?_
  have : s'.call checked (.isData d) [v] = s'.give (.lit (.bool (s.isData d))) := by
    cases v <;> simp only [Value.shape, Option.some.injEq, reduceCtorEq] at hv <;> subst hv <;> rfl
  rw [this]
  exact give

/-- A value of type `Any` that passed the test has the right fields. -/
theorem any_data {d : Nat} {D : Data} {qs : Term} (facts : DataFacts d D) (hT : anyArgs D.ty D.covariant D.exact = some qs) (hq : IsArgs qs)
    {s : Stage} (hs : s.Good) {a : Term} {v : Value} (h : AnyReal s a v) (test : Join (app (atom (.isData d)) (arg .many a done)) yes)
    {P : Meaning} (hP : Means (dataType d qs) P) :
    P.Prog s v := by
  obtain ⟨⟨w, sh, hw, hsh, hv⟩, keeps, _⟩ := anyReal_iff.mp h
  have result : Steps (app (atom (.isData d)) (arg .many a done)) (lit (.bool (sh.isData d))) :=
    (Steps.node (g := .app .total) (.refl (atom (.isData d))) (steps_args hw (.refl done))).trans (.one (.isData hsh))
  have passed := bool_eq result test
  have : ∃ c parts, v = .data d c parts := by
    cases sh with
    | data e =>
      have : d = e := by simpa [Shape.isData] using passed
      subst this
      cases v <;> simp only [Value.shape, Option.some.injEq, reduceCtorEq, Shape.data.injEq] at hv
      subst hv
      exact ⟨_, _, rfl⟩
    | _ => cases passed
  obtain ⟨c, parts, rfl⟩ := this
  obtain ⟨l, hP⟩ := hP
  obtain ⟨c', C, R, fs, parts', hC, hR, hr, e, later⟩ := hs.claim.mp (keeps d c parts rfl s (le_refl s)) D qs facts.declared hT l P hP
  cases e
  obtain ⟨D', R', hD', _, hR', mem, reals⟩ := data_parts hq hP
  rw [facts.declared] at hD'
  cases hD'
  have same := hR.unique (hR' _ C hC) trivial
  injection same with same
  subst same
  exact ⟨app (atom (.ctor d _ C.cells)) (append qs fs), (mem _).mpr ⟨_, C, _, fs, hC, .refl _, .of_append hq fs, hr⟩,
    (reals s hs _ _).mpr ⟨_, C, _, fs, _, hC, .refl _, .of_append hq fs, hr, rfl, later⟩⟩

/-- Those arguments mention no variable. -/
theorem anyArgs_closed : ∀ {K : Term} {covariant exact : List Bool} {qs : Term}, anyArgs K covariant exact = some qs →
    IsArgs qs ∧ ∀ σ, qs.subst σ = qs := by
  intro K
  induction K with
  | var | atom => intro _ _ _ h; cases h
  | node g a b _ _ =>
    intro _ _ _ h
    cases g <;> first | cases h; exact ⟨.done, fun _ => rfl⟩ | cases h
  | bind g a b _ ih =>
    intro covariant exact qs h
    unfold anyArgs at h
    split at h
    · split at h
      · rename_i e _
        cases e
        obtain ⟨qs, hq, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨h1, h2⟩ := ih hq
        exact ⟨.arg h1, fun σ => congrArg (arg .erased (base .any)) (h2 σ)⟩
      · cases h
    · rename_i e; cases e
    · cases h

end Typekernel
