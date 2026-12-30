import Typekernel.Live.Data

/-!
# Running programs with typed equality: programs that use data

The steps of `match`, of a field, of the test `S?`, and what a value of type `Any` tells once it passed that test. This is `RunData.lean` again.
-/

namespace Typekernel.Core.Live

set_option linter.unusedSectionVars false

variable [Decls]

open Term Stage
open Typekernel.Interp (IsTele)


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
theorem read_slot {s : Stage} (hg : s.Genuine) {heap : List Value} (hh : s.Fine heap) {m : Nat} {A B : Term} (hw : s.world[m]? = some (.box B))
    (j : Same A B) {P : Meaning} (hP : Means A P) : ∃ v, heap[m]? = some v ∧ ∃ x, P x ∧ s.Later fun u => P.real u x v := by
  obtain ⟨v, hv, content⟩ := hg.read hh hw
  obtain ⟨P', x, hP', hx, later⟩ := content.resolve_left id
  cases hP.unique (hP'.same j.symm)
  exact ⟨v, hv, x, hx, later⟩

/-- The current contents of the parts are right for the declared types. -/
theorem read_cells {T : Term} (h : Telescope T) : ∀ {cells : List Bool} {σ : Nat → Term} {l l' : Nat} {R Ru : FieldMeaning} {s : Stage}
    {heap : List Value} {fs : Term} {parts : List Value}, CellsExist T cells → s.Genuine → s.Fine heap → 0 < s.steps → At l (markCells cells (T.subst σ)) (.fields R) →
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
    obtain ⟨Pu, Fu, hPu, hFu, hTu, rfl⟩ := Shown.fieldsPi_inv (π := π) (A := A.subst σ) (T := T.subst (liftSubst σ)) hRu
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
      obtain ⟨P, Rm, hP, hT, rfl⟩ := Shown.fieldsCell_inv (A := A.subst σ) hR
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
theorem plain_field_value {d : Nat} {D : Data} {ps : Term} {P : Meaning} (facts : DataFacts d D) {σ : Nat → Term} {i : Nat} {C : Ctor}
    {T A : Term} {π : Count} (hC : D.ctors = [C]) (hT : ps.applyType C.ty = some T) (hA : PlainFieldType ps.argCount T i π A)
    (hP : Means (dataType d (ps.subst σ)) P) :
    ps.argCount ≤ i ∧ ∀ s : Stage, s.Genuine → ∀ w, P.Prog s w → ∃ parts, w = .data d 0 (List.replicate ps.argCount .hole ++ parts) ∧
      (0 < s.steps →
        (C.cells[i]? ≠ some true ∧ ∃ x Q, parts[i - ps.argCount]? = some x ∧ Means (A.subst σ) Q ∧ (π ≠ .erased → s.Later fun u => Q.Prog u x)) ∨
        (C.cells[i]? = some true ∧ ∃ m B, parts[i - ps.argCount]? = some (.cell m) ∧ s.world[m]? = some (.box B) ∧ Same (A.subst σ) B)) := by
  have cf := facts.ctors 0 C (by rw [hC]; rfl)
  obtain ⟨hps, ht, same⟩ := cf.fields hT
  obtain ⟨l, hP⟩ := hP
  obtain ⟨D', R, hD', _, hR, _, reals⟩ := data_parts (hps.subst σ) hP
  rw [facts.declared] at hD'
  cases hD'
  have hR := hR 0 C (by rw [hC]; rfl)
  rw [same σ] at hR
  obtain ⟨hle, typed⟩ := plainFieldType_holds hA ht
  refine ⟨hle, ?_⟩
  rintro s hs w ⟨b, _, hv⟩
  obtain ⟨c, C', _, rs, fs, parts, hc, h, _, _, _, hr, hw, later⟩ := (reals s hs _ _).mp hv
  obtain ⟨rfl, rfl⟩ := only_ctor hC hc
  rw [argCount_subst hps] at hw
  refine ⟨parts, hw, fun hpos => ?_⟩
  have index : (C'.cells.drop ps.argCount)[i - ps.argCount]? = C'.cells[i]? := by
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

/-- An immutable field of a total value stands for the term that reads it. -/
theorem field_value {d : Nat} {D : Data} {ps v : Term} {P : Meaning} (facts : DataFacts d D) {σ : Nat → Term} {i : Nat} {C : Ctor} {T A : Term} {π : Count}
    (hC : D.ctors = [C]) (hT : ps.applyType C.ty = some T) (hA : FieldType v ps.argCount T i π A) (cell : C.cells[i]? = some false)
    (hP : Means (dataType d (ps.subst σ)) P) (hv : P (v.subst σ)) :
    ∃ Q, Means (A.subst σ) Q ∧ ps.argCount ≤ i ∧
      ∀ s : Stage, s.Genuine → ∀ w, P.real s (v.subst σ) w → ∃ parts, w = .data d 0 (List.replicate ps.argCount .hole ++ parts) ∧
        s.Later fun u => ∃ x, parts[i - ps.argCount]? = some x ∧ ((π = .erased ∧ x = .hole) ∨ (π ≠ .erased ∧ Q.real u (field i (v.subst σ)) x)) := by
  have cf := facts.ctors 0 C (by rw [hC]; rfl)
  obtain ⟨hps, ht, same⟩ := cf.fields hT
  obtain ⟨l, hP⟩ := hP
  obtain ⟨D', R, hD', _, hR, mem, reals⟩ := data_parts (hps.subst σ) hP
  rw [facts.declared] at hD'
  cases hD'
  have hR := hR 0 C (by rw [hC]; rfl)
  rw [same σ] at hR
  obtain ⟨hle, typed⟩ := fieldType_holds hA ht
  have here : (C.cells.drop ps.argCount)[i - ps.argCount]? ≠ some true := by
    rw [List.getElem?_drop, show ps.argCount + (i - ps.argCount) = i by omega, cell]
    simp
  have core (rs fs : Term) (h : Steps (v.subst σ) (app (atom (.ctor d 0 C.cells)) (append rs fs))) (hrs : IsArgs rs) (count : rs.argCount = (ps.subst σ).argCount)
      (hr : (R 0) fs) : ∃ Q, At l (A.subst σ) (.type Q) ∧ Holding (R 0) fs (i - ps.argCount) π Q ∧
        ∀ a, fs.nthArg (i - ps.argCount) = some a → Join (field i (v.subst σ)) a := by
    rw [argCount_subst hps] at count
    have read (j : Nat) (a : Term) (hj : ps.argCount + j ≤ i) (hc : (C.cells.drop ps.argCount)[j]? ≠ some true) (ha : fs.nthArg j = some a) :
        Steps (field (ps.argCount + j) (v.subst σ)) a := by
      have hcell : C.cells[ps.argCount + j]? = some false := by
        have hi := (List.getElem?_eq_some_iff.mp cell).1
        have : C.cells[ps.argCount + j]? = some (C.cells[ps.argCount + j]'(by omega)) := List.getElem?_eq_getElem _
        rw [List.getElem?_drop, this] at hc
        rw [this]
        cases h : C.cells[ps.argCount + j]'(by omega) with
        | true => rw [h] at hc; exact absurd rfl hc
        | false => rfl
      have hn := append_nth hrs fs j
      rw [count, ha] at hn
      exact (Steps.node h (.refl done)).trans (.one (.field hn hcell (.refl _)))
    obtain ⟨Q, hQ, holds⟩ := typed hR hr here fun j a hj hc ha => read j a (by omega) hc ha
    refine ⟨Q, hQ, holds, fun a ha => ⟨a, ?_, .refl _⟩⟩
    have := read (i - ps.argCount) a (by omega) here ha
    rwa [show ps.argCount + (i - ps.argCount) = i by omega] at this
  obtain ⟨c, C', _, rs, fs, hc, h, hrs, count, rfl, hr⟩ := (mem _).mp hv
  obtain ⟨rfl, rfl⟩ := only_ctor hC hc
  obtain ⟨Q, hQ, _, _⟩ := core _ _ h hrs count hr
  refine ⟨Q, ⟨l, hQ⟩, hle, fun s hs w hv => ?_⟩
  obtain ⟨c, C', _, rs', fs', parts, hc, h', hrs', count', rfl, hr', hw, later⟩ := (reals s hs _ _).mp hv
  obtain ⟨rfl, rfl⟩ := only_ctor hC hc
  obtain ⟨Q', hQ', ⟨a, ha, _, real⟩, j⟩ := core _ _ h' hrs' count' hr'
  cases Means.unique ⟨l, hQ⟩ ⟨l, hQ'⟩
  rw [argCount_subst hps] at hw
  refine ⟨parts, hw, fun u hu => ?_⟩
  obtain ⟨x, hx, hv⟩ := real _ parts (later u hu)
  exact ⟨x, hx, hv.imp id fun hv => ⟨hv.1, (Means.good ⟨l, hQ⟩).2.1 _ _ _ _ hv.2 (j a ha).symm⟩⟩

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
theorem run_match {d : Nat} {D : Data} {ps : Term} {P PB : Meaning} (facts : DataFacts d D) {σ : Nat → Term} {ρ : List Value}
    {arms B : Term} {ε : Mode} {w : Option Term} {u : Stage} {b : Term} {x : Value}
    (hP : Means (dataType d (ps.subst σ)) P) (hB : Means (B.subst σ) PB) (hu : u.Genuine) (hx : P.real u b x)
    (works : ∀ (i : Nat) (C : Ctor), D.ctors[i]? = some C → ∃ T arm, ps.applyType C.ty = some T ∧ arms.nthCase i = some arm ∧
      arms.erase.nthCase i = some arm.erase ∧ ∃ R, Calls ((armType ε T w B (app (atom (.ctor d i C.cells)) ps)).subst σ) R ∧
        R.real u (fun as => app (arm.subst σ) as) (entered ρ arm.erase) ∧
        (ε = .total → ∃ R0, Core.Calls ((armType ε T w B (app (atom (.ctor d i C.cells)) ps)).subst σ) R0 ∧
          R0 (fun as => app (arm.subst σ) as) fun as => app (arm.subst σ) as))
    (learns : ∀ v, w = some v → D.frozen = true ∧ b = v.subst σ ∧ P b)
    {Q : Stage → Value → Prop} {frames : List Frame} (hf : Accepts u frames Q)
    (result : ∀ (i : Nat) (C : Ctor) (arm rs fs : Term), arms.nthCase i = some arm → IsArgs rs → rs.argCount = ps.argCount → IsArgs fs →
      (D.frozen = true → Steps b (app (atom (.ctor d i C.cells)) (append rs fs))) →
      (ε = .total → PB (app (arm.subst σ) (snoc .erased (proof (atom .refl)) fs))) →
      ∀ t v, Out ε PB (app (arm.subst σ) (snoc .erased (proof (atom .refl)) fs)) t v → Q t v)
    (c : Control) {heap : List Value} (hh : u.Fine heap) :
    OutSafe u.steps (State.resume ⟨c, frames, heap⟩ x (.cases ps.argCount ρ arms.erase)) := by
  rcases Nat.eq_zero_or_pos u.steps with hs | hs
  · rw [hs]; trivial
  -- The parameters are a proper list, since the value has a constructor.
  have hps : IsArgs ps := by
    obtain ⟨_, hP0⟩ := hP.known
    obtain ⟨qs, hq, j⟩ := Core.Means.data_args hP0
    obtain ⟨l, hP⟩ := hP.join j
    obtain ⟨D', _, hD', _, _, _, reals⟩ := data_parts hq hP
    rw [facts.declared] at hD'
    cases hD'
    obtain ⟨i, C, _, _, _, _, hC, _⟩ := (reals u hu _ _).mp hx
    obtain ⟨T, _, hT, _⟩ := works i C hC
    exact ((facts.ctors i C hC).fields hT).1
  obtain ⟨P0, hP0⟩ := hP.known
  obtain ⟨l0, hP⟩ := hP
  obtain ⟨D', R, hD', count, hR, mem, reals⟩ := data_parts (hps.subst σ) hP
  rw [facts.declared] at hD'
  cases hD'
  rw [argCount_subst hps] at count
  obtain ⟨i, C, _, rs, fs, parts, hC, h, hrs, hn, rfl, hr, rfl, later⟩ := (reals u hu _ _).mp hx
  obtain ⟨T, arm, hT, harm, herase, R', hR', hrun, total⟩ := works i C hC
  have cf := facts.ctors i C hC
  obtain ⟨_, ht, same, exist⟩ := fields_of_apply (n := 0) cf.closed cf.telescope (by rwa [shift_zero])
  have hR := hR i C hC
  rw [← same σ] at hR
  have step : State.resume ⟨c, frames, heap⟩ (.data d i (List.replicate (ps.subst σ).argCount .hole ++ parts)) (.cases ps.argCount ρ arms.erase) =
      State.call ⟨c, frames, heap⟩ false (.closure ρ arm.erase) (State.contents heap parts ++ [.hole]) := by
    simp only [State.resume, herase]
    rw [argCount_subst hps, List.drop_left' (by simp)]
  rw [step]
  obtain ⟨Ru, hRu⟩ := unmarked ht hR
  obtain ⟨fs', hr', later', frozen⟩ := read_cells ht (exist cf.cells) hu hh hs hR hRu hr later
  have hfs' : IsArgs fs' := fields_isArgs (cells := []) ht (by rw [mark_nil]; exact hRu) fs' hr'
  have unchanged (h : D.frozen = true) : fs' = fs := frozen ((frozen_cells h hC).drop _)
  rw [argCount_subst hps] at hn
  -- The type of the fields, seen from the declaration.
  obtain ⟨happ, rfl⟩ := applyType_eq (τ := var) cf.telescope (by rw [cf.closed.subst_eq]; exact hT)
  have ends := cf.ends
  rw [count] at ends
  have own := congrArg (·.subst σ) (ownParams_apply happ var)
  simp only [subst_subst] at own
  rw [armType_subst ht _ _ _ _ _ _ hps, subst_subst] at hR' total
  rw [subst_subst] at hRu
  have learned : ∀ v, w.map (·.subst σ) = some v → ∃ P, Core.Means (dataType d ((ownParams ps.argCount 0).subst fun i => (argsSubst ps var i).subst σ)) P ∧
      P v (app (atom (.ctor d i C.cells)) (append (ps.subst σ) fs')) := by
    intro v hv
    obtain ⟨v, rfl, rfl⟩ := Option.map_eq_some_iff.mp hv
    obtain ⟨hD, rfl, hb⟩ := learns v rfl
    rw [unchanged hD, own]
    refine ⟨P0, hP0, ?_⟩
    -- The value and the constructor with these fields have the same size.
    obtain ⟨l1, R1, _, hR1, mem1⟩ := data_value facts.declared (hps.subst σ) hP0
    have hR1 := hR1 i C hC
    have hfs : (R1 i) fs fs := by
      have h1 := Core.At.mono (Nat.le_max_left l1 l0) hR1
      have h2 := (‹∀ (c : Nat) (C : Ctor), D.ctors[c]? = some C → At l0 (C.fieldsFor (ps.subst σ)) (.fields (R c))› i C hC).mono (Nat.le_max_right l1 l0)
      exact (h2.agree h1 fs).mp hr
    obtain ⟨m, hfs⟩ := hfs
    exact ⟨m + 1, (mem1 _ _ _).mpr ⟨i, C, rs, ps.subst σ, fs, fs, m, rfl, hC, hrs, hps.subst σ, by rw [argCount_subst hps]; exact hn, rfl, ⟨_, h, .refl _⟩, .refl _, hfs⟩⟩
  have call := arm_real (ε := ε) (k := .ctor d i C.cells) ends (hps.subst σ) hB hRu hR' fs' hr' learned (fun as => app (arm.subst σ) as) u _ _ hrun later' hs frames ?_
  · exact entered_call call c heap false hh
  refine hf.weaken (result i C arm rs fs' harm hrs hn hfs' (fun h' => by rw [unchanged h']; exact h) fun hε => ?_)
  subst hε
  obtain ⟨R0, hR0, hq⟩ := total rfl
  obtain ⟨PB0, hB0⟩ := hB.known
  exact (hB.mem hB0 _).mpr (arm_member ends (hps.subst σ) hB0 hRu hR0 hq fs' hr' learned)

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
    {s : Stage} (hs : s.Genuine) {a : Term} {v : Value} (h : AnyReal s a v) (test : Join (app (atom (.isData d)) (arg .many a done)) yes)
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
  exact ⟨app (atom (.ctor d _ C.cells)) (append qs fs), (mem _).mpr ⟨_, C, _, qs, fs, hC, .refl _, hq, rfl, rfl, hr⟩,
    (reals s hs _ _).mpr ⟨_, C, _, qs, fs, _, hC, .refl _, hq, rfl, rfl, hr, rfl, later⟩⟩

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

end Typekernel.Core.Live
