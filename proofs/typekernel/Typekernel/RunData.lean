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

theorem contents_same (heap : List Value) : ∀ {parts : List Value}, (∀ x ∈ parts, ∀ a, x ≠ .cell a) → State.contents heap parts = parts := by
  intro parts
  induction parts with
  | nil => intro _; rfl
  | cons v parts ih =>
    intro h
    have rest := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    cases v with
    | cell a => exact absurd rfl (h _ (List.mem_cons_self ..) a)
    | _ => simp only [State.contents, rest]

/-- Accepted types have no mutable fields, so no part is an address of one. -/
theorem fields_no_cell {T : Term} (h : Telescope T) : ∀ {l : Nat} {σ : Nat → Term} {R : FieldMeaning} {s : Stage} {fs : Term} {parts : List Value},
    At l (T.subst σ) (.fields R) → R.real s fs parts → ∀ x ∈ parts, ∀ a, x ≠ .cell a := by
  induction h with
  | ret ε D r =>
    intro l σ R s fs parts hR hr
    have hR : At l (node (.ret ε) (D.subst σ) (r.subst σ)) (.fields R) := hR
    cases hR.fieldsEnd_inv
    obtain ⟨_, rfl⟩ := hr
    exact fun x hx => by cases hx
  | pi _ ih =>
    intro l σ R s fs parts hR hr
    obtain ⟨P, F, hP, _, hT, rfl⟩ := hR.fieldsPi_inv
    obtain ⟨a, rest, Ra, v, more, rfl, ha, hRa, rfl, hv, hr⟩ := hr
    have hRa := hT a Ra ha hRa
    rw [subst_cons] at hRa
    intro x hx b
    rcases List.mem_cons.mp hx with rfl | hx
    · rcases hv with ⟨_, rfl⟩ | ⟨_, hv⟩
      · exact fun h => by cases h
      · exact (Means.agrees ⟨l, hP⟩ hv).not_cell b
    · exact ih hRa hr x hx b

/-! ## Fields -/

theorem read_field {u : Stage} {frames : List Frame} {Q : Stage → Value → Prop} (hf : Accepts u frames Q) {heap : List Value} (hh : u.Fine heap)
    (c : Control) {d n i : Nat} {parts : List Value} (hn : n ≤ i)
    (h : u.Later fun t => ∃ x, parts[i - n]? = some x ∧ (∀ a, x ≠ .cell a) ∧ x ≠ .hole ∧ Q t x) :
    OutSafe u.steps (State.resume ⟨c, frames, heap⟩ (.data d 0 (List.replicate n .hole ++ parts)) (.field i)) := by
  rcases Nat.eq_zero_or_pos u.steps with hs | hs
  · rw [hs]; trivial
  obtain ⟨x, hx, cell, hole, _⟩ := h 0 hs
  have get : (State.contents heap (List.replicate n .hole ++ parts))[i]? = some x := by
    refine contents_get heap cell ?_
    rw [List.getElem?_append_right (by simpa using hn)]
    simpa using hx
  have : State.resume ⟨c, frames, heap⟩ (.data d 0 (List.replicate n .hole ++ parts)) (.field i) = State.give ⟨c, frames, heap⟩ x := by
    simp only [State.resume, get]
  rw [this]
  refine outSafe_next.mpr (hf.value hh fun k hk => ?_)
  obtain ⟨y, hy, _, _, hQ⟩ := h k hk
  rw [hx] at hy
  cases hy
  exact hQ

/-- As `field_value`, for a value that need not be total. -/
theorem plain_field_value {d : Nat} {D : Data} {ps : Term} {P : Meaning} (facts : DataFacts d D) {σ : Nat → Term} {n i : Nat} {C : Ctor}
    {T A : Term} {π : Count} (hC : D.ctors = [C]) (hT : ps.applyType (C.ty.shift n) = some T) (hA : PlainFieldType ps.argCount T i π A)
    (hπ : π ≠ .erased) (hP : Means (dataType d (ps.subst σ)) P) {Q : Meaning} (hQ : Means (A.subst σ) Q) :
    ps.argCount ≤ i ∧ ∀ s w, P.Prog s w → ∃ parts, w = .data d 0 (List.replicate ps.argCount .hole ++ parts) ∧
      s.Later fun u => ∃ x, parts[i - ps.argCount]? = some x ∧ Q.Prog u x := by
  have cf := facts.ctors 0 C (by rw [hC]; rfl)
  obtain ⟨hps, _, same⟩ := fields_of_apply cf.closed cf.telescope hT
  obtain ⟨l, hP⟩ := hP
  obtain ⟨D', R, hD', _, hR, rfl⟩ := hP.data_inv (hps.subst σ)
  rw [facts.declared] at hD'
  cases hD'
  have hR := hR 0 C (by rw [hC]; rfl)
  rw [← same σ] at hR
  obtain ⟨hle, typed⟩ := plainFieldType_holds hA
  refine ⟨hle, ?_⟩
  rintro s w ⟨b, _, c, C', as, fs, parts, hc, h, hf, hr, hw, later⟩
  have : c = 0 := by
    rw [hC] at hc
    cases c with
    | zero => rfl
    | succ => simp at hc
  subst this
  obtain ⟨Q', hQ', a, _, ha, real⟩ := typed hR hr
  cases hQ.unique ⟨l, hQ'⟩
  rw [argCount_subst hps] at hw
  refine ⟨parts, hw, fun u hu => ?_⟩
  obtain ⟨x, hx, hv⟩ := real _ parts (later u hu)
  exact ⟨x, hx, a, ha, (hv.resolve_left fun h => hπ h.1).2⟩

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
    (hP : Means (dataType d (ps.subst σ)) P) (hB : Means (B.subst σ) PB) (hx : P.real u b x)
    (works : ∀ (i : Nat) (C : Ctor), D.ctors[i]? = some C → ∃ T arm, ps.applyType (C.ty.shift n) = some T ∧ arms.nthCase i = some arm ∧
      arms.erase.nthCase i = some arm.erase ∧ ∀ R, Calls ((armType ε T w B (app (atom (.ctor d i C.cells)) ps)).subst σ) R →
        R (fun as => app (arm.subst σ) as) ∧ R.real u (fun as => app (arm.subst σ) as) (entered ρ arm.erase))
    (learns : ∀ made, Join b made → Learns (w.map (·.subst σ)) made)
    {Q : Stage → Value → Prop} {frames : List Frame} (hf : Accepts u frames Q)
    (result : ∀ (i : Nat) (C : Ctor) (arm as fs : Term), arms.nthCase i = some arm → IsArgs ps → IsArgs as → as.dropArgs ps.argCount = fs →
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
  obtain ⟨D', R, hD', _, hR, rfl⟩ := hP0.data_inv (hps.subst σ)
  rw [facts.declared] at hD'
  cases hD'
  obtain ⟨i, C, as, fs, parts, hC, h, split, hr, rfl, later⟩ := hx
  obtain ⟨T, arm, hT, harm, herase, run⟩ := works i C hC
  obtain ⟨_, ht, same⟩ := fields_of_apply (facts.ctors i C hC).closed (facts.ctors i C hC).telescope hT
  have hR := hR i C hC
  rw [← same σ] at hR
  have hfs := fields_isArgs ht hR fs hr
  have step : State.resume ⟨c, frames, heap⟩ (.data d i (List.replicate (ps.subst σ).argCount .hole ++ parts)) (.cases ps.argCount ρ arms.erase) =
      State.call ⟨c, frames, heap⟩ false (.closure ρ arm.erase) (parts ++ [.hole]) := by
    simp only [State.resume, herase]
    rw [argCount_subst hps, List.drop_left' (by simp), contents_same heap (fields_no_cell ht hR (later 0 hs))]
  rw [step]
  rw [armType_subst ht _ _ _ _ _ _ hps] at run
  obtain ⟨l', hB⟩ := hB
  have hR := At.mono (Nat.le_max_left l0 l') hR
  have hB := At.mono (Nat.le_max_right l0 l') hB
  obtain ⟨R', hR'⟩ := arm_exists (ε := ε) (k := .ctor d i C.cells) (w := w.map (·.subst σ)) ht (hps.subst σ) hR hB
  have made : Join b (app (atom (.ctor d i C.cells)) (append (ps.subst σ) fs)) :=
    Join.trans ⟨_, h, .refl _⟩ (Join.node (.refl _) split.join.symm)
  obtain ⟨mem, real⟩ := arm_calls (ε := ε) ht (hps.subst σ) hR hB hR' fs hr (learns _ made) fun as => app (arm.subst σ) as
  obtain ⟨hm, hrun⟩ := run R' ⟨_, hR'⟩
  have drop := split.drop
  rw [argCount_subst hps] at drop
  refine entered_call (real u _ parts hrun later hs frames ?_) c heap false hh
  have accepts := hf.weaken (result i C arm as fs harm hps (split.isArgs hfs) drop h (mem hm))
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
theorem any_data {d : Nat} {D : Data} (facts : DataFacts d D) (hT : D.ty = ret .total type0) {s : Stage} (hs : s.Good) {a : Term} {v : Value}
    (h : AnyReal s a v) (test : Join (app (atom (.isData d)) (arg .many a done)) yes) {P : Meaning} (hP : Means (dataType d done) P) :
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
  obtain ⟨c', C, l, R, fs, parts', hC, hR, hr, e, later⟩ := hs.claim.mp (keeps d c parts rfl s (le_refl s)) D facts.declared hT
  cases e
  obtain ⟨l', hP⟩ := hP
  obtain ⟨D', R', hD', _, hR', rfl⟩ := hP.data_inv .done
  rw [facts.declared] at hD'
  cases hD'
  have same := (At.mono (Nat.le_max_left l l') hR).unique (At.mono (Nat.le_max_right l l') (hR' c C hC)) trivial
  injection same with same
  subst same
  exact ⟨app (atom (.ctor d c C.cells)) fs, ⟨c, C, fs, fs, hC, .refl _, .done fs, hr⟩,
    c, C, fs, fs, parts, hC, .refl _, .done fs, hr, rfl, later⟩

end Typekernel
