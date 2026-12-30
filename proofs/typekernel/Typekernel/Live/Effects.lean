import Typekernel.Live.Running

/-!
# Running programs with typed equality: effects

`perform` looks for the nearest handler of the effect. The work up to that handler, and the handler itself, become the continuation. This is `Effects.lean`
again.
-/

namespace Typekernel.Core.Live

set_option linter.unusedSectionVars false

variable [Decls]

open Term Stage
open Typekernel.Interp (IsTele)


open Typekernel.Core.Live.Meaning (Continues)

/-- The arm for the effect `arm.1` gives what `P` allows, for each request and continuation. `B` is the type of the whole `handle`. -/
def ArmOk (s : Stage) (ρ : List Value) (B : Term) (P : Meaning) (arm : Nat × Term) : Prop :=
  ∃ A R, s.world[arm.1]? = some (.effect A R) ∧ ∀ u, u ≤ s → ∀ a v inner used, Stands u A a v → u.world[used]? = some .mark →
    (u.Later fun w => Continues w (answerTo R a) B inner) → Runs u (.resume inner used :: v :: ρ) arm.2 P.Prog

theorem ArmOk.mono {s t : Stage} {ρ : List Value} {B : Term} {P : Meaning} {arm : Nat × Term} (h : ArmOk s ρ B P arm) (ht : t ≤ s) : ArmOk t ρ B P arm := by
  obtain ⟨A, R, hw, run⟩ := h
  exact ⟨A, R, lookup ht hw, fun u hu => run u (le_trans hu ht)⟩

/-- The body of a `handle` can perform the effects of its arms, and also the ones that handlers outside handle. -/
theorem Accepts.handler {ρ : List Value} {arms : List (Nat × Term)} {B : Term} {P : Meaning} (hP : Means B P) {s : Stage} (hg : s.Genuine)
    (ok : ∀ arm ∈ arms, ArmOk s ρ B P arm) : ∀ {frames : List Frame}, Accepts s frames P.Prog → Accepts s (.handler ρ arms :: frames) P.Prog := by
  generalize hn : s.steps = n
  induction n using Nat.strongRecOn generalizing s with
  | _ n ih =>
    intro frames hf
    refine accepts_iff.mpr fun u hu k hk heap hh => ?_
    have hgu := hg.mono hu
    have hsteps := hu.steps
    have hle : u.upto k ≤ u := upto_le (by omega)
    obtain ⟨h1, _, h3⟩ := accepts_iff.mp hf u hu k hk heap hh
    refine ⟨h1, fun v hv => .of_step fun m hm => ?_, fun c inner id A R a v hw hv hi raises after => ?_⟩
    · cases hk.symm.trans hm
      exact outSafe_next.mpr ((hf.mono (le_trans hle hu)).value (hgu.pass hh (by omega)) ((hP.prog_lasting v).later hv))
    -- The same handler is there after the body goes on.
    have again {t : Stage} (ht : t ≤ u.upto k) {outer : List Frame} (ho : Accepts t outer P.Prog) :
        Accepts t (inner ++ .handler ρ arms :: outer) (u.Answers (answerTo R a)) := by
      have less := ht.steps
      simp only [upto] at less
      have hts := le_trans ht (le_trans hle hu)
      exact after t ht _ (ih t.steps (by omega) (hg.mono hts) (fun arm ha => (ok arm ha).mono hts) rfl ho)
    have more (outer : List Frame) : inner ++ .handler ρ arms :: outer = (inner ++ [.handler ρ arms]) ++ outer := by simp
    cases found : arms.find? (·.1 == id) with
    | none =>
      have hi' : State.findHandler id (inner ++ [.handler ρ arms]) = none := by
        rw [findHandler_append _ hi]
        simp only [State.findHandler, found, Option.map_none]
      rw [more]
      refine h3 c _ id A R a v hw hv hi' (by rw [← more]; exact raises) fun t ht outer ho => ?_
      rw [← more]
      exact again ht ho
    | some arm =>
      obtain ⟨id', body⟩ := arm
      have same : id' = id := by simpa using List.find?_some found
      subst same
      obtain ⟨A', R', hw', run⟩ := ok _ (List.mem_of_find?_eq_some found)
      rw [lookup hu hw'] at hw
      cases hw
      have step : State.perform ⟨c, inner ++ .handler ρ arms :: frames, heap⟩ id' v =
          .next ⟨.eval (.resume (inner ++ [.handler ρ arms]) heap.length :: v :: ρ) body, frames, heap ++ [.lit (.bool false)]⟩ := by
        simp only [State.perform, findHandler_append _ hi, State.findHandler, found, Option.map_some]
      rw [step]
      -- The mark that tells whether `k` was used gets an address of its own.
      have hnew := u.grow_le .mark
      have fine := hgu.add hh (slot := .mark) (v := .lit (.bool false)) (.inl trivial)
      refine outSafe_next.mpr (run _ (le_trans hnew hu) a v _ _ ((hgu.stands.mp hv).of_le (fun j hj => upto_mono hnew (Nat.le_of_lt hj)) (Nat.le_refl _))
        (hgu.new hh .mark) (fun j hj t ht used hused x hx outer ho c heap checked hh => ?_) _ (le_refl _) frames _ fine (hf.mono (le_trans hnew hu)))
      have hj : j < u.steps := hj
      have less := ht.steps
      simp only [upto] at less
      have hgrow : t ≤ u.grow .mark := le_trans ht (upto_le (Nat.le_of_lt hj))
      have htu : t ≤ u.upto k := ⟨(le_trans hgrow hnew).world, by simp only [upto]; omega, (le_trans hgrow hnew).right⟩
      have hgt := hgu.mono (le_trans hgrow hnew)
      have ho := ho.unanswered hgt (le_refl t) hP
      simp only [State.call]
      split
      · have fine := hgt.write hh hused (v := .lit (.bool true)) (.inl trivial)
        have accepts := again htu ho
        rw [more] at accepts
        exact outSafe_next.mpr (accepts.value fine (hgu.answers (le_trans hgrow hnew) (hgt.value.mp hx)))
      · exact ho.fail hh c _

/-- A request, once the effect and the request have values. -/
theorem Accepts.performs {s : Stage} (hg : s.Genuine) {frames : List Frame} {Q : Stage → Value → Prop} (hf : Accepts s frames Q) {heap : List Value}
    (hh : s.Fine heap) (c : Control) {id : Nat} {A R a : Term} {v : Value} (hw : s.world[id]? = some (.effect A R)) (hv : Stands s A a v) {P : Meaning}
    (hP : Means (answerTo R a) P) (answers : ∀ u v, P.Prog u v → Q u v) : OutSafe s.steps (State.perform ⟨c, frames, heap⟩ id v) := by
  cases hs : s.steps with
  | zero => trivial
  | succ k =>
    obtain ⟨h1, _, h3⟩ := accepts_iff.mp hf s (le_refl s) k hs heap hh
    have hle : s.upto k ≤ s := upto_le (by omega)
    have := h3 c [] id A R a v hw (hg.stands.mpr hv) rfl h1 fun t ht outer ho => ho.weakenFrom fun w x hw hx => by
      have := (le_trans hw ht).steps
      simp only [upto] at this
      exact answers _ _ (hg.answer (le_trans hw (le_trans ht hle)) (by omega) hx hP)
    rw [hs] at this
    exact this

/-- A member of `Type 0` is a type, and it is the same as itself. -/
theorem type0_same {P : Meaning} (h : Means type0 P) {A : Term} (hA : P A) : Same A A ∧ ∃ Q, Means A Q ∧ ∀ v, Q v → Canon v := by
  have h0 := Core.Means.sort (.type 0)
  obtain ⟨P', h1, _, h3, twin⟩ := (univ_iff (Nat.lt_succ_self _)).mp (flat_iff.mp ((h.mem h0 A).mp hA))
  have same : Same A A := ⟨_, twin⟩
  obtain ⟨Q, hQ⟩ := same.shown
  exact ⟨same, Q, hQ, fun v hv => baseRel_mem (b := .any) |>.mp (h3 v v ((hQ.mem ⟨_, h1⟩ v).mp hv))⟩

/-- An effect with these requests and answers is the same as itself. -/
theorem same_effect {A B : Term} {P Q : Meaning} (hP : Means type0 P) (hA : P A) (hQ : Means (pi .many A (ret .total type0)) Q) (hB : Q B) :
    Same (effect A B) (effect A B) := by
  have h0 := Core.Means.sort (.type 0)
  obtain ⟨PA, h1, _, _, twin⟩ := (univ_iff (Nat.lt_succ_self _)).mp (flat_iff.mp ((hP.mem h0 A).mp hA))
  obtain ⟨Q', hQ'⟩ := hQ.known
  refine ⟨0, .effect twin fun P a b hP hab => ?_⟩
  have := family_twin hQ' ((hQ.mem hQ' B).mp hB) hP hab
  exact this

/-- `make-effect`: the new address gets the types of the effect. -/
theorem makeEffect_real {R : CallMeaning} (h : Calls (Prim.ty .makeEffect) R) {s : Stage} (hg : s.Genuine) :
    R.real s (fun as => app (prim .makeEffect) as) (Meaning.callOf (.prim .makeEffect)) := by
  refine h.pi_intro_real fun P0 hP0 A hA R h t ht x _ => ?_
  have h : Calls (pi .erased (pi .many A (ret .total type0)) (ret .prog (effect (A.shift 1) (var 0)))) R := h
  refine h.pi_intro_real fun P1 hP1 B hB R h t' ht' y _ => ?_
  rw [show (ret .prog (effect (A.shift 1) (var 0))).inst B = ret .prog (effect A B) from congrArg (fun A => ret .prog (effect A B)) (shift_inst A B)] at h
  obtain ⟨P, hP, rfl⟩ := h.retProg
  cases hP.unique ⟨0, .effect A B⟩
  intro u hu frames hf c heap checked hh
  have hgu := hg.mono (le_trans hu (le_trans ht' ht))
  refine outSafe_next.mpr ((hf.mono (u.grow_le (.effect A B))).value (hgu.add hh (slot := .effect A B) (v := .hole) (.inl trivial)) fun k _ => ?_)
  exact ⟨address heap.length, ⟨_, .refl _⟩, heap.length, A, B, .refl _, rfl, hgu.new hh _, same_effect hP0 hA hP1 hB⟩

/-- What a continuation argument is, once a step is left. -/
theorem resume_arg {A B b : Term} {P : Meaning} (hP : Means (resumption A B) P) {t : Stage} {v : Value} (hv : P.Passed .many t b v)
    (hs : 0 < t.steps) : ∃ inner used, v = .resume inner used ∧ t.world[used]? = some .mark ∧ P.real (t.upto 0) b v := by
  have hv := (hv.resolve_left fun h => by cases h.1).2 0 hs
  have hv' := hv
  rw [hP.unique ⟨0, .resumption A B⟩] at hv'
  obtain ⟨inner, used, _, _, _, rfl, hw, _⟩ := hv'
  exact ⟨inner, used, rfl, hw, hv⟩

/-- `effect/copy`: the copy has the same pending work and a mark of its own. -/
theorem copy_real {R : CallMeaning} (h : Calls (Prim.ty .copy) R) {s : Stage} (hg : s.Genuine) :
    R.real s (fun as => app (prim .copy) as) (Meaning.callOf (.prim .copy)) := by
  refine h.pi_intro_real fun _ _ A _ R h t ht x _ => ?_
  have h : Calls (pi .erased type0 (pi .many (resumption (A.shift 1) (var 0)) (ret .prog (resumption ((A.shift 1).shift 1) (var 1))))) R := h
  refine h.pi_intro_real fun _ _ B _ R h t' ht' y _ => ?_
  have h : Calls (pi .many (resumption ((A.shift 1).inst B) B)
      (ret .prog (resumption (((A.shift 1).shift 1).subst (liftSubst (single B))) (B.shift 1)))) R := h
  rw [shift_inst] at h
  refine h.pi_intro_real fun P hP b _ R h t'' ht'' v hv => h.busy (fun vs => callOf_idle _ (x :: y :: v :: vs)) fun hs => ?_
  obtain ⟨inner, used, rfl, hw, _⟩ := resume_arg hP hv hs
  have h : Calls (ret .prog (resumption ((((A.shift 1).shift 1).subst (liftSubst (single B))).inst b) ((B.shift 1).inst b))) R := h
  rw [shift_inst, subst_cons, shift_cons, shift_zero, show (A.shift 1).subst (single B) = A from shift_inst A B] at h
  obtain ⟨Q, hQ, rfl⟩ := h.retProg
  cases hQ.unique ⟨0, .resumption A B⟩
  intro u hu frames hf c heap checked hh
  have hgu := hg.mono (le_trans hu (le_trans ht'' (le_trans ht' ht)))
  show OutSafe u.steps (State.callPrim ⟨c, frames, heap⟩ checked .copy [x, y, .resume inner used])
  simp only [State.callPrim]
  split
  · have hle := u.grow_le .mark
    refine outSafe_next.mpr ((hf.mono hle).value (hgu.add hh (slot := .mark) (v := .lit (.bool false)) (.inl trivial)) fun k hk => ?_)
    have old := (hv.resolve_left fun h => by cases h.1).2 k (Nat.lt_of_lt_of_le hk hu.steps)
    rw [hP.unique ⟨0, .resumption A B⟩] at old
    obtain ⟨_, _, R', B', _, e, _, jR, jB, go⟩ := old
    cases e
    refine ⟨address heap.length, ⟨_, .refl _⟩, inner, heap.length, R', B', .refl _, rfl, hgu.new hh _, jR, jB, fun w hw => go w (le_trans hw ?_)⟩
    exact upto_mono (le_trans hle hu) (Nat.le_of_lt hk)
  · exact hf.fail hh c _

/-- `effect/cancel` uses the continuation up. -/
theorem cancel_real {R : CallMeaning} (h : Calls (Prim.ty .cancel) R) {s : Stage} (hg : s.Genuine) :
    R.real s (fun as => app (prim .cancel) as) (Meaning.callOf (.prim .cancel)) := by
  refine h.pi_intro_real fun _ _ A _ R h t ht x _ => ?_
  have h : Calls (pi .erased type0 (pi .many (resumption (A.shift 1) (var 0)) (ret .prog (base .void)))) R := h
  refine h.pi_intro_real fun _ _ B _ R h t' ht' y _ => ?_
  have h : Calls (pi .many (resumption ((A.shift 1).inst B) B) (ret .prog (base .void))) R := h
  refine h.pi_intro_real fun P hP b _ R h t'' ht'' v hv => h.busy (fun vs => callOf_idle _ (x :: y :: v :: vs)) fun hs => ?_
  obtain ⟨inner, used, rfl, hw, _⟩ := resume_arg hP hv hs
  obtain ⟨Q, hQ, rfl⟩ := h.retProg
  rw [Means.base_inv (b := .void) hQ]
  intro u hu frames hf c heap checked hh
  have hgu := hg.mono (le_trans hu (le_trans ht'' (le_trans ht' ht)))
  show OutSafe u.steps (State.callPrim ⟨c, frames, heap⟩ checked .cancel [x, y, .resume inner used])
  simp only [State.callPrim]
  split
  · have fine := hgu.write hh (lookup hu hw) (v := .lit (.bool true)) (.inl trivial)
    exact outSafe_next.mpr (hf.value fine fun _ _ => ⟨lit .void, .refl _, .refl _, _, .refl _, rfl⟩)
  · exact hf.fail hh c _

end Typekernel.Core.Live
