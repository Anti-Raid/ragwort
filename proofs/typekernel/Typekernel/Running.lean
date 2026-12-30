import Typekernel.Consistent

/-!
# Running a term

What it means that running a term does not go wrong, and what the values of its variables have to be. The proofs about single primitives
are in `Primitives.lean`, and the proof about all rules is in `NeverWrong.lean`.
-/

namespace Typekernel

set_option linter.unusedSectionVars false

variable [Decls]

open Term Stage

/-! ## The programs that are covered -/

def Prim.plain : Prim → Bool
  | .makeEffect => false
  | _ => true

def Tag.plain : Tag → Bool
  | .setField _ | .perform | .handle | .arms | .arm => false
  | _ => true

def Binder.plain : Binder → Bool
  | .request | .resume _ => false
  | _ => true

/-- Whether an erased program uses neither effects nor fields of data. -/
def Term.plain : Term → Bool
  | var _ => true
  | atom (.prim p) => p.plain
  | atom _ => true
  | node g a b => g.plain && a.plain && b.plain
  | .bind g a b => g.plain && a.plain && b.plain

/-! ## Results -/

/-- What a computation of mode `ε` gives. If it is total, the value stands for the computation itself. -/
def Out : Mode → Meaning → Term → Stage → Value → Prop
  | .total, P, a => P.Total a
  | .prog, P, _ => P.Prog

section
variable {ε : Mode} {A : Term} {P : Meaning} {a : Term} {s : Stage} {v : Value}

theorem Out.elim (h : Out ε P a s v) (ha : ε = .total → P a) : ∃ b, P b ∧ P.real s b v ∧ (ε = .total → b = a) := by
  cases ε with
  | total => exact ⟨a, ha rfl, h, fun _ => rfl⟩
  | prog => obtain ⟨b, hb, hv⟩ := h; exact ⟨b, hb, hv, fun h => by cases h⟩

theorem Out.prog (h : Out ε P a s v) (ha : ε = .total → P a) : P.Prog s v := by
  obtain ⟨b, hb, hv, _⟩ := h.elim ha
  exact ⟨b, hb, hv⟩

theorem Out.join (hP : Means A P) {b : Term} (h : Out ε P a s v) (j : Join a b) : Out ε P b s v := by
  cases ε with
  | total => exact hP.good.2.1 _ _ _ _ h j
  | prog => exact h

theorem Means.lasting (h : Means A P) (a : Term) (v : Value) : Lasting fun s => P.real s a v := h.good.2.2 a v

theorem Means.prog_lasting (h : Means A P) (v : Value) : Lasting fun s => P.Prog s v :=
  fun _ _ ⟨a, ha, hv⟩ ht => ⟨a, ha, h.lasting a v _ _ hv ht⟩

/-- A result is what an address of this type may hold. -/
theorem Means.holds (h : Means A P) (hv : P.Prog s v) : Holds s A v := by
  obtain ⟨a, ha, hv⟩ := hv
  exact ⟨P, a, h, ha, (h.lasting a v).later hv⟩

theorem Holds.prog (h : Holds s A v) (hP : Means A P) : s.Later fun u => P.Prog u v := by
  obtain ⟨P', x, hP', hx, hv⟩ := h
  cases hP.unique hP'
  exact fun k hk => ⟨x, hx, hv k hk⟩

end

/-- With one step left, what holds after it holds later. -/
theorem Lasting.after {Q : Stage → Prop} (hQ : Lasting Q) {s : Stage} {k : Nat} (hs : s.steps = k + 1) (h : Q (s.upto k)) : s.Later Q :=
  fun i hi => hQ _ _ h ⟨⟨[], by simp [upto]⟩, by simp only [upto]; omega, fun _ _ _ _ => Iff.rfl⟩

section
variable {T : Term} {R : CallMeaning} {s t : Stage} {k k' : Term → Term} {c c' : Comp}

theorem Calls.real_mono (h : Calls T R) (hc : R.real s k c) (ht : t ≤ s) : R.real t k c := h.good.2.2 _ _ _ _ hc ht

theorem Calls.real_join (h : Calls T R) (hc : R.real s k c) (j : ∀ as, Join (k as) (k' as)) : R.real s k' c := h.good.2.1 _ _ _ _ j hc

theorem Calls.weaken (h : Calls T R) (hc : R.real s k c) (w : ∀ vs u frames, u ≤ s → c vs u frames → c' vs u frames) : R.real s k c' := by
  obtain ⟨l, h⟩ := h
  generalize hS : Sense.call R = S at h
  induction h generalizing R s k c c' with
  | step _ _ ih => exact ih hc w hS
  | retProg | retTotal | all => cases hS; exact fun u hu frames hf => w _ _ _ hu (hc u hu frames hf)
  | pi _ _ _ _ ihT =>
    cases hS
    exact fun a R ha hR t ht v hv => ihT a R ha hR (hc a R ha hR t ht v hv) (fun vs u frames hu => w (v :: vs) u frames (le_trans hu ht)) rfl
  | _ => cases hS

/-- If no step is left, a call cannot go wrong any more. -/
theorem Calls.busy (h : Calls T R) (idle : ∀ vs u frames, u.steps = 0 → c vs u frames) (hc : 0 < s.steps → R.real s k c) : R.real s k c := by
  cases hs : s.steps with
  | succ => exact hc (by omega)
  | zero =>
    clear hc
    obtain ⟨l, h⟩ := h
    generalize hS : Sense.call R = S at h
    induction h generalizing R s k c with
    | step _ _ ih => exact ih idle hs hS
    | retProg | retTotal | all => cases hS; exact fun u hu frames hf => idle _ _ _ (by have := hu.steps; omega)
    | pi _ _ _ _ ihT =>
      cases hS
      exact fun a R ha hR t ht v hv => ihT a R ha hR (fun vs => idle (v :: vs)) (by have := ht.steps; omega) rfl
    | _ => cases hS

end

theorem callOf_idle (v : Value) (vs : List Value) (u : Stage) (frames : List Frame) (h : u.steps = 0) : Meaning.callOf v vs u frames := by
  intro c heap checked _
  rw [h]
  trivial

/-! ## Runs -/

/-- To accept values with one more frame, show what the frame does with each. -/
theorem Accepts.push {s : Stage} (hg : s.Good) {frame : Frame} {frames : List Frame} {Q Q' : Stage → Value → Prop}
    (h : Accepts s frames Q) (guardless : State.findGuard (frame :: frames) = State.findGuard frames)
    (rest : ∀ u, u ≤ s → u.steps < s.steps → ∀ v heap c, u.Fine heap → Q' u v → OutSafe u.steps (State.resume ⟨c, frames, heap⟩ v frame)) :
    Accepts s (frame :: frames) Q' := by
  intro u hu k hk heap hh
  refine ⟨fun c e b he => ?_, fun v hv => .of_step fun m hm => ?_⟩
  · have := (h u hu k hk heap hh).1 c e b he
    simp only [State.raise, guardless] at this ⊢
    exact this
  · have hsteps := hu.steps
    cases hk.symm.trans hm
    have hle : k ≤ u.steps := by omega
    exact rest (u.upto k) (le_trans (upto_le hle) hu) (by simp only [upto]; omega) v heap _ ((hg.mono hu).pass hh hle) hv

/-- Running `t` at this stage or later does not go wrong, if the pending work accepts the values of `Q`. -/
def Runs (s : Stage) (ρ : List Value) (t : Term) (Q : Stage → Value → Prop) : Prop :=
  ∀ u, u ≤ s → ∀ frames heap, u.Fine heap → Accepts u frames Q → Safe u.steps ⟨.eval ρ t, frames, heap⟩

theorem Runs.weakenFrom {s : Stage} {ρ : List Value} {t : Term} {Q Q' : Stage → Value → Prop} (h : Runs s ρ t Q)
    (w : ∀ u v, u ≤ s → Q u v → Q' u v) : Runs s ρ t Q' :=
  fun u hu frames heap hh hf => h u hu frames heap hh (hf.weakenFrom fun x v hx => w x v (le_trans hx hu))

theorem Runs.weaken {s : Stage} {ρ : List Value} {t : Term} {Q Q' : Stage → Value → Prop} (h : Runs s ρ t Q) (w : ∀ u v, Q u v → Q' u v) :
    Runs s ρ t Q' := fun u hu frames heap hh hf => h u hu frames heap hh (hf.weaken w)

/-- Takes the first step of a run. -/
theorem Runs.first {s : Stage} (hg : s.Good) {ρ : List Value} {t : Term} {Q : Stage → Value → Prop}
    (h : ∀ u, u ≤ s → u.steps < s.steps → ∀ frames heap, u.Fine heap → Accepts u frames Q →
      OutSafe u.steps (State.step ⟨.eval ρ t, frames, heap⟩)) : Runs s ρ t Q := by
  intro u hu frames heap hh hf
  refine .of_step fun k hk => ?_
  have hle : k ≤ u.steps := by omega
  have hsteps := hu.steps
  exact h (u.upto k) (le_trans (upto_le hle) hu) (by simp only [upto]; omega) frames heap ((hg.mono hu).pass hh hle) (hf.mono (upto_le hle))

/-- A term that is a value already. -/
theorem Runs.value {s : Stage} (hg : s.Good) {ρ : List Value} {t : Term} {Q : Stage → Value → Prop} {v : Value}
    (h : ∀ s : State, s.eval ρ t = s.give v) (hv : ∀ u, u ≤ s → u.steps < s.steps → Q u v) : Runs s ρ t Q := by
  refine .first hg fun u hu hs frames heap hh hf => ?_
  have : State.step ⟨.eval ρ t, frames, heap⟩ = State.give ⟨.eval ρ t, frames, heap⟩ v := h _
  rw [this]
  refine outSafe_next.mpr (hf.value hh fun k hk => hv _ (le_trans (upto_le (Nat.le_of_lt hk)) hu) ?_)
  simp only [upto]
  omega

/-- Evaluates a part first. The frame says what happens with its value. -/
theorem push_run {s : Stage} (hg : s.Good) {ρ : List Value} {t part : Term} {frame : Frame} {Q Q' : Stage → Value → Prop}
    (first : ∀ frames heap, State.step ⟨.eval ρ t, frames, heap⟩ = .next ⟨.eval ρ part, frame :: frames, heap⟩)
    (guardless : ∀ frames, State.findGuard (frame :: frames) = State.findGuard frames) (hpart : Runs s ρ part Q')
    (rest : ∀ u, u ≤ s → u.steps < s.steps → ∀ frames, Accepts u frames Q → ∀ v heap c, u.Fine heap → Q' u v →
      OutSafe u.steps (State.resume ⟨c, frames, heap⟩ v frame)) : Runs s ρ t Q := by
  refine .first hg fun u hu hs frames heap hh hf => ?_
  rw [first]
  refine outSafe_next.mpr (hpart u hu _ _ hh (hf.push (hg.mono hu) (guardless _) fun w hw hs' v heap c hh hv => ?_))
  exact rest w (le_trans hw hu) (Nat.lt_trans hs' hs) frames (hf.mono hw) v heap c hh hv

/-! ## The values of the variables -/

/-- Each variable that `U` uses has a value that stands for its term, or an address of the right type if it is assigned. -/
def Env (s : Stage) (Γ : Ctx) (σ : Nat → Term) (ρ : List Value) (U : Uses) : Prop :=
  ∀ i, U i ≠ .erased → ∃ (e : Entry) (v : Value), Γ[i]? = some e ∧ ρ[i]? = some v ∧
    (e.late = true → ∃ address, v = .cell address ∧ s.world[address]? = some (.cell ((e.ty.shift (i + 1)).subst σ))) ∧
    (e.late = false → ∀ P, Means ((e.ty.shift (i + 1)).subst σ) P → s.Later fun u => P.real u (σ i) v)

section
variable {s t : Stage} {Γ : Ctx} {σ : Nat → Term} {ρ : List Value} {U V : Uses} {π : Count}

theorem Env.mono (h : Env s Γ σ ρ U) (ht : t ≤ s) : Env t Γ σ ρ U := by
  intro i hi
  obtain ⟨e, v, he, hv, late, h⟩ := h i hi
  refine ⟨e, v, he, hv, fun hl => ?_, fun hl P hP => (h hl P hP).mono (hP.lasting _ _) ht⟩
  obtain ⟨address, hv, hw⟩ := late hl
  exact ⟨address, hv, lookup ht hw⟩

theorem Env.sub (h : Env s Γ σ ρ U) (hU : ∀ i, U i = .erased → V i = .erased) : Env s Γ σ ρ V :=
  fun i hi => h i fun e => hi (hU i e)

theorem Env.left (h : Env s Γ σ ρ (U.plus V)) : Env s Γ σ ρ U := h.sub fun _ h => (Count.plus_erased.mp h).1
theorem Env.right (h : Env s Γ σ ρ (U.plus V)) : Env s Γ σ ρ V := h.sub fun _ h => (Count.plus_erased.mp h).2
theorem Env.first (h : Env s Γ σ ρ (U.larger V)) : Env s Γ σ ρ U := h.sub fun _ h => (Count.larger_erased.mp h).1
theorem Env.second (h : Env s Γ σ ρ (U.larger V)) : Env s Γ σ ρ V := h.sub fun _ h => (Count.larger_erased.mp h).2
theorem Env.inside (h : Env s Γ σ ρ (U.times π)) (hπ : π ≠ .erased) : Env s Γ σ ρ U :=
  h.sub fun _ h => (Count.times_erased.mp h).resolve_left hπ

theorem Env.cons (h : Env s Γ σ ρ U.outside) {e : Entry} {a : Term} {v : Value}
    (hv : U 0 ≠ .erased → (e.late = true → ∃ address, v = .cell address ∧ s.world[address]? = some (.cell (e.ty.subst σ))) ∧
      (e.late = false → ∀ P, Means (e.ty.subst σ) P → s.Later fun u => P.real u a v)) :
    Env s (e :: Γ) (cons a σ) (v :: ρ) U := by
  intro i hi
  cases i with
  | zero =>
    refine ⟨e, v, rfl, rfl, ?_⟩
    rw [shift_cons, shift_zero]
    exact hv hi
  | succ i =>
    obtain ⟨e', v', he, hv, h⟩ := h i hi
    refine ⟨e', v', he, hv, ?_⟩
    rw [shift_cons]
    exact h

end

theorem allows_used {π ρ : Count} (h : π.allows ρ = true) (hρ : ρ ≠ .erased) : π ≠ .erased := by
  rintro rfl
  exact hρ (Count.erased_allows.mp h)

end Typekernel
