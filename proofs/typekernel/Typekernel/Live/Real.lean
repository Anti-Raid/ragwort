import Typekernel.TypesSame

/-!
# Running programs with typed equality: values of type `Any`

This is the second half of `Real.lean` again. The only difference is what untyped code may assume about an effect: each answer is an `Any`. The function that
gives the type of the answer may be written in another way than `(lambda (r) Any)`, since equal functions count as the same here.
-/

namespace Typekernel.Core.Live

set_option linter.unusedSectionVars false

open Term Stage

/-! ## `Any` -/

/-- At this stage, the value stands for the term `a` of type `Any`: tests see the same, data has right fields, and untyped calls do not go
wrong. What untyped code reads from it is an `Any` again, and what untyped code can write has the type `Any`. -/
def AnyReal (s : Stage) (a : Term) (v : Value) : Prop :=
  Agrees a v ∧ s.Keeps v ∧
  ((∀ n, v = .box n → ∃ A, s.world[n]? = some (.box A) ∧ Join (base .any) A) ∧
    (∀ n, v = .effect n → ∃ Q R, s.world[n]? = some (.effect Q R) ∧ Join (base .any) Q ∧
      ∀ a, Canon a → Join (base .any) (Term.answerTo R a)) ∧
    ∀ d c parts, v = .data d c parts → ∀ k, (_ : k < s.steps) → ∀ x ∈ parts, x = .hole ∨
      (∃ n A, x = .cell n ∧ s.world[n]? = some (.box A) ∧ Join (base .any) A) ∨ ∃ b, AnyReal (s.upto k) b x) ∧
  ∀ t : Stage, (_ : t ≤ s) → ∀ vs : List Value, (∀ x ∈ vs, ∃ b, Canon b ∧ ∀ k, (_ : k < t.steps) → AnyReal (t.upto k) b x) →
    ∀ frames : List Frame, AcceptsAt (fun u e => ∃ _ : u.steps < t.steps, ∃ b, AnyReal u b e) (fun u e => ∃ _ : u.steps < t.steps, ∃ b, AnyReal u b e) t frames →
    ∀ c heap, t.Fine heap → OutSafe t.steps (State.call ⟨c, frames, heap⟩ true v vs)
termination_by s.steps
decreasing_by
  all_goals
    try simp only [Stage.upto]
    first
    | omega
    | have := Stage.After.steps ‹t ≤ s›
      omega

def IsAny (s : Stage) (v : Value) : Prop := ∃ b, AnyReal s b v

/-- The pending work can continue with an error, with each value of `Q`, and with each request for an effect. -/
def Accepts (s : Stage) (frames : List Frame) (Q : Stage → Value → Prop) : Prop := AcceptsAt IsAny Q s frames

theorem accepts_iff {s : Stage} {frames : List Frame} {Q : Stage → Value → Prop} : Accepts s frames Q ↔
    ∀ u, u ≤ s → ∀ k, u.steps = k + 1 → ∀ heap, u.Fine heap →
      (∀ c e, IsAny (u.upto k) e → OutSafe u.steps (State.raise ⟨c, frames, heap⟩ e)) ∧
      (∀ v, Q (u.upto k) v → Safe u.steps ⟨.value v, frames, heap⟩) ∧
      ∀ c inner id A R a v, u.world[id]? = some (.effect A R) → u.right u.steps u.world (.stands A a v) → State.findHandler id inner = none →
        (∀ c e, IsAny (u.upto k) e → OutSafe u.steps (State.raise ⟨c, inner ++ frames, heap⟩ e)) →
        (∀ t, t ≤ u.upto k → ∀ outer, Accepts t outer Q → Accepts t (inner ++ outer) (u.Answers (Term.answerTo R a))) →
        OutSafe u.steps (State.perform ⟨c, inner ++ frames, heap⟩ id v) := by
  unfold Accepts
  rw [AcceptsAt]

/-- A part of a value that untyped code may have. A hole stands for something erased, which untyped code does not find. -/
def PartOpen (s : Stage) (x : Value) : Prop :=
  x = .hole ∨ (∃ n A, x = .cell n ∧ s.world[n]? = some (.box A) ∧ Join (base .any) A) ∨ IsAny s x

/-- What untyped code can reach through a value is an `Any` again. -/
structure Opens (s : Stage) (v : Value) : Prop where
  box : ∀ n, v = .box n → ∃ A, s.world[n]? = some (.box A) ∧ Join (base .any) A
  effect : ∀ n, v = .effect n → ∃ Q R, s.world[n]? = some (.effect Q R) ∧ Join (base .any) Q ∧
      ∀ a, Canon a → Join (base .any) (Term.answerTo R a)
  parts : ∀ d c parts, v = .data d c parts → ∀ k, k < s.steps → ∀ x ∈ parts, PartOpen (s.upto k) x

theorem Opens.function {s : Stage} {v : Value} {n : Nat} (h : v.arity = some n) : Opens s v := by
  constructor <;> (intros; subst_vars; cases h)

theorem Opens.lit (s : Stage) (l : Lit) : Opens s (.lit l) :=
  ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ _ _ h => (by cases h)⟩

/-- An argument of type `Any`. -/
def AnyArg (s : Stage) (v : Value) : Prop := ∃ b, Canon b ∧ s.Later fun u => AnyReal u b v

theorem anyReal_iff {s : Stage} {a : Term} {v : Value} :
    AnyReal s a v ↔ Agrees a v ∧ s.Keeps v ∧ Opens s v ∧ ∀ t, t ≤ s → ∀ vs : List Value, (∀ x ∈ vs, AnyArg t x) → ∀ frames, Accepts t frames IsAny →
      ∀ c heap, t.Fine heap → OutSafe t.steps (State.call ⟨c, frames, heap⟩ true v vs) := by
  have same (t : Stage) (u : Stage) (e : Value) (h : u.steps < t.steps) : (∃ _ : u.steps < t.steps, ∃ b, AnyReal u b e) ↔ IsAny u e :=
    ⟨fun ⟨_, h⟩ => h, fun h' => ⟨h, h'⟩⟩
  rw [AnyReal]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩⟩ ⟨fun h t ht vs hvs frames hf => ?_, fun h t ht vs hvs frames hf => ?_⟩
  · exact h t ht vs hvs frames (acceptsAt_congr (Nat.le_refl _) (fun u e hu => (same t u e hu).symm) (fun u e hu => (same t u e hu).symm) hf)
  · exact h t ht vs hvs frames (acceptsAt_congr (Nat.le_refl _) (same t) (same t) hf)

theorem AnyReal.agrees {s : Stage} {a : Term} {v : Value} (h : AnyReal s a v) : Agrees a v := (anyReal_iff.mp h).1

theorem AnyReal.canon {s : Stage} {a : Term} {v : Value} (h : AnyReal s a v) : Canon a := by
  obtain ⟨w, shape, h1, h2, _⟩ := h.agrees
  exact ⟨w, shape, h1, h2⟩

theorem AnyReal.lasting (a : Term) (v : Value) : Lasting fun s => AnyReal s a v := by
  intro s t h ht
  generalize hn : s.steps = n
  induction n using Nat.strongRecOn generalizing s t a v with
  | _ n ih =>
    simp only [anyReal_iff] at h ⊢
    obtain ⟨agrees, keeps, opens, calls⟩ := h
    refine ⟨agrees, fun d c parts e u hu => keeps d c parts e u (le_trans hu ht), ⟨fun n e => ?_, fun n e => ?_, fun d c parts e k hk x hx => ?_⟩,
      fun u hu => calls u (le_trans hu ht)⟩
    · obtain ⟨A, hA, j⟩ := opens.box n e; exact ⟨A, lookup ht hA, j⟩
    · obtain ⟨Q, R, hQ, j⟩ := opens.effect n e; exact ⟨Q, R, lookup ht hQ, j⟩
    · have hk' := Nat.lt_of_lt_of_le hk ht.steps
      rcases opens.parts d c parts e k hk' x hx with h | ⟨n, A, h, hA, j⟩ | ⟨b, hb⟩
      · exact .inl h
      · exact .inr (.inl ⟨n, A, h, lookup (upto_mono ht (Nat.le_of_lt hk)) hA, j⟩)
      · exact .inr (.inr ⟨b, ih k (by omega) b x _ _ hb (upto_mono ht (Nat.le_of_lt hk)) rfl⟩)

theorem Accepts.mono {s t : Stage} {frames : List Frame} {Q : Stage → Value → Prop} (h : Accepts s frames Q) (ht : t ≤ s) :
    Accepts t frames Q := accepts_iff.mpr fun u hu => accepts_iff.mp h u (le_trans hu ht)

/-- As `weaken`, for a reason that holds only from this stage on. -/
theorem Accepts.weakenLater {s : Stage} {frames : List Frame} {Q Q' : Stage → Value → Prop} (h : Accepts s frames Q)
    (hQ : ∀ u v, u ≤ s → u.steps < s.steps → Q' u v → Q u v) : Accepts s frames Q' := by
  generalize hn : s.steps = n
  induction n using Nat.strongRecOn generalizing s frames with
  | _ n ih =>
    refine accepts_iff.mpr fun u hu k hk heap hh => ?_
    obtain ⟨h1, h2, h3⟩ := accepts_iff.mp h u hu k hk heap hh
    have hle : u.upto k ≤ s := le_trans (upto_le (by omega)) hu
    refine ⟨h1, fun v hv => h2 v (hQ _ v hle (by have := hu.steps; simp only [upto]; omega) hv), fun c inner id A R a v hw hv hi raises after => ?_⟩
    refine h3 c inner id A R a v hw hv hi raises fun t ht outer ho => after t ht outer ?_
    have less := ht.steps
    have := hu.steps
    simp only [upto] at less
    exact ih t.steps (by omega) ho (fun w v hw hs => hQ w v (le_trans hw (le_trans ht hle)) (by omega)) rfl

theorem Accepts.weakenFrom {s : Stage} {frames : List Frame} {Q Q' : Stage → Value → Prop} (h : Accepts s frames Q)
    (hQ : ∀ u v, u ≤ s → Q' u v → Q u v) : Accepts s frames Q' := h.weakenLater fun u v hu _ => hQ u v hu

theorem Accepts.weaken {s : Stage} {frames : List Frame} {Q Q' : Stage → Value → Prop} (h : Accepts s frames Q)
    (hQ : ∀ u v, Q' u v → Q u v) : Accepts s frames Q' := h.weakenFrom fun u v _ => hQ u v

theorem Accepts.raises {s : Stage} {frames : List Frame} {Q : Stage → Value → Prop} (h : Accepts s frames Q) {heap : List Value}
    (hh : s.Fine heap) (c : Control) {e : Value} {b : Term} (he : s.Later fun u => AnyReal u b e) :
    OutSafe s.steps (State.raise ⟨c, frames, heap⟩ e) := by
  cases hs : s.steps with
  | zero => trivial
  | succ k =>
    have := (accepts_iff.mp h s (le_refl s) k hs heap hh).1 c e ⟨b, he k (by omega)⟩
    rwa [hs] at this

theorem Accepts.value {s : Stage} {frames : List Frame} {Q : Stage → Value → Prop} (h : Accepts s frames Q) {heap : List Value}
    (hh : s.Fine heap) {v : Value} (hv : s.Later fun u => Q u v) : Safe s.steps ⟨.value v, frames, heap⟩ := by
  cases hs : s.steps with
  | zero => exact safe_zero _
  | succ k =>
    have := (accepts_iff.mp h s (le_refl s) k hs heap hh).2.1 v (hv k (by omega))
    rwa [hs] at this

theorem anyReal_lit (s : Stage) : ∀ l : Lit, AnyReal s (lit l) (.lit l) := by
  generalize hn : s.steps = n
  induction n using Nat.strongRecOn generalizing s with
  | _ n ih =>
    intro l
    refine anyReal_iff.mpr ⟨⟨_, _, .refl _, rfl, rfl⟩, fun _ _ _ h => (by cases h), .lit s l, fun t ht vs _ frames h c heap hh => ?_⟩
    obtain ⟨message, hm⟩ := wrong_count ⟨c, frames, heap⟩ (v := .lit l) (vs := vs) (by simp [Value.arity])
    rw [hm]
    have := ht.steps
    exact h.raises hh c (b := lit (.string message)) fun k hk => ih k (by omega) (t.upto k) rfl _

theorem Accepts.fail {s : Stage} {frames : List Frame} {Q : Stage → Value → Prop} (h : Accepts s frames Q) {heap : List Value}
    (hh : s.Fine heap) (c : Control) (message : String) : OutSafe s.steps (State.fail ⟨c, frames, heap⟩ message) :=
  h.raises hh c fun _ _ => anyReal_lit _ (.string message)

theorem findHandler_append {id : Nat} : ∀ {inner : List Frame} (outer : List Frame), State.findHandler id inner = none →
    State.findHandler id (inner ++ outer) = (State.findHandler id outer).map fun found => (inner ++ found.1, found.2) := by
  intro inner
  induction inner with
  | nil => intro outer _; show State.findHandler id outer = _; cases State.findHandler id outer <;> rfl
  | cons frame inner ih =>
    intro outer h
    cases frame with
    | handler ρ arms =>
      simp only [List.cons_append, State.findHandler] at h ⊢
      cases hf : arms.find? (·.1 == id) with
      | some arm => rw [hf] at h; cases h
      | none =>
        rw [hf] at h
        simp only [Option.map_eq_none_iff] at h
        rw [ih outer h]
        cases State.findHandler id outer <;> rfl
    | _ =>
      simp only [List.cons_append, State.findHandler, Option.map_eq_none_iff] at h ⊢
      rw [ih outer h]
      cases State.findHandler id outer <;> rfl

/-- No pending work: a request without a handler is an ordinary error. -/
theorem accepts_nil (s : Stage) (Q : Stage → Value → Prop) : Accepts s [] Q := by
  refine accepts_iff.mpr fun u _ k hk heap _ => ⟨fun c e _ => ?_, fun v _ => .of_step fun m _ => ?_, ?_⟩
  · rw [hk]; trivial
  · cases m <;> trivial
  · intro c inner id A R a v _ _ hi raises _
    have : State.perform ⟨c, inner ++ [], heap⟩ id v = State.fail ⟨c, inner ++ [], heap⟩ "unhandled effect" := by
      simp only [State.perform, findHandler_append [] hi, State.findHandler, Option.map_none]
    rw [this]
    exact raises c _ ⟨_, anyReal_lit _ (.string _)⟩

/-- Puts a frame that handles no effects on the pending work. `step` says what the frame does, on all work that accepts `Q`. -/
theorem Accepts.extend {s : Stage} {frame : Frame} {Q Q' : Stage → Value → Prop} (handlerless : ∀ id, State.findHandler id [frame] = none)
    (step : ∀ u, u ≤ s → ∀ k, u.steps = k + 1 → ∀ frames, Accepts u frames Q → ∀ heap, u.Fine heap →
      (∀ c e, IsAny (u.upto k) e → OutSafe u.steps (State.raise ⟨c, frame :: frames, heap⟩ e)) ∧
      ∀ v, Q' (u.upto k) v → Safe u.steps ⟨.value v, frame :: frames, heap⟩) :
    ∀ {frames : List Frame}, Accepts s frames Q → Accepts s (frame :: frames) Q' := by
  generalize hn : s.steps = n
  induction n using Nat.strongRecOn generalizing s with
  | _ n ih =>
    intro frames hf
    refine accepts_iff.mpr fun u hu k hk heap hh => ?_
    obtain ⟨h1, h2⟩ := step u hu k hk frames (hf.mono hu) heap hh
    refine ⟨h1, h2, fun c inner id A R a v hw hv hi raises after => ?_⟩
    have more (outer : List Frame) : inner ++ frame :: outer = (inner ++ [frame]) ++ outer := by simp
    have hi' : State.findHandler id (inner ++ [frame]) = none := by rw [findHandler_append [frame] hi, handlerless]; rfl
    rw [more]
    refine (accepts_iff.mp hf u hu k hk heap hh).2.2 c (inner ++ [frame]) id A R a v hw hv hi' (by rw [← more]; exact raises) fun t ht outer ho => ?_
    rw [← more]
    have less := ht.steps
    have := hu.steps
    simp only [upto] at less
    have hts : t ≤ s := le_trans ht (le_trans (upto_le (by omega)) hu)
    exact after t ht _ (ih t.steps (by omega) (fun u hu => step u (le_trans hu hts)) rfl ho)

end Typekernel.Core.Live
