import Typekernel.Values

/-!
# Which values stand for which terms

Types can mention terms, but a running program has values. This file says when a value of the machine stands for a term, first for `Any`.
`Model.lean` does the same for the other types.

A value of type `Any` can be a function that takes an `Any`, so the definition would mention itself. It therefore counts steps: `n` says
for how many steps of the machine the value has to behave well.
-/

namespace Typekernel

open Term

/-! ## Runs that do not go wrong -/

/-- The first `n - 1` steps do not go wrong. With one step less than `n`, a value needs to be right only once it is used. -/
def Safe (n : Nat) (s : State) : Prop := ∀ m, m < n → State.run m s ≠ .wrong

def OutSafe : Nat → Outcome → Prop
  | 0, _ => True
  | n + 1, .next s => Safe (n + 1) s
  | _ + 1, .wrong => False
  | _ + 1, _ => True

theorem safe_zero (s : State) : Safe 0 s := fun _ h => absurd h (Nat.not_lt_zero _)

theorem outSafe_next {n : Nat} {s : State} : OutSafe n (.next s) ↔ Safe n s := by
  cases n with
  | zero => exact ⟨fun _ => safe_zero s, fun _ => trivial⟩
  | succ => exact Iff.rfl

theorem safe_succ {n : Nat} {s : State} : Safe (n + 1) s ↔ OutSafe n s.step := by
  constructor
  · intro h
    cases n with
    | zero => trivial
    | succ n =>
      cases hs : s.step with
      | next s' =>
        intro m hm
        have := h (m + 1) (Nat.succ_lt_succ hm)
        simpa only [State.run, hs] using this
      | wrong => exact h 1 (by omega) (by simp only [State.run, hs])
      | done | raised => trivial
  · intro h m hm
    cases m with
    | zero => intro h; cases h
    | succ m =>
      cases n with
      | zero => omega
      | succ n =>
        simp only [State.run]
        cases hs : s.step with
        | next s' => rw [hs] at h; exact h m (Nat.lt_of_succ_lt_succ hm)
        | wrong => rw [hs] at h; exact h.elim
        | done | raised => intro h; cases h

/-- To run for `n` steps, take one step and run for fewer. -/
theorem Safe.of_step {n : Nat} {s : State} (h : ∀ k, n = k + 1 → OutSafe k s.step) : Safe n s := by
  cases n with
  | zero => exact safe_zero s
  | succ n => exact safe_succ.mpr (h n rfl)

/-! ## Stages

A value in the heap can be a function that reads the same heap. What a value has to do is therefore said for a stage of a run: the
number of steps that are left, and the types of what the heap holds. A value in the heap only has to be right for fewer steps. -/

/-- The type of an address. -/
inductive Slot where
  | box (A : Term)
  /-- An assigned or `letrec` variable, which can still be without a value. -/
  | cell (A : Term)
  /-- An effect with requests of type `Q`. The function `R` gives the type of the answer to each request. -/
  | effect (Q R : Term)
  /-- Something that only the machine reads. -/
  | mark

abbrev World := List Slot

/-- What a stage can say about values. -/
inductive Claim where
  /-- The heap is right for the types of its addresses. -/
  | heap (h : List Value)
  /-- `v` is a right value of the data type `d`. -/
  | data (d : Nat) (v : Value)
  /-- `parts` are right values for the fields `fs` of constructor `c` of the type `d` with the parameters `ps`. -/
  | fields (d c : Nat) (ps fs : Term) (parts : List Value)
  /-- As soon as one step is taken, `v` stands for some term of type `A`. -/
  | value (A : Term) (v : Value)
  /-- The same for the term `a`. -/
  | stands (A a : Term) (v : Value)

structure Stage where
  /-- `right n W claim`: for `n` steps, the claim holds if `W` are the types of the heap. `Heap.lean` gives the real definition. -/
  right : Nat → World → Claim → Prop
  world : World
  steps : Nat

namespace Stage

/-- `t ≤ s`: the stage `t` can come after `s`. The heap can only grow, and types of addresses never change. -/
structure After (t s : Stage) : Prop where
  world : ∃ more, t.world = s.world ++ more
  steps : t.steps ≤ s.steps
  right : ∀ m, m ≤ t.steps → ∀ W claim, t.right m W claim ↔ s.right m W claim

instance : LE Stage := ⟨After⟩

theorem le_refl (s : Stage) : s ≤ s := ⟨⟨[], by simp⟩, Nat.le_refl _, fun _ _ _ _ => Iff.rfl⟩

theorem le_trans {u t s : Stage} (h : u ≤ t) (h' : t ≤ s) : u ≤ s := by
  obtain ⟨⟨a, ha⟩, hs, hh⟩ := h
  obtain ⟨⟨b, hb⟩, hs', hh'⟩ := h'
  exact ⟨⟨b ++ a, by rw [ha, hb, List.append_assoc]⟩, Nat.le_trans hs hs',
    fun m hm W h => (hh m hm W h).trans (hh' m (Nat.le_trans hm hs) W h)⟩

/-- The same stage with only `k` steps left. -/
def upto (s : Stage) (k : Nat) : Stage := { s with steps := k }

theorem upto_le {s : Stage} {k : Nat} (h : k ≤ s.steps) : s.upto k ≤ s := ⟨⟨[], by simp [upto]⟩, h, fun _ _ _ _ => Iff.rfl⟩

theorem upto_mono {t s : Stage} (h : t ≤ s) {k : Nat} (hk : k ≤ t.steps) : t.upto k ≤ s.upto k :=
  ⟨h.world, Nat.le_refl k, fun m hm => h.right m (Nat.le_trans hm hk)⟩

theorem lookup {t s : Stage} (h : t ≤ s) {a : Nat} {slot : Slot} (ha : s.world[a]? = some slot) : t.world[a]? = some slot := by
  obtain ⟨more, hw⟩ := h.world
  rw [hw, List.getElem?_append_left (List.getElem?_eq_some_iff.mp ha).1]
  exact ha

/-- The heap is right at this stage. -/
def Fine (s : Stage) (h : List Value) : Prop := s.right s.steps s.world (.heap h)

/-- If the value is data, then it is right from this stage on. -/
def Keeps (s : Stage) (v : Value) : Prop := ∀ d c parts, v = .data d c parts → ∀ t, t ≤ s → t.right t.steps t.world (.data d v)

/-- At the stage `w`, which comes after `s`, the value answers a request of an effect whose answers have the type `R`. -/
def Answers (s : Stage) (R : Term) (w : Stage) (v : Value) : Prop := s.right (w.steps + 1) w.world (.value R v)

/-- Something holds as soon as one step is taken. -/
def Later (s : Stage) (Q : Stage → Prop) : Prop := ∀ k, k < s.steps → Q (s.upto k)

end Stage

open Stage

/-- What holds at a stage holds at each later one. -/
def Lasting (Q : Stage → Prop) : Prop := ∀ s t, Q s → t ≤ s → Q t

theorem Stage.Later.mono {Q : Stage → Prop} (hQ : Lasting Q) {s t : Stage} (h : s.Later Q) (ht : t ≤ s) : t.Later Q :=
  fun k hk => hQ _ _ (h k (Nat.lt_of_lt_of_le hk ht.steps)) (upto_mono ht (Nat.le_of_lt hk))

theorem Stage.Later.now {Q : Stage → Prop} (hQ : Lasting Q) {s u : Stage} (h : s.Later Q) (hu : u ≤ s) (hs : u.steps < s.steps) : Q u :=
  hQ _ _ (h u.steps hs) ⟨hu.world, Nat.le_refl _, hu.right⟩

theorem Lasting.later {Q : Stage → Prop} (hQ : Lasting Q) {s : Stage} (h : Q s) : s.Later Q := fun _ hk => hQ _ _ h (upto_le (Nat.le_of_lt hk))

/-! ## Pending work -/

/-- The pending work can continue with an error of `E`, with each value of `Q`, and with each request for an effect.

A request comes from code in more pending work `inner`, which has no handler for the effect. A handler in `frames` keeps `inner` in a
continuation and can put it on top of other work later. So `inner` has to turn all work that accepts `Q` into work that accepts the
answer. That matters only after a step, so the definition does not go in circles. -/
def AcceptsAt (E Q : Stage → Value → Prop) (s : Stage) (frames : List Frame) : Prop :=
  ∀ u : Stage, (_ : u ≤ s) → ∀ k, (_ : u.steps = k + 1) → ∀ heap, u.Fine heap →
    (∀ c e, E (u.upto k) e → OutSafe u.steps (State.raise ⟨c, frames, heap⟩ e)) ∧
    (∀ v, Q (u.upto k) v → Safe u.steps ⟨.value v, frames, heap⟩) ∧
    ∀ c inner id A R a v, u.world[id]? = some (.effect A R) → u.right u.steps u.world (.stands A a v) → State.findHandler id inner = none →
      (∀ c e, E (u.upto k) e → OutSafe u.steps (State.raise ⟨c, inner ++ frames, heap⟩ e)) →
      (∀ t : Stage, (_ : t ≤ u.upto k) → ∀ outer, AcceptsAt E Q t outer → AcceptsAt E (u.Answers (Term.answerTo R a)) t (inner ++ outer)) →
      OutSafe u.steps (State.perform ⟨c, inner ++ frames, heap⟩ id v)
termination_by s.steps
decreasing_by
  all_goals
    have h1 := Stage.After.steps ‹u ≤ s›
    have h2 := Stage.After.steps ‹t ≤ u.upto k›
    simp only [Stage.upto] at h2
    omega

/-- Only what holds with fewer steps matters. -/
theorem acceptsAt_congr : ∀ {n : Nat} {s : Stage} {E E' Q Q' : Stage → Value → Prop} {frames : List Frame}, s.steps ≤ n →
    (∀ u v, u.steps < n → (E u v ↔ E' u v)) → (∀ u v, u.steps < n → (Q u v ↔ Q' u v)) → AcceptsAt E Q s frames → AcceptsAt E' Q' s frames := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro s E E' Q Q' frames hs hE hQ h
    rw [AcceptsAt] at h ⊢
    intro u hu k hk heap hh
    have hsteps := hu.steps
    obtain ⟨h1, h2, h3⟩ := h u hu k hk heap hh
    have hE' (e : Value) : E (u.upto k) e ↔ E' (u.upto k) e := hE _ e (by simp only [upto]; omega)
    refine ⟨fun c e he => h1 c e ((hE' e).mpr he), fun v hv => h2 v ((hQ _ v (by simp only [upto]; omega)).mpr hv), ?_⟩
    intro c inner id A R a v hw hv hi raises after
    refine h3 c inner id A R a v hw hv hi (fun c e he => raises c e ((hE' e).mp he)) fun t ht outer ho => ?_
    have less := ht.steps
    simp only [upto] at less
    have hE (u : Stage) (v : Value) (h : u.steps < k) : E u v ↔ E' u v := hE u v (by omega)
    have := after t ht outer (ih k (by omega) less hE (fun u v h => hQ u v (by omega)) ho)
    exact ih k (by omega) less (fun u v h => (hE u v h).symm) (fun _ _ _ => Iff.rfl) this

/-! ## `Any` -/

/-- At this stage, the value stands for the term `a` of type `Any`: tests see the same, data has right fields, and untyped calls do not go
wrong. What untyped code reads from it is an `Any` again, and what untyped code can write has the type `Any`. -/
def AnyReal (s : Stage) (a : Term) (v : Value) : Prop :=
  Agrees a v ∧ s.Keeps v ∧
  ((∀ n, v = .box n → ∃ A, s.world[n]? = some (.box A) ∧ Join (base .any) A) ∧
    (∀ n, v = .effect n → ∃ Q R, s.world[n]? = some (.effect Q R) ∧ Join (base .any) Q ∧ Join (constant (base .any) (base .any)) R) ∧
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
  effect : ∀ n, v = .effect n → ∃ Q R, s.world[n]? = some (.effect Q R) ∧ Join (base .any) Q ∧ Join (constant (base .any) (base .any)) R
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

end Typekernel
