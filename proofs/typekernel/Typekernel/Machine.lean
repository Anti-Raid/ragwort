import Typekernel.Values

/-!
# Running programs

What it means that a run does not go wrong, and what a value has to do in the rest of a run.

A value in the heap can be a function that reads the same heap, so a definition of a right value would mention itself. The definitions
therefore count steps: `n` says for how many steps of the machine a value has to behave well.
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
  /-- `right n W claim`: for `n` steps, the claim holds if `W` are the types of the heap. `Live/Heap.lean` gives the real definition. -/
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

open Term Stage

def Slot.type : Slot → Term
  | .box A | .cell A => A
  | .effect _ _ | .mark => base .any

/-- What the address may hold besides a value of its type. -/
def Slot.allows : Slot → Value → Prop
  | .box _, _ => False
  | .cell _, v => v = .hole
  | .effect _ _, _ | .mark, _ => True

namespace Stage

/-- The stage after a new address was added. -/
def grow (s : Stage) (slot : Slot) : Stage := { s with world := s.world ++ [slot] }

theorem grow_le (s : Stage) (slot : Slot) : s.grow slot ≤ s := ⟨⟨[slot], rfl⟩, Nat.le_refl _, fun _ _ _ _ => Iff.rfl⟩

end Stage

open Term Stage

/-! ## Results -/

/-- With one step left, what holds after it holds later. -/
theorem Lasting.after {Q : Stage → Prop} (hQ : Lasting Q) {s : Stage} {k : Nat} (hs : s.steps = k + 1) (h : Q (s.upto k)) : s.Later Q :=
  fun i hi => hQ _ _ h ⟨⟨[], by simp [upto]⟩, by simp only [upto]; omega, fun _ _ _ _ => Iff.rfl⟩

end Typekernel
