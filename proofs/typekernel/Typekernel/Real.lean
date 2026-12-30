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

abbrev World := List Slot

/-- What a stage can say about values. -/
inductive Claim where
  /-- The heap is right for the types of its addresses. -/
  | heap (h : List Value)
  /-- `v` is a right value of the data type `d`. -/
  | data (d : Nat) (v : Value)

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

/-! ## `Any` -/

/-- At this stage, the value stands for the term `a` of type `Any`: tests see the same, data has right fields, and untyped calls do not go
wrong. -/
def AnyReal (s : Stage) (a : Term) (v : Value) : Prop :=
  Agrees a v ∧ s.Keeps v ∧ ∀ t : Stage, (_ : t ≤ s) → ∀ vs : List Value, (∀ x ∈ vs, ∃ b, Canon b ∧ ∀ k, (_ : k < t.steps) → AnyReal (t.upto k) b x) →
    ∀ frames : List Frame,
    (∀ u : Stage, (_ : u ≤ t) → ∀ k, (_ : u.steps = k + 1) → ∀ heap, u.Fine heap →
      (∀ c e b, AnyReal (u.upto k) b e → OutSafe u.steps (State.raise ⟨c, frames, heap⟩ e)) ∧
      ∀ x, (∃ b, AnyReal (u.upto k) b x) → Safe u.steps ⟨.value x, frames, heap⟩) →
    ∀ c heap, t.Fine heap → OutSafe t.steps (State.call ⟨c, frames, heap⟩ true v vs)
termination_by s.steps
decreasing_by
  all_goals
    simp only [Stage.upto]
    have := Stage.After.steps ‹t ≤ s›
    first
    | omega
    | (have := Stage.After.steps ‹u ≤ t›; omega)

/-- The pending work can continue with an error and with each value of `Q`. -/
def Accepts (s : Stage) (frames : List Frame) (Q : Stage → Value → Prop) : Prop :=
  ∀ u, u ≤ s → ∀ k, u.steps = k + 1 → ∀ heap, u.Fine heap →
    (∀ c e b, AnyReal (u.upto k) b e → OutSafe u.steps (State.raise ⟨c, frames, heap⟩ e)) ∧
    ∀ v, Q (u.upto k) v → Safe u.steps ⟨.value v, frames, heap⟩

def IsAny (s : Stage) (v : Value) : Prop := ∃ b, AnyReal s b v

/-- An argument of type `Any`. -/
def AnyArg (s : Stage) (v : Value) : Prop := ∃ b, Canon b ∧ s.Later fun u => AnyReal u b v

theorem anyReal_iff {s : Stage} {a : Term} {v : Value} :
    AnyReal s a v ↔ Agrees a v ∧ s.Keeps v ∧ ∀ t, t ≤ s → ∀ vs : List Value, (∀ x ∈ vs, AnyArg t x) → ∀ frames, Accepts t frames IsAny →
      ∀ c heap, t.Fine heap → OutSafe t.steps (State.call ⟨c, frames, heap⟩ true v vs) := by
  rw [AnyReal]
  rfl

theorem AnyReal.agrees {s : Stage} {a : Term} {v : Value} (h : AnyReal s a v) : Agrees a v := (anyReal_iff.mp h).1

theorem AnyReal.lasting (a : Term) (v : Value) : Lasting fun s => AnyReal s a v := by
  intro s t h ht
  simp only [anyReal_iff] at h ⊢
  exact ⟨h.1, fun d c parts e u hu => h.2.1 d c parts e u (le_trans hu ht), fun u hu => h.2.2 u (le_trans hu ht)⟩

theorem Accepts.mono {s t : Stage} {frames : List Frame} {Q : Stage → Value → Prop} (h : Accepts s frames Q) (ht : t ≤ s) :
    Accepts t frames Q := fun u hu => h u (le_trans hu ht)

/-- As `weaken`, for a reason that holds only from this stage on. -/
theorem Accepts.weakenFrom {s : Stage} {frames : List Frame} {Q Q' : Stage → Value → Prop} (h : Accepts s frames Q)
    (hQ : ∀ u v, u ≤ s → Q' u v → Q u v) : Accepts s frames Q' :=
  fun u hu k hk heap hh => ⟨(h u hu k hk heap hh).1,
    fun v hv => (h u hu k hk heap hh).2 v (hQ _ v (le_trans (upto_le (by omega)) hu) hv)⟩

theorem Accepts.weaken {s : Stage} {frames : List Frame} {Q Q' : Stage → Value → Prop} (h : Accepts s frames Q)
    (hQ : ∀ u v, Q' u v → Q u v) : Accepts s frames Q' :=
  fun u hu k hk heap hh => ⟨(h u hu k hk heap hh).1, fun v hv => (h u hu k hk heap hh).2 v (hQ _ v hv)⟩

theorem Accepts.raises {s : Stage} {frames : List Frame} {Q : Stage → Value → Prop} (h : Accepts s frames Q) {heap : List Value}
    (hh : s.Fine heap) (c : Control) {e : Value} {b : Term} (he : s.Later fun u => AnyReal u b e) :
    OutSafe s.steps (State.raise ⟨c, frames, heap⟩ e) := by
  cases hs : s.steps with
  | zero => trivial
  | succ k =>
    have := (h s (le_refl s) k hs heap hh).1 c e b (he k (by omega))
    rwa [hs] at this

theorem Accepts.value {s : Stage} {frames : List Frame} {Q : Stage → Value → Prop} (h : Accepts s frames Q) {heap : List Value}
    (hh : s.Fine heap) {v : Value} (hv : s.Later fun u => Q u v) : Safe s.steps ⟨.value v, frames, heap⟩ := by
  cases hs : s.steps with
  | zero => exact safe_zero _
  | succ k =>
    have := (h s (le_refl s) k hs heap hh).2 v (hv k (by omega))
    rwa [hs] at this

theorem accepts_nil (s : Stage) (Q : Stage → Value → Prop) : Accepts s [] Q := by
  intro u _ k hk heap _
  rw [hk]
  refine ⟨fun c e b _ => trivial, fun v _ => .of_step fun m _ => ?_⟩
  cases m <;> trivial

theorem anyReal_lit (s : Stage) : ∀ l : Lit, AnyReal s (lit l) (.lit l) := by
  generalize hn : s.steps = n
  induction n using Nat.strongRecOn generalizing s with
  | _ n ih =>
    intro l
    refine anyReal_iff.mpr ⟨⟨_, _, .refl _, rfl, rfl⟩, fun _ _ _ h => (by cases h), fun t ht vs _ frames h c heap hh => ?_⟩
    obtain ⟨message, hm⟩ := wrong_count ⟨c, frames, heap⟩ (v := .lit l) (vs := vs) (by simp [Value.arity])
    rw [hm]
    have := ht.steps
    exact h.raises hh c (b := lit (.string message)) fun k hk => ih k (by omega) (t.upto k) rfl _

theorem Accepts.fail {s : Stage} {frames : List Frame} {Q : Stage → Value → Prop} (h : Accepts s frames Q) {heap : List Value}
    (hh : s.Fine heap) (c : Control) (message : String) : OutSafe s.steps (State.fail ⟨c, frames, heap⟩ message) :=
  h.raises hh c fun _ _ => anyReal_lit _ (.string message)

end Typekernel
