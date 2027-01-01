import Typekernel.Run

/-!
# Conversions that are left out

The kernel sees a struct that becomes a record as a new value, built from some fields of the struct. The program that runs has no such step and
passes the struct itself. This file compares the two runs.

A record keeps a field at the same place as the struct does, and has a hole at each place that it does not show. So a place stands for the name of
a field, by which the runtime finds it.
-/

namespace Typekernel.LeaveOut

open Term

/-- A variable, or a field of a path. -/
inductive Path : Term → Prop where
  | var (i : Nat) : Path (.var i)
  | field (i : Nat) {p : Term} : Path p → Path (.node (.field i) p (.atom .done))

variable (record : Nat → Bool)

section
variable (read struct : Term → Prop)

mutual

/-- `t` is the path `p`, or builds a record from it. `read` holds for each path that is read, and `struct` for each path that becomes a
record. -/
inductive Conv : Term → Term → Prop where
  | keep {p : Term} : Path p → read p → Conv p p
  | build {r c ε cells args p} : record r = true → Path p → struct p → Picks p 0 cells args →
      Conv (.node (.app ε) (.atom (.ctor r c cells)) args) p

/-- The arguments for the fields of a record from place `i` on: each is a hole or the same field of `p`, which can become a record as well. -/
inductive Picks : Term → Nat → List Bool → Term → Prop where
  | done {p i} : Picks p i [] (.atom .done)
  | hide {p i cells a rest} : Picks p (i + 1) cells rest → Picks p i (false :: cells) (.node (.arg .erased) a rest)
  | show {p i cells π t rest} : π ≠ .erased → Conv t (.node (.field i) p (.atom .done)) → Picks p (i + 1) cells rest →
      Picks p i (false :: cells) (.node (.arg π) t rest)

end
end

/-- `u` is the program `t` with some conversions left out. -/
inductive Out : Term → Term → Prop where
  | var (i : Nat) : Out (.var i) (.var i)
  | atom (a : Atom) : Out (.atom a) (.atom a)
  | node (g : Tag) {a b a' b'} : Out a a' → Out b b' → Out (.node g a b) (.node g a' b')
  | bind (g : Binder) {a b a' b'} : Out a a' → Out b b' → Out (.bind g a b) (.bind g a' b')
  | leave {r c ε cells args p} : Conv record (fun _ => True) (fun _ => True) (.node (.app ε) (.atom (.ctor r c cells)) args) p →
      Out (.node (.app ε) (.atom (.ctor r c cells)) args) p

/-- The arms of a handler. -/
inductive OutArms : List (Nat × Term) → List (Nat × Term) → Prop where
  | nil : OutArms [] []
  | cons (id : Nat) {t u ts us} : Out record t u → OutArms ts us → OutArms ((id, t) :: ts) ((id, u) :: us)

mutual

/-- The first value stands in the run with all conversions where the second one stands in the run without them. -/
inductive Same : Value → Value → Prop where
  | lit (l : Lit) : Same (.lit l) (.lit l)
  | prim (p : Prim) : Same (.prim p) (.prim p)
  | closure {env env' t u} : Sames env env' → Out record t u → Same (.closure env t) (.closure env' u)
  | cell (a : Nat) : Same (.cell a) (.cell a)
  | fix (n : Nat) {f f'} : Same f f' → Same (.fix n f) (.fix n f')
  | again (n : Nat) {f f'} : Same f f' → Same (.again n f) (.again n f')
  | ctor (d c : Nat) (cells : List Bool) : Same (.ctor d c cells) (.ctor d c cells)
  | isData (d : Nat) : Same (.isData d) (.isData d)
  | data (d c : Nat) {parts parts'} : Sames parts parts' → Same (.data d c parts) (.data d c parts')
  /-- A record and the struct that it was made from. -/
  | shown {r c d c' parts parts'} : record r = true → Shows parts parts' → Same (.data r c parts) (.data d c' parts')
  | box (a : Nat) : Same (.box a) (.box a)
  | effect (id : Nat) : Same (.effect id) (.effect id)
  | resume {fs fs'} (used : Nat) : SameFrames fs fs' → Same (.resume fs used) (.resume fs' used)
  | escape {fs fs'} : SameFrames fs fs' → Same (.escape fs) (.escape fs')
  | hole : Same .hole .hole
  | lock (as : List Nat) : Same (.lock as) (.lock as)

inductive Sames : List Value → List Value → Prop where
  | nil : Sames [] []
  | cons {v w vs ws} : Same v w → Sames vs ws → Sames (v :: vs) (w :: ws)

/-- Each part of a record is a hole, or a part at the same place that cannot change. -/
inductive Shows : List Value → List Value → Prop where
  | nil {ws} : Shows [] ws
  | hide {w vs ws} : Shows vs ws → Shows (.hole :: vs) (w :: ws)
  | over {vs} : Shows vs [] → Shows (.hole :: vs) []
  | show {v w vs ws} : Same v w → (∀ a, v ≠ .cell a) → Shows vs ws → Shows (v :: vs) (w :: ws)

inductive SameFrame : Frame → Frame → Prop where
  | callee (checked : Bool) {env env' t u} : Sames env env' → Out record t u → SameFrame (.callee checked env t) (.callee checked env' u)
  | argument (checked : Bool) {env env' f f' done done' t u} : Sames env env' → Same f f' → Sames done done' → Out record t u →
      SameFrame (.argument checked env f done t) (.argument checked env' f' done' u)
  | applied {v w} : Same v w → SameFrame (.applied v) (.applied w)
  | tied {vs ws} : Sames vs ws → SameFrame (.tied vs) (.tied ws)
  | fix (n : Nat) : SameFrame (.fix n) (.fix n)
  | test {env env' t u} : Sames env env' → Out record t u → SameFrame (.test env t) (.test env' u)
  | cases (n : Nat) {env env' t u} : Sames env env' → Out record t u → SameFrame (.cases n env t) (.cases n env' u)
  | field (i : Nat) : SameFrame (.field i) (.field i)
  | fetch {v w} : Same v w → SameFrame (.fetch v) (.fetch w)
  | setField (i : Nat) {env env' t u} : Sames env env' → Out record t u → SameFrame (.setField i env t) (.setField i env' u)
  | store (i : Nat) {v w} : Same v w → SameFrame (.store i v) (.store i w)
  | letIn (assigned : Bool) {env env' t u} : Sames env env' → Out record t u → SameFrame (.letIn assigned env t) (.letIn assigned env' u)
  | recIn (a : Nat) {env env' t u} : Sames env env' → Out record t u → SameFrame (.recIn a env t) (.recIn a env' u)
  | assign (a : Nat) : SameFrame (.assign a) (.assign a)
  | performed {env env' t u} : Sames env env' → Out record t u → SameFrame (.performed env t) (.performed env' u)
  | request {v w} : Same v w → SameFrame (.request v) (.request w)
  | arms {env env' t u rest rest' body body' done done'} : Sames env env' → Out record t u → Out record rest rest' → Out record body body' →
      OutArms record done done' → SameFrame (.arms env t rest body done) (.arms env' u rest' body' done')
  | handler {env env' ts us} : Sames env env' → OutArms record ts us → SameFrame (.handler env ts) (.handler env' us)
  | guard {env env' t u} : Sames env env' → Out record t u → SameFrame (.guard env t) (.guard env' u)
  | assert (b : Base) : SameFrame (.assert b) (.assert b)

inductive SameFrames : List Frame → List Frame → Prop where
  | nil : SameFrames [] []
  | cons {f g fs gs} : SameFrame f g → SameFrames fs gs → SameFrames (f :: fs) (g :: gs)

end

inductive SameControl : Control → Control → Prop where
  | eval {env env' t u} : Sames record env env' → Out record t u → SameControl (.eval env t) (.eval env' u)
  | value {v w} : Same record v w → SameControl (.value v) (.value w)

structure SameState (s s' : State) : Prop where
  control : SameControl record s.control s'.control
  frames : SameFrames record s.frames s'.frames
  heap : Sames record s.heap s'.heap

/-- The run with all conversions never goes `wrong`, see `Live.never_wrong`, so nothing is said about that. -/
def SameOutcome : Outcome → Outcome → Prop
  | .wrong, _ => True
  | .next s, .next s' => SameState record s s'
  | .done v, .done w => Same record v w
  | .raised v, .raised w => Same record v w
  | _, _ => False

variable {record}

/-! ## Lists -/

theorem Sames.length {vs ws} (h : Sames record vs ws) : vs.length = ws.length := by
  induction vs generalizing ws with
  | nil => cases h; rfl
  | cons _ _ ih => cases h with | cons _ h => simp [ih h]

theorem Sames.get {vs ws} (h : Sames record vs ws) (i : Nat) :
    (vs[i]? = none ∧ ws[i]? = none) ∨ ∃ v w, vs[i]? = some v ∧ ws[i]? = some w ∧ Same record v w := by
  induction vs generalizing ws i with
  | nil => cases h; exact .inl ⟨by simp, by simp⟩
  | cons v vs ih =>
    cases h with
    | cons hv h =>
      cases i with
      | zero => exact .inr ⟨_, _, rfl, rfl, hv⟩
      | succ i => simpa using ih h i

theorem Sames.append {vs ws vs' ws'} (h : Sames record vs ws) (h' : Sames record vs' ws') : Sames record (vs ++ vs') (ws ++ ws') := by
  induction vs generalizing ws with
  | nil => cases h; exact h'
  | cons _ _ ih => cases h with | cons hv h => exact .cons hv (ih h)

theorem Sames.one {v w} (h : Same record v w) : Sames record [v] [w] := .cons h .nil

theorem Sames.take {vs ws} (h : Sames record vs ws) (n : Nat) : Sames record (vs.take n) (ws.take n) := by
  induction vs generalizing ws n with
  | nil => cases h; simp; exact .nil
  | cons _ _ ih =>
    cases h with
    | cons hv h => cases n with
      | zero => exact .nil
      | succ n => exact .cons hv (ih h n)

theorem Sames.drop {vs ws} (h : Sames record vs ws) (n : Nat) : Sames record (vs.drop n) (ws.drop n) := by
  induction vs generalizing ws n with
  | nil => cases h; simp; exact .nil
  | cons _ _ ih =>
    cases h with
    | cons hv h => cases n with
      | zero => exact .cons hv h
      | succ n => exact ih h n

theorem Sames.set {vs ws} (h : Sames record vs ws) (i : Nat) {v w} (hv : Same record v w) : Sames record (vs.set i v) (ws.set i w) := by
  induction vs generalizing ws i with
  | nil => cases h; exact .nil
  | cons _ _ ih =>
    cases h with
    | cons h₁ h => cases i with
      | zero => exact .cons hv h
      | succ i => exact .cons h₁ (ih h i)

theorem SameFrames.append {fs gs fs' gs'} (h : SameFrames record fs gs) (h' : SameFrames record fs' gs') : SameFrames record (fs ++ fs') (gs ++ gs') := by
  induction fs generalizing gs with
  | nil => cases h; exact h'
  | cons _ _ ih => cases h with | cons hf h => exact .cons hf (ih h)

theorem OutArms.append {ts us ts' us'} (h : OutArms record ts us) (h' : OutArms record ts' us') : OutArms record (ts ++ ts') (us ++ us') := by
  induction h with
  | nil => exact h'
  | cons id ht _ ih => exact .cons id ht ih

/-! ## The parts of values -/

theorem same_contents {heap heap'} (hh : Sames record heap heap') {vs ws} (h : Sames record vs ws) :
    Sames record (State.contents heap vs) (State.contents heap' ws) := by
  induction vs generalizing ws with
  | nil => cases h; exact .nil
  | cons v vs ih =>
    cases h with
    | cons hv h =>
      have rest := ih h
      cases hv
      case cell a =>
        refine .cons ?_ rest
        rcases hh.get a with ⟨h1, h2⟩ | ⟨v, w, h1, h2, h3⟩
        · simp only [List.getD, h1, h2]; exact .hole
        · simp only [List.getD, h1, h2]; exact h3
      all_goals exact .cons (by first | exact .shown ‹_› ‹_› | (constructor! <;> assumption)) rest

theorem contents_get {heap : List Value} : ∀ {vs : List Value} {i : Nat} {v : Value}, vs[i]? = some v → (∀ a, v ≠ .cell a) →
    (State.contents heap vs)[i]? = some v
  | [], _, _, h, _ => by simp at h
  | w :: vs, 0, v, h, hc => by
    simp at h
    subst h
    cases w <;> first | rfl | exact absurd rfl (hc _)
  | w :: vs, i + 1, v, h, hc => by
    have := contents_get (heap := heap) (vs := vs) (i := i) (by simpa using h) hc
    cases w <;> simpa [State.contents] using this

/-- What a record shows at a place is what the struct has there. -/
theorem Shows.get {vs ws} (h : Shows record vs ws) : ∀ {i : Nat} {v : Value}, vs[i]? = some v → v ≠ .hole →
    (∀ a, v ≠ .cell a) ∧ ∃ w, ws[i]? = some w ∧ Same record v w := by
  induction vs generalizing ws with
  | nil => intro i v hv; simp at hv
  | cons v₀ vs ih =>
    intro i v hv hole
    cases i with
    | zero =>
      simp at hv
      subst hv
      cases h with
      | hide | over => exact absurd rfl hole
      | «show» hs hc _ => exact ⟨hc, _, rfl, hs⟩
    | succ i =>
      have hv : vs[i]? = some v := by simpa using hv
      cases h with
      | hide h | «show» _ _ h => simpa using ih h hv hole
      | over h =>
        obtain ⟨_, w, hw, _⟩ := ih h hv hole
        simp at hw

theorem Shows.contents_get {heap heap' vs ws} (h : Shows record vs ws) {i : Nat} {v : Value} (hv : (State.contents heap vs)[i]? = some v)
    (hole : v ≠ .hole) : ∃ w, (State.contents heap' ws)[i]? = some w ∧ Same record v w := by
  have plain : ∀ {vs ws}, Shows record vs ws → State.contents heap vs = vs := by
    intro vs
    induction vs with
    | nil => intros; rfl
    | cons v vs ih =>
      intro ws h
      cases h with
      | hide h | over h => simp [State.contents, ih h]
      | «show» _ hc h => cases v <;> first | exact absurd rfl (hc _) | simp [State.contents, ih h]
  rw [plain h] at hv
  obtain ⟨hc, w, hw, hs⟩ := h.get hv hole
  refine ⟨w, LeaveOut.contents_get hw ?_, hs⟩
  rintro a rfl
  cases hs
  exact hc _ rfl

theorem same_cells {vs ws} (h : Sames record vs ws) : vs.map State.isCell = ws.map State.isCell := by
  induction vs generalizing ws with
  | nil => cases h; rfl
  | cons _ _ ih => cases h with | cons hv h => simp only [List.map, ih h]; cases hv <;> rfl

theorem same_addresses {vs ws} (h : Sames record vs ws) : State.addresses vs = State.addresses ws := by
  induction vs generalizing ws with
  | nil => cases h; rfl
  | cons _ _ ih => cases h with | cons hv h => cases hv <;> simp [State.addresses, ih h]

theorem same_locked {heap heap'} (h : Sames record heap heap') (a : Nat) : State.isLocked heap a = State.isLocked heap' a := by
  unfold State.isLocked
  induction heap generalizing heap' with
  | nil => cases h; rfl
  | cons _ _ ih => cases h with | cons hv h => simp only [List.any_cons, ih h]; cases hv <;> rfl

theorem same_allocate : ∀ {vs ws} {cells : List Bool} {heap heap'}, Sames record vs ws → Sames record heap heap' →
    Sames record (State.allocate heap vs cells).1 (State.allocate heap' ws cells).1 ∧
    Sames record (State.allocate heap vs cells).2 (State.allocate heap' ws cells).2 := by
  intro vs
  induction vs with
  | nil => intro ws cells heap heap' h hh; cases h; exact ⟨.nil, hh⟩
  | cons v vs ih =>
    intro ws cells heap heap' h hh
    cases h with
    | cons hv h =>
      cases cells with
      | nil => exact ⟨.nil, hh⟩
      | cons cell cells =>
        cases cell with
        | false => obtain ⟨h1, h2⟩ := ih (cells := cells) h hh; exact ⟨.cons hv h1, h2⟩
        | true =>
          obtain ⟨h1, h2⟩ := ih (cells := cells) h (hh.append (.one hv))
          refine ⟨?_, h2⟩
          show Sames record (.cell heap.length :: _) (.cell heap'.length :: _)
          rw [hh.length]
          exact .cons (.cell _) h1

theorem allocate_plain : ∀ {vs : List Value} {cells : List Bool} {heap : List Value}, vs.length = cells.length → (∀ c ∈ cells, c = false) →
    State.allocate heap vs cells = (vs, heap)
  | [], [], _, _, _ => rfl
  | v :: vs, c :: cells, heap, h, hc => by
    have : c = false := hc c (by simp)
    subst this
    simp [State.allocate, allocate_plain (heap := heap) (by simpa using h) (fun c h => hc c (by simp [h]))]

/-! ## What has to hold in the run with all conversions

The rules of the kernel see to it: a conversion is total, and no record type is open to untyped code. -/

/-- The value, unless reading it can go wrong or give something else later. -/
def fixed : Option Value → Option Value
  | some .hole | some (.cell _) | none => none
  | some v => some v

/-- The value of a path that reads nothing that can change. -/
def found (env : List Value) : Term → Option Value
  | .var i => fixed env[i]?
  | .node (.field i) p _ =>
    match found env p with
    | some (.data _ _ parts) => fixed parts[i]?
    | _ => none
  | _ => none

def IsRecord (record : Nat → Bool) (v : Value) : Prop := ∃ r c parts, v = .data r c parts ∧ record r = true

/-- The operations that untyped code uses on structs, and those of the host. -/
def untyped : Value → Bool
  | .prim .write | .prim .freeze | .prim .copyTable | .prim (.host ..) | .isData _ => true
  | _ => false

/-- The arguments of a call, if no other argument has to be evaluated. -/
def lastArgs : List Value → Term → Option (List Value)
  | done, .atom .done => some done
  | done, .node (.arg .erased) _ rest => lastArgs (done ++ [.hole]) rest
  | _, _ => none

/-- The call that the next step makes. -/
def calls (s : State) : Option (Value × List Value) :=
  match s.control, s.frames with
  | .value v, .callee _ _ args :: _ => (lastArgs [] args).map (v, ·)
  | .value v, .argument _ _ f done rest :: _ => (lastArgs (done ++ [v]) rest).map (f, ·)
  | .value v, .applied a :: _ => some (v, [a])
  | .value v, .tied as :: _ => some (v, as)
  | _, _ => none

/-- The path is read without anything that can change. -/
abbrev Reads (env : List Value) (q : Term) : Prop := ∃ v, found env q = some v

/-- The path is a struct as well. -/
abbrev Structs (env : List Value) (q : Term) : Prop := ∃ d c parts, found env q = some (.data d c parts)

structure Fine (record : Nat → Bool) (s : State) : Prop where
  /-- A conversion reads only fields that exist and cannot change. -/
  total : ∀ env r c ε cells args p, s.control = .eval env (.node (.app ε) (.atom (.ctor r c cells)) args) →
    Conv record (fun _ => True) (fun _ => True) (.node (.app ε) (.atom (.ctor r c cells)) args) p →
    Conv record (Reads env) (Structs env) (.node (.app ε) (.atom (.ctor r c cells)) args) p
  /-- No untyped operation gets a record. -/
  closed : ∀ f as, calls s = some (f, as) → untyped f = true → ∀ v ∈ as, ¬ IsRecord record v
  notFetched : ∀ v key rest, s.control = .value v → s.frames = .fetch key :: rest → ¬ IsRecord record v
  /-- Typed code reads a record by its fields, and never with `match`. -/
  notMatched : ∀ v n env arms rest, s.control = .value v → s.frames = .cases n env arms :: rest → ¬ IsRecord record v

/-- An operation of the host gives the same in both runs, if it gets no record. -/
def HostSame (record : Nat → Bool) : Prop := ∀ name (s s' : State) vs ws, SameFrames record s.frames s'.frames → Sames record s.heap s'.heap →
  Sames record vs ws → (∀ v ∈ vs, ¬ IsRecord record v) → State.hostResult name s vs = State.hostResult name s' ws

/-! ## Conversions -/

theorem fixed_some {o : Option Value} {v : Value} (h : fixed o = some v) : o = some v ∧ v ≠ .hole ∧ ∀ a, v ≠ .cell a := by
  unfold fixed at h
  split at h <;> cases h
  rename_i h1 h2
  exact ⟨rfl, fun e => h1 (by rw [e]), fun a e => h2 a (by rw [e])⟩

theorem fixed_of {v : Value} (h : v ≠ .hole) (hc : ∀ a, v ≠ .cell a) : fixed (some v) = some v := by
  cases v <;> first | rfl | exact absurd rfl h | exact absurd rfl (hc _)

theorem Same.plain {v w} (h : Same record v w) (hole : v ≠ .hole) (hc : ∀ a, v ≠ .cell a) : w ≠ .hole ∧ ∀ a, w ≠ .cell a := by
  cases h <;> simp_all

theorem found_same {env env'} (he : Sames record env env') {p} (hp : Path p) : ∀ {v}, found env p = some v →
    ∃ w, found env' p = some w ∧ Same record v w := by
  induction hp with
  | var i =>
    intro v h
    obtain ⟨h, hole, hc⟩ := fixed_some h
    rcases he.get i with ⟨h1, _⟩ | ⟨v', w, h1, h2, hs⟩
    · simp [h1] at h
    · rw [h1] at h
      cases h
      have := hs.plain hole hc
      exact ⟨w, by simp only [found, h2]; exact fixed_of this.1 this.2, hs⟩
  | field i hp ih =>
    intro v h
    simp only [found] at h
    split at h
    · rename_i parts hf
      obtain ⟨h, hole, hc⟩ := fixed_some h
      obtain ⟨w, hw, hs⟩ := ih hf
      simp only [found, hw]
      cases hs with
      | data d c hp =>
        rcases hp.get i with ⟨h1, _⟩ | ⟨v', w, h1, h2, hs⟩
        · simp [h1] at h
        · rw [h1] at h
          cases h
          have := hs.plain hole hc
          exact ⟨w, by simp only [h2]; exact fixed_of this.1 this.2, hs⟩
      | shown _ hp =>
        obtain ⟨_, w, h2, hs⟩ := hp.get h hole
        have := hs.plain hole hc
        exact ⟨w, by simp only [h2]; exact fixed_of this.1 this.2, hs⟩
    · cases h

/-- What a run of `n` more steps gives. -/
def after (n : Nat) : Outcome → Outcome
  | .next s => State.run n s
  | o => o

theorem run_succ (n : Nat) (s : State) : State.run (n + 1) s = after n s.step := by
  simp only [State.run]; cases s.step <;> rfl

theorem run_add (m n : Nat) (s : State) : State.run (m + n) s = after n (State.run m s) := by
  induction m generalizing s with
  | zero => simp [State.run, after]
  | succ m ih =>
    rw [show m + 1 + n = (m + n) + 1 by omega, run_succ, run_succ]
    cases h : s.step <;> simp [after, ih]

theorem path_run {env p} (hp : Path p) : ∀ {v}, found env p = some v →
    ∃ k, ∀ frames heap, State.run (k + 1) ⟨.eval env p, frames, heap⟩ = .next ⟨.value v, frames, heap⟩ := by
  induction hp with
  | var i =>
    intro v h
    obtain ⟨h, hole, hc⟩ := fixed_some h
    refine ⟨0, fun frames heap => ?_⟩
    simp only [run_succ, State.step, State.eval, h]
    cases v <;> first | rfl | exact absurd rfl hole | exact absurd rfl (hc _)
  | field i hp ih =>
    intro v h
    simp only [found] at h
    split at h
    · rename_i d c parts hf
      obtain ⟨h, hole, hc⟩ := fixed_some h
      obtain ⟨k, hk⟩ := ih hf
      refine ⟨k + 2, fun frames heap => ?_⟩
      rw [run_succ]
      show State.run ((k + 1) + 1) _ = _
      rw [run_add, hk]
      show State.run 1 _ = _
      simp only [run_succ, State.step, State.resume, contents_get h hc]
      cases v <;> first | rfl | exact absurd rfl hole
    · cases h

mutual

/-- A conversion ends in a value that the struct can stand for, and changes nothing else. -/
theorem conv_run {env env' t p} (he : Sames record env env') : Conv record (Reads env) (Structs env) t p →
    ∃ k v w, (∀ frames heap, State.run (k + 1) ⟨.eval env t, frames, heap⟩ = .next ⟨.value v, frames, heap⟩) ∧ found env' p = some w ∧ Same record v w
  | .keep hp ⟨v, hv⟩ => by
    obtain ⟨k, hk⟩ := path_run hp hv
    obtain ⟨w, hw, hs⟩ := found_same he hp hv
    exact ⟨k, v, w, hk, hw, hs⟩
  | .build (r := r) (c := c) (cells := cells) hr hp ⟨d, d', parts, hv⟩ picks => by
    obtain ⟨w, hw, hs⟩ := found_same he hp hv
    obtain ⟨d₁, c₁, parts', rfl⟩ : ∃ d c parts, w = .data d c parts := by cases hs <;> exact ⟨_, _, _, rfl⟩
    obtain ⟨all, k, vs, len, hk, shows⟩ := picks_run he hw picks
    refine ⟨k + 2, .data r c vs, _, fun frames heap => ?_, hw, .shown hr (by simpa using shows)⟩
    rw [run_succ]
    show State.run (k + 2) ⟨.eval env (.atom (.ctor r c cells)), _, heap⟩ = _
    rw [run_succ]
    show State.run (k + 1) ⟨.value (.ctor r c cells), .callee false env _ :: frames, heap⟩ = _
    rw [run_succ]
    exact hk r c cells (.value (.ctor r c cells)) frames heap [] (by simp) all

theorem picks_run {env env' args p d' c' parts i cells} (he : Sames record env env') (hw : found env' p = some (.data d' c' parts)) :
    Picks record (Reads env) (Structs env) p i cells args →
    (∀ c ∈ cells, c = false) ∧ ∃ k vs, vs.length = cells.length ∧
      (∀ r c all control frames heap done, done.length + cells.length = all.length → (∀ x ∈ all, x = false) →
        after k (State.nextArgument ⟨control, frames, heap⟩ false env (.ctor r c all) done args) =
          .next ⟨.value (.data r c (done ++ vs)), frames, heap⟩) ∧
      Shows record vs (parts.drop i)
  | .done => by
    refine ⟨by simp, 0, [], rfl, fun r c all control frames heap done len plain => ?_, .nil⟩
    have len : done.length = all.length := by simpa using len
    simp only [State.nextArgument, State.call, len, ite_true, allocate_plain len plain, after, State.run, List.append_nil]
  | .hide rest => by
    obtain ⟨all, k, vs, len, hk, shows⟩ := picks_run he hw rest
    refine ⟨by simpa using all, k, .hole :: vs, by simp [len], fun r c all control frames heap done len plain => ?_, ?_⟩
    · have := hk r c all control frames heap (done ++ [.hole]) (by simp at len ⊢; omega) plain
      simpa [State.nextArgument] using this
    · cases h : parts[i]? with
      | none =>
        have h := List.getElem?_eq_none_iff.mp h
        rw [List.drop_eq_nil_of_le h]
        rw [List.drop_eq_nil_of_le (by omega)] at shows
        exact .over shows
      | some w =>
        obtain ⟨hi, hx⟩ := List.getElem?_eq_some_iff.mp h
        rw [List.drop_eq_getElem_cons hi]
        exact .hide shows
  | .show (π := π) (t := t) (rest := rest) hπ conv picks => by
    obtain ⟨all, k, vs, len, hk, shows⟩ := picks_run he hw picks
    obtain ⟨k', v, w, hv, hf, hs⟩ := conv_run he conv
    refine ⟨by simpa using all, (k' + 1) + (k + 1), v :: vs, by simp [len], fun r c all control frames heap done len plain => ?_, ?_⟩
    · have step : State.nextArgument ⟨control, frames, heap⟩ false env (.ctor r c all) done (.node (.arg π) t rest) =
          .next ⟨.eval env t, .argument false env (.ctor r c all) done rest :: frames, heap⟩ := by
        cases π <;> first | rfl | exact absurd rfl hπ
      rw [step]
      show State.run ((k' + 1) + (k + 1)) _ = _
      rw [run_add, hv]
      show State.run (k + 1) _ = _
      rw [run_succ]
      have := hk r c all (.value v) frames heap (done ++ [v]) (by simp at len ⊢; omega) plain
      simpa [State.step, State.resume] using this
    · simp only [found, hw] at hf
      obtain ⟨hf, _, hc⟩ := fixed_some hf
      obtain ⟨hi, hx⟩ := List.getElem?_eq_some_iff.mp hf
      rw [List.drop_eq_getElem_cons hi, hx]
      exact .show hs (by rintro a rfl; cases hs; exact hc _ rfl) shows

end

/-! ## One step -/

/-- What the next step of both runs can use. -/
structure SameRest (record : Nat → Bool) (s s' : State) : Prop where
  frames : SameFrames record s.frames s'.frames
  heap : Sames record s.heap s'.heap

theorem same_guard {fs fs'} (h : SameFrames record fs fs') :
    (State.findGuard fs = none ∧ State.findGuard fs' = none) ∨ ∃ env t rest env' t' rest', State.findGuard fs = some (env, t, rest) ∧
      State.findGuard fs' = some (env', t', rest') ∧ Sames record env env' ∧ Out record t t' ∧ SameFrames record rest rest' := by
  induction fs generalizing fs' with
  | nil => cases h; exact .inl ⟨rfl, rfl⟩
  | cons f fs ih =>
    cases h with
    | cons hf h =>
      cases hf
      case guard he ht => exact .inr ⟨_, _, _, _, _, _, rfl, rfl, he, ht, h⟩
      all_goals
        have rest := ih h
        exact rest

theorem raise_same {s s' : State} (h : SameRest record s s') {v w} (hv : Same record v w) : SameOutcome record (s.raise v) (s'.raise w) := by
  unfold State.raise
  rcases same_guard h.frames with ⟨h1, h2⟩ | ⟨_, _, _, _, _, _, h1, h2, he, ht, hr⟩
  · simp only [h1, h2]; exact hv
  · simp only [h1, h2]; exact ⟨.eval (.cons hv he) ht, hr, h.heap⟩

theorem fail_same {s s' : State} (h : SameRest record s s') (message : String) : SameOutcome record (s.fail message) (s'.fail message) :=
  raise_same h (.lit _)

theorem give_same {s s' : State} (h : SameRest record s s') {v w} (hv : Same record v w) : SameOutcome record (s.give v) (s'.give w) :=
  ⟨.value hv, h.frames, h.heap⟩

theorem mismatch_same {s s' : State} (h : SameRest record s s') (checked : Bool) (message : String) :
    SameOutcome record (s.mismatch checked message) (s'.mismatch checked message) := by
  cases checked with
  | false => trivial
  | true => exact fail_same h message

theorem put_same {s s' : State} (h : SameRest record s s') (a : Nat) {v w} (hv : Same record v w) {c c'} (hc : SameControl record c c') :
    SameOutcome record (s.put a v c) (s'.put a w c') := by
  unfold State.put
  rw [h.heap.length]
  split
  · exact ⟨hc, h.frames, h.heap.set a hv⟩
  · trivial

theorem same_enter {t u} (ht : Out record t u) : ∀ {env env' vs ws}, Sames record env env' → Sames record vs ws →
    (State.enter env t vs = none ∧ State.enter env' u ws = none) ∨ ∃ e b e' b', State.enter env t vs = some (e, b) ∧
      State.enter env' u ws = some (e', b') ∧ Sames record e e' ∧ Out record b b' := by
  induction ht with
  | var | atom => intro env env' vs ws _ hv; cases hv <;> exact .inl ⟨rfl, rfl⟩
  | node g ha hb _ _ =>
    intro env env' vs ws he hv
    cases g
    case body => cases hv with
      | nil => exact .inr ⟨_, _, _, _, rfl, rfl, he, ha⟩
      | cons => exact .inl ⟨rfl, rfl⟩
    all_goals cases hv <;> exact .inl ⟨rfl, rfl⟩
  | bind g _ _ _ ih =>
    intro env env' vs ws he hv
    cases g
    case lam => cases hv with
      | nil => exact .inl ⟨rfl, rfl⟩
      | cons h hv => exact ih (.cons h he) hv
    all_goals cases hv <;> exact .inl ⟨rfl, rfl⟩
  | leave conv =>
    intro env env' vs ws _ hv
    cases conv with
    | keep hp => cases hp
    | build _ hp => cases hp <;> cases hv <;> exact .inl ⟨rfl, rfl⟩

theorem same_handler (id : Nat) {fs fs'} (h : SameFrames record fs fs') :
    (State.findHandler id fs = none ∧ State.findHandler id fs' = none) ∨
    ∃ i env t o i' env' t' o', State.findHandler id fs = some (i, env, t, o) ∧ State.findHandler id fs' = some (i', env', t', o') ∧
      SameFrames record i i' ∧ Sames record env env' ∧ Out record t t' ∧ SameFrames record o o' := by
  have arms : ∀ {ts us}, OutArms record ts us → (ts.find? (·.1 == id) = none ∧ us.find? (·.1 == id) = none) ∨
      ∃ n t u, ts.find? (·.1 == id) = some (n, t) ∧ us.find? (·.1 == id) = some (n, u) ∧ Out record t u := by
    intro ts us h
    induction h with
    | nil => exact .inl ⟨rfl, rfl⟩
    | cons n ht _ ih =>
      by_cases e : (n == id) = true
      · exact .inr ⟨n, _, _, by simp [List.find?, e], by simp [List.find?, e], ht⟩
      · simpa [List.find?, e] using ih
  induction fs generalizing fs' with
  | nil => cases h; exact .inl ⟨rfl, rfl⟩
  | cons f fs ih =>
    cases h with
    | cons hf h =>
      have rest := ih h
      cases hf
      case handler he ha =>
        rcases arms ha with ⟨h1, h2⟩ | ⟨n, t, u, h1, h2, ht⟩
        · rcases rest with ⟨h3, h4⟩ | ⟨_, _, _, _, _, _, _, _, h3, h4, hi, r⟩
          · exact .inl ⟨by simp [State.findHandler, h1, h3], by simp [State.findHandler, h2, h4]⟩
          · exact .inr ⟨_, _, _, _, _, _, _, _, by simp only [State.findHandler, h1, h3]; rfl, by simp only [State.findHandler, h2, h4]; rfl,
              .cons (.handler he ha) hi, r⟩
        · exact .inr ⟨_, _, _, _, _, _, _, _, by simp only [State.findHandler, h1] <;> rfl, by simp only [State.findHandler, h2] <;> rfl,
            .cons (.handler he ha) .nil, he, ht, h⟩
      all_goals
        rcases rest with ⟨h3, h4⟩ | ⟨_, _, _, _, _, _, _, _, h3, h4, hi, r⟩
        · exact .inl ⟨by simp [State.findHandler, h3], by simp [State.findHandler, h4]⟩
        · exact .inr ⟨_, _, _, _, _, _, _, _, by simp only [State.findHandler, h3]; rfl, by simp only [State.findHandler, h4]; rfl,
            .cons (by constructor <;> assumption) hi, r⟩

theorem perform_same {s s' : State} (h : SameRest record s s') (id : Nat) {v w} (hv : Same record v w) :
    SameOutcome record (s.perform id v) (s'.perform id w) := by
  unfold State.perform
  rcases same_handler id h.frames with ⟨h1, h2⟩ | ⟨_, _, _, _, _, _, _, _, h1, h2, hi, he, ht, ho⟩
  · simp only [h1, h2]; exact fail_same h _
  · simp only [h1, h2, h.heap.length]
    exact ⟨.eval (.cons (.resume _ hi) (.cons hv he)) ht, ho, h.heap.append (.one (.lit _))⟩

theorem same_base {v w} (h : Same record v w) (b : Base) : State.hasBase b v = State.hasBase b w := by
  cases h <;> cases b <;> rfl

theorem same_truthy {v w} (h : Same record v w) : State.truthy v = State.truthy w := by cases h <;> rfl

theorem same_fits : ∀ {takes vs ws}, Sames record vs ws → State.fitsAll takes vs = State.fitsAll takes ws
  | [], _, _, h => by cases h <;> rfl
  | _ :: _, _, _, h => by
    cases h with
    | nil => rfl
    | cons hv h => simp only [State.fitsAll, same_base hv, same_fits h]

/-- Without records, the two runs have values of the same form. -/
theorem same_struct {v w} (h : Same record v w) (hr : ¬ IsRecord record v) :
    (∃ d c parts parts', v = .data d c parts ∧ w = .data d c parts' ∧ Sames record parts parts') ∨
      (∀ d c parts, v ≠ .data d c parts) ∧ ∀ d c parts, w ≠ .data d c parts := by
  cases h
  case data hp => exact .inl ⟨_, _, _, _, rfl, rfl, hp⟩
  case shown hr' _ => exact absurd ⟨_, _, _, rfl, hr'⟩ hr
  all_goals exact .inr ⟨by simp, by simp⟩

theorem same_part {parts parts' key key'} (h : Sames record parts parts') (hk : Same record key key') :
    (State.partAt parts key = none ∧ State.partAt parts' key' = none) ∨
      ∃ v w, State.partAt parts key = some v ∧ State.partAt parts' key' = some w ∧ Same record v w := by
  cases hk
  case lit l =>
    cases l
    case int i =>
      by_cases hi : i < 0
      · exact .inl ⟨by simp [State.partAt, hi], by simp [State.partAt, hi]⟩
      · simpa [State.partAt, hi] using h.get i.toNat
    all_goals exact .inl ⟨rfl, rfl⟩
  all_goals exact .inl ⟨rfl, rfl⟩

/-- The mark of a continuation is the same in both runs. -/
theorem same_mark {heap heap'} (h : Sames record heap heap') (a : Nat) :
    (heap[a]? = some (.lit (.bool false)) ∧ heap'[a]? = some (.lit (.bool false))) ∨
      heap[a]? ≠ some (.lit (.bool false)) ∧ heap'[a]? ≠ some (.lit (.bool false)) := by
  rcases h.get a with ⟨h1, h2⟩ | ⟨v, w, h1, h2, hs⟩
  · exact .inr ⟨by simp [h1], by simp [h2]⟩
  · by_cases e : v = .lit (.bool false)
    · subst e; cases hs; exact .inl ⟨h1, h2⟩
    · refine .inr ⟨by simpa [h1] using e, ?_⟩
      rw [h2]
      rintro ⟨⟩
      cases hs
      exact e rfl

/-- Looks at an argument, and closes the cases in which the operation gets a wrong one. -/
local macro "look" h:ident wrong:ident : tactic => `(tactic| all_goals (try (cases $h:ident <;> first | exact $wrong:ident | skip)))

theorem prim_same (host : HostSame record) {s s' : State} (h : SameRest record s s') (checked : Bool) (p : Prim) {vs ws}
    (hv : Sames record vs ws) (closed : untyped (.prim p) = true → ∀ v ∈ vs, ¬ IsRecord record v) :
    SameOutcome record (s.callPrim checked p vs) (s'.callPrim checked p ws) := by
  have wrong := mismatch_same h checked "wrong arguments"
  cases p
  case host name takes gives =>
    simp only [State.callPrim, ← same_fits hv, ← host name s s' vs ws h.frames h.heap hv (closed rfl)]
    split
    · split
      · split
        · exact give_same h (.lit _)
        · exact fail_same h _
      · exact fail_same h _
    · exact wrong
  case arith op row =>
    rcases hv with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, h4⟩⟩⟩ <;> first | exact wrong | skip
    look h1 wrong
    look h2 wrong
    simp only [State.callPrim]
    split
    · split
      · split
        · exact give_same h (.lit _)
        · exact fail_same h _
      · exact fail_same h _
    · exact wrong
  case same kind =>
    rcases hv with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, h4⟩⟩⟩ <;> first | exact wrong | skip
    look h2 wrong
    look h1 wrong
    all_goals try (rename_i l; cases l <;> exact wrong)
    all_goals try (rename_i l l'; cases l <;> cases l' <;> exact wrong)
    all_goals (rename_i l l'; cases l <;> cases l' <;> first | exact wrong | exact give_same h (.lit _))
  case stringLength =>
    rcases hv with _ | ⟨h1, _ | ⟨h2, h3⟩⟩ <;> first | exact wrong | skip
    look h1 wrong
    all_goals (rename_i l; cases l <;> first | exact wrong | exact give_same h (.lit _))
  case is b =>
    rcases hv with _ | ⟨h1, _ | ⟨h2, h3⟩⟩ <;> first | exact wrong | skip
    cases h1 <;> exact give_same h (.lit _)
  case isNil =>
    rcases hv with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, h4⟩⟩⟩ <;> first | exact wrong | skip
    cases h2 <;> exact give_same h (.lit _)
  case truthy =>
    rcases hv with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, h4⟩⟩⟩ <;> first | exact wrong | skip
    simp only [State.callPrim, same_truthy h2]
    exact give_same h (.lit _)
  case box =>
    rcases hv with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, h4⟩⟩⟩ <;> first | exact wrong | skip
    simp only [State.callPrim, h.heap.length]
    exact ⟨.value (.box _), h.frames, h.heap.append (.one h2)⟩
  case unbox =>
    rcases hv with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, h4⟩⟩⟩ <;> first | exact wrong | skip
    look h2 wrong
    rename_i a
    simp only [State.callPrim]
    rcases h.heap.get a with ⟨h1, h2⟩ | ⟨v, w, h1, h2, hs⟩
    · simp only [h1]; trivial
    · simp only [h1, h2]; exact give_same h hs
  case setBox =>
    rcases hv with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, h5⟩⟩⟩⟩ <;> first | exact wrong | skip
    look h2 wrong
    exact put_same h _ h3 (.value (.lit _))
  case sameBox =>
    rcases hv with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, h5⟩⟩⟩⟩ <;> first | exact wrong | skip
    look h2 wrong
    look h3 wrong
    exact give_same h (.lit _)
  case freeze =>
    rcases hv with _ | ⟨h1, _ | ⟨h2, h3⟩⟩ <;> first | exact wrong | skip
    rcases same_struct h1 (closed rfl _ (by simp)) with ⟨d, c, parts, parts', rfl, rfl, hp⟩ | ⟨n, _⟩
    · refine ⟨.value (.data d c hp), h.frames, h.heap.append (.one ?_)⟩
      rw [same_addresses hp]
      exact .lock _
    · cases h1 <;> first | exact fail_same h _ | exact absurd rfl (n _ _ _)
  case copyTable =>
    rcases hv with _ | ⟨h1, _ | ⟨h2, h3⟩⟩ <;> first | exact wrong | skip
    rcases same_struct h1 (closed rfl _ (by simp)) with ⟨d, c, parts, parts', rfl, rfl, hp⟩ | ⟨n, _⟩
    · have := same_allocate (cells := parts'.map State.isCell) (same_contents h.heap hp) h.heap
      simp only [State.callPrim, same_cells hp]
      exact ⟨.value (.data d c this.1), h.frames, this.2⟩
    · cases h1 <;> first | exact fail_same h _ | exact absurd rfl (n _ _ _)
  case read =>
    rcases hv with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, h4⟩⟩⟩ <;> first | exact wrong | skip
    exact ⟨.value h1, .cons (.fetch h2) h.frames, h.heap⟩
  case write =>
    rcases hv with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, h5⟩⟩⟩⟩ <;> first | exact wrong | skip
    rcases same_struct h1 (closed rfl _ (by simp)) with ⟨d, c, parts, parts', rfl, rfl, hp⟩ | ⟨n, _⟩
    · simp only [State.callPrim]
      rcases same_part hp h2 with ⟨h1, h2⟩ | ⟨v, w, h1, h2, hs⟩
      · simp only [h1, h2]; exact fail_same h _
      · simp only [h1, h2]
        cases hs
        case cell a =>
          simp only [same_locked h.heap a]
          split
          · exact fail_same h _
          · exact ⟨.value h3, .cons (.assign a) h.frames, h.heap⟩
        all_goals exact fail_same h _
    · cases h1 <;> first | exact fail_same h _ | exact absurd rfl (n _ _ _)
  case asBox =>
    rcases hv with _ | ⟨h1, _ | ⟨h2, h3⟩⟩ <;> first | exact wrong | skip
    cases h1 <;> first | exact fail_same h _ | exact give_same h (.box _)
  case asEffect =>
    rcases hv with _ | ⟨h1, _ | ⟨h2, h3⟩⟩ <;> first | exact wrong | skip
    cases h1 <;> first | exact fail_same h _ | exact give_same h (.effect _)
  case raise =>
    rcases hv with _ | ⟨h1, _ | ⟨h2, h3⟩⟩ <;> first | exact wrong | exact raise_same h h1
  case callcc => cases hv <;> exact wrong
  case makeEffect =>
    rcases hv with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, h4⟩⟩⟩ <;> first | exact wrong | skip
    simp only [State.callPrim, h.heap.length]
    exact ⟨.value (.effect _), h.frames, h.heap.append (.one .hole)⟩
  case copy =>
    rcases hv with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, h5⟩⟩⟩⟩ <;> first | exact wrong | skip
    look h3 wrong
    rename_i used hf
    simp only [State.callPrim]
    rcases same_mark h.heap used with ⟨m, m'⟩ | ⟨m, m'⟩
    · simp only [m, m', h.heap.length]
      exact ⟨.value (.resume _ hf), h.frames, h.heap.append (.one (.lit _))⟩
    · split <;> first | contradiction | skip
      first
      | exact fail_same h _
      | split <;> first | contradiction | exact fail_same h _
  case cancel =>
    rcases hv with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, h5⟩⟩⟩⟩ <;> first | exact wrong | skip
    look h3 wrong
    rename_i used hf
    simp only [State.callPrim]
    rcases same_mark h.heap used with ⟨m, m'⟩ | ⟨m, m'⟩
    · simp only [m, m']
      exact ⟨.value (.lit _), h.frames, h.heap.set _ (.lit _)⟩
    · split <;> first | contradiction | skip
      first
      | exact fail_same h _
      | split <;> first | contradiction | exact fail_same h _

theorem call_same (host : HostSame record) {s s' : State} (h : SameRest record s s') (checked : Bool) {f f' vs ws} (hf : Same record f f')
    (hv : Sames record vs ws) (closed : untyped f = true → ∀ v ∈ vs, ¬ IsRecord record v) :
    SameOutcome record (s.call checked f vs) (s'.call checked f' ws) := by
  cases hf
  case closure he ht =>
    simp only [State.call]
    rcases same_enter ht he hv with ⟨h1, h2⟩ | ⟨_, _, _, _, h1, h2, he, hb⟩
    · simp only [h1, h2]; exact mismatch_same h _ _
    · simp only [h1, h2]; exact ⟨.eval he hb, h.frames, h.heap⟩
  case fix hf =>
    simp only [State.call, hv.length]
    split
    · exact ⟨.value hf, .cons (.tied (hv.append (.one (.again _ hf)))) h.frames, h.heap⟩
    · exact mismatch_same h _ _
  case again hf =>
    simp only [State.call, hv.length]
    split
    · exact ⟨.value hf, .cons (.tied ((hv.take _).append (.one (.again _ hf)))) h.frames, h.heap⟩
    · exact mismatch_same h _ _
  case prim p =>
    by_cases hp : p = .callcc
    · subst hp
      rcases hv with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, h4⟩⟩⟩ <;> first | exact mismatch_same h _ _ | skip
      exact ⟨.value h2, .cons (.applied (.escape h.frames)) h.frames, h.heap⟩
    · have := prim_same host h checked p hv closed
      cases p <;> first | exact absurd rfl hp | exact this
  case ctor d c cells =>
    simp only [State.call, hv.length]
    split
    · obtain ⟨h1, h2⟩ := same_allocate (cells := cells) hv h.heap
      exact ⟨.value (.data d c h1), h.frames, h2⟩
    · exact mismatch_same h _ _
  case isData d =>
    rcases hv with _ | ⟨h1, _ | ⟨h2, h3⟩⟩ <;> first | exact mismatch_same h _ _ | skip
    rcases same_struct h1 (closed rfl _ (by simp)) with ⟨d, c, parts, parts', rfl, rfl, hp⟩ | ⟨n, _⟩
    · exact give_same h (.lit _)
    · cases h1 <;> first | exact give_same h (.lit _) | exact absurd rfl (n _ _ _)
  case resume used hf =>
    rcases hv with _ | ⟨h1, _ | ⟨h2, h3⟩⟩ <;> first | exact mismatch_same h _ _ | skip
    simp only [State.call]
    rcases same_mark h.heap used with ⟨m, m'⟩ | ⟨m, m'⟩
    · simp only [m, m']
      exact ⟨.value h1, hf.append h.frames, h.heap.set _ (.lit _)⟩
    · split <;> first | contradiction | skip
      first
      | exact fail_same h _
      | split <;> first | contradiction | exact fail_same h _
  case escape hf =>
    rcases hv with _ | ⟨h1, _ | ⟨h2, h3⟩⟩ <;> first | exact mismatch_same h _ _ | skip
    exact ⟨.value h1, hf, h.heap⟩
  all_goals cases hv <;> exact mismatch_same h _ _

theorem next_same (host : HostSame record) {s s' : State} (h : SameRest record s s') (checked : Bool) {env env' f f'} (he : Sames record env env')
    (hf : Same record f f') : ∀ {t u}, Out record t u → ∀ {done done'}, Sames record done done' →
    (∀ vs, lastArgs done t = some vs → untyped f = true → ∀ v ∈ vs, ¬ IsRecord record v) →
    SameOutcome record (s.nextArgument checked env f done t) (s'.nextArgument checked env' f' done' u) := by
  intro t u ht
  induction ht with
  | var | bind | leave => intros; trivial
  | atom a =>
    intro done done' hd closed
    cases a
    case done => exact call_same host h checked hf hd (closed _ rfl)
    all_goals trivial
  | node g ha hb _ ih =>
    intro done done' hd closed
    cases g
    case arg π =>
      cases π
      case erased => exact ih (hd.append (.one .hole)) closed
      all_goals exact ⟨.eval he ha, .cons (.argument checked he hf hd hb) h.frames, h.heap⟩
    all_goals trivial

theorem start_same {s s' : State} (h : SameRest record s s') {env env' body body' done done' t u} (he : Sames record env env')
    (hb : Out record body body') (hd : OutArms record done done') (ht : Out record t u) :
    SameOutcome record (s.startHandler env body done t) (s'.startHandler env' body' done' u) := by
  cases ht
  case atom a =>
    cases a
    case done => exact ⟨.eval he hb, .cons (.handler he hd) h.frames, h.heap⟩
    all_goals trivial
  case node g _ _ _ _ ha hr =>
    cases g
    case arms =>
      cases ha
      case node g _ _ _ _ hf hq =>
        cases g
        case arm =>
          cases hq
          case bind g _ _ _ _ _ hk =>
            cases g
            case request =>
              cases hk
              case bind g _ _ _ _ _ ht =>
                cases g
                case resume => exact ⟨.eval he hf, .cons (.arms he ht hr hb hd) h.frames, h.heap⟩
                all_goals trivial
              all_goals trivial
            all_goals trivial
          all_goals trivial
        all_goals trivial
      all_goals trivial
    all_goals trivial
  all_goals trivial

/-- A step that evaluates a term, unless the term is a conversion that is left out. -/
theorem eval_same {s s' : State} (h : SameRest record s s') {env env' t u} (he : Sames record env env') (ht : Out record t u) :
    SameOutcome record (s.eval env t) (s'.eval env' u) ∨ ∃ r c ε cells args, t = .node (.app ε) (.atom (.ctor r c cells)) args ∧
      Conv record (fun _ => True) (fun _ => True) (.node (.app ε) (.atom (.ctor r c cells)) args) u := by
  cases ht
  case leave conv => exact .inr ⟨_, _, _, _, _, rfl, conv⟩
  all_goals refine .inl ?_
  case var i =>
    simp only [State.eval]
    rcases he.get i with ⟨h1, _⟩ | ⟨v, w, h1, h2, hs⟩
    · simp only [h1]; trivial
    · simp only [h1, h2]
      cases hs
      case cell a =>
        rcases h.heap.get a with ⟨h1, h2⟩ | ⟨v, w, h1, h2, hs⟩
        · simp only [h1, h2]; exact fail_same h _
        · simp only [h1, h2]
          cases hs <;> first | exact fail_same h _ | exact give_same h (.shown ‹_› ‹_›) | exact give_same h (by constructor! <;> assumption)
      all_goals first | trivial | exact give_same h (.shown ‹_› ‹_›) | exact give_same h (by constructor! <;> assumption)
  case atom a =>
    cases a <;> first | trivial | exact give_same h (by constructor)
  case bind g _ _ _ _ ha hb =>
    cases g
    case lam => exact give_same h (.closure he (.bind _ ha hb))
    case recVar =>
      cases hb
      case node g _ _ _ _ ht hu =>
        cases g
        case recIn =>
          simp only [State.eval, h.heap.length]
          exact ⟨.eval (.cons (.cell _) he) ht, .cons (.recIn _ (.cons (.cell _) he) hu) h.frames, h.heap.append (.one .hole)⟩
        case declare =>
          simp only [State.eval, h.heap.length]
          exact ⟨.eval (.cons (.cell _) he) ht, h.frames, h.heap.append (.one .hole)⟩
        all_goals trivial
      all_goals trivial
    all_goals trivial
  case node g _ _ _ _ ha hb =>
    cases g
    case mat n => exact ⟨.eval he ha, .cons (.cases n he hb) h.frames, h.heap⟩
    case field i => exact ⟨.eval he ha, .cons (.field i) h.frames, h.heap⟩
    case fix n => exact ⟨.eval he ha, .cons (.fix n) h.frames, h.heap⟩
    case setField i => exact ⟨.eval he ha, .cons (.setField i he hb) h.frames, h.heap⟩
    case app => exact ⟨.eval he ha, .cons (.callee false he hb) h.frames, h.heap⟩
    case appAny => exact ⟨.eval he ha, .cons (.callee true he hb) h.frames, h.heap⟩
    case ite => exact ⟨.eval he ha, .cons (.test he hb) h.frames, h.heap⟩
    case letIn π ε =>
      cases π <;> cases hb <;> first | trivial | skip
      case erased.bind g _ _ _ _ _ hu => exact ⟨.eval (.cons .hole he) hu, h.frames, h.heap⟩
      all_goals
        rename_i g _ _ _ _ _ hu
        cases g <;> first | trivial | exact ⟨.eval he ha, .cons (.letIn _ he hu) h.frames, h.heap⟩
    case assign =>
      cases ha
      case var i =>
        simp only [State.eval]
        rcases he.get i with ⟨h1, _⟩ | ⟨v, w, h1, h2, hs⟩
        · simp only [h1]; trivial
        · simp only [h1, h2]
          cases hs
          case cell a => exact ⟨.eval he hb, .cons (.assign a) h.frames, h.heap⟩
          all_goals trivial
      all_goals trivial
    case perform => exact ⟨.eval he ha, .cons (.performed he hb) h.frames, h.heap⟩
    case handle => exact start_same h he ha .nil hb
    case guard =>
      cases hb
      case bind g _ _ _ _ _ hh => cases g <;> first | trivial | exact ⟨.eval he ha, .cons (.guard he hh) h.frames, h.heap⟩
      all_goals trivial
    case assert b => exact ⟨.eval he ha, .cons (.assert b) h.frames, h.heap⟩
    case body ε => exact give_same h (.closure he (.node _ ha hb))
    all_goals trivial

theorem resume_same (host : HostSame record) {s s' : State} (h : SameRest record s s') {v w f g} (hv : Same record v w) (hf : SameFrame record f g)
    (closed : ∀ g vs, calls ⟨.value v, f :: s.frames, s.heap⟩ = some (g, vs) → untyped g = true → ∀ v ∈ vs, ¬ IsRecord record v)
    (notFetched : ∀ key, f = .fetch key → ¬ IsRecord record v) (notMatched : ∀ n env arms, f = .cases n env arms → ¬ IsRecord record v) :
    SameOutcome record (s.resume v f) (s'.resume w g) := by
  cases hf
  case callee checked _ _ _ _ he ht =>
    exact next_same host h checked he hv ht .nil fun vs e => closed v vs (by simp only [calls, e]; rfl)
  case argument checked _ _ f _ _ _ _ _ he hg hd ht =>
    exact next_same host h checked he hg ht (hd.append (.one hv)) fun vs e => closed f vs (by simp only [calls, e]; rfl)
  case applied ha => exact call_same host h false hv (.one ha) (closed _ _ rfl)
  case tied ha => exact call_same host h false hv ha (closed _ _ rfl)
  case fix n => exact give_same h (.fix n hv)
  case test he ht =>
    cases ht
    case node g _ _ _ _ ha hb =>
      cases g
      case branches =>
        cases ha
        case bind g _ _ _ _ _ ha =>
          cases g
          case branch =>
            cases hb
            case bind g _ _ _ _ _ hb =>
              cases g
              case branch =>
                simp only [State.resume, same_truthy hv]
                split
                · exact ⟨.eval (.cons .hole he) ha, h.frames, h.heap⟩
                · exact ⟨.eval (.cons .hole he) hb, h.frames, h.heap⟩
              all_goals trivial
            all_goals trivial
          all_goals trivial
        all_goals trivial
      all_goals trivial
    all_goals trivial
  case cases n _ _ _ _ he ht =>
    have arm : ∀ {t u}, Out record t u → ∀ c, (t.nthCase c = none) ∨ ∃ a b, t.nthCase c = some a ∧ u.nthCase c = some b ∧ Out record a b := by
      intro t u ht
      induction ht with
      | var | atom | bind | leave => intro c; cases c <;> exact .inl rfl
      | node g ha hb _ ih =>
        intro c
        cases g
        case case => cases c with
          | zero => exact .inr ⟨_, _, rfl, rfl, ha⟩
          | succ c => exact ih c
        all_goals cases c <;> exact .inl rfl
    rcases same_struct hv (notMatched _ _ _ rfl) with ⟨d, c, parts, parts', rfl, rfl, hp⟩ | ⟨n, _⟩
    · simp only [State.resume]
      rcases arm ht c with e | ⟨a, b, e, e', hab⟩
      · simp only [e]; trivial
      · simp only [e, e']
        exact call_same host h false (.closure he hab) ((same_contents h.heap (hp.drop n)).append (.one .hole)) (by intro e; cases e)
    · cases hv <;> first | trivial | exact absurd rfl (n _ _ _)
  case field i =>
    have read : ∀ {ps ps' : List Value}, (∀ v, ps[i]? = some v → v ≠ .hole → ∃ w, ps'[i]? = some w ∧ Same record v w) →
        SameOutcome record (match ps[i]? with | some .hole | none => .wrong | some part => s.give part)
          (match ps'[i]? with | some .hole | none => .wrong | some part => s'.give part) := by
      intro ps ps' found
      cases e : ps[i]? with
      | none => trivial
      | some v =>
        by_cases hole : v = .hole
        · subst hole; trivial
        · obtain ⟨w, hw, hs⟩ := found v e hole
          simp only [hw]
          cases hs <;> first | exact absurd rfl hole | exact give_same h (by assumption) | exact give_same h (by constructor! <;> assumption) | exact give_same h (.shown ‹_› ‹_›)
    cases hv
    case data hp =>
      refine read fun v e _ => ?_
      rcases (same_contents h.heap hp).get i with ⟨h1, _⟩ | ⟨v', w, h1, h2, hs⟩
      · simp [h1] at e
      · rw [h1] at e; cases e; exact ⟨w, h2, hs⟩
    case shown hp => exact read fun v e hole => hp.contents_get e hole
    all_goals trivial
  case fetch key _ hk =>
    rcases same_struct hv (notFetched _ rfl) with ⟨d, c, parts, parts', rfl, rfl, hp⟩ | ⟨n, _⟩
    · simp only [State.resume]
      rcases same_part (same_contents h.heap hp) hk with ⟨h1, h2⟩ | ⟨a, b, h1, h2, hs⟩
      · simp only [h1, h2]; exact give_same h (.lit _)
      · simp only [h1, h2]
        cases hs <;> first | exact give_same h (.lit _) | exact give_same h (by constructor! <;> assumption) | exact give_same h (.shown ‹_› ‹_›)
    · cases hv <;> first | exact fail_same h _ | exact absurd rfl (n _ _ _)
  case setField i _ _ _ _ he ht => exact ⟨.eval he ht, .cons (.store i hv) h.frames, h.heap⟩
  case store i _ _ ht =>
    cases ht
    case data hp =>
      simp only [State.resume]
      rcases hp.get i with ⟨h1, _⟩ | ⟨a, b, h1, h2, hs⟩
      · simp only [h1]; trivial
      · simp only [h1, h2]
        cases hs
        case cell a =>
          simp only [same_locked h.heap a]
          split
          · exact fail_same h _
          · exact put_same h a hv (.value (.lit _))
        all_goals trivial
    case shown hp =>
      simp only [State.resume]
      split
      · rename_i e
        exact absurd rfl ((hp.get e (by simp)).1 _)
      · trivial
    all_goals trivial
  case letIn assigned _ _ _ _ he ht =>
    cases assigned
    · exact ⟨.eval (.cons hv he) ht, h.frames, h.heap⟩
    · simp only [State.resume, h.heap.length]
      exact ⟨.eval (.cons (.cell _) he) ht, h.frames, h.heap.append (.one hv)⟩
  case recIn a _ _ _ _ he ht => exact put_same h a hv (.eval he ht)
  case assign a => exact put_same h a hv (.value (.lit _))
  case performed he ht => exact ⟨.eval he ht, .cons (.request hv) h.frames, h.heap⟩
  case request hr =>
    cases hr
    case effect id => exact perform_same h id hv
    all_goals trivial
  case arms he ht hr hb hd =>
    cases hv
    case effect id => exact start_same h he hb (hd.append (.cons id ht .nil)) hr
    all_goals trivial
  case handler => exact give_same h hv
  case guard => exact give_same h hv
  case assert b =>
    simp only [State.resume, same_base hv]
    split
    · exact give_same h hv
    · exact fail_same h _

/-! ## Whole runs -/

/-- After some steps, the two runs agree again. Only a conversion takes more than one step. -/
theorem meet (host : HostSame record) {s s' : State} (h : SameState record s s') (fine : Fine record s) :
    ∃ k j, SameOutcome record (State.run (k + 1) s) (State.run (j + 1) s') := by
  have one {s : State} : State.run 1 s = s.step := by rw [run_succ]; cases s.step <;> rfl
  obtain ⟨c, frames, heap⟩ := s
  obtain ⟨c', frames', heap'⟩ := s'
  obtain ⟨hc, hf, hh⟩ := h
  cases hc with
  | eval he ht =>
    rcases eval_same (s := ⟨_, frames, heap⟩) (s' := ⟨_, frames', heap'⟩) ⟨hf, hh⟩ he ht with h | ⟨r, c, ε, cells, args, rfl, conv⟩
    · exact ⟨0, 0, by rw [one, one]; exact h⟩
    · have conv := fine.total _ _ _ _ _ _ _ rfl conv
      obtain ⟨k, v, w, hk, hw, hs⟩ := conv_run he conv
      have path : ∀ {env t p}, Conv record (Reads env) (Structs env) t p → Path p := by intro _ _ _ conv; cases conv <;> assumption
      obtain ⟨j, hj⟩ := path_run (path conv) hw
      exact ⟨k, j, by rw [hk, hj]; exact ⟨.value hs, hf, hh⟩⟩
  | value hv =>
    refine ⟨0, 0, ?_⟩
    rw [one, one]
    cases hf with
    | nil => exact hv
    | cons hf hfs =>
      exact resume_same host (s := ⟨_, _, heap⟩) (s' := ⟨_, _, heap'⟩) ⟨hfs, hh⟩ hv hf (fun g vs e => fine.closed g vs e)
        (fun key e => fine.notFetched _ key _ rfl (by rw [e])) (fun n env arms e => fine.notMatched _ n env arms _ rfl (by rw [e]))

def Ended : Outcome → Prop
  | .next _ => False
  | _ => True

theorem after_ended {o : Outcome} (h : Ended o) (n : Nat) : after n o = o := by cases o <;> first | rfl | exact h.elim

theorem ended_of_same {o o'} (h : SameOutcome record o o') (ho : Ended o) (hw : o ≠ .wrong) : Ended o' := by
  cases o <;> cases o' <;> first | trivial | exact ho.elim | exact absurd rfl hw | exact h.elim

/-- Each state of the run follows the rules for conversions and records. -/
def Obeys (record : Nat → Bool) (s : State) : Prop := ∀ n s', State.run n s = .next s' → Fine record s'

def NeverWrong (s : State) : Prop := ∀ n, State.run n s ≠ .wrong

theorem Obeys.later {s s₁ : State} (h : Obeys record s) {k : Nat} (hk : State.run k s = .next s₁) : Obeys record s₁ :=
  fun n s' hn => h (k + n) s' (by rw [run_add, hk]; exact hn)

theorem NeverWrong.later {s s₁ : State} (h : NeverWrong s) {k : Nat} (hk : State.run k s = .next s₁) : NeverWrong s₁ :=
  fun n hn => h (k + n) (by rw [run_add, hk]; exact hn)

/-- A run that has ended after `n` steps, and goes on after `k` steps, has steps left after `k`. -/
theorem rest_of_run {s s₁ : State} {n k : Nat} (ended : Ended (State.run n s)) (hk : State.run k s = .next s₁) :
    ∃ m, n = k + m ∧ State.run m s₁ = State.run n s := by
  rcases Nat.le_total n k with h | h
  · have : State.run k s = State.run n s := by
      rw [show k = n + (k - n) by omega, run_add, after_ended ended]
    rw [← this, hk] at ended
    exact ended.elim
  · refine ⟨n - k, by omega, ?_⟩
    conv => rhs; rw [show n = k + (n - k) by omega, run_add, hk]
    rfl

theorem same_end {s : State} {n k : Nat} (h : Ended (State.run n s)) (h' : Ended (State.run k s)) : State.run n s = State.run k s := by
  rcases Nat.le_total n k with e | e
  · rw [show k = n + (k - n) by omega, run_add, after_ended h]
  · rw [show n = k + (n - k) by omega, run_add, after_ended h']

theorem ended_forward (host : HostSame record) : ∀ (n : Nat) {s s' : State}, SameState record s s' → Obeys record s → NeverWrong s →
    Ended (State.run n s) → ∃ m, Ended (State.run m s') ∧ SameOutcome record (State.run n s) (State.run m s') := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro s s' h obeys never ended
    obtain ⟨k, j, same⟩ := meet host h (obeys 0 s rfl)
    cases e : State.run (k + 1) s with
    | next s₁ =>
      cases e' : State.run (j + 1) s' with
      | next s₁' =>
        rw [e, e'] at same
        obtain ⟨m, hm, hr⟩ := rest_of_run ended e
        obtain ⟨m', he, hs⟩ := ih m (by omega) same (obeys.later e) (never.later e) (by rw [hr]; exact ended)
        refine ⟨(j + 1) + m', ?_, ?_⟩ <;> rw [run_add, e']
        · exact he
        · rw [← hr]; exact hs
      | _ => rw [e, e'] at same; exact same.elim
    | _ =>
      have he : Ended (State.run (k + 1) s) := by rw [e]; trivial
      have := ended_of_same same he (never _)
      exact ⟨j + 1, this, by rw [same_end ended he]; exact same⟩

theorem ended_backward (host : HostSame record) : ∀ (m : Nat) {s s' : State}, SameState record s s' → Obeys record s → NeverWrong s →
    Ended (State.run m s') → ∃ n, Ended (State.run n s) ∧ SameOutcome record (State.run n s) (State.run m s') := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro s s' h obeys never ended
    obtain ⟨k, j, same⟩ := meet host h (obeys 0 s rfl)
    cases e : State.run (k + 1) s with
    | next s₁ =>
      cases e' : State.run (j + 1) s' with
      | next s₁' =>
        rw [e, e'] at same
        obtain ⟨n, hn, hr⟩ := rest_of_run ended e'
        obtain ⟨n', he, hs⟩ := ih n (by omega) same (obeys.later e) (never.later e) (by rw [hr]; exact ended)
        refine ⟨(k + 1) + n', ?_, ?_⟩ <;> rw [run_add, e]
        · exact he
        · rw [← hr]; exact hs
      | _ => rw [e, e'] at same; exact same.elim
    | _ =>
      have he : Ended (State.run (k + 1) s) := by rw [e]; trivial
      have := ended_of_same same he (never _)
      exact ⟨k + 1, he, by rw [same_end ended this]; exact same⟩

/-- **Leaving out conversions does not change what a program does.** `t` is the program that the kernel has checked, and `u` the one that runs.
They end together, in the same way, and with the same number, string and so on. -/
theorem same_outcome (host : HostSame record) {t u : Term} (h : Out record t u) (obeys : Obeys record ⟨.eval [] t, [], []⟩)
    (never : NeverWrong ⟨.eval [] t, [], []⟩) :
    (∀ n, Ended (State.run n ⟨.eval [] t, [], []⟩) → ∃ m, SameOutcome record (State.run n ⟨.eval [] t, [], []⟩) (State.run m ⟨.eval [] u, [], []⟩)) ∧
    (∀ m, Ended (State.run m ⟨.eval [] u, [], []⟩) → ∃ n, Ended (State.run n ⟨.eval [] t, [], []⟩) ∧
      SameOutcome record (State.run n ⟨.eval [] t, [], []⟩) (State.run m ⟨.eval [] u, [], []⟩)) ∧
    ∀ m, State.run m ⟨.eval [] u, [], []⟩ ≠ .wrong := by
  have start : SameState record ⟨.eval [] t, [], []⟩ ⟨.eval [] u, [], []⟩ := ⟨.eval .nil h, .nil, .nil⟩
  refine ⟨fun n ended => ?_, fun m ended => ended_backward host m start obeys never ended, fun m wrong => ?_⟩
  · obtain ⟨m, _, hs⟩ := ended_forward host n start obeys never ended
    exact ⟨m, hs⟩
  · obtain ⟨n, ended, same⟩ := ended_backward host m start obeys never (by rw [wrong]; trivial)
    rw [wrong] at same
    cases e : State.run n ⟨.eval [] t, [], []⟩ with
    | wrong => exact never n e
    | _ => rw [e] at same; exact same.elim

/-! ## Examples

Type 0 is a struct with the fields 0, 1 and 2, and type 1 is a record that shows only field 0. -/

def onlyOne (r : Nat) : Bool := r == 1

abbrev call (f args : Term) : Term := .node (.app .prog) f args
abbrev more (a rest : Term) : Term := .node (.arg .many) a rest
abbrev skip (rest : Term) : Term := .node (.arg .erased) .hole rest
abbrev fin : Term := .atom .done
abbrev int (n : Int) : Term := .atom (.lit (.int n))
abbrev at_ (i : Nat) (v : Term) : Term := .node (.field i) v fin

/-- `(let ((p (Struct 7 8 9))) body)`. Field 0 can change if `mutable` is set. -/
abbrev withStruct (mutable : Bool) (body : Term) : Term :=
  .node (.letIn .many .prog) (call (.atom (.ctor 0 0 [mutable, false, false])) (more (int 7) (more (int 8) (more (int 9) fin))))
    (.bind (.letVar .many false) .hole body)

/-- The variable `i` as a record. -/
abbrev toRecord (i : Nat) : Term := call (.atom (.ctor 1 0 [false, false])) (more (at_ 0 (.var i)) (skip fin))

theorem toRecord_out (i : Nat) : Out onlyOne (toRecord i) (.var i) :=
  .leave (.build rfl (.var i) trivial (.show (by decide) (.keep (.field 0 (.var i)) trivial) (.hide .done)))

/-- The value at the end of a run -/
def result (n : Nat) (t : Term) : Option Lit :=
  match State.run n ⟨.eval [] t, [], []⟩ with
  | .done (.lit l) => some l
  | _ => none

/-- Reading the field of the record gives the same with and without the conversion. -/
example : result 40 (withStruct false (at_ 0 (toRecord 0))) = some (.int 7) ∧ result 40 (withStruct false (at_ 0 (.var 0))) = some (.int 7) := by
  constructor <;> rfl

/-- **Why a record never becomes an `Any`:** untyped code reads field 1, which the record does not show. It gets `#nil` from the record, and the
hidden value from the struct. -/
theorem hidden_field_seen :
    result 40 (withStruct false (call (.atom (.prim .read)) (more (toRecord 0) (more (int 1) fin)))) = some .nil ∧
      result 40 (withStruct false (call (.atom (.prim .read)) (more (.var 0) (more (int 1) fin)))) = some (.int 8) := by
  constructor <;> rfl

/-- `(let ((r conversion)) (begin (set-field! p 0 5) (field 0 r)))` for a struct `p` whose field 0 can change -/
abbrev changed (conversion : Term) : Term :=
  withStruct true (.node (.letIn .many .prog) conversion (.bind (.letVar .many false) .hole
    (.node (.letIn .many .prog) (.node (.setField 0) (.var 1) (int 5)) (.bind (.letVar .many false) .hole (at_ 0 (.var 1))))))

/-- **Why a conversion reads no field that can change:** the record keeps the old value, and the struct has the new one. -/
theorem changed_field_seen : result 60 (changed (toRecord 0)) = some (.int 7) ∧ result 60 (changed (.var 0)) = some (.int 5) := by
  constructor <;> rfl

end Typekernel.LeaveOut
