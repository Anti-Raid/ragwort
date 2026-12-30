import Typekernel.Effects

/-!
# Primitives

Each primitive gives a value of the type in the table `Prim.ty`.
-/

namespace Typekernel

set_option linter.unusedSectionVars false

variable [Decls]

open Term Stage

theorem steps_of_agrees {a : Term} {l : Lit} : Agrees a (.lit l) → Steps a (lit l) := by
  rintro ⟨w, s, h, hw, hv⟩
  cases hv
  exact lit_of_shape hw ▸ h

theorem baseReal_lit {b : Base} (hb : b ≠ .any) {s : Stage} {a : Term} {l : Lit} (hm : baseMem b a) (h : Steps a (lit l)) :
    baseReal b s a (.lit l) := by
  cases b <;> first | exact absurd rfl hb | exact ⟨hm, l, h, rfl⟩

theorem lit_real {l : Lit} {P : Meaning} (h : Means l.ty P) (s : Stage) : P.real s (lit l) (.lit l) := by
  cases l <;> rw [Means.base_inv h] <;>
    first
    | exact ⟨⟨_, .refl _⟩, _, .refl _, rfl⟩
    | exact ⟨.refl _, _, .refl _, rfl⟩

/-- An argument, once a step is left. -/
theorem Meaning.Passed.real {P : Meaning} {π : Count} {s : Stage} {a : Term} {v : Value} (h : P.Passed π s a v)
    (hπ : π ≠ .erased) (hs : 0 < s.steps) : P.real (s.upto 0) a v := (h.resolve_left fun h => hπ h.1).2 0 hs

theorem Meaning.Passed.later {P : Meaning} {π : Count} {s : Stage} {a : Term} {v : Value} (h : P.Passed π s a v) (hπ : π ≠ .erased) :
    s.Later fun u => P.real u a v := (h.resolve_left fun h => hπ h.1).2

namespace Value

def isInt (v : Value) : Bool := v matches .lit (.int _)
def isString (v : Value) : Bool := v matches .lit (.string _)
def isNone (v : Value) : Bool := v matches .lit .none
def isNil (v : Value) : Bool := v matches .lit .nil

end Value

theorem value_isInt {v : Value} {s : Shape} (h : v.shape = some s) : s.test .isInt = some v.isInt := by
  cases v with
  | lit l => cases h; cases l <;> rfl
  | _ => cases h <;> rfl

theorem value_isString {v : Value} {s : Shape} (h : v.shape = some s) : s.test .isString = some v.isString := by
  cases v with
  | lit l => cases h; cases l <;> rfl
  | _ => cases h <;> rfl

theorem value_isNone {v : Value} {s : Shape} (h : v.shape = some s) : s.test .isNone = some v.isNone := by
  cases v with
  | lit l => cases h; cases l <;> rfl
  | _ => cases h <;> rfl

theorem value_isNil {v : Value} {s : Shape} (h : v.shape = some s) : s.typedTest .isNil = some v.isNil := by
  cases v with
  | lit l => cases h; cases l <;> rfl
  | _ => cases h <;> rfl

theorem value_truthy {v : Value} {s : Shape} (h : v.shape = some s) : State.truthy v = s.truthy := by
  cases v with
  | lit l =>
    cases h
    cases l with
    | bool b => cases b <;> rfl
    | _ => rfl
  | _ => cases h <;> rfl

/-- A total call ends if its result is a literal and the machine gives that literal. -/
theorem ends_total {b : Base} (hb : b ≠ .any) {R : CallMeaning} (h : Calls (ret .total (base b)) R) {s : Stage} {k : Term → Term} {l : Lit}
    (hk : Steps (k done) (lit l)) (hm : baseMem b (k done)) {v : Value} {vs : List Value}
    (hc : ∀ n (state : State) checked, OutSafe n (state.give (.lit l)) → (∀ message, OutSafe n (state.fail message)) →
      OutSafe n (state.call checked v vs)) : R.real s k fun ws => Meaning.callOf v (vs ++ ws) := by
  obtain ⟨P, hP, rfl⟩ := h.retTotal
  rw [hP.base_inv]
  intro t _ frames hf c heap checked hh
  rw [List.append_nil]
  exact hc _ _ _ (outSafe_next.mpr (hf.value hh fun _ _ => baseReal_lit hb hm hk)) fun message => hf.fail hh c message

theorem int_arg {s : Stage} {P : Meaning} (hP : Means (base .int) P) {a : Term} (ha : P a) {v : Value} (hv : P.Passed .many s a v)
    (hs : 0 < s.steps) : ∃ m, Steps a (lit (.int m)) ∧ v = .lit (.int m) := by
  have hv := hP.agrees (hv.real (by decide) hs)
  rw [hP.base_inv] at ha
  obtain ⟨m, h⟩ := ha
  exact ⟨m, h, lit_of_agrees hv h⟩

theorem two_ints {a b : Term} {m n : Int} (f : Prim) (ha : Steps a (lit (.int m))) (hb : Steps b (lit (.int n))) :
    Steps (app (prim f) (arg .many a (arg .many b done))) (app (prim f) (arg .many (lit (.int m)) (arg .many (lit (.int n)) done))) :=
  .node (.refl _) (steps_args ha (steps_args hb (.refl _)))

/-- A test of one value. -/
theorem test_real {f : Prim} {test : Value → Bool} (hf : f.ty = pi .many (base .any) (ret .total (base .bool)))
    (shape : ∀ {v : Value} {s : Shape}, v.shape = some s → s.test f = some (test v))
    (run : ∀ (s : State) checked v, s.call checked (.prim f) [v] = s.give (.lit (.bool (test v))))
    {R : CallMeaning} (h : Calls f.ty R) (s : Stage) : R.real s (fun as => app (prim f) as) (Meaning.callOf (.prim f)) := by
  rw [hf] at h
  refine h.pi_intro_real fun P hP a ha R h t _ v hv => h.busy (fun vs => callOf_idle _ (v :: vs)) fun hs => ?_
  obtain ⟨w, s, hw, hs, hv⟩ := hP.agrees (hv.real (by decide) hs)
  have result := test_result hw hs (shape hv)
  exact ends_total (b := .bool) (vs := [v]) (by decide) h result ⟨_, result⟩ fun n s checked give _ => by rw [run]; exact give

/-- A test that also takes the type of its value. -/
theorem typedTest_real {f : Prim} {test : Value → Bool} (hf : f.ty = pi .erased type0 (pi .many (var 0) (ret .total (base .bool))))
    (shape : ∀ {v : Value} {s : Shape}, v.shape = some s → s.typedTest f = some (test v))
    (run : ∀ (s : State) checked v w, s.call checked (.prim f) [v, w] = s.give (.lit (.bool (test w))))
    {R : CallMeaning} (h : Calls f.ty R) (s : Stage) : R.real s (fun as => app (prim f) as) (Meaning.callOf (.prim f)) := by
  rw [hf] at h
  refine h.pi_intro_real fun _ _ A _ R h _ _ x _ => ?_
  have h : Calls (pi .many A (ret .total (base .bool))) R := h
  refine h.pi_intro_real fun P hP a ha R h t _ v hv => h.busy (fun vs => callOf_idle _ (x :: v :: vs)) fun hs => ?_
  obtain ⟨w, s, hw, hs, hv⟩ := hP.agrees (hv.real (by decide) hs)
  have result := typedTest_result (A := A) hw hs (shape hv)
  exact ends_total (b := .bool) (vs := [x, v]) (by decide) h result ⟨_, result⟩ fun n s checked give _ => by rw [run]; exact give

/-- `call/cc`: the function gets a continuation, and both ways of returning give a value to the same pending work. -/
theorem callcc_real {R : CallMeaning} (h : Calls (Prim.ty .callcc) R) {s : Stage} (hg : s.Good) :
    R.real s (fun as => app (prim .callcc) as) (Meaning.callOf (.prim .callcc)) := by
  refine h.pi_intro_real fun P hP A hA R h t ht v hv => ?_
  obtain ⟨rfl⟩ := (hv.resolve_right fun h => h.1 rfl).2
  obtain ⟨PA, hPA, _⟩ := type0_member hP hA
  have hPA : Means A PA := ⟨0, hPA⟩
  let K : Term := pi .many A (ret .prog (base .never))
  have h : Calls (pi .many (pi .many K (ret .prog (A.shift 1))) (ret .prog (A.shift 1))) R := h
  refine h.pi_intro_real fun PF hPF f hf R h t' ht' v hv => ?_
  have hv := hv.later (by decide)
  rw [show (ret .prog (A.shift 1)).inst f = ret .prog A from congrArg (ret .prog) (shift_inst A f)] at h
  obtain ⟨PA', hPA', rfl⟩ := h.retProg
  cases hPA'.unique hPA
  intro u hu frames hframes c heap checked hh
  have hgu := hg.mono (le_trans hu (le_trans ht' ht))
  refine outSafe_next.mpr (Safe.of_step fun k hk => ?_)
  have hle : k ≤ u.steps := by omega
  have hw := upto_le hle
  -- The continuation as a value of type `K`.
  obtain ⟨_, RK, hRK, _⟩ : SemTele (.type 0) K := by
    obtain ⟨_, hA0, _⟩ := type0_member hP hA
    exact semPi (l := 0) (s := .type 0) hA0 ⟨_, rfl⟩ fun _ _ => semRet .prog (.base .never)
  have hRK : Calls K RK := ⟨0, hRK⟩
  have hK : Means K (.function false 1 RK) := .function rfl hRK
  let escape : Term := body .prog done
  have memK : (Meaning.function false 1 RK) escape :=
    ⟨fun _ => ⟨escape, .refl _, rfl⟩, hRK.pi_intro fun _ _ _ _ _ h => h.program _⟩
  have realK : (Meaning.function false 1 RK).real (u.upto k) escape (.escape frames) := by
    refine ⟨⟨escape, _, .refl _, rfl, rfl⟩, rfl, hRK.pi_intro_real fun P1 hP1 a ha R h w hw' x hx => ?_⟩
    obtain ⟨_, _, rfl⟩ := h.retProg
    cases hP1.unique hPA
    intro w2 hw2 frames2 _ c2 heap2 checked2 hh2
    have hx := (hx.later (by decide)).mono (hPA.lasting a x) hw2
    exact outSafe_next.mpr ((hframes.mono (le_trans hw2 (le_trans hw' hw))).value hh2 fun i hi => ⟨a, ha, hx i hi⟩)
  obtain ⟨RF, hRF, _, real⟩ := hPF.head trivial
  obtain ⟨R', hR', _, hr⟩ := Calls.pi_elim hRF hK memK
  rw [show (ret .prog (A.shift 1)).inst escape = ret .prog A from congrArg (ret .prog) (shift_inst A escape)] at hR'
  obtain ⟨PA', hPA', rfl⟩ := hR'.retProg
  cases hPA'.unique hPA
  have now := hv.now (hPF.lasting f v) (le_trans hw hu) (by have := hu.steps; simp only [upto]; omega)
  exact hr _ _ _ (real _ f v now) _ (le_refl _) (.escape frames) (.inr ⟨by decide, (hK.lasting _ _).later realK⟩) _ (le_refl _) frames
    (hframes.mono hw) _ heap false (hgu.pass hh hle)

/-- `box`: the new address gets the type of the content. -/
theorem box_real {R : CallMeaning} (h : Calls (Prim.ty .box) R) {s : Stage} (hg : s.Good) :
    R.real s (fun as => app (prim .box) as) (Meaning.callOf (.prim .box)) := by
  refine h.pi_intro_real fun P hP A hA R h t ht x _ => ?_
  have h : Calls (pi .many A (ret .prog (boxOf (A.shift 1)))) R := h
  refine h.pi_intro_real fun PA hPA a ha R h t' ht' v hv => ?_
  have hv := hv.later (by decide)
  rw [show (ret .prog (boxOf (A.shift 1))).inst a = ret .prog (boxOf A) from congrArg (fun B => ret .prog (boxOf B)) (shift_inst A a)] at h
  obtain ⟨PB, hPB, rfl⟩ := h.retProg
  cases hPB.unique ⟨0, .boxOf A done⟩
  intro u hu frames hf c heap checked hh
  have hgu := hg.mono (le_trans hu (le_trans ht' ht))
  have content : (Slot.box A).Content u v := .inr ⟨PA, a, hPA, ha, hv.mono (hPA.lasting a v) hu⟩
  refine outSafe_next.mpr ((hf.mono (u.grow_le (.box A))).value (hgu.add hh content) fun k _ => ?_)
  exact ⟨address heap.length, ⟨_, .refl _⟩, heap.length, A, .refl _, rfl, hgu.new hh _, .refl A⟩

/-- What a box argument is, once a step is left. -/
theorem box_arg {A b : Term} {P : Meaning} (hP : Means (boxOf A) P) {t : Stage} {v : Value} (hv : P.Passed .many t b v) (hs : 0 < t.steps) :
    ∃ n A', Steps b (address n) ∧ v = .box n ∧ t.world[n]? = some (.box A') ∧ Join A A' := by
  have hv := hv.real (by decide) hs
  rw [hP.unique ⟨0, .boxOf A done⟩] at hv
  exact hv

theorem unbox_real {R : CallMeaning} (h : Calls (Prim.ty .unbox) R) {s : Stage} (hg : s.Good) :
    R.real s (fun as => app (prim .unbox) as) (Meaning.callOf (.prim .unbox)) := by
  refine h.pi_intro_real fun P hP A hA R h t ht x _ => ?_
  obtain ⟨PA, hPA, _⟩ := type0_member hP hA
  have hPA : Means A PA := ⟨0, hPA⟩
  have h : Calls (pi .many (boxOf A) (ret .prog (A.shift 1))) R := h
  refine h.pi_intro_real fun PB hPB b _ R h t' ht' v hv => h.busy (fun vs => callOf_idle _ (x :: v :: vs)) fun hs => ?_
  obtain ⟨n, A', _, rfl, hw, j⟩ := box_arg hPB hv hs
  rw [show (ret .prog (A.shift 1)).inst b = ret .prog A from congrArg (ret .prog) (shift_inst A b)] at h
  obtain ⟨PA', hPA', rfl⟩ := h.retProg
  cases hPA'.unique hPA
  intro u hu frames hf c heap checked hh
  obtain ⟨v, hv, content⟩ := (hg.mono (le_trans hu (le_trans ht' ht))).read hh (lookup hu hw)
  have content := (content.resolve_left id).prog (hPA.join j)
  have : State.call ⟨c, frames, heap⟩ checked (.prim .unbox) [x, .box n] = State.give ⟨c, frames, heap⟩ v := by
    simp only [State.call, State.callPrim, hv]
  show OutSafe u.steps (State.call ⟨c, frames, heap⟩ checked (.prim .unbox) [x, .box n])
  rw [this]
  exact outSafe_next.mpr (hf.value hh content)

theorem setBox_real {R : CallMeaning} (h : Calls (Prim.ty .setBox) R) {s : Stage} (hg : s.Good) :
    R.real s (fun as => app (prim .setBox) as) (Meaning.callOf (.prim .setBox)) := by
  refine h.pi_intro_real fun P hP A hA R h t ht x _ => ?_
  have h : Calls (pi .many (boxOf A) (pi .many (A.shift 1) (ret .prog (base .void)))) R := h
  refine h.pi_intro_real fun PB hPB b _ R h t' ht' w hw => h.busy (fun vs => callOf_idle _ (x :: w :: vs)) fun hs => ?_
  obtain ⟨n, A', _, rfl, hw, j⟩ := box_arg hPB hw hs
  rw [show (pi .many (A.shift 1) (ret .prog (base .void))).inst b = pi .many A (ret .prog (base .void)) from
    congrArg (pi .many · (ret .prog (base .void))) (shift_inst A b)] at h
  refine h.pi_intro_real fun PA hPA a ha R h t'' ht'' v hv => ?_
  obtain ⟨PV, hPV, rfl⟩ := h.retProg
  rw [Means.base_inv (b := .void) hPV]
  intro u hu frames hf c heap checked hh
  have content : (Slot.box A').Content u v := .inr ⟨PA, a, hPA.join j, ha, (hv.later (by decide)).mono (hPA.lasting a v) hu⟩
  have fine := (hg.mono (le_trans hu (le_trans ht'' (le_trans ht' ht)))).write hh (lookup (le_trans hu ht'') hw) content
  exact outSafe_next.mpr (hf.value fine fun _ _ => ⟨lit .void, .refl _, .refl _, _, .refl _, rfl⟩)

/-- The test compares addresses, and so do types. -/
theorem sameBox_real {R : CallMeaning} (h : Calls (Prim.ty .sameBox) R) (s : Stage) :
    R.real s (fun as => app (prim .sameBox) as) (Meaning.callOf (.prim .sameBox)) := by
  refine h.pi_intro_real fun _ _ A _ R h t _ x _ => ?_
  have h : Calls (pi .many (boxOf A) (pi .many (boxOf (A.shift 1)) (ret .total (base .bool)))) R := h
  refine h.pi_intro_real fun P hP a _ R h t' _ v hv => ?_
  have h : Calls (pi .many (boxOf ((A.shift 1).inst a)) (ret .total (base .bool))) R := h
  refine h.pi_intro_real fun Q hQ b _ R h t'' ht'' w hw => h.busy (fun vs => callOf_idle _ (x :: v :: w :: vs)) fun hs => ?_
  obtain ⟨m, _, ha, rfl, _⟩ := box_arg hP hv (Nat.lt_of_lt_of_le hs ht''.steps)
  obtain ⟨n, _, hb, rfl, _⟩ := box_arg hQ hw hs
  have args := steps_args (π := .erased) (.refl A) (steps_args (π := .many) ha (steps_args (π := .many) hb (.refl done)))
  have result := (Steps.node (g := .app .total) (.refl (prim .sameBox)) args).trans (.one (.sameBox m n))
  exact ends_total (b := .bool) (vs := [_, _, _]) (by decide) h result ⟨_, result⟩ fun _ _ _ give _ => give

/-- What untyped code has in its hands, once a step is left. -/
theorem opens_arg {s : Stage} {a : Term} {v : Value} (hv : (baseMeaning .any).Passed .many s a v) (hs : 0 < s.steps) : Opens (s.upto 0) v :=
  (anyReal_iff.mp (hv.real (by decide) hs)).2.2.1

theorem asBox_real {R : CallMeaning} (h : Calls (Prim.ty .asBox) R) (s : Stage) :
    R.real s (fun as => app (prim .asBox) as) (Meaning.callOf (.prim .asBox)) := by
  refine h.pi_intro_real fun P hP a _ R h t _ v hv => h.busy (fun vs => callOf_idle _ (v :: vs)) fun hs => ?_
  rw [Means.base_inv (b := .any) hP] at hv
  obtain ⟨PB, hPB, rfl⟩ := h.retProg
  cases hPB.unique ⟨0, .boxOf (base .any) done⟩
  intro u hu frames hf c heap checked hh
  have wrong : OutSafe u.steps (State.fail ⟨c, frames, heap⟩ "wrong type") := hf.fail hh c "wrong type"
  show OutSafe u.steps (State.call ⟨c, frames, heap⟩ checked (.prim .asBox) [v])
  cases v with
  | box n =>
    obtain ⟨A, hA, j⟩ := (opens_arg hv hs).box n rfl
    exact outSafe_next.mpr (hf.value hh fun k _ => ⟨address n, ⟨_, .refl _⟩, n, A, .refl _, rfl, lookup hu hA, j⟩)
  | _ => exact wrong

theorem asEffect_real {R : CallMeaning} (h : Calls (Prim.ty .asEffect) R) (s : Stage) :
    R.real s (fun as => app (prim .asEffect) as) (Meaning.callOf (.prim .asEffect)) := by
  refine h.pi_intro_real fun P hP a _ R h t _ v hv => h.busy (fun vs => callOf_idle _ (v :: vs)) fun hs => ?_
  rw [Means.base_inv (b := .any) hP] at hv
  obtain ⟨PB, hPB, rfl⟩ := h.retProg
  cases hPB.unique ⟨0, .effect (base .any) (base .any)⟩
  intro u hu frames hf c heap checked hh
  have wrong : OutSafe u.steps (State.fail ⟨c, frames, heap⟩ "wrong type") := hf.fail hh c "wrong type"
  show OutSafe u.steps (State.call ⟨c, frames, heap⟩ checked (.prim .asEffect) [v])
  cases v with
  | effect n =>
    obtain ⟨Q, A, hw, jQ, jR⟩ := (opens_arg hv hs).effect n rfl
    exact outSafe_next.mpr (hf.value hh fun k _ => ⟨address n, ⟨_, .refl _⟩, n, Q, A, .refl _, rfl, lookup hu hw, jQ, jR⟩)
  | _ => exact wrong

theorem contents_part {heap : List Value} {x : Value} : ∀ {parts : List Value} {i : Nat}, (State.contents heap parts)[i]? = some x →
    ∃ y ∈ parts, (∃ n, y = .cell n ∧ x = heap.getD n .hole) ∨ (y = x ∧ ∀ n, y ≠ .cell n) := by
  intro parts
  induction parts with
  | nil => intro i h; simp [State.contents] at h
  | cons y parts ih =>
    intro i h
    cases i with
    | zero =>
      cases y with
      | cell n => exact ⟨_, .head _, .inl ⟨n, rfl, by simpa [State.contents] using h.symm⟩⟩
      | _ => exact ⟨_, .head _, .inr ⟨by simpa [State.contents] using h, fun _ h => by cases h⟩⟩
    | succ i =>
      have h : (State.contents heap parts)[i]? = some x := by cases y <;> exact h
      obtain ⟨z, hz, h⟩ := ih h
      exact ⟨z, .tail _ hz, h⟩

theorem partAt_some {parts : List Value} {key x : Value} (h : State.partAt parts key = some x) : ∃ i : Nat, parts[i]? = some x := by
  unfold State.partAt at h
  split at h
  · split at h
    · cases h
    · exact ⟨_, h⟩
  · cases h

/-- What untyped code reads is an `Any`. -/
theorem fetch_real {s : Stage} (hg : s.Good) {frames : List Frame} (hf : Accepts s frames IsAny) {heap : List Value} (hh : s.Fine heap)
    (c : Control) (key : Value) {a : Term} {v : Value} (hv : AnyReal s a v) :
    OutSafe s.steps (State.resume ⟨c, frames, heap⟩ v (.fetch key)) := by
  have wrong : OutSafe s.steps (State.fail ⟨c, frames, heap⟩ "wrong type") := hf.fail hh c "wrong type"
  have absent : OutSafe s.steps (State.give ⟨c, frames, heap⟩ (.lit .nil)) :=
    outSafe_next.mpr (hf.value hh fun _ _ => ⟨_, anyReal_lit _ .nil⟩)
  cases v with
  | data d i parts =>
    show OutSafe s.steps (match State.partAt (State.contents heap parts) key with
      | some .hole | none => State.give ⟨c, frames, heap⟩ (.lit .nil)
      | some part => State.give ⟨c, frames, heap⟩ part)
    split
    · exact absent
    · exact absent
    · rename_i x hx found
      obtain ⟨i, found⟩ := partAt_some found
      obtain ⟨y, hy, reads⟩ := contents_part found
      refine outSafe_next.mpr (hf.value hh fun k hk => ?_)
      rcases (anyReal_iff.mp hv).2.2.1.parts _ _ _ rfl k hk y hy with rfl | ⟨n, A, rfl, hA, j⟩ | ⟨b, hb⟩
      · rcases reads with ⟨_, h, _⟩ | ⟨rfl, _⟩
        · cases h
        · exact absurd rfl hx
      · rcases reads with ⟨m, h, hx⟩ | ⟨_, plain⟩
        · cases h
          obtain ⟨w, hw, content⟩ := hg.read hh hA
          obtain ⟨P, z, hP, _, hz⟩ := content.resolve_left id
          rw [List.getD_eq_getElem?_getD, hw] at hx
          cases hx
          cases hP.unique (Means.join ⟨0, .base .any⟩ j)
          exact ⟨z, hz k hk⟩
        · exact absurd rfl (plain n)
      · rcases reads with ⟨n, rfl, _⟩ | ⟨rfl, _⟩
        · exact absurd rfl (hb.agrees.not_cell n)
        · exact ⟨b, hb⟩
  | _ => exact wrong

theorem read_real {R : CallMeaning} (h : Calls (Prim.ty .read) R) {s : Stage} (hg : s.Good) :
    R.real s (fun as => app (prim .read) as) (Meaning.callOf (.prim .read)) := by
  refine h.pi_intro_real fun P hP a _ R h t ht v hv => h.pi_intro_real fun Q _ b _ R h t' ht' key _ => ?_
  rw [Means.base_inv (b := .any) hP] at hv
  obtain ⟨PA, hPA, rfl⟩ := h.retProg
  rw [Means.base_inv (b := .any) hPA]
  intro u hu frames hf c heap checked hh
  have hgu := hg.mono (le_trans hu (le_trans ht' ht))
  have hv := (hv.later (by decide)).mono (AnyReal.lasting a v) (le_trans hu ht')
  have hf : Accepts u frames IsAny := hf.weaken fun _ _ ⟨b, hb⟩ => ⟨b, hb.canon, hb⟩
  have pushed : Accepts u (.fetch key :: frames) fun u v => AnyReal u a v :=
    hf.push hgu (fun _ => rfl) fun w hw _ frames hf v heap c hh hv => fetch_real (hgu.mono hw) hf hh c key hv
  exact outSafe_next.mpr (pushed.value hh hv)

theorem write_real {R : CallMeaning} (h : Calls (Prim.ty .write) R) {s : Stage} (hg : s.Good) :
    R.real s (fun as => app (prim .write) as) (Meaning.callOf (.prim .write)) := by
  refine h.pi_intro_real fun P hP a _ R h t ht v hv => h.pi_intro_real fun Q _ b _ R h t' ht' key _ =>
    h.busy (fun vs => callOf_idle _ (v :: key :: vs)) fun hs => h.pi_intro_real fun PX hPX x hx R h t'' ht'' w hw => ?_
  rw [Means.base_inv (b := .any) hP] at hv
  obtain ⟨PV, hPV, rfl⟩ := h.retProg
  rw [Means.base_inv (b := .void) hPV]
  intro u hu frames hf c heap checked hh
  have hut : u ≤ t := le_trans hu (le_trans ht'' ht')
  have fail (message : String) : OutSafe u.steps (State.fail ⟨c, frames, heap⟩ message) := hf.fail hh c message
  show OutSafe u.steps (State.call ⟨c, frames, heap⟩ checked (.prim .write) [v, key, w])
  cases v with
  | data d i parts =>
    show OutSafe u.steps (match State.partAt parts key with
      | some (.cell a) =>
        if State.isLocked heap a then State.fail ⟨c, frames, heap⟩ "immutable" else .next ⟨.value (.lit .void), frames, heap.set a w⟩
      | some _ => State.fail ⟨c, frames, heap⟩ "immutable"
      | none => State.fail ⟨c, frames, heap⟩ "sealed")
    split
    · rename_i n found
      split
      · exact fail _
      · obtain ⟨i, found⟩ := partAt_some found
        -- With one step left, nothing can go wrong any more.
        by_cases short : u.steps ≤ 1
        · exact outSafe_next.mpr fun m hm => by
            cases (by omega : m = 0)
            intro h
            cases h
        have known : ∃ A, t.world[n]? = some (.box A) ∧ Join (base .any) A := by
          have value := hv.later (by decide) 1 (by have := hut.steps; omega)
          rcases (anyReal_iff.mp value).2.2.1.parts _ _ _ rfl 0 Nat.zero_lt_one _ (List.mem_of_getElem? found) with h | ⟨_, A, h, hA, j⟩ | ⟨b, hb⟩
          · cases h
          · cases h; exact ⟨A, hA, j⟩
          · exact absurd rfl (hb.agrees.not_cell n)
        obtain ⟨A, hA, j⟩ := known
        have content : (Slot.box A).Content u w := .inr ⟨PX, x, hPX.join j, hx, (hw.later (by decide)).mono (hPX.lasting x w) hu⟩
        have fine := (hg.mono (le_trans hut ht)).write hh (lookup hut hA) content
        exact outSafe_next.mpr (hf.value fine fun _ _ => ⟨lit .void, .refl _, .refl _, _, .refl _, rfl⟩)
    · exact fail _
    · exact fail _
  | _ => exact fail _

theorem prim_real (f : Prim) {R : CallMeaning} (h : Calls f.ty R) {s : Stage} (hg : s.Good) :
    R.real s (fun as => app (prim f) as) (Meaning.callOf (.prim f)) := by
  cases f with
  | makeEffect => exact makeEffect_real h hg
  | copy => exact copy_real h hg
  | cancel => exact cancel_real h hg
  | callcc => exact callcc_real h hg
  | read => exact read_real h hg
  | write => exact write_real h hg
  | asBox => exact asBox_real h s
  | asEffect => exact asEffect_real h s
  | box => exact box_real h hg
  | unbox => exact unbox_real h hg
  | setBox => exact setBox_real h hg
  | sameBox => exact sameBox_real h s
  | add =>
    refine h.pi_intro_real fun P hP a ha R h t _ v hv => h.pi_intro_real fun Q hQ b hb R h t' ht' w hw =>
      h.busy (fun vs => callOf_idle _ (v :: w :: vs)) fun hs => ?_
    obtain ⟨x, hx, rfl⟩ := int_arg hP ha hv (Nat.lt_of_lt_of_le hs ht'.steps)
    obtain ⟨y, hy, rfl⟩ := int_arg hQ hb hw hs
    have result := (two_ints .add hx hy).trans (.one (.add x y))
    refine ends_total (b := .int) (vs := [_, _]) (by decide) h result ⟨_, result⟩ fun n s checked give fail => ?_
    show OutSafe n (if State.fits (x + y) then _ else _)
    split
    · exact give
    · exact fail _
  | less =>
    refine h.pi_intro_real fun P hP a ha R h t _ v hv => h.pi_intro_real fun Q hQ b hb R h t' ht' w hw =>
      h.busy (fun vs => callOf_idle _ (v :: w :: vs)) fun hs => ?_
    obtain ⟨x, hx, rfl⟩ := int_arg hP ha hv (Nat.lt_of_lt_of_le hs ht'.steps)
    obtain ⟨y, hy, rfl⟩ := int_arg hQ hb hw hs
    have result := (two_ints .less hx hy).trans (.one (.less x y))
    exact ends_total (b := .bool) (vs := [_, _]) (by decide) h result ⟨_, result⟩ fun n s checked give _ => give
  | stringLength =>
    refine h.pi_intro_real fun P hP a ha R h t _ v hv => h.busy (fun vs => callOf_idle _ (v :: vs)) fun hs => ?_
    have agrees := hP.agrees (hv.real (by decide) hs)
    rw [Means.base_inv (b := .string) hP] at ha
    obtain ⟨text, ha⟩ := ha
    cases lit_of_agrees agrees ha
    have result := (Steps.node (g := .app .total) (.refl (prim .stringLength)) (steps_args (π := .many) ha (.refl done))).trans
      (.one (.stringLength text))
    exact ends_total (b := .int) (vs := [_]) (by decide) h result ⟨_, result⟩ fun n s checked give _ => give
  | isInt => exact test_real rfl value_isInt (fun _ _ _ => rfl) h s
  | isString => exact test_real rfl value_isString (fun _ _ _ => rfl) h s
  | isNone => exact test_real rfl value_isNone (fun _ _ _ => rfl) h s
  | isNil => exact typedTest_real rfl value_isNil (fun _ _ _ _ => rfl) h s
  | truthy => exact typedTest_real (f := .truthy) (test := State.truthy) rfl (fun h => congrArg some (value_truthy h).symm) (fun _ _ _ _ => rfl) h s
  | freeze =>
    refine h.pi_intro_real fun P hP a ha R h t ht v hv => h.busy (fun vs => callOf_idle _ (v :: vs)) fun hs => ?_
    rw [Means.base_inv (b := .any) hP] at hv ha
    have hv := hv.later (by decide)
    obtain ⟨PA, hPA, rfl⟩ := h.retProg
    rw [Means.base_inv (b := .any) hPA]
    intro u hu frames hf c heap checked hh
    have hgu := hg.mono (le_trans hu ht)
    have wrong : OutSafe u.steps (State.fail ⟨c, frames, heap⟩ "wrong type") := hf.fail hh c "wrong type"
    show OutSafe u.steps (State.call ⟨c, frames, heap⟩ checked (.prim .freeze) [v])
    cases v with
    | data d i parts =>
      -- The mark gets an address of its own.
      have hle := u.grow_le .mark
      have fine := hgu.add hh (slot := .mark) (v := .lock (State.addresses parts)) (.inl trivial)
      exact outSafe_next.mpr ((hf.mono hle).value fine fun k hk =>
        ⟨a, ha, (hv.mono (AnyReal.lasting a _) (le_trans hle hu)) k hk⟩)
    | _ => exact wrong
  | raise =>
    refine h.pi_intro_real fun P hP a ha R h t _ v hv => ?_
    rw [Means.base_inv (b := .any) hP] at hv
    obtain ⟨_, _, rfl⟩ := h.retProg
    intro u hu frames hf c heap checked hh
    exact hf.raises hh c ((hv.later (by decide)).mono (AnyReal.lasting a v) hu)

theorem prim_ending (f : Prim) : f.ty.ending = some (false, f.arity) := by cases f <;> rfl

end Typekernel
