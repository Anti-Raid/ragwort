import Typekernel.Consistent

/-!
# Accepted programs never misuse a value

`works` shows for each rule that running the erased term does not go wrong, and that the pending work gets only values which stand for a
term of the right type. `sound` supplies what the rules rely on: a proof that the test of an `if` succeeded is never a lie.

`Term.plain` says which programs this covers. Assigned variables, `letrec`, boxes, effects and data types are missing.
-/

namespace Typekernel

open Term
open Interp (IsTele)

/-! ## The programs that are covered -/

def Prim.plain : Prim → Bool
  | .box | .unbox | .setBox | .makeEffect => false
  | _ => true

def Tag.plain : Tag → Bool
  | .setField _ | .recIn | .assign | .perform | .handle | .arms | .arm => false
  | _ => true

def Binder.plain : Binder → Bool
  | .recVar | .letVar _ true | .request | .resume _ => false
  | _ => true

/-- Whether an erased program uses neither the heap nor effects. -/
def Term.plain : Term → Bool
  | var _ => true
  | atom (.prim p) => p.plain
  | atom _ => true
  | node g a b => g.plain && a.plain && b.plain
  | .bind g a b => g.plain && a.plain && b.plain

/-! ## Results -/

/-- What a computation of mode `ε` gives. If it is total, the value stands for the computation itself. -/
def Out : Mode → Meaning → Term → Nat → Value → Prop
  | .total, P, a => P.Total a
  | .prog, P, _ => P.Prog

theorem Out.elim {ε : Mode} {P : Meaning} {a : Term} {n : Nat} {v : Value} (h : Out ε P a n v) (ha : ε = .total → P a) :
    ∃ b, P b ∧ P.real n b v ∧ (ε = .total → b = a) := by
  cases ε with
  | total => exact ⟨a, ha rfl, h, fun _ => rfl⟩
  | prog => obtain ⟨b, hb, hv⟩ := h; exact ⟨b, hb, hv, fun h => by cases h⟩

theorem Out.prog {ε : Mode} {P : Meaning} {a : Term} {n : Nat} {v : Value} (h : Out ε P a n v) (ha : ε = .total → P a) : P.Prog n v := by
  obtain ⟨b, hb, hv, _⟩ := h.elim ha
  exact ⟨b, hb, hv⟩

theorem Out.join {ε : Mode} {A : Term} {P : Meaning} (hP : Means A P) {a b : Term} {n : Nat} {v : Value} (h : Out ε P a n v)
    (j : Join a b) : Out ε P b n v := by
  cases ε with
  | total => exact hP.good.2.1 _ _ _ _ h j
  | prog => exact h

theorem Means.real_mono {A : Term} {P : Meaning} (h : Means A P) {n m : Nat} {a : Term} {v : Value} (hv : P.real n a v) (hm : m ≤ n) :
    P.real m a v := h.good.2.2 _ _ _ _ hv hm

theorem Calls.real_mono {T : Term} {R : CallMeaning} (h : Calls T R) {n m : Nat} {k : Term → Term} {c : Comp} (hc : R.real n k c)
    (hm : m ≤ n) : R.real m k c := h.good.2.2 _ _ _ _ hc hm

theorem Calls.real_join {T : Term} {R : CallMeaning} (h : Calls T R) {n : Nat} {k k' : Term → Term} {c : Comp} (hc : R.real n k c)
    (j : ∀ as, Join (k as) (k' as)) : R.real n k' c := h.good.2.1 _ _ _ _ j hc

theorem Calls.weaken {T : Term} {R : CallMeaning} (h : Calls T R) {n : Nat} {k : Term → Term} {c c' : Comp} (hc : R.real n k c)
    (w : ∀ vs j frames, c vs j frames → c' vs j frames) : R.real n k c' := by
  obtain ⟨l, h⟩ := h
  generalize hS : Sense.call R = S at h
  induction h generalizing R n k c c' with
  | step _ _ ih => exact ih hc w hS
  | retProg | retTotal | all => cases hS; exact fun j hj frames hf => w _ _ _ (hc j hj frames hf)
  | pi _ _ _ _ ihT => cases hS; exact fun a R ha hR m hm v hv => ihT a R ha hR (hc a R ha hR m hm v hv) (fun vs => w (v :: vs)) rfl
  | _ => cases hS

/-- Running `t` for up to `n` steps does not go wrong, if the pending work accepts the values of `Q`. -/
def Runs (n : Nat) (ρ : List Value) (t : Term) (Q : Nat → Value → Prop) : Prop :=
  ∀ i, i ≤ n → ∀ frames heap, Accepts i frames Q → Safe i ⟨.eval ρ t, frames, heap⟩

theorem Runs.weaken {n : Nat} {ρ : List Value} {t : Term} {Q Q' : Nat → Value → Prop} (h : Runs n ρ t Q) (w : ∀ i v, Q i v → Q' i v) :
    Runs n ρ t Q' := fun i hi frames heap hf => h i hi frames heap (hf.weaken w)

/-- A term that is a value already. -/
theorem Runs.value {n : Nat} {ρ : List Value} {t : Term} {Q : Nat → Value → Prop} {v : Value}
    (h : ∀ s : State, s.eval ρ t = s.give v) (hv : ∀ i, i ≤ n → Q i v) : Runs n ρ t Q := by
  intro i hi frames heap hf
  refine .of_step fun m hm => ?_
  have : State.step ⟨.eval ρ t, frames, heap⟩ = State.give ⟨.eval ρ t, frames, heap⟩ v := h _
  rw [this]
  exact (hf.mono (Nat.le_of_lt hm)).value (hv m (Nat.le_trans (Nat.le_of_lt hm) hi)) heap

/-! ## The values of the variables -/

/-- Each variable that `U` uses has a value that stands for its term. -/
def Env (n : Nat) (Γ : Ctx) (σ : Nat → Term) (ρ : List Value) (U : Uses) : Prop :=
  ∀ i, U i ≠ .erased → ∃ (e : Entry) (v : Value), Γ[i]? = some e ∧ ρ[i]? = some v ∧ e.late = false ∧
    ∀ P, Means ((e.ty.shift (i + 1)).subst σ) P → P.real n (σ i) v

section
variable {n m : Nat} {Γ : Ctx} {σ : Nat → Term} {ρ : List Value} {U V : Uses} {π : Count}

theorem Env.nil (n : Nat) (σ : Nat → Term) : Env n [] σ [] Uses.none := fun _ h => absurd rfl h

theorem Env.mono (h : Env n Γ σ ρ U) (hm : m ≤ n) : Env m Γ σ ρ U := by
  intro i hi
  obtain ⟨e, v, he, hv, hl, h⟩ := h i hi
  exact ⟨e, v, he, hv, hl, fun P hP => hP.real_mono (h P hP) hm⟩

theorem Env.sub (h : Env n Γ σ ρ U) (hU : ∀ i, U i = .erased → V i = .erased) : Env n Γ σ ρ V :=
  fun i hi => h i fun e => hi (hU i e)

theorem Env.left (h : Env n Γ σ ρ (U.plus V)) : Env n Γ σ ρ U := h.sub fun _ h => (Count.plus_erased.mp h).1
theorem Env.right (h : Env n Γ σ ρ (U.plus V)) : Env n Γ σ ρ V := h.sub fun _ h => (Count.plus_erased.mp h).2
theorem Env.first (h : Env n Γ σ ρ (U.larger V)) : Env n Γ σ ρ U := h.sub fun _ h => (Count.larger_erased.mp h).1
theorem Env.second (h : Env n Γ σ ρ (U.larger V)) : Env n Γ σ ρ V := h.sub fun _ h => (Count.larger_erased.mp h).2
theorem Env.inside (h : Env n Γ σ ρ (U.times π)) (hπ : π ≠ .erased) : Env n Γ σ ρ U :=
  h.sub fun _ h => (Count.times_erased.mp h).resolve_left hπ

theorem Env.cons (h : Env n Γ σ ρ U.outside) {e : Entry} {a : Term} {v : Value}
    (hv : U 0 ≠ .erased → e.late = false ∧ ∀ P, Means (e.ty.subst σ) P → P.real n a v) :
    Env n (e :: Γ) (cons a σ) (v :: ρ) U := by
  intro i hi
  cases i with
  | zero =>
    refine ⟨e, v, rfl, rfl, (hv hi).1, fun P hP => (hv hi).2 P ?_⟩
    rw [shift_cons, shift_zero] at hP
    exact hP
  | succ i =>
    obtain ⟨e', v', he, hv, hl, h⟩ := h i hi
    refine ⟨e', v', he, hv, hl, fun P hP => h P ?_⟩
    rw [shift_cons] at hP
    exact hP

end

theorem allows_used {π ρ : Count} (h : π.allows ρ = true) (hρ : ρ ≠ .erased) : π ≠ .erased := by
  rintro rfl
  exact hρ (Count.erased_allows.mp h)

/-! ## Primitives -/

theorem steps_of_agrees {a : Term} {l : Lit} : Agrees a (.lit l) → Steps a (lit l) := by
  rintro ⟨w, s, h, hw, hv⟩
  cases hv
  exact lit_of_shape hw ▸ h

theorem baseReal_lit {b : Base} (hb : b ≠ .any) {n : Nat} {a : Term} {l : Lit} (hm : baseMem b a) (h : Steps a (lit l)) :
    baseReal b n a (.lit l) := by
  cases b <;> first | exact absurd rfl hb | exact ⟨hm, l, h, rfl⟩

theorem lit_real {l : Lit} {P : Meaning} (h : Means l.ty P) (n : Nat) : P.real n (lit l) (.lit l) := by
  cases l <;> rw [Means.base_inv h] <;>
    first
    | exact ⟨⟨_, .refl _⟩, _, .refl _, rfl⟩
    | exact ⟨.refl _, _, .refl _, rfl⟩

theorem Meaning.Passed.real {P : Meaning} {π : Count} {n : Nat} {a : Term} {v : Value} (h : P.Passed π n a v) (hπ : π ≠ .erased) :
    P.real n a v := (h.resolve_left fun h => hπ h.1).2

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
theorem ends_total {b : Base} (hb : b ≠ .any) {R : CallMeaning} (h : Calls (ret .total (base b)) R) {n : Nat} {k : Term → Term} {l : Lit}
    (hk : Steps (k done) (lit l)) (hm : baseMem b (k done)) {c : Comp}
    (hc : ∀ j, j ≤ n → ∀ frames, Raises j frames → (∀ heap, Safe j ⟨.value (.lit l), frames, heap⟩) → c [] j frames) : R.real n k c := by
  obtain ⟨P, hP, rfl⟩ := h.retTotal
  rw [hP.base_inv]
  exact fun j hj frames hf => hc j hj frames hf.raises fun heap => hf.value (baseReal_lit hb hm hk) heap

theorem int_arg {n : Nat} {P : Meaning} (hP : Means (base .int) P) {a : Term} (ha : P a) {v : Value} (hv : P.Passed .many n a v) :
    ∃ m, Steps a (lit (.int m)) ∧ v = .lit (.int m) := by
  rw [hP.base_inv] at ha hv
  obtain ⟨m, h⟩ := ha
  exact ⟨m, h, lit_of_agrees (Means.agrees ⟨0, .base .int⟩ (hv.real (by decide))) h⟩

theorem two_ints {a b : Term} {m n : Int} (f : Prim) (ha : Steps a (lit (.int m))) (hb : Steps b (lit (.int n))) :
    Steps (app (prim f) (arg .many a (arg .many b done))) (app (prim f) (arg .many (lit (.int m)) (arg .many (lit (.int n)) done))) :=
  .node (.refl _) (steps_args ha (steps_args hb (.refl _)))

/-- `call/cc`: the function gets a continuation, and both ways of returning give a value to the same pending work. -/
theorem callcc_real {R : CallMeaning} (h : Calls (Prim.ty .callcc) R) (n : Nat) :
    R.real n (fun as => app (prim .callcc) as) (Meaning.callOf (.prim .callcc)) := by
  refine h.pi_intro_real fun P hP A hA R h m _ v hv => ?_
  obtain ⟨rfl⟩ := (hv.resolve_right fun h => h.1 rfl).2
  obtain ⟨PA, hPA, _⟩ := type0_member hP hA
  let K : Term := pi .many A (ret .prog (base .never))
  have h : Calls (pi .many (pi .many K (ret .prog (A.shift 1))) (ret .prog (A.shift 1))) R := h
  refine h.pi_intro_real fun PF hPF f hf R h m' hm' v hv => ?_
  have hv := hv.real (by decide)
  rw [show (ret .prog (A.shift 1)).inst f = ret .prog A from congrArg (ret .prog) (shift_inst A f)] at h
  obtain ⟨PA', hPA', rfl⟩ := h.retProg
  cases hPA'.unique ⟨0, hPA⟩
  intro j hj frames hframes c heap checked
  refine Safe.of_step fun i hi => ?_
  -- The continuation as a value of type `K`.
  have tele : SemTele (.type 0) K := semPi (l := 0) (s := .type 0) hPA ⟨_, rfl⟩ fun _ _ => semRet .prog (.base .never)
  obtain ⟨_, RK, hRK, _⟩ := tele
  have hRK : Calls K RK := ⟨0, hRK⟩
  have hK : Means K (.function false 1 RK) := .function rfl hRK
  let k : Term := body .prog done
  have memK : (Meaning.function false 1 RK) k :=
    ⟨fun _ => ⟨k, .refl _, rfl⟩, hRK.pi_intro fun _ _ _ _ _ h => h.program _⟩
  have realK : (Meaning.function false 1 RK).real i k (.escape frames) := by
    refine ⟨⟨k, _, .refl _, rfl, rfl⟩, rfl, hRK.pi_intro_real fun P1 hP1 a ha R h m2 hm2 x hx => ?_⟩
    obtain ⟨_, _, rfl⟩ := h.retProg
    cases hP1.unique ⟨0, hPA⟩
    intro j2 hj2 frames2 _ c2 heap2 checked2
    have hx := hP1.real_mono (hx.real (by decide)) hj2
    exact (hframes.mono (Nat.le_trans hj2 (Nat.le_trans hm2 (Nat.le_of_lt hi)))).value ⟨a, ha, hx⟩ heap2
  obtain ⟨RF, hRF, _, real⟩ := hPF.head trivial
  obtain ⟨R', hR', _, hr⟩ := Calls.pi_elim hRF hK memK
  rw [show (ret .prog (A.shift 1)).inst k = ret .prog A from congrArg (ret .prog) (shift_inst A k)] at hR'
  obtain ⟨PA', hPA', rfl⟩ := hR'.retProg
  cases hPA'.unique ⟨0, hPA⟩
  have him : i ≤ m' := Nat.le_trans (Nat.le_of_lt hi) hj
  exact hr m' _ _ (real m' f v hv) i him (.escape frames) (.inr ⟨by decide, realK⟩) i (Nat.le_refl i) frames
    (hframes.mono (Nat.le_of_lt hi)) _ heap false

theorem prim_real (f : Prim) (hf : f.plain = true) {R : CallMeaning} (h : Calls f.ty R) (n : Nat) :
    R.real n (fun as => app (prim f) as) (Meaning.callOf (.prim f)) := by
  cases f with
  | box | unbox | setBox | makeEffect => cases hf
  | callcc => exact callcc_real h n
  | add =>
    refine h.pi_intro_real fun P hP a ha R h m _ v hv => h.pi_intro_real fun Q hQ b hb R h m' _ w hw => ?_
    obtain ⟨x, hx, rfl⟩ := int_arg hP ha hv
    obtain ⟨y, hy, rfl⟩ := int_arg hQ hb hw
    have result := (two_ints .add hx hy).trans (.one (.add x y))
    refine ends_total (b := .int) (by decide) h result ⟨_, result⟩ fun j _ frames hr hs c heap checked => ?_
    show OutSafe j (if State.fits (x + y) then _ else _)
    split
    · exact hs heap
    · exact hr.fail c heap _
  | less =>
    refine h.pi_intro_real fun P hP a ha R h m _ v hv => h.pi_intro_real fun Q hQ b hb R h m' _ w hw => ?_
    obtain ⟨x, hx, rfl⟩ := int_arg hP ha hv
    obtain ⟨y, hy, rfl⟩ := int_arg hQ hb hw
    have result := (two_ints .less hx hy).trans (.one (.less x y))
    exact ends_total (b := .bool) (by decide) h result ⟨_, result⟩ fun j _ frames _ hs c heap checked => hs heap
  | stringLength =>
    refine h.pi_intro_real fun P hP a ha R h m _ v hv => ?_
    rw [Means.base_inv (b := .string) hP] at ha hv
    obtain ⟨t, ha⟩ := ha
    cases lit_of_agrees (Means.agrees ⟨0, .base .string⟩ (hv.real (by decide))) ha
    have result := (Steps.node (g := .app .total) (.refl (prim .stringLength)) (steps_args (π := .many) ha (.refl done))).trans
      (.one (.stringLength t))
    exact ends_total (b := .int) (by decide) h result ⟨_, result⟩ fun j _ frames _ hs c heap checked => hs heap
  | isInt =>
    refine h.pi_intro_real fun P hP a ha R h m _ v hv => ?_
    obtain ⟨w, s, hw, hs, shape⟩ := hP.agrees (hv.real (by decide))
    have result := test_result hw hs (value_isInt shape)
    exact ends_total (b := .bool) (by decide) h result ⟨_, result⟩ fun j _ frames _ hs c heap checked => hs heap
  | isString =>
    refine h.pi_intro_real fun P hP a ha R h m _ v hv => ?_
    obtain ⟨w, s, hw, hs, shape⟩ := hP.agrees (hv.real (by decide))
    have result := test_result hw hs (value_isString shape)
    exact ends_total (b := .bool) (by decide) h result ⟨_, result⟩ fun j _ frames _ hs c heap checked => hs heap
  | isNone =>
    refine h.pi_intro_real fun P hP a ha R h m _ v hv => ?_
    obtain ⟨w, s, hw, hs, shape⟩ := hP.agrees (hv.real (by decide))
    have result := test_result hw hs (value_isNone shape)
    exact ends_total (b := .bool) (by decide) h result ⟨_, result⟩ fun j _ frames _ hs c heap checked => hs heap
  | isNil =>
    refine h.pi_intro_real fun _ _ A _ R h _ _ _ _ => h.pi_intro_real fun P hP a ha R h m _ v hv => ?_
    obtain ⟨w, s, hw, hs, shape⟩ := hP.agrees (hv.real (by decide))
    have result := typedTest_result (A := A) hw hs (value_isNil shape)
    exact ends_total (b := .bool) (by decide) h result ⟨_, result⟩ fun j _ frames _ hs c heap checked => hs heap
  | truthy =>
    refine h.pi_intro_real fun _ _ A _ R h _ _ _ _ => h.pi_intro_real fun P hP a ha R h m _ v hv => ?_
    obtain ⟨w, s, hw, hs, shape⟩ := hP.agrees (hv.real (by decide))
    have result := typedTest_result (f := .truthy) (A := A) hw hs rfl
    rw [← value_truthy shape] at result
    exact ends_total (b := .bool) (by decide) h result ⟨_, result⟩ fun j _ frames _ hs c heap checked => hs heap
  | raise =>
    refine h.pi_intro_real fun P hP a ha R h m _ v hv => ?_
    rw [Means.base_inv (b := .any) hP] at hv
    obtain ⟨_, _, rfl⟩ := h.retProg
    intro j hj frames hf c heap checked
    exact hf.raises c heap v a (AnyReal.mono (hv.real (by decide)) hj)

theorem prim_ending (f : Prim) : f.ty.ending = some (false, f.arity) := by cases f <;> rfl

/-! ## Calls -/

/-- A call of `f` in which the arguments `done` are evaluated already. -/
def callFrom (checked : Bool) (f : Value) (done : List Value) : Comp :=
  fun vs j frames => ∀ c heap, OutSafe j (State.call ⟨c, frames, heap⟩ checked f (done ++ vs))

/-- Running the body of a function with these arguments. -/
def entered (ρ : List Value) (code : Term) : Comp := fun vs j frames =>
  ∃ env t, State.enter ρ code vs = some (env, t) ∧ ∀ heap, Safe j ⟨.eval env t, frames, heap⟩

theorem entered_call {ρ : List Value} {code : Term} {vs : List Value} {j : Nat} {frames : List Frame} (h : entered ρ code vs j frames) :
    Meaning.callOf (.closure ρ code) vs j frames := by
  obtain ⟨env, t, he, h⟩ := h
  intro c heap checked
  simp only [State.call, he]
  exact h heap

/-- Untyped code may call a value of type `Any` at each type that has only `Any`. -/
theorem AnyTele.calls {T : Term} (h : AnyTele T) (σ : Nat → Term) : T.subst σ = T ∧ ∃ R, Calls T R ∧ (∀ k, R k) ∧
    ∀ n k c, (∀ j, j ≤ n → ∀ vs : List Value, (∀ x ∈ vs, IsAny j x) → ∀ frames, Accepts j frames IsAny → c vs j frames) →
      R.real n k c := by
  induction h generalizing σ with
  | ret =>
    refine ⟨rfl, _, ⟨0, .retProg (.base .any)⟩, fun _ => trivial, fun n k c h j hj frames hf => ?_⟩
    refine h j hj [] (fun x hx => by cases hx) frames (hf.weaken fun i v ⟨a, hv⟩ => ?_)
    obtain ⟨w, s, h1, h2, _⟩ := hv.agrees
    exact ⟨a, ⟨w, s, h1, h2⟩, hv⟩
  | @pi T _ ih =>
    have closed (a : Term) : T.inst a = T := (ih _).1
    obtain ⟨_, R, hR, mem, real⟩ := ih σ
    refine ⟨congrArg (Term.pi .many (base .any)) (ih _).1, .pi .many (baseMeaning .any) fun _ R' => R' = R, ?_, ?_, ?_⟩
    · obtain ⟨l, hR⟩ := hR
      exact ⟨l, .pi (.base .any) (fun _ _ => ⟨R, rfl⟩) fun a R' _ h => by rw [closed, h]; exact hR⟩
    · rintro k a R' _ rfl
      exact mem _
    · rintro n k c h a R' _ rfl m hm v hv
      refine real m _ _ fun j hj vs hvs frames hf => h j (Nat.le_trans hj hm) (v :: vs) (fun x hx => ?_) frames hf
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨a, AnyReal.mono (hv.real (by decide)) hj⟩
      · exact hvs x hx

theorem hasBase_real {b : Base} {n : Nat} {a : Term} {v : Value} (h : AnyReal n a v) (hb : State.hasBase b v = true) :
    baseMeaning b a ∧ (baseMeaning b).real n a v := by
  have ha := h.agrees
  cases b with
  | any => obtain ⟨w, s, h1, h2, _⟩ := ha; exact ⟨⟨w, s, h1, h2⟩, h⟩
  | _ =>
    cases v with
    | lit l =>
      have hl := steps_of_agrees ha
      cases l <;>
        first
        | exact ⟨⟨_, hl⟩, ⟨_, hl⟩, _, hl, rfl⟩
        | exact ⟨hl, hl, _, hl, rfl⟩
        | cases hb
    | _ => simp [State.hasBase] at hb

/-! ## What each judgment promises about runs -/

def Works : Judg → Prop
  | .term p Γ t A ε U => p = .runtime → t.erase.plain = true → (∀ σ, Fits Γ σ → ∃ P, Means (A.subst σ) P) ∧
      ∀ n σ ρ, Fits Γ σ → Env n Γ σ ρ U → ∀ P, Means (A.subst σ) P → Runs n ρ t.erase (Out ε P (t.subst σ))
  | .lams p Γ t T U => p = .runtime → t.erase.plain = true →
      (∃ b k, T.ending = some (b, k) ∧ t.erase.codeArity = some k) ∧ (∀ (s : State) ρ, s.eval ρ t.erase = s.give (.closure ρ t.erase)) ∧
      ∀ n σ ρ, Fits Γ σ → Env n Γ σ ρ U → ∀ R, Calls (T.subst σ) R → R.real n (fun as => app (t.subst σ) as) (entered ρ t.erase)
  | .args p Γ as T B ε U => p = .runtime → as.erase.plain = true → ∀ n σ ρ, Fits Γ σ → Env n Γ σ ρ U →
      ∀ R, Calls (T.subst σ) R → ∀ k, R k → ∀ checked f done, R.real n k (callFrom checked f done) → ∀ P, Means (B.subst σ) P →
      ∀ i, i ≤ n → ∀ frames c heap, Accepts i frames (Out ε P (k (as.subst σ))) →
        OutSafe i (State.nextArgument ⟨c, frames, heap⟩ checked ρ f done as.erase)
  | _ => True

theorem Works.run {p : Place} {Γ : Ctx} {t A : Term} {ε : Mode} {U : Uses} (w : Works (.term p Γ t A ε U)) (hp : p = .runtime)
    (hplain : t.erase.plain = true) (n : Nat) (σ : Nat → Term) (ρ : List Value) (f : Fits Γ σ) (r : Env n Γ σ ρ U) :
    ∃ P, Means (A.subst σ) P ∧ Runs n ρ t.erase (Out ε P (t.subst σ)) := by
  obtain ⟨P, hP⟩ := (w hp hplain).1 σ f
  exact ⟨P, hP, (w hp hplain).2 n σ ρ f r P hP⟩

/-- Evaluates a part first. The frame says what happens with its value. -/
theorem push_run {n : Nat} {ρ : List Value} {t part : Term} {frame : Frame} {Q Q' : Nat → Value → Prop}
    (first : ∀ frames heap, State.step ⟨.eval ρ t, frames, heap⟩ = .next ⟨.eval ρ part, frame :: frames, heap⟩)
    (guardless : ∀ frames, State.findGuard (frame :: frames) = State.findGuard frames) (hpart : Runs n ρ part Q')
    (rest : ∀ i, i < n → ∀ frames, Accepts i frames Q → ∀ v heap c, Q' (i + 1) v →
      OutSafe i (State.resume ⟨c, frames, heap⟩ v frame)) : Runs n ρ t Q := by
  intro i hi frames heap hf
  refine .of_step fun m hm => ?_
  rw [first]
  have hmn := Nat.lt_of_lt_of_le hm hi
  refine hpart m (Nat.le_of_lt hmn) _ _ ((hf.mono (Nat.le_of_lt hm)).push (guardless _) fun j hj v heap c hv => ?_)
  exact rest j (Nat.lt_trans hj hmn) frames (hf.mono (Nat.le_of_lt (Nat.lt_trans hj hm))) v heap c hv

theorem plain_tag {g : Tag} {a b : Term} (h : (node g a b).plain = true) : g.plain = true := by
  simp only [Term.plain, Bool.and_eq_true] at h
  exact h.1.1

theorem test_true {v : Value} (h : State.truthy v = true) (s : State) (ρ : List Value) (A t B u : Term) :
    s.resume v (.test ρ (node .branches (.bind .branch A t) (.bind .branch B u))) = .next { s with control := .eval (.hole :: ρ) t } := by
  simp [State.resume, h]

theorem test_false {v : Value} (h : State.truthy v = false) (s : State) (ρ : List Value) (A t B u : Term) :
    s.resume v (.test ρ (node .branches (.bind .branch A t) (.bind .branch B u))) = .next { s with control := .eval (.hole :: ρ) u } := by
  simp [State.resume, h]

theorem plain_node {g : Tag} {a b : Term} (h : (node g a b).plain = true) : a.plain = true ∧ b.plain = true := by
  simp only [Term.plain, Bool.and_eq_true] at h
  exact ⟨h.1.2, h.2⟩

theorem plain_bind {g : Binder} {a b : Term} (h : (Term.bind g a b).plain = true) : g.plain = true ∧ b.plain = true := by
  simp only [Term.plain, Bool.and_eq_true] at h
  exact ⟨h.1.1, h.2⟩

theorem same_type_cons (B a : Term) (σ : Nat → Term) : (B.shift 1).subst (cons a σ) = B.subst σ := by rw [shift_cons, shift_zero]

theorem join_modes {δ ε : Mode} (h : δ.join ε = .total) : δ = .total ∧ ε = .total := by
  cases δ <;> cases ε <;> first | exact ⟨rfl, rfl⟩ | cases h

/-- **Running what a rule accepts does not go wrong.** -/
theorem works {M : Module} (hd : ∀ c, M.defn c = none) (hdata : ∀ d, M.data d = none) {j : Judg} (h : Ok M j) : Works j := by
  have single {Γ : Ctx} {σ : Nat → Term} {π : Count} {A a : Term} {P : Meaning} (f : Fits Γ σ) (hA : Means (A.subst σ) P) (ha : P a) :
      Fits (⟨π, A, none, false, false⟩ :: Γ) (cons a σ) := f.cons ⟨P, hA, fun _ => ha⟩ (fun _ h => by cases h) rfl
  have known {Γ : Ctx} {σ : Nat → Term} {π : Count} {A t : Term} {P : Meaning} (f : Fits Γ σ) (hA : Means (A.subst σ) P) (ha : P (t.subst σ)) :
      Fits (⟨π, A, some t, false, false⟩ :: Γ) (cons (t.subst σ) σ) :=
    f.cons ⟨P, hA, fun _ => ha⟩ (fun _ h => by cases h; exact .refl _) rfl
  have branch {Γ : Ctx} {σ : Nat → Term} {test : Term} {b : Bool} (f : Fits Γ σ) (h : Steps (test.subst σ) (lit (.bool b))) :
      Fits (⟨.erased, eq (base .bool) test (lit (.bool b)), none, false, false⟩ :: Γ) (cons (proof (atom .refl)) σ) :=
    single f ⟨0, .eq _ _ _⟩ ⟨_, h, .refl _⟩
  -- The value of a new variable that is used.
  have fresh {n : Nat} {Γ : Ctx} {σ : Nat → Term} {ρ : List Value} {U : Uses} {π : Count} {A a : Term} {val : Option Term} {P : Meaning}
      {v : Value} (r : Env n Γ σ ρ U.outside) (hA : Means (A.subst σ) P) (allowed : π.allows (U 0) = true)
      (hv : π ≠ .erased → P.real n a v) : Env n (⟨π, A, val, false, false⟩ :: Γ) (cons a σ) (v :: ρ) U :=
    r.cons fun hu => ⟨rfl, fun P' hP' => by cases hA.unique hP'; exact hv (allows_used allowed hu)⟩
  -- A variable that is not used, such as the proof in a branch.
  have hidden {n : Nat} {Γ : Ctx} {σ : Nat → Term} {ρ : List Value} {U : Uses} {e : Entry} {a : Term} {v : Value}
      (r : Env n Γ σ ρ U.outside) (hU : U 0 = .erased) : Env n (e :: Γ) (cons a σ) (v :: ρ) U := r.cons fun hu => absurd hU hu
  -- Total terms belong to the meaning of their type.
  have member {p : Place} {Γ : Ctx} {t A : Term} {ε : Mode} {U : Uses} {σ : Nat → Term} {P : Meaning} (h : Ok M (.term p Γ t A ε U))
      (f : Fits Γ σ) (hP : Means (A.subst σ) P) (hε : ε = .total) : P (t.subst σ) := by
    obtain ⟨P', hP', ht⟩ := sound hd hdata h hε σ f
    cases hP.unique hP'
    exact ht
  have ofSort {Γ : Ctx} {A : Term} {s : Level} {U : Uses} {σ : Nat → Term} (h : Ok M (.term .erased Γ A (sort s) .total U)) (f : Fits Γ σ) :
      ∃ P, Means (A.subst σ) P := (SemType.of (sound hd hdata h rfl σ f)).means
  induction h with
  | @var p Γ i e hi hl =>
    intro hp _
    subst hp
    refine ⟨fun σ f => (f.typed i e hi).imp fun _ h => h.1, fun n σ ρ f r P hP => ?_⟩
    obtain ⟨e', v, hi', hv, _, real⟩ := r i (by simp [Place.use, Uses.one])
    rw [hi] at hi'
    cases hi'
    have hr := real P hP
    refine .value (v := v) (fun s => ?_) fun j hj => hP.real_mono hr hj
    have agrees := hP.agrees hr
    simp only [Term.erase, State.eval, hv]
    cases v with
    | hole => exact absurd rfl agrees.not_hole
    | cell a => exact absurd rfl (agrees.not_cell a)
    | _ => rfl
  | @late p Γ i e hi hl =>
    intro hp _
    subst hp
    refine ⟨fun σ f => (f.typed i e hi).imp fun _ h => h.1, fun n σ ρ f r P hP => ?_⟩
    obtain ⟨e', v, hi', _, hl', _⟩ := r i (by simp [Place.use, Uses.one])
    rw [hi] at hi'
    cases hi'
    rw [hl] at hl'
    cases hl'
  | const hc => rw [hd] at hc; cases hc
  | prim =>
    rename_i g
    intro _ hp
    obtain ⟨_, _, _, R, hR, _⟩ := prim_type g
    have hT : Means g.ty (.function false g.arity R) := .function (prim_ending g) ⟨_, hR⟩
    refine ⟨fun σ _ => ⟨_, by rw [prim_subst]; exact hT⟩, fun n σ ρ _ _ P hP => ?_⟩
    rw [prim_subst] at hP
    cases hP.unique hT
    exact .value (v := .prim g) (fun _ => rfl) fun i _ => ⟨⟨_, _, .refl _, rfl, rfl⟩, rfl, prim_real g hp ⟨_, hR⟩ i⟩
  | @lit _ _ l =>
    intro _ _
    have closed (σ : Nat → Term) : l.ty.subst σ = l.ty := by cases l <;> rfl
    refine ⟨fun σ _ => ?_, fun n σ ρ _ _ P hP => ?_⟩
    · rw [closed]
      obtain ⟨P, hP, _⟩ := lit_member l
      exact ⟨P, hP⟩
    · rw [closed] at hP
      exact .value (v := .lit l) (fun _ => rfl) fun i _ => lit_real hP i
  | sort | base | falsum | boxOf | nullable | effect | eqType | refl | proof | tele => intro hp; cases hp
  | lam hT ht _ iht =>
    intro hp hplain
    obtain ⟨⟨b, k, hb, hk⟩, value, real⟩ := iht hp hplain
    refine ⟨fun σ f => ((sound hd hdata hT).2 σ f).type.means, fun n σ ρ f r P hP => ?_⟩
    obtain ⟨R, hR, rfl⟩ := hP.function_inv (ending_subst hb)
    refine .value (value · ρ) fun i hi => ⟨⟨_, _, .refl _, (sound hd hdata ht σ f).1, rfl⟩, hk, ?_⟩
    exact hR.weaken (real i σ ρ f (r.mono hi) R hR) fun _ _ _ => entered_call
  | @lamsBody p Γ δ ε t B U ht fits ih =>
    intro hp hplain
    have hplain := (plain_node (g := .body ε) hplain).1
    refine ⟨⟨_, _, rfl, rfl⟩, fun _ _ => rfl, fun n σ ρ f r R hR => ?_⟩
    obtain ⟨P, hP, run⟩ := Works.run ih hp hplain n σ ρ f r
    have mem := member ht f hP
    cases ε with
    | prog =>
      obtain ⟨P', hP', rfl⟩ := Calls.retProg hR
      cases hP.unique hP'
      exact fun j hj frames hf => ⟨_, _, rfl, fun heap => run j hj frames heap (hf.weaken fun _ _ hv => hv.prog mem)⟩
    | total =>
      cases δ with
      | prog => cases fits
      | total =>
        obtain ⟨P', hP', rfl⟩ := Calls.retTotal hR
        cases hP.unique hP'
        refine fun j hj frames hf => ⟨_, _, rfl, fun heap => run j hj frames heap (hf.weaken fun _ _ hv => ?_)⟩
        exact hP.good.2.1 _ _ _ _ hv (Join.one (.body (.refl _))).symm
  | lamsProof _ ih =>
    intro hp hplain
    have hplain := (plain_node (g := .body .total) hplain).1
    refine ⟨⟨_, _, rfl, rfl⟩, fun _ _ => rfl, fun n σ ρ f r R hR => ?_⟩
    obtain ⟨P, hP, run⟩ := Works.run ih hp hplain n σ ρ f r
    obtain ⟨P', hP', rfl⟩ := Calls.all hR
    cases hP.unique hP'
    refine fun j hj frames hf => ⟨_, _, rfl, fun heap => run j hj frames heap (hf.weaken fun _ _ hv => ?_)⟩
    exact hP.good.2.1 _ _ _ _ hv (Join.one (.body (.refl _))).symm
  | @lamsLam p Γ π A t T U _ allowed ih =>
    intro hp hplain
    have hplain := (plain_bind (g := .lam π) hplain).2
    obtain ⟨⟨b, k, hb, hk⟩, _, real⟩ := ih hp hplain
    refine ⟨⟨b, k + 1, ending_pi hb, ?_⟩, fun _ _ => rfl, fun n σ ρ f r R hR => ?_⟩
    · show (t.erase.codeArity).map (· + 1) = _
      rw [hk]
      rfl
    refine Calls.pi_intro_real hR fun P hP a ha R' hR' m hm v hv => ?_
    rw [subst_cons] at hR'
    have inner := real m _ _ (single f hP ha) (fresh (r.mono hm) hP allowed fun hπ => hv.real hπ) R' hR'
    refine hR'.weaken (hR'.real_join inner fun as => ?_) fun vs j frames h => h
    rw [← subst_cons]
    exact (Join.one (.param (.refl _) (.refl _) (.refl _))).symm
  | @app p Γ f as T B δ ε U V hf has hr ihf ihas _ =>
    intro hp hplain
    subst hp
    have hplain := plain_node (g := .app (δ.join ε)) hplain
    refine ⟨fun σ fit => ?_, fun n σ ρ fit r P hP => ?_⟩
    · cases h : δ.join ε with
      | total => obtain ⟨P, hP, _⟩ := sound hd hdata (.app hf has hr) h σ fit; exact ⟨P, hP⟩
      | prog => exact sound hd hdata hr h σ fit
    obtain ⟨PF, hPF, run⟩ := Works.run ihf rfl hplain.1 n σ ρ fit r.left
    have args := sound hd hdata has
    obtain ⟨R, hR, mem, real⟩ := hPF.head (isTele_subst args.1 σ)
    refine push_run (frame := .callee false ρ as.erase) (fun _ _ => rfl) (fun _ => rfl) run fun i hi frames hframes v heap c hv => ?_
    obtain ⟨g, hg, hv, same⟩ := hv.elim (member hf fit hPF)
    have call := hR.weaken (c' := callFrom false v []) (real _ g v hv) fun vs j frames h c heap => h c heap false
    refine ihas rfl hplain.2 i σ ρ fit (r.right.mono (Nat.le_of_lt hi)) R hR _ (mem g hg) false v [] (hR.real_mono call (Nat.le_succ i)) P hP i
      (Nat.le_refl i) frames c heap (hframes.weaken fun j x hx => ?_)
    cases h : δ.join ε with
    | total =>
      obtain ⟨rfl, rfl⟩ := join_modes h
      rw [same rfl] at hx
      exact hx
    | prog =>
      refine hx.prog fun hε => ?_
      obtain ⟨P', hP', h⟩ := args.2 hε σ fit R hR _ (mem g hg)
      cases hP.unique hP'
      exact h
  | @argsDone p Γ ε B =>
    intro _ _ n σ ρ f _ R hR k _ checked g done real P hP i hi frames c heap hf
    show OutSafe i (State.call _ checked g done)
    rw [← List.append_nil done]
    cases ε with
    | total =>
      obtain ⟨P', hP', rfl⟩ := Calls.retTotal hR
      cases hP.unique hP'
      exact real i hi frames hf c heap
    | prog =>
      obtain ⟨P', hP', rfl⟩ := Calls.retProg hR
      cases hP.unique hP'
      exact real i hi frames hf c heap
  | argsProof =>
    intro _ _ n σ ρ f _ R hR k _ checked g done real P hP i hi frames c heap hf
    show OutSafe i (State.call _ checked g done)
    rw [← List.append_nil done]
    obtain ⟨P', hP', rfl⟩ := Calls.all hR
    cases hP.unique hP'
    exact real i hi frames hf c heap
  | @argsErased p Γ a as A T B ε V ha _ _ ih =>
    intro hp hplain n σ ρ f r R hR k hk checked g done real P hP i hi frames c heap hf
    have hplain := (plain_node (g := .arg .erased) hplain).2
    obtain ⟨PA, hPA, ha⟩ := sound hd hdata ha rfl σ f
    obtain ⟨R', hR', mem, hr⟩ := Calls.pi_elim hR hPA ha
    rw [← inst_subst] at hR'
    refine ih hp hplain n σ ρ f r R' hR' _ (mem k hk) checked g (done ++ [.hole]) ?_ P hP i hi frames c heap hf
    refine hR'.weaken (hr n k _ real n (Nat.le_refl n) .hole (.inl ⟨rfl, rfl⟩)) fun vs j frames h c heap => ?_
    have := h c heap
    simpa using this
  | @argsTotal p Γ π a as A T B ε U V hπ ha _ iha ih =>
    intro hp hplain n σ ρ f r R hR k hk checked g done real P hP i hi frames c heap hf
    subst hp
    rw [erase_arg hπ] at hplain ⊢
    have hplain := plain_node (g := .arg π) hplain
    have next : State.nextArgument ⟨c, frames, heap⟩ checked ρ g done (arg π a.erase as.erase) =
        .next ⟨.eval ρ a.erase, .argument checked ρ g done as.erase :: frames, heap⟩ := by
      cases π <;> first | exact absurd rfl hπ | rfl
    rw [next]
    obtain ⟨PA, hPA, run⟩ := Works.run iha rfl hplain.1 n σ ρ f (r.left.inside hπ)
    obtain ⟨PA', hPA', ha⟩ := sound hd hdata ha rfl σ f
    cases hPA.unique hPA'
    obtain ⟨R', hR', mem, hr⟩ := Calls.pi_elim hR hPA ha
    rw [← inst_subst] at hR'
    refine run i hi _ heap (hf.push rfl fun j hj v heap c hv => ?_)
    have hjn := Nat.le_trans (Nat.le_of_lt hj) hi
    refine ih rfl hplain.2 j σ ρ f (r.right.mono hjn) R' hR' _ (mem k hk) checked g (done ++ [v]) ?_ P hP j (Nat.le_refl j) frames c heap
      (hf.mono (Nat.le_of_lt hj))
    refine hR'.weaken (hr n k _ real j hjn v (.inr ⟨hπ, hPA.real_mono hv (Nat.le_succ j)⟩)) fun vs j frames h c heap => ?_
    have := h c heap
    simpa using this
  | @argsProg p Γ π a as A T B ε U V hπ ha has iha ih =>
    intro hp hplain n σ ρ f r R hR k hk checked g done real P hP i hi frames c heap hf
    subst hp
    rw [erase_arg hπ] at hplain ⊢
    have hplain := plain_node (g := .arg π) hplain
    have next : State.nextArgument ⟨c, frames, heap⟩ checked ρ g done (arg π a.erase as.erase) =
        .next ⟨.eval ρ a.erase, .argument checked ρ g done as.erase :: frames, heap⟩ := by
      cases π <;> first | exact absurd rfl hπ | rfl
    rw [next]
    obtain ⟨PA, hPA, run⟩ := Works.run iha rfl hplain.1 n σ ρ f (r.left.inside hπ)
    refine run i hi _ heap (hf.push rfl fun j hj v heap c hv => ?_)
    obtain ⟨b, hb, hv⟩ := hv
    obtain ⟨R', hR', mem, hr⟩ := Calls.pi_elim hR hPA hb
    rw [subst_cons, same_type_cons] at hR'
    have hjn := Nat.le_trans (Nat.le_of_lt hj) hi
    refine ih rfl hplain.2 j σ ρ f (r.right.mono hjn) R' hR' _ (mem k hk) checked g (done ++ [v]) ?_ P hP j (Nat.le_refl j) frames c heap
      ((hf.mono (Nat.le_of_lt hj)).weaken fun j x hx => hx.prog fun hε => ?_)
    · refine hR'.weaken (hr n k _ real j hjn v (.inr ⟨hπ, hPA.real_mono hv (Nat.le_succ j)⟩)) fun vs j frames h c heap => ?_
      have := h c heap
      simpa using this
    · obtain ⟨P', hP', h⟩ := (sound hd hdata has).2 hε σ f R' hR' _ (mem k hk)
      cases hP.unique hP'
      exact h
  | @letErased p Γ A t u B s ε V _ ht _ hV _ _ ih =>
    intro hp hplain
    have hplain := (plain_bind (g := .letVar .erased false) (plain_node (g := .letIn .erased .total) hplain).2).2
    refine ⟨fun σ f => ?_, fun n σ ρ f r P hP => ?_⟩ <;> obtain ⟨PA, hPA, ht⟩ := sound hd hdata ht rfl σ f
    · rw [inst_cons]
      exact (ih hp hplain).1 _ (known f hPA ht)
    rw [inst_cons] at hP
    have run := (ih hp hplain).2 n _ (.hole :: ρ) (known f hPA ht) (hidden r hV) P hP
    refine fun i hi frames heap hf => .of_step fun m hm => ?_
    refine run m (Nat.le_trans (Nat.le_of_lt hm) hi) frames heap ((hf.mono (Nat.le_of_lt hm)).weaken fun _ _ hv => hv.join hP ?_)
    rw [← subst_cons]
    exact (Join.one (.letIn (.refl _) (.refl _))).symm
  | @letTotal p Γ π A t u B l ε U V hπ _ ht _ allowed _ iht ih =>
    intro hp hplain
    subst hp
    rw [erase_letIn hπ, erase_letVar] at hplain ⊢
    have hplain := plain_node (g := .letIn π .total) hplain
    have hplain' := (plain_bind (g := .letVar π false) hplain.2).2
    refine ⟨fun σ f => ?_, fun n σ ρ f r P hP => ?_⟩
    · obtain ⟨PA, hPA, ht⟩ := sound hd hdata ht rfl σ f
      rw [inst_cons]
      exact (ih rfl hplain').1 _ (known f hPA ht)
    obtain ⟨PA, hPA, run⟩ := Works.run iht rfl hplain.1 n σ ρ f (r.left.inside hπ)
    have ht := member ht f hPA rfl
    rw [inst_cons] at hP
    refine push_run (frame := .letIn false ρ u.erase) (fun _ _ => by cases π <;> first | exact absurd rfl hπ | rfl) (fun _ => rfl) run
      fun i hi frames hf v heap c hv => ?_
    have env := fresh (val := some t) (r.right.mono (Nat.le_of_lt hi)) hPA allowed fun _ => hPA.real_mono hv (Nat.le_succ i)
    refine (ih rfl hplain').2 i _ (v :: ρ) (known f hPA ht) env P hP i (Nat.le_refl i) frames heap (hf.weaken fun _ _ hv => hv.join hP ?_)
    rw [← subst_cons]
    exact (Join.one (.letIn (.refl _) (.refl _))).symm
  | @letProg p Γ π A t u B l ε U V hπ _ _ hu allowed hr _ iht ih _ =>
    intro hp hplain
    subst hp
    rw [erase_letIn hπ, erase_letVar] at hplain ⊢
    have hplain := plain_node (g := .letIn π .prog) hplain
    have hplain' := (plain_bind (g := .letVar π false) hplain.2).2
    refine ⟨sound hd hdata hr rfl, fun n σ ρ f r P hP => ?_⟩
    obtain ⟨PA, hPA, run⟩ := Works.run iht rfl hplain.1 n σ ρ f (r.left.inside hπ)
    refine push_run (frame := .letIn false ρ u.erase) (fun _ _ => by cases π <;> first | exact absurd rfl hπ | rfl) (fun _ => rfl) run
      fun i hi frames hf v heap c ⟨a, ha, hv⟩ => ?_
    have env := fresh (val := none) (r.right.mono (Nat.le_of_lt hi)) hPA allowed fun _ => hPA.real_mono hv (Nat.le_succ i)
    rw [← same_type_cons B a σ] at hP
    exact (ih rfl hplain').2 i _ (v :: ρ) (single f hPA ha) env P hP i (Nat.le_refl i) frames heap
      (hf.weaken fun _ _ hv => hv.prog (member hu (single f hPA ha) hP))
  | letAssigned => intro _ hplain; cases (plain_bind (plain_node hplain).2).1
  | letRec => intro _ hplain; cases (plain_bind hplain).1
  | assign | setField | perform | handle => intro _ hplain; cases plain_tag hplain
  | @iteTotal p Γ b _ _ t u B ε U V W hb hP hQ ht hV hu hW hr ihb iht ihu _ =>
    subst hP hQ
    intro hp hplain
    have hplain := plain_node (g := .ite) hplain
    have branches := plain_node (g := .branches) hplain.2
    have hplainT := (plain_bind (g := .branch) branches.1).2
    have hplainU := (plain_bind (g := .branch) branches.2).2
    refine ⟨fun σ f => ?_, fun n σ ρ f r P hP => ?_⟩
    · cases ε with
      | total => obtain ⟨P, hP, _⟩ := sound hd hdata (.iteTotal hb rfl rfl ht hV hu hW hr) rfl σ f; exact ⟨P, hP⟩
      | prog => exact sound hd hdata hr rfl σ f
    obtain ⟨PB, hPB, run⟩ := Works.run ihb hp hplain.1 n σ ρ f r.left
    refine push_run (frame := .test ρ (node .branches (.bind .branch hole t.erase) (.bind .branch hole u.erase))) (fun _ _ => rfl) (fun _ => rfl) run fun i hi frames hf v heap c hv => ?_
    have hv : PB.real (i + 1) (b.subst σ) v := hv
    have mem := member hb f hPB rfl
    have agrees := hPB.agrees hv
    rw [Means.base_inv (b := .bool) hPB] at mem
    obtain ⟨x, hx⟩ := mem
    cases lit_of_agrees agrees hx
    have start (branches : Term) := Join.node (g := .ite) ⟨_, hx, .refl _⟩ (.refl branches)
    have r := r.right.mono (Nat.le_of_lt hi)
    cases x with
    | true =>
      rw [test_true rfl]
      rw [← same_type_cons B (proof (atom .refl)) σ] at hP
      refine (iht hp hplainT).2 i _ (.hole :: ρ) (branch f hx) (hidden r.first hV) P hP i (Nat.le_refl i) frames heap
        (hf.weaken fun _ _ hv => hv.join hP ?_)
      rw [← subst_cons]
      exact ((start _).trans (.one (.iteTrue rfl rfl (.refl _)))).symm
    | false =>
      rw [test_false rfl]
      rw [← same_type_cons B (proof (atom .refl)) σ] at hP
      refine (ihu hp hplainU).2 i _ (.hole :: ρ) (branch f hx) (hidden r.second hW) P hP i (Nat.le_refl i) frames heap
        (hf.weaken fun _ _ hv => hv.join hP ?_)
      rw [← subst_cons]
      exact ((start _).trans (.one (.iteFalse rfl rfl (.refl _)))).symm
  | @iteTruthy p Γ b A _ _ t u B ε U V W hA hb hP hQ ht hV hu hW hr _ ihb iht ihu _ =>
    subst hP hQ
    intro hp hplain
    have hplain := plain_node (g := .ite) hplain
    have branches := plain_node (g := .branches) hplain.2
    have hplainT := (plain_bind (g := .branch) branches.1).2
    have hplainU := (plain_bind (g := .branch) branches.2).2
    refine ⟨fun σ f => ?_, fun n σ ρ f r P hP => ?_⟩
    · cases ε with
      | total => obtain ⟨P, hP, _⟩ := sound hd hdata (.iteTruthy hA hb rfl rfl ht hV hu hW hr) rfl σ f; exact ⟨P, hP⟩
      | prog => exact sound hd hdata hr rfl σ f
    obtain ⟨PB, hPB, run⟩ := Works.run ihb hp hplain.1 n σ ρ f r.left
    refine push_run (frame := .test ρ (node .branches (.bind .branch hole t.erase) (.bind .branch hole u.erase))) (fun _ _ => rfl) (fun _ => rfl) run fun i hi frames hf v heap c hv => ?_
    have hv : PB.real (i + 1) (b.subst σ) v := hv
    obtain ⟨w, s, hw, hs, shape⟩ := hPB.agrees hv
    have result := typedTest_result (f := .truthy) (A := A.subst σ) hw hs rfl
    have start (branches : Term) := Join.node (g := .ite) ⟨_, hw, .refl _⟩ (.refl branches)
    have r := r.right.mono (Nat.le_of_lt hi)
    have same := value_truthy shape
    cases hT : s.truthy with
    | true =>
      rw [hT] at result same
      rw [test_true same]
      rw [← same_type_cons B (proof (atom .refl)) σ] at hP
      refine (iht hp hplainT).2 i _ (.hole :: ρ) (branch f result) (hidden r.first hV) P hP i (Nat.le_refl i) frames heap
        (hf.weaken fun _ _ hv => hv.join hP ?_)
      rw [← subst_cons]
      exact ((start _).trans (.one (.iteTrue hs hT (.refl _)))).symm
    | false =>
      rw [hT] at result same
      rw [test_false same]
      rw [← same_type_cons B (proof (atom .refl)) σ] at hP
      refine (ihu hp hplainU).2 i _ (.hole :: ρ) (branch f result) (hidden r.second hW) P hP i (Nat.le_refl i) frames heap
        (hf.weaken fun _ _ hv => hv.join hP ?_)
      rw [← subst_cons]
      exact ((start _).trans (.one (.iteFalse hs hT (.refl _)))).symm
  | @iteProg p Γ b A _ t u B ε U V W _ hP ht hV hu hW hr ihb iht ihu _ =>
    subst hP
    intro hp hplain
    have hplain := plain_node (g := .ite) hplain
    have branches := plain_node (g := .branches) hplain.2
    have hplainT := (plain_bind (g := .branch) branches.1).2
    have hplainU := (plain_bind (g := .branch) branches.2).2
    refine ⟨sound hd hdata hr rfl, fun n σ ρ f r P hP => ?_⟩
    obtain ⟨PB, hPB, run⟩ := Works.run ihb hp hplain.1 n σ ρ f r.left
    refine push_run (frame := .test ρ (node .branches (.bind .branch hole t.erase) (.bind .branch hole u.erase))) (fun _ _ => rfl) (fun _ => rfl) run fun i hi frames hf v heap c _ => ?_
    have r := r.right.mono (Nat.le_of_lt hi)
    have f' := branch (test := yes) (b := true) f (.refl _)
    rw [← same_type_cons B (proof (atom .refl)) σ] at hP
    cases hT : State.truthy v with
    | true =>
      rw [test_true hT]
      exact (iht hp hplainT).2 i _ (.hole :: ρ) f' (hidden r.first hV) P hP i (Nat.le_refl i) frames heap
        (hf.weaken fun _ _ hv => hv.prog (member ht f' hP))
    | false =>
      rw [test_false hT]
      exact (ihu hp hplainU).2 i _ (.hole :: ρ) f' (hidden r.second hW) P hP i (Nat.le_refl i) frames heap
        (hf.weaken fun _ _ hv => hv.prog (member hu f' hP))
  | absurd hA hq _ _ =>
    intro _ _
    refine ⟨fun σ f => ofSort hA f, fun n σ ρ f _ _ _ => ?_⟩
    obtain ⟨P, hP, hq⟩ := sound hd hdata hq rfl σ f
    rw [hP.unique ⟨0, .falsum⟩] at hq
    exact hq.elim
  | data h | ctor h | isData h | matchTotal h | matchProg h | field h | fieldProg h => rw [hdata] at h; cases h
  | conv _ e hB iht _ =>
    intro hp hplain
    refine ⟨fun σ f => ofSort hB f, fun n σ ρ f r P hP => ?_⟩
    exact (iht hp hplain).2 n σ ρ f r P (hP.join (e.join hd f.fills).symm)
  | @up p Γ t A B _ ε U ht hs hB iht _ _ =>
    intro hp hplain
    refine ⟨fun σ f => ofSort hB f, fun n σ ρ f r Q hQ => ?_⟩
    obtain ⟨P, hP, run⟩ := Works.run iht hp hplain n σ ρ f r
    have fits := sound hd hdata hs σ f P Q hP hQ
    have mem := member ht f hP
    refine run.weaken fun i v hv => ?_
    refine Out.join hQ ?_ (Join.one (.up (.refl _))).symm
    cases ε with
    | total => exact fits.2 i _ v (mem rfl) hv
    | prog => obtain ⟨a, ha, hv⟩ := hv; exact ⟨a, fits.1 a ha, fits.2 i a v ha hv⟩
  | down hx narrows hq ihx _ =>
    intro hp hplain
    refine ⟨fun σ f => ?_, fun n σ ρ f r Q hQ => ?_⟩
    · obtain ⟨Q, hQ, _⟩ := sound hd hdata (.down hx narrows hq) rfl σ f
      exact ⟨Q, hQ⟩
    obtain ⟨P, hP, run⟩ := Works.run ihx hp hplain n σ ρ f r
    obtain ⟨E, hE, hq⟩ := sound hd hdata hq rfl σ f
    rw [hE.unique ⟨0, .eq _ _ _⟩] at hq
    obtain ⟨Q', hQ', _, real⟩ := (narrows.subst σ).sound hP (member hx f hP rfl) hq
    cases hQ.unique hQ'
    exact run.weaken fun i v hv => Out.join (ε := .total) hQ (real i v hv) (Join.one (.down (.refl _))).symm
  | @guard p Γ t h B δ ε U V ht hh hr iht ihh _ =>
    intro hp hplain
    have hplain := plain_node (g := .guard) hplain
    have hplain' := (plain_bind (g := .caught) hplain.2).2
    refine ⟨sound hd hdata hr rfl, fun n σ ρ f r P hP => ?_⟩
    have run := (iht hp hplain.1).2 n σ ρ f r.left P hP
    refine fun i hi frames heap hf => .of_step fun m hm => ?_
    have hmn := Nat.le_trans (Nat.le_of_lt hm) hi
    refine run m hmn (.guard ρ h.erase :: frames) heap fun j hj => ⟨fun c heap e b he => ?_, fun heap v hv => ?_⟩
    · -- An error goes to the handler.
      have hany : Means ((base .any).subst σ) (baseMeaning .any) := ⟨0, .base .any⟩
      obtain ⟨w, s, h1, h2, _⟩ := he.agrees
      have hb : baseMeaning .any b := ⟨w, s, h1, h2⟩
      have f' := single (π := .many) f hany hb
      have env := fresh (π := .many) (val := none) (v := e) (r.right.mono (Nat.le_trans hj hmn)) hany rfl fun _ => he
      rw [← same_type_cons B b σ] at hP
      exact (ihh hp hplain').2 j _ (e :: ρ) f' env P hP j (Nat.le_refl j) frames heap
        ((hf.mono (Nat.le_trans hj (Nat.le_of_lt hm))).weaken fun _ _ hv => hv.prog (member hh f' hP))
    · refine .of_step fun k hk => ?_
      have hki := Nat.le_trans (Nat.le_of_lt hk) (Nat.le_trans hj (Nat.le_of_lt hm))
      have hv := hv.prog (member ht f hP)
      obtain ⟨a, ha, hv⟩ := hv
      exact (hf.mono hki).value ⟨a, ha, hP.real_mono hv (Nat.le_of_lt hk)⟩ heap
  | @assert p Γ t A b ε U ht hs iht _ =>
    intro hp hplain
    have hplain := (plain_node (g := .assert b) hplain).1
    refine ⟨fun σ _ => ⟨_, 0, .base b⟩, fun n σ ρ f r P hP => ?_⟩
    obtain ⟨PA, hPA, run⟩ := Works.run iht hp hplain n σ ρ f r
    have fits := sound hd hdata hs σ f PA _ hPA ⟨0, .base .any⟩
    refine push_run (frame := .assert b) (fun _ _ => rfl) (fun _ => rfl) run fun i hi frames hf v heap c hv => ?_
    obtain ⟨a, ha, hv⟩ := hv.prog (member ht f hPA)
    have any : AnyReal i a v := AnyReal.mono (fits.2 _ a v ha hv) (Nat.le_succ i)
    show OutSafe i (if State.hasBase b v then _ else _)
    split
    · rename_i hb
      obtain ⟨h1, h2⟩ := hasBase_real any hb
      rw [Means.base_inv (b := b) hP] at hf
      exact hf.value ⟨a, h1, h2⟩ heap
    · exact hf.raises.fail c heap _
  | @appAny p Γ f as T δ ε U V hf hT has ihf ihas =>
    intro hp hplain
    subst hp
    have hplain := plain_node (g := .appAny) hplain
    refine ⟨fun σ _ => ⟨_, 0, .base .any⟩, fun n σ ρ fit r P hP => ?_⟩
    obtain ⟨PF, hPF, run⟩ := Works.run ihf rfl hplain.1 n σ ρ fit r.left
    obtain ⟨closed, R, hR, mem, real⟩ := hT.calls σ
    rw [← closed] at hR
    refine push_run (frame := .callee true ρ as.erase) (fun _ _ => rfl) (fun _ => rfl) run fun i hi frames hframes v heap c hv => ?_
    obtain ⟨g, _, hv⟩ := hv.prog (member hf fit hPF)
    rw [Means.base_inv (b := .any) hPF] at hv
    have call : R.real i (fun as => app g as) (callFrom true v []) := by
      refine real i _ _ fun j hj vs hvs frames hf c heap => ?_
      exact (anyReal_iff.mp hv).2 j (Nat.lt_succ_of_le hj) vs hvs frames hf c heap
    refine ihas rfl hplain.2 i σ ρ fit (r.right.mono (Nat.le_of_lt hi)) R hR _ (mem _) true v [] call P hP i (Nat.le_refl i) frames c heap
      (hframes.weaken fun j x hx => hx.prog fun hε => ?_)
    obtain ⟨P', hP', h⟩ := (sound hd hdata has).2 hε σ fit R hR _ (mem fun as => app g as)
    cases hP.unique hP'
    exact h
  | _ => trivial

/-- The use counts name only variables that are in scope. -/
def Scoped : Judg → Prop
  | .term _ Γ _ _ _ U | .lams _ Γ _ _ U | .args _ Γ _ _ _ _ U | .arms _ Γ _ _ U | .cases _ Γ _ _ _ _ _ _ _ _ U =>
    ∀ i, Γ.length ≤ i → U i = .erased
  | _ => True

theorem scoped_of_ok {M : Module} {j : Judg} (h : Ok M j) : Scoped j := by
  have use {p : Place} {Γ : Ctx} {i : Nat} {e : Entry} (hi : Γ[i]? = some e) (k : Nat) (hk : Γ.length ≤ k) : p.use i k = .erased := by
    have : i < Γ.length := (List.getElem?_eq_some_iff.mp hi).1
    have : k ≠ i := by omega
    cases p <;> simp [Place.use, Uses.one, Uses.none, this]
  induction h with
  | var hi | late hi => exact use hi
  | assign hi _ _ ih => intro k hk; simp only [Uses.plus, use hi k hk, ih k hk]; rfl
  | _ =>
    first
    | trivial
    | (intro k hk
       simp_all [Scoped, Uses.none, Uses.plus, Uses.times, Uses.larger, Uses.outside, Count.erased_plus, Count.times_none, Count.larger]
       done)

/-- **S1 and S3 for plain programs.** An accepted program never uses a value against its type, and never reads anything erased. This
covers modules without data types and definitions, and programs without assigned variables, `letrec`, boxes and effects. -/
theorem never_wrong_plain {M : Module} (hd : ∀ c, M.defn c = none) (hdata : ∀ d, M.data d = none) {t A : Term} {ε : Mode} {U : Uses}
    (h : Ok M (.term .runtime [] t A ε U)) (hplain : t.erase.plain = true) (n : Nat) : t.run n ≠ .wrong := by
  have env : Env n [] var [] U := fun i hi => absurd (scoped_of_ok h i (Nat.zero_le i)) hi
  obtain ⟨P, _, run⟩ := Works.run (works hd hdata h) rfl hplain n var [] (.nil _) env
  exact run n (Nat.le_refl n) [] [] (accepts_nil n _)

end Typekernel
