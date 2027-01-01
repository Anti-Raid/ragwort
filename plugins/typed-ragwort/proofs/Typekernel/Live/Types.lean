import Typekernel.Live.Heap

/-!
# Running programs with typed equality: types and calls

What the proofs about the rules use: values for the variables, calls, and which values may enter `Any`. The meanings are those of
`Live/Model.lean`. What the file says about terms comes from `sound`.
-/

namespace Typekernel.Core.Live

set_option linter.unusedSectionVars false

variable [Decls]

open Term Stage
open Typekernel.Interp (IsTele)

/-- Each variable has a term of its type, and each type is the same as itself. -/
structure Fits (Γ : Ctx) (σ : Nat → Term) : Prop where
  suits : Suits Γ σ σ
  /-- Only declarations of data types have such parameters. -/
  notSafe : ∀ (i : Nat) (e : Entry), Γ[i]? = some e → e.safe = false

theorem Fits.fills {Γ : Ctx} {σ : Nat → Term} (f : Fits Γ σ) : Fills Γ σ := f.suits.fits.fills

theorem Fits.nil (σ : Nat → Term) : Fits [] σ := ⟨.nil, fun _ _ h => by cases h⟩

theorem Fits.cons {Γ : Ctx} {σ : Nat → Term} (f : Fits Γ σ) {e : Entry} {a : Term} {P : Meaning} (hA : Means (e.ty.subst σ) P)
    (same : Same (e.ty.subst σ) (e.ty.subst σ)) (ha : e.late = false → P a) (known : ∀ v, e.val = some v → Join a (v.subst σ))
    (hs : e.safe = false) : Fits (e :: Γ) (cons a σ) := by
  obtain ⟨P', hP'⟩ := hA.known
  refine ⟨f.suits.add hP' hP' same (fun h => (hA.mem hP' a).mp (ha h)) known known, fun i e' hi => ?_⟩
  cases i with
  | zero => cases hi; exact hs
  | succ i => exact f.notSafe i e' hi

/-- A variable whose value is not known. -/
theorem Fits.plain {Γ : Ctx} {σ : Nat → Term} (f : Fits Γ σ) {π : Count} {A a : Term} {P : Meaning} (hA : Means (A.subst σ) P)
    (same : Same (A.subst σ) (A.subst σ)) (ha : P a) : Fits (⟨π, A, none, false, false⟩ :: Γ) (Typekernel.cons a σ) :=
  f.cons hA same (fun _ => ha) (fun _ h => by cases h) rfl

/-! ## Function types that are the same as themselves -/

/-- Each part of the function type is the same as itself, for equal arguments. -/
def SameCalls (T : Term) : Prop := ∃ l, TwinAt l (.calls T T)

theorem _root_.Typekernel.Core.SameTele.calls {s : Level} {T T' : Term} (h : SameTele s T T') : SameCalls T := by
  refine ⟨s.number, ?_⟩
  have h := h.2.1
  exact Twin.between (univ_good _) (g := .calls T T) ⟨T', h, Twin.symm (univ_good _) h⟩

theorem SameCalls.shown {T : Term} : SameCalls T → ∀ {R : CallRel}, Core.Calls T R → ∃ R, Calls T R := by
  rintro ⟨l, h⟩ R ⟨m, hR⟩
  obtain ⟨R', h'⟩ := Shown.exist (hR.mono (Nat.le_max_right l m)) (h.mono (Nat.le_max_left l m))
  exact ⟨R', _, h'⟩

theorem SameCalls.pi {π : Count} {A T : Term} (h : SameCalls (pi π A T)) : Same A A ∧ ∀ P a, Means A P → P a → SameCalls (T.inst a) := by
  obtain ⟨l, h⟩ := h
  obtain ⟨V, V', j, j', i⟩ := h.look
  cases i with
  | ret => exact absurd j Join.pi_ret
  | all => exact absurd j (Join.bind_node rfl)
  | pi hA hT =>
    obtain ⟨rfl, a, u⟩ := j.pi_inv
    obtain ⟨_, a', u'⟩ := j'.pi_inv
    have hA := hA.join (univ_good _) a.symm a'.symm
    refine ⟨⟨l, hA⟩, fun P x hP hx => ⟨l, ?_⟩⟩
    obtain ⟨Q, hQ, _⟩ := hA.means
    exact (hT Q x x (hQ.join (univ_good _) a) ((hP.mem ⟨l, hQ⟩ x).mp hx)).joinCalls (u.symm.inst x) (u'.symm.inst x)

/-! ## Calls -/

theorem Calls.retProg {B : Term} {R : CallMeaning} (h : Calls (ret .prog B) R) : ∃ P, Means B P ∧ R = .retProg P := by
  obtain ⟨_, h⟩ := h
  obtain ⟨P, hP, hR⟩ := h.retProg_inv
  exact ⟨P, ⟨_, hP⟩, hR⟩

theorem Calls.retTotal {B : Term} {R : CallMeaning} (h : Calls (ret .total B) R) : ∃ P, Means B P ∧ R = .retTotal P := by
  obtain ⟨_, h⟩ := h
  obtain ⟨P, hP, hR⟩ := h.retTotal_inv
  exact ⟨P, ⟨_, hP⟩, hR⟩

theorem Calls.all {B : Term} {R : CallMeaning} (h : Calls (all B) R) : ∃ P, Means B P ∧ R = .retTotal P := by
  obtain ⟨_, h⟩ := h
  obtain ⟨P, hP, hR⟩ := h.all_inv
  exact ⟨P, ⟨_, hP⟩, hR⟩

/-- To belong to a function type, show it for each argument. -/
theorem Calls.pi_intro_real {π : Count} {A T : Term} {R : CallMeaning} (h : Calls (pi π A T) R) {s : Stage} {k : Term → Term} {c : Comp}
    (hk : ∀ P, Means A P → ∀ a, P a → ∀ R', Calls (T.inst a) R' → ∀ t, t ≤ s → ∀ v, P.Passed π t a v →
      R'.real t (fun as => k (arg π a as)) fun vs => c (v :: vs)) : R.real s k c := by
  obtain ⟨_, h⟩ := h
  obtain ⟨P, F, hP, _, hT, rfl⟩ := h.pi_inv
  exact fun a R' ha hR => hk P ⟨_, hP⟩ a ha R' ⟨_, hT a R' ha hR⟩

/-- A function can be called with any argument of the right type. -/
theorem Calls.pi_elim {π : Count} {A T : Term} {R : CallMeaning} (h : Calls (pi π A T) R) {P : Meaning} (hA : Means A P) {a : Term}
    (ha : P a) : ∃ R', Calls (T.inst a) R' ∧
      ∀ s k c, R.real s k c → ∀ t, t ≤ s → ∀ v, P.Passed π t a v → R'.real t (fun as => k (arg π a as)) fun vs => c (v :: vs) := by
  obtain ⟨_, h⟩ := h
  obtain ⟨P', F, hP, hF, hT, rfl⟩ := h.pi_inv
  cases hA.unique ⟨_, hP⟩
  obtain ⟨R', hR⟩ := hF a ha
  exact ⟨R', ⟨_, hT a R' ha hR⟩, fun _ _ _ hk => hk a R' ha hR⟩

theorem Means.base_inv {b : Base} {P : Meaning} (h : Means (base b) P) : P = baseMeaning b := h.unique ⟨0, .base b⟩

/-- A statement has no values at run time, but a function type that returns one can have. -/
theorem Means.function_head {T : Term} {P : Meaning} (h : Means T P) (ht : IsTele T) : ∃ P' R b n T', Core.Means T P' ∧ Calls T R ∧
    P = .function (fun a => P' a a) n R ∧ Steps T T' ∧ T'.ending = some (b, n) := by
  obtain ⟨l, h⟩ := h
  generalize hS : Sense.type P = S at h
  induction h with
  | step s _ ih =>
    obtain ⟨P', R, b, n, T', ⟨m, h1⟩, ⟨k, h2⟩, h3, h4, h5⟩ := ih (ht.par s) hS
    exact ⟨P', R, b, n, T', ⟨m, .step s h1⟩, ⟨k, .step s h2⟩, h3, .head s h4, h5⟩
  | function hb h hR => cases hS; exact ⟨_, _, _, _, _, ⟨l, h⟩, ⟨l, hR⟩, rfl, .refl _, hb⟩
  | silent _ k => cases k <;> exact ht.elim
  | retProg | retTotal | all | pi | fieldsEnd | fieldsPi | fieldsCell => cases hS
  | _ => exact ht.elim

/-- What a value of a function type does when it is called. -/
theorem Means.head {T : Term} {P : Meaning} (h : Means T P) (ht : IsTele T) :
    ∃ R, Calls T R ∧ ∀ n f v, P.real n f v → R.real n (fun as => app f as) (Meaning.callOf v) := by
  obtain ⟨_, R, _, _, _, _, hR, rfl, _⟩ := h.function_head ht
  exact ⟨R, hR, fun _ _ _ h => h.2.2⟩

/-! ## What an address with an `Any` holds -/

theorem _root_.Typekernel.Core.Same.of_base {b : Base} {A : Term} : Same (base b) A → Join (base b) A := by
  rintro ⟨l, h⟩
  obtain ⟨_, k, V, V', j, j', i⟩ := h.look
  cases (HasKind.base b).join (i.kinds (univ_good _)).1 j
  cases i
  exact j'.symm

theorem answer_any (a : Term) : Join (answerTo (constant (base .any) (base .any)) a) (base .any) := by
  have first : Par (answerTo (constant (base .any) (base .any)) a) (app (body .total (base .any)) done) :=
    .param (t := body .total ((base .any).shift 1)) (.refl _) (.refl _) (.refl _)
  exact (Join.one first).trans (.one (.body (.refl _)))

theorem _root_.Typekernel.Core.Same.of_effect {Q F Q' F' : Term} : Same (effect Q F) (effect Q' F') → Same Q Q' ∧
    ∀ P a b, Core.Means Q P → P a b → Same (answerTo F a) (answerTo F' b) := by
  rintro ⟨l, h⟩
  obtain ⟨_, k, V, V', j, j', i⟩ := h.look
  cases (HasKind.effect _ _).join (i.kinds (univ_good _)).1 j
  cases i with
  | effect hQ hF =>
    obtain ⟨_, a, b⟩ := j.node_inv rfl rfl
    obtain ⟨_, a', b'⟩ := j'.node_inv rfl rfl
    have hQ := hQ.join (univ_good _) a.symm a'.symm
    refine ⟨⟨l, hQ⟩, fun P x y hP hxy => ⟨l, ?_⟩⟩
    obtain ⟨P', h1, _⟩ := hQ.means
    cases hP.unique ⟨l, h1⟩
    exact (hF P x y (h1.join (univ_good _) a) hxy).join (univ_good _) (b.symm.node (.refl _)) (b'.symm.node (.refl _))

/-- An effect of untyped code, whatever function gives the type of the answer. -/
theorem any_effect {Q F : Term} (h : Same (plainEffect (base .any) (base .any)) (effect Q F)) :
    Join (base .any) Q ∧ ∀ a, Canon a → Join (base .any) (answerTo F a) := by
  obtain ⟨hQ, hF⟩ := h.of_effect
  refine ⟨hQ.of_base, fun a ha => ?_⟩
  exact ((hF _ a a (.base .any) (flat_iff.mpr (baseRel_mem.mpr ha))).join (answer_any a) (.refl _)).of_base

/-! ## What the rules say about terms -/

section
variable {M : Module} (hM : Facts M) {p : Place} {Γ : Ctx} {t A : Term} {ε : Mode} {U : Uses} {σ : Nat → Term}
include hM

/-- The type of a term that a rule accepts has a meaning at run time. -/
theorem typed (h : Ok M (.term p Γ t A ε U)) (f : Fits Γ σ) : ∃ P, Means (A.subst σ) P := (types_same hM h σ σ f.suits).shown

/-- A total term belongs to its type. -/
theorem member (h : Ok M (.term p Γ t A .total U)) (f : Fits Γ σ) {P : Meaning} (hP : Means (A.subst σ) P) : P (t.subst σ) := by
  obtain ⟨P', h1, _, h2⟩ := sound hM h rfl σ σ f.suits.fits
  exact (hP.mem h1 _).mpr h2

theorem same_type (h : Ok M (.term p Γ t A ε U)) (f : Fits Γ σ) : Same (A.subst σ) (A.subst σ) := types_same hM h σ σ f.suits

/-- A type that was checked is the same as itself. -/
theorem same_sort {s : Level} (h : Ok M (.term p Γ A (sort s) .total U)) (f : Fits Γ σ) : Same (A.subst σ) (A.subst σ) :=
  (sound hM h rfl σ σ f.suits.fits).sort.same

theorem of_sort {s : Level} (h : Ok M (.term p Γ A (sort s) .total U)) (f : Fits Γ σ) : ∃ P, Means (A.subst σ) P := (same_sort hM h f).shown

/-- Two equal types have the same meaning at run time. -/
theorem same_means {B : Term} {s : Level} (h : Ok M (.same Γ A B (sort s))) (f : Fits Γ σ) {P : Meaning} (hP : Means (A.subst σ) P) : Means (B.subst σ) P :=
  hP.same (sound hM h σ σ f.suits.fits).sort.same

/-- A test that a proof talks about really gives this result. -/
theorem test_join {q test v : Term} (h : Ok M (.term p Γ q (eq (base .bool) test v) .total U)) (f : Fits Γ σ) : Join (test.subst σ) (v.subst σ) := by
  obtain ⟨P, h1, _, h2⟩ := sound hM h rfl σ σ f.suits.fits
  obtain ⟨l, h1⟩ := h1
  obtain ⟨Q, hQ, rfl⟩ := Interp.eq_inv (univ_good _) (A := base .bool) (a := test.subst σ) (b := v.subst σ) h1
  cases hQ.unique (univ_good _) (.base .bool) trivial
  obtain ⟨_, _, h3, h4⟩ := flat_iff.mp (flat_iff.mp h2)
  exact ⟨_, h3, h4⟩

/-- Total code cannot prove `False`. -/
theorem no_absurd {q : Term} (h : Ok M (.term p Γ q (atom .false) .total U)) (f : Fits Γ σ) : False := by
  obtain ⟨P, ⟨l, h1⟩, _, h2⟩ := sound hM h rfl σ σ f.suits.fits
  cases h1.unique (univ_good _) (.falsum) trivial
  exact flat_iff.mp h2
end

/-- If the test really gives this result, then the values of the term really have the narrower type. -/
theorem narrows_real {A B x test v : Term} (h : Narrows A B x test v) {P Q : Meaning} (hP : Means A P) (hQ : Means B Q) (hx : P x) (j : Join test v) :
    ∀ n v, P.real n x v → Q.real n x v := by
  cases h with
  | @anyBase b _ hb =>
    rw [hP.base_inv] at hx ⊢
    rw [hQ.base_inv]
    obtain ⟨w, s, hw, hs⟩ := hx
    cases s with
    | lit l =>
      cases lit_of_shape hs
      have holds := bool_eq (test_result (f := .is b) hw hs rfl) j
      have mem := (baseMem_iff hb).mpr ⟨l, holds, hw⟩
      intro n v hv
      cases b <;> first | exact absurd rfl hb | exact ⟨mem, _, hw, lit_of_agrees hv.agrees hw⟩
    | _ => cases bool_eq (test_result (f := .is b) hw hs rfl) j
  | @base a b _ ha hb =>
    rw [hP.base_inv] at hx ⊢
    rw [hQ.base_inv]
    obtain ⟨l, _, hw⟩ := (baseMem_iff ha).mp hx
    have holds := bool_eq (test_result (f := .is b) (Steps.head (.up (.refl _)) hw) rfl rfl) j
    have mem := (baseMem_iff hb).mpr ⟨l, holds, hw⟩
    intro n v hv
    have : ∃ l, Steps x (lit l) ∧ v = .lit l := by cases a <;> first | exact absurd rfl ha | exact hv.2
    cases b <;> first | exact absurd rfl hb | exact ⟨mem, this⟩
  | such =>
    obtain ⟨l, hQ⟩ := hQ
    obtain ⟨Q', hQ', rfl⟩ := hQ.such_inv
    cases hP.unique ⟨l, hQ'⟩
    exact fun _ _ hv => ⟨⟨hx, j⟩, hv⟩
  | notNil =>
    obtain ⟨l, hP⟩ := hP
    obtain ⟨P', hP', rfl⟩ := hP.nullable_inv
    cases hQ.unique ⟨l, hP'⟩
    have notNil : ¬ Steps x (lit .nil) := fun hx => by cases bool_eq (typedTest_result (b := true) hx rfl rfl) j
    exact fun n v hv => (hv.resolve_left fun h => notNil h.1).2
  | notFalse =>
    obtain ⟨l, hP⟩ := hP
    obtain ⟨P', hP', rfl⟩ := hP.nullable_inv
    cases hQ.unique ⟨l, hP'⟩
    have notNil : ¬ Steps x (lit .nil) := fun hx => by cases bool_eq (typedTest_result (f := .truthy) (b := false) hx rfl rfl) j
    exact fun n v hv => (hv.resolve_left fun h => notNil h.1).2
  | notTrue _ always =>
    obtain ⟨l, hP⟩ := hP
    obtain ⟨P', hP', rfl⟩ := hP.nullable_inv
    rw [hQ.base_inv]
    intro n v hv
    cases hv with
    | inl hv => exact ⟨hv.1, _, hv.1, hv.2⟩
    | inr hv =>
      obtain ⟨_, known⟩ := Means.known ⟨l, hP'⟩
      obtain ⟨w, s, hw, shape, yes⟩ := always.truthy known ((Means.mem ⟨l, hP'⟩ known _).mp hv.1)
      cases bool_eq (typedTest_result (f := .truthy) (b := true) hw shape (congrArg some yes)) j

/-! ## Function types that fit `Any` -/

/-- For less than `n` steps, functions of type `T` do not go wrong if they get values of type `Any`. -/
def AnyCalls (n : Nat) (T : Term) : Prop := ∀ R, Calls T R → ∀ T' b k, Steps T T' → T'.ending = some (b, k) → ∀ s q c, s.Genuine → s.steps < n →
  R.real s q c → ∀ t, t ≤ s → ∀ vs : List Value, vs.length = k → (∀ x ∈ vs, AnyArg t x) → ∀ frames, Accepts t frames IsAny → c vs t frames

theorem AnyCalls.join {n : Nat} {T T' : Term} (h : AnyCalls n T') (j : Join T T') : AnyCalls n T := by
  intro R hR S b k hS hb
  obtain ⟨c, h1, h2⟩ := j
  obtain ⟨d, h3, h4⟩ := h1.meet hS
  exact h R (hR.join ⟨c, h1, h2⟩) d b k (h2.trans h3) (h4.ending hb)

theorem AnyCalls.none {n : Nat} {T : Term} (h : ∀ T', Steps T T' → T'.ending = none) : AnyCalls n T := by
  intro R _ T' b k hT hb
  rw [h T' hT] at hb
  cases hb

/-- A function is a value of type `Any` if untyped code can call it. -/
theorem AnyCalls.real {n : Nat} {T : Term} (h : AnyCalls n T) (ht : IsTele T) {P : Meaning} (hP : Means T P) {s : Stage} {f : Term} {v : Value}
    (hg : s.Genuine) (hs : s.steps < n) (hv : P.real s f v) : AnyReal s f v := by
  obtain ⟨_, R, b, k, T', _, hR, rfl, hT, hb⟩ := hP.function_head ht
  obtain ⟨agrees, arity, real⟩ := hv
  refine anyReal_iff.mpr ⟨agrees, fun d c parts e => (by rw [e] at arity; cases arity), .function arity, fun t ht vs hvs frames hf c heap hh => ?_⟩
  by_cases hk : v.arity = some vs.length
  · rw [arity] at hk
    cases hk
    exact h R hR T' b _ hT hb s _ _ hg hs real t ht vs rfl hvs frames hf c heap true hh
  · obtain ⟨message, hm⟩ := wrong_count ⟨c, frames, heap⟩ hk
    rw [hm]
    exact hf.fail hh c message

theorem _root_.Typekernel.NotProof.shown {T : Term} (h : NotProof T) (ht : IsTele T) {P : Meaning} (hP : Means T P) {a : Term} (ha : P a) : Canon a := by
  obtain ⟨P', _, b, k, T', hP', _, rfl, hT, hb⟩ := hP.function_head ht
  cases b with
  | true => exact absurd hb (h T' k hT)
  | false =>
    obtain ⟨_, _, rfl⟩ := (hP'.join ⟨T', hT, .refl _⟩).function_inv hb
    obtain ⟨w, hw, shape⟩ := ((flat_iff.mp ha).1 rfl).1
    exact ⟨w, _, hw, shape⟩

/-- For less than `n` steps, values of type `A` may enter `Any`. The number of steps is there for types that contain themselves. -/
structure SafeBelow (n : Nat) (A : Term) : Prop where
  canon : ∀ P, Means A P → ∀ a, P a → Canon a
  enters : ∀ P, Means A P → ∀ s a v, s.Genuine → s.steps < n → P a → P.real s a v → AnyReal s a v
  calls : AnyCalls n A
  notProof : NotProof A

theorem SafeBelow.mono {m n : Nat} {A : Term} (h : SafeBelow n A) (hm : m ≤ n) : SafeBelow m A :=
  ⟨h.canon, fun P hP s a v hg hs => h.enters P hP s a v hg (Nat.lt_of_lt_of_le hs hm),
    fun R hR T' b k hT hb s q c hg hs => h.calls R hR T' b k hT hb s q c hg (Nat.lt_of_lt_of_le hs hm), h.notProof⟩

theorem SafeBelow.join {n : Nat} {A B : Term} (h : SafeBelow n B) (j : Join A B) : SafeBelow n A :=
  ⟨fun P hP => h.canon P (hP.join j), fun P hP => h.enters P (hP.join j), h.calls.join j, h.notProof.join j⟩

/-- All arguments of a data type may enter `Any`, and those that have to be `Any` are. -/
def SafeList (n : Nat) : List Bool → Term → Prop
  | exact, node (.arg π) a rest => π = .erased ∧ SafeBelow n a ∧ (exact.headD false = true → Join a (base .any)) ∧ SafeList n exact.tail rest
  | _, _ => True

theorem SafeList.mono {m n : Nat} {ps : Term} (hp : IsArgs ps) (hm : m ≤ n) : ∀ {exact : List Bool}, SafeList n exact ps → SafeList m exact ps := by
  induction hp with
  | done => exact fun _ => trivial
  | arg _ ih => exact fun h => ⟨h.1, h.2.1.mono hm, h.2.2.1, ih h.2.2.2⟩

/-- The variables that a declaration takes as safe. -/
def SafeVars (n : Nat) (Γ : Ctx) (σ : Nat → Term) : Prop :=
  ∀ i (e : Entry), Γ[i]? = some e → e.safe = true → e.val = none → SafeBelow n (σ i)

theorem Fits.safeVars {Γ : Ctx} {σ : Nat → Term} (f : Fits Γ σ) (n : Nat) : SafeVars n Γ σ :=
  fun i e hi hs _ => by rw [f.notSafe i e hi] at hs; cases hs

end Typekernel.Core.Live
