import Typekernel.RelationData

/-!
# Equality that knows types: functions that call themselves

`fix n F` calls itself only where its measure is smaller. So by induction on the size of the measure, equal arguments give equal results.
-/

namespace Typekernel.Core

set_option linter.unusedSectionVars false

variable [Decls]

open Term

/-! ### Lists of equal arguments -/

/-- `Inputs T σ τ as bs σ' τ' B`: `as` and `bs` are equal arguments for all parameters of `T`, whose other variables have the values `σ` and `τ`. After
that, all variables have the values `σ'` and `τ'`, and the result has the type `B`. The types are seen with the first values. -/
inductive Inputs : Term → (Nat → Term) → (Nat → Term) → Term → Term → (Nat → Term) → (Nat → Term) → Term → Prop where
  | done {g B r σ τ} : Inputs (node g B r) σ τ done done σ τ B
  | arg {π A T σ τ a b as bs σ' τ' B} {P : Meaning} : Means (A.subst σ) P → P a b → Inputs T (cons a σ) (cons b τ) as bs σ' τ' B →
      Inputs (pi π A T) σ τ (arg π a as) (arg π b bs) σ' τ' B

section
variable {T as bs B : Term} {σ τ σ' τ' : Nat → Term}

theorem Inputs.isArgs (h : Inputs T σ τ as bs σ' τ' B) : IsArgs as ∧ IsArgs bs := by
  induction h with
  | done => exact ⟨.done, .done⟩
  | arg _ _ _ ih => exact ⟨.arg ih.1, .arg ih.2⟩

theorem Inputs.count (h : Inputs T σ τ as bs σ' τ' B) : as.argCount = T.pis ∧ bs.argCount = T.pis := by
  induction h with
  | done => exact ⟨rfl, rfl⟩
  | arg _ _ _ ih => exact ⟨congrArg (· + 1) ih.1, congrArg (· + 1) ih.2⟩

theorem Inputs.values (h : Inputs T σ τ as bs σ' τ' B) : σ' = argsSubst as σ := by
  induction h with
  | done => rfl
  | arg _ _ _ ih => exact ih

/-- The variables outside of the parameters keep their values. -/
theorem Inputs.outer (h : Inputs T σ τ as bs σ' τ' B) (i : Nat) : τ' (i + T.pis) = τ i := by
  have e : τ' = argsSubst bs τ := by
    induction h with
    | done => rfl
    | arg _ _ _ ih => exact ih
  rw [e, ← h.count.2, argsSubst_outer h.isArgs.2]

theorem Inputs.scope (h : Inputs T σ τ as bs σ' τ' B) : ∀ {Γ : Ctx} {R : CallRel}, Fits Γ σ τ → Both (T.subst σ) (T.subst τ) R → Fits (scope T Γ) σ' τ' := by
  induction h with
  | done => exact fun f _ => by unfold Typekernel.scope; exact f
  | @arg π A T σ τ a b _ _ _ _ _ _ hP hab _ ih =>
    intro Γ R f both
    cases (both : Both (Term.pi π (A.subst σ) (T.subst (liftSubst σ))) (Term.pi π (A.subst τ) (T.subst (liftSubst τ))) R) with
    | pi h1 h2 exist _ hT =>
      cases h1.unique hP
      obtain ⟨R', hR'⟩ := exist a (h1.good.left hab)
      have next := hT a b R' hab hR'
      rw [subst_cons, subst_cons] at next
      exact ih (f.cons h1 h2 hab) next
end

/-- To show that two total functions are equal, show it for each list of equal arguments. -/
theorem calls_intro {T : Term} (ht : TotalType T) : ∀ {σ τ : Nat → Term} {R : CallRel} {k k' : Term → Term}, Calls (T.subst σ) R →
    (∀ as bs σ' τ' B, Inputs T σ τ as bs σ' τ' B → ∀ P, Means (B.subst σ') P → P (k as) (k' bs)) → R k k' := by
  induction ht with
  | ret => intro σ τ R k k' h hk; obtain ⟨l, h⟩ := h; obtain ⟨P, hP, rfl⟩ := Interp.retTotal_inv h; exact hk _ _ _ _ _ .done P ⟨l, hP⟩
  | all => intro σ τ R k k' h hk; obtain ⟨l, h⟩ := h; obtain ⟨P, hP, rfl⟩ := Interp.all_inv h; exact hk _ _ _ _ _ .done P ⟨l, hP⟩
  | @pi π A T _ ih =>
    intro σ τ R k k' h hk
    refine Calls.pi_intro h fun P hP a b hab R' hR' => ?_
    rw [subst_cons] at hR'
    exact ih (τ := cons b τ) hR' fun as bs σ' τ' B hi => hk _ _ _ _ _ (.arg hP hab hi)

theorem calls_elim {T as bs B : Term} {σ τ σ' τ' : Nat → Term} (hi : Inputs T σ τ as bs σ' τ' B) : TotalType T → ∀ {R : CallRel} {k k' : Term → Term},
    Calls (T.subst σ) R → R k k' → ∃ P, Means (B.subst σ') P ∧ P (k as) (k' bs) := by
  induction hi with
  | done =>
    intro ht R k k' h hk
    cases ht with
    | ret => obtain ⟨l, h⟩ := h; obtain ⟨P, hP, rfl⟩ := Interp.retTotal_inv h; exact ⟨P, ⟨l, hP⟩, hk⟩
    | all => obtain ⟨l, h⟩ := h; obtain ⟨P, hP, rfl⟩ := Interp.all_inv h; exact ⟨P, ⟨l, hP⟩, hk⟩
  | @arg π A T σ τ a b _ _ _ _ _ _ hP hab _ ih =>
    intro ht R k k' h hk
    cases ht with
    | pi ht =>
      obtain ⟨Q, hQ, exist, _, elim⟩ := Calls.pi (A := A.subst σ) h
      cases hQ.unique hP
      obtain ⟨R', hR'⟩ := exist a (hQ.good.left hab)
      have hk := elim _ _ hk a b R' hab hR'
      rw [subst_cons] at hR'
      exact ih ht hR' hk

/-! ### One more argument -/

theorem Inputs.add {T as bs B S s s' : Term} {σ τ σ' τ' : Nat → Term} {π : Count} {Q : Meaning} (h : Inputs T σ τ as bs σ' τ' B) (hQ : Means (S.subst σ') Q)
    (hs : Q s s') : Inputs (addLast π S T) σ τ (snoc π s as) (snoc π s' bs) (cons s σ') (cons s' τ') (B.shift 1) := by
  induction h with
  | done => exact .arg hQ hs .done
  | arg hP hab _ ih => exact .arg hP hab (ih hQ)

theorem Inputs.added {T : Term} (ht : TotalType T) {S : Term} {π : Count} : ∀ {σ τ σ'' τ'' : Nat → Term} {cs ds B' : Term},
    Inputs (addLast π S T) σ τ cs ds σ'' τ'' B' → ∃ as bs σ' τ' s s' B Q, cs = snoc π s as ∧ ds = snoc π s' bs ∧ σ'' = cons s σ' ∧ B' = B.shift 1 ∧
      Inputs T σ τ as bs σ' τ' B ∧ Means (S.subst σ') Q ∧ Q s s' := by
  induction ht with
  | ret | all =>
    intro σ τ σ'' τ'' cs ds B' h
    cases h with
    | arg hQ hs h => cases h; exact ⟨Term.done, Term.done, σ, τ, _, _, _, _, rfl, rfl, rfl, rfl, .done, hQ, hs⟩
  | pi _ ih =>
    intro σ τ σ'' τ'' cs ds B' h
    cases h with
    | arg hP hab h =>
      obtain ⟨as, bs, σ', τ', s, s', B, Q, rfl, rfl, rfl, rfl, hi, hQ, hs⟩ := ih h
      exact ⟨_, _, σ', τ', s, s', B, Q, rfl, rfl, rfl, rfl, .arg hP hab hi, hQ, hs⟩

/-- The type of the last parameter has a meaning if the whole function type has one. -/
theorem last_means {T as bs B S : Term} {σ τ σ' τ' : Nat → Term} {π : Count} (hi : Inputs T σ τ as bs σ' τ' B) : ∀ {R : CallRel},
    Calls ((addLast π S T).subst σ) R → ∃ Q, Means (S.subst σ') Q := by
  induction hi with
  | @done g B r σ τ =>
    intro R h
    obtain ⟨P, hP, _⟩ := Calls.pi (π := π) (A := S.subst σ) h
    exact ⟨P, hP⟩
  | @arg ρ A T σ τ a b _ _ _ _ _ _ hP hab _ ih =>
    intro R h
    obtain ⟨Q, hQ, exist, _⟩ := Calls.pi (π := ρ) (A := A.subst σ) h
    cases hQ.unique hP
    obtain ⟨R', hR'⟩ := exist a (hQ.good.left hab)
    rw [subst_cons] at hR'
    exact ih hR'

/-- The same arguments, for a type whose variables were renamed. -/
theorem Inputs.renamed (T : Term) : ∀ {ξ : Nat → Nat} {σ τ σ' τ' : Nat → Term} {as bs B : Term}, Inputs (T.rename ξ) σ τ as bs σ' τ' B →
    ∃ ρ ρ' B', Inputs T (fun i => σ (ξ i)) (fun i => τ (ξ i)) as bs ρ ρ' B' ∧ B.subst σ' = B'.subst ρ := by
  induction T with
  | var | atom => intro _ _ _ _ _ _ _ _ h; cases h
  | node g B r _ _ => intro ξ σ τ σ' τ' as bs B' h; cases h; exact ⟨_, _, _, .done, subst_rename _ _ _⟩
  | bind g A T _ ih =>
    intro ξ σ τ σ' τ' as bs B h
    cases h with
    | @arg _ _ _ _ _ a b _ _ _ _ _ _ hP hab h =>
      obtain ⟨ρ, ρ', B', h, e⟩ := ih h
      rw [subst_rename] at hP
      have (a : Term) (σ : Nat → Term) : (fun i => cons a σ (liftName ξ i)) = cons a (fun i => σ (ξ i)) := by funext i; cases i <;> rfl
      rw [this, this] at h
      exact ⟨ρ, ρ', B', .arg hP hab h, e⟩

/-! ### Something gets smaller -/

/-- How much the measure `x` weighs. `P` is the meaning of its type. -/
def Weighs (o : Order) (P : Meaning) (x : Term) (k : Nat) : Prop :=
  match o with
  | .parts => P.sized k x x
  | .ints => ∃ i : Int, Steps x (lit (.int i)) ∧ k = i.toNat

theorem weighs_exists {o : Order} {A x y : Term} {σ : Nat → Term} {P : Meaning} (h : Measures o A) (hP : Means (A.subst σ) P) (hx : P x y) : ∃ k, Weighs o P x k := by
  cases o with
  | parts => obtain ⟨k, hx⟩ := hx; exact ⟨k, hP.graded.left hx⟩
  | ints =>
    cases (h : A = base .int)
    obtain ⟨i, hi, _⟩ := int_steps ((base_inv (b := .int) hP).mp hx)
    exact ⟨_, i, hi, rfl⟩

theorem Means.part_inv {A y B x : Term} {P : Meaning} : Means (partOf A y B x) P → ∃ Q Q', Means A Q ∧ Means B Q' ∧ ∀ {a b}, P a b ↔ Smaller Q y Q' x := by
  rintro ⟨l, h⟩
  obtain ⟨Q, Q', hQ, hQ', rfl⟩ := Interp.part_inv (univ_good _) h
  exact ⟨Q, Q', ⟨l, hQ⟩, ⟨l, hQ'⟩, flat_iff⟩

/-- A proof that an integer gets smaller. -/
theorem ints_smaller {y x : Term} {σ : Nat → Term} {m n : Int} (hm : Steps (y.subst σ) (lit (.int m))) (hn : Steps (x.subst σ) (lit (.int n))) {Q : Meaning} {q q' : Term}
    (hQ : Means ((Order.smaller y x .ints).subst σ) Q) (hq : Q q q') : 0 ≤ m ∧ m < n := by
  have hq := test_join (c := true) (test_inv (Means.join hQ (.refl _)) hq)
  have test (a b : Term) (i j : Int) (ha : Steps a (lit (.int i))) (hb : Steps b (lit (.int j))) :
      Steps (app (prim .less) (arg .many a (arg .many b done))) (lit (.bool (decide (i < j)))) :=
    (Steps.node (.refl _) (steps_args ha (steps_args hb (.refl _)))).trans (.one (.arith rfl))
  have first := test _ _ m 0 hm (.refl _)
  have second := test _ _ m n hm hn
  have go : Steps ((ite (app (prim .less) (arg .many y (arg .many (lit (.int 0)) done))) (eq (base .bool) (app (prim .less) (arg .many y (arg .many (lit (.int 0)) done))) yes) no
      (eq (base .bool) (app (prim .less) (arg .many y (arg .many (lit (.int 0)) done))) no)
      ((app (prim .less) (arg .many y (arg .many x done))).shift 1)).subst σ) (lit (.bool (if m < 0 then false else decide (m < n)))) := by
    refine (Steps.node first (.refl _)).trans ?_
    by_cases h : m < 0
    · rw [ite_eq_left h, show decide (m < 0) = true by simp [h]]
      exact .one (.iteTrue rfl rfl (.refl _))
    · rw [ite_eq_right h, show decide (m < 0) = false by simp [h]]
      refine Steps.trans (.one (.iteFalse rfl rfl (.refl _))) ?_
      have e : (((app (prim .less) (arg .many y (arg .many x done))).shift 1).subst (liftSubst σ)).inst (proof (atom .refl)) =
          (app (prim .less) (arg .many y (arg .many x done))).subst σ := by rw [subst_cons, shift_cons, shift_zero]
      exact e ▸ second
  have := bool_eq go ⟨_, hq, .refl _⟩
  by_cases h : m < 0
  · rw [ite_eq_left h] at this; cases this
  · rw [ite_eq_right h] at this
    exact ⟨by omega, by simpa using this⟩

/-- What a proof of the statement says. `σ` and `σ'` are the values for the smaller and the larger measure. -/
theorem smaller_right {o : Order} {A A1 A2 y y1 x x1 q q' : Term} {σ σ' ρ : Nat → Term} {P P' Q : Meaning} (h : Measures o A) (e1 : A1.subst ρ = A.subst σ)
    (e2 : A2.subst ρ = A.subst σ') (e3 : y1.subst ρ = y.subst σ) (e4 : x1.subst ρ = x.subst σ') (hP : Means (A.subst σ) P) (hy : P (y.subst σ) (y.subst σ))
    (hP' : Means (A.subst σ') P') (hQ : Means ((smaller A1 y1 A2 x1 o).subst ρ) Q) (hq : Q q q') {k : Nat} (hk : Weighs o P' (x.subst σ') k) :
    ∃ j, Weighs o P (y.subst σ) j ∧ j < k := by
  cases o with
  | parts =>
    have hQ : Means (partOf (A1.subst ρ) (y1.subst ρ) (A2.subst ρ) (x1.subst ρ)) Q := hQ
    rw [e1, e2, e3, e4] at hQ
    obtain ⟨S, S', h1, h2, e⟩ := hQ.part_inv
    cases h1.unique hP
    cases h2.unique hP'
    obtain ⟨m, n, hm, hn, less⟩ := e.mp hq
    cases (hP'.graded.trans hn hk).1
    exact ⟨m, hm, less⟩
  | ints =>
    cases (h : A = base .int)
    obtain ⟨m, hm, _⟩ := int_steps ((base_inv (b := .int) hP).mp hy)
    obtain ⟨n, hn, rfl⟩ := hk
    obtain ⟨h0, h1⟩ := ints_smaller (by rw [e3]; exact hm) (by rw [e4]; exact hn) hQ hq
    exact ⟨_, ⟨m, hm, rfl⟩, by omega⟩

theorem selfType_total {T : Term} (h : TotalType T) (o : Order) (A m : Term) : TotalType (selfType o A m T) := (h.rename _).addLast _ _

theorem selfType_pis {T : Term} (h : TotalType T) (o : Order) (A m : Term) : (selfType o A m T).pis = T.pis + 1 :=
  ((h.rename (· + T.pis)).pis_addLast .erased _).trans (congrArg (· + 1) (pis_rename T _))

/-! ### Results -/

section
variable {T F G m A : Term} {o : Order} {σ τ : Nat → Term} (ht : TotalType T) (ho : Measures o A)
  (hm : ∀ as bs σ' τ' B, Inputs T σ τ as bs σ' τ' B → ∃ P, Means (A.subst σ') P ∧ P (m.subst σ') (m.subst τ'))
include ht ho hm

/-- What the arguments of a call of itself are. The last one is a proof, so the measure of the call is smaller. -/
theorem self_inputs {as bs B : Term} {σ' τ' : Nat → Term} (hi : Inputs T σ τ as bs σ' τ' B) {cs ds B' : Term} {σ'' τ'' : Nat → Term}
    (hcs : Inputs (selfType o A m T) σ' τ' cs ds σ'' τ'' B') {P : Meaning} (hP : Means (A.subst σ') P) {k : Nat} (hk : Weighs o P (m.subst σ') k)
    (outer' : ∀ i, τ' (i + T.pis) = τ i) :
    ∃ as2 bs2 σ2 τ2 B2 q q', cs = snoc .erased q as2 ∧ ds = snoc .erased q' bs2 ∧ Inputs T σ τ as2 bs2 σ2 τ2 B2 ∧ B'.subst σ'' = B2.subst σ2 ∧
      ∃ P2 j, Means (A.subst σ2) P2 ∧ Weighs o P2 (m.subst σ2) j ∧ j < k := by
  obtain ⟨as2, bs2, ρ, ρ', q, q', B1, Q, rfl, rfl, rfl, rfl, h1, hQ, hq⟩ := Inputs.added (ht.rename _) hcs
  obtain ⟨σ2, τ2, B2, h2, e⟩ := Inputs.renamed T h1
  have outer (i : Nat) : σ' (i + T.pis) = σ i := by rw [hi.values, ← hi.count.1, argsSubst_outer hi.isArgs.1]
  rw [show (fun i => σ' (i + T.pis)) = σ from funext outer, show (fun i => τ' (i + T.pis)) = τ from funext outer'] at h2
  refine ⟨as2, bs2, σ2, τ2, B2, q, q', rfl, rfl, h2, by rw [shift_cons, shift_zero, e], ?_⟩
  have count := h2.count.1
  have own (t : Term) : (t.rename (skipName T.pis)).subst ρ = t.subst σ2 := by
    rw [subst_rename]
    congr
    funext i
    rw [h1.values, h2.values]
    unfold skipName
    split
    · rename_i h; exact argsSubst_inner h2.isArgs.1 _ _ i (by rw [count]; exact h)
    · rename_i h
      obtain ⟨j, rfl⟩ : ∃ j, i = j + as2.argCount := ⟨i - as2.argCount, by omega⟩
      rw [← count, argsSubst_outer h2.isArgs.1 (i := j + as2.argCount), argsSubst_outer h2.isArgs.1, count]
      exact outer j
  have callers (t : Term) : (t.shift T.pis).subst ρ = t.subst σ' := by
    unfold shift
    rw [subst_rename]
    congr
    funext i
    rw [h1.values, ← count, argsSubst_outer h2.isArgs.1]
  obtain ⟨P2, hP2, my⟩ := hm _ _ _ _ _ h2
  obtain ⟨j, hj, less⟩ := smaller_right ho (own A) (callers A) (own m) (callers m) hP2 (hP2.good.left my) hP hQ hq hk
  exact ⟨P2, j, hP2, hj, less⟩

variable {R : CallRel} (hR : Calls ((addLast .many (selfType o A m T) T).subst σ) R) (hF : R (fun cs => app F cs) fun cs => app G cs)
include hR hF

/-- **Each call of a function that calls itself has a result, which is the same for equal arguments.** -/
theorem fix_call : ∀ as bs σ' τ' B, Inputs T σ τ as bs σ' τ' B → (∀ i, τ' (i + T.pis) = τ i) → ∃ P, Means (B.subst σ') P ∧ P (app (fix T.pis F) as) (app (fix T.pis G) bs) := by
  have go : ∀ (k : Nat) as bs σ' τ' B, Inputs T σ τ as bs σ' τ' B → (∀ i, τ' (i + T.pis) = τ i) → ∀ P, Means (A.subst σ') P → Weighs o P (m.subst σ') k →
      ∃ P, Means (B.subst σ') P ∧ P (app (fix T.pis F) as) (app (fix T.pis G) bs) := by
    intro k
    induction k using Nat.strongRecOn with
    | _ k ih =>
      intro as bs σ' τ' B hi outer PA hPA hk
      obtain ⟨Q, hQ⟩ := last_means hi hR
      obtain ⟨b, hb⟩ := (selfType_total ht o A m).ending
      obtain ⟨RS, hRS, rfl⟩ := hQ.function_inv (ending_subst hb)
      have self : (flat (funRel b RS)) (again T.pis F) (again T.pis G) := by
        refine flat_iff.mpr ⟨fun _ => ⟨⟨_, .refl _, rfl⟩, ⟨_, .refl _, rfl⟩⟩, calls_intro (τ := τ') (selfType_total ht o A m) hRS fun cs ds σ'' τ'' B' hcs P hP => ?_⟩
        obtain ⟨as2, bs2, σ2, τ2, B2, q, q', rfl, rfl, h2, e, P2, j, hP2, hj, less⟩ := self_inputs ht ho hm hi hcs hPA hk outer
        obtain ⟨P', hP', mem⟩ := ih j less _ _ _ _ _ h2 (h2.outer) P2 hP2 hj
        rw [e] at hP
        cases hP.unique hP'
        have step {F as2 q : Term} (h : IsArgs as2) (count : as2.argCount = T.pis) : Join (app (fix T.pis F) as2) (app (again T.pis F) (snoc .erased q as2)) := by
          have step := Par.again (n := T.pis) (h.snoc .erased q) (.refl F) (.refl _)
          rw [← count, takeArgs_snoc h] at step
          rw [← count]
          exact (Join.one step).symm
        exact hP'.good.join mem (step h2.isArgs.1 h2.count.1) (step h2.isArgs.2 h2.count.2)
      obtain ⟨P, hP, mem⟩ := calls_elim (hi.add hQ self) (ht.addLast _ _) hR hF
      rw [shift_cons, shift_zero] at hP
      exact ⟨P, hP, hP.good.join mem (Join.one (.fix hi.isArgs.1 (.refl _) (.refl _))).symm (Join.one (.fix hi.isArgs.2 (.refl _) (.refl _))).symm⟩
  intro as bs σ' τ' B hi outer
  obtain ⟨P, hP, mem⟩ := hm _ _ _ _ _ hi
  obtain ⟨k, hk⟩ := weighs_exists ho hP mem
  exact go k as bs σ' τ' B hi outer P hP hk

/-- What the function gets as its last argument has the type that it expects. -/
theorem self_member {as bs B : Term} {σ' τ' : Nat → Term} (hi : Inputs T σ τ as bs σ' τ' B) (outer : ∀ i, τ' (i + T.pis) = τ i) {Q : Meaning}
    (hQ : Means ((selfType o A m T).subst σ') Q) : Q (again T.pis F) (again T.pis G) := by
  obtain ⟨b, hb⟩ := (selfType_total ht o A m).ending
  obtain ⟨RS, hRS, rfl⟩ := hQ.function_inv (ending_subst hb)
  obtain ⟨PA, hPA, mem⟩ := hm _ _ _ _ _ hi
  obtain ⟨k, hk⟩ := weighs_exists ho hPA mem
  refine flat_iff.mpr ⟨fun _ => ⟨⟨_, .refl _, rfl⟩, ⟨_, .refl _, rfl⟩⟩, calls_intro (τ := τ') (selfType_total ht o A m) hRS fun cs ds σ'' τ'' B' hcs P hP => ?_⟩
  obtain ⟨as2, bs2, σ2, τ2, B2, q, q', rfl, rfl, h2, e, _⟩ := self_inputs ht ho hm hi hcs hPA hk outer
  obtain ⟨P', hP', mem⟩ := fix_call ht ho hm hR hF _ _ _ _ _ h2 h2.outer
  rw [e] at hP
  cases hP.unique hP'
  have step {F as2 q : Term} (h : IsArgs as2) (count : as2.argCount = T.pis) : Join (app (fix T.pis F) as2) (app (again T.pis F) (snoc .erased q as2)) := by
    have step := Par.again (n := T.pis) (h.snoc .erased q) (.refl F) (.refl _)
    rw [← count, takeArgs_snoc h] at step
    rw [← count]
    exact (Join.one step).symm
  exact hP'.good.join mem (step h2.isArgs.1 h2.count.1) (step h2.isArgs.2 h2.count.2)

theorem fix_member {RT : CallRel} (hRT : Calls (T.subst σ) RT) : RT (fun as => app (fix T.pis F) as) fun as => app (fix T.pis G) as :=
  calls_intro (τ := τ) ht hRT fun as bs σ' τ' B hi P hP => by
    obtain ⟨P', hP', mem⟩ := fix_call ht ho hm hR hF as bs σ' τ' B hi hi.outer
    cases hP.unique hP'
    exact mem
end

end Typekernel.Core
