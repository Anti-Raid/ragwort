import Typekernel.Parts

/-!
# Total functions that call themselves

`fix n F` is a function of `n` arguments, and `F` gets the function as one more argument. A call of itself has to prove that something gets
smaller. So by induction on that, each call has a result of the right type (`fix_member`).
-/

namespace Typekernel

set_option linter.unusedSectionVars false

variable [Decls]

open Term

/-! ## Lists of arguments for a function type -/

/-- `Inputs T σ as τ B`: `as` are arguments for all parameters of `T`, whose other variables have the values `σ`. After that, all variables have
the values `τ`, and the result has the type `B`. -/
inductive Inputs : Term → (Nat → Term) → Term → (Nat → Term) → Term → Prop where
  | done {g B r σ} : Inputs (node g B r) σ done σ B
  | arg {π A T σ a as τ B P} : Means (A.subst σ) P → P a → Inputs T (cons a σ) as τ B → Inputs (pi π A T) σ (arg π a as) τ B

theorem Inputs.isArgs {T as B : Term} {σ τ : Nat → Term} (h : Inputs T σ as τ B) : IsArgs as := by
  induction h with
  | done => exact .done
  | arg _ _ _ ih => exact .arg ih

theorem Inputs.count {T as B : Term} {σ τ : Nat → Term} (h : Inputs T σ as τ B) : as.argCount = T.pis := by
  induction h with
  | done => rfl
  | arg _ _ _ ih => exact congrArg (· + 1) ih

theorem Inputs.values {T as B : Term} {σ τ : Nat → Term} (h : Inputs T σ as τ B) : τ = argsSubst as σ := by
  induction h with
  | done => rfl
  | arg _ _ _ ih => exact ih

/-- The variables outside of the parameters keep their values. -/
theorem argsSubst_outer {as : Term} (h : IsArgs as) : ∀ (σ : Nat → Term) (i : Nat), argsSubst as σ (i + as.argCount) = σ i := by
  induction h with
  | done => exact fun _ _ => rfl
  | @arg _ a rest _ ih =>
    intro σ i
    show argsSubst rest (cons a σ) (i + (rest.argCount + 1)) = σ i
    rw [show i + (rest.argCount + 1) = (i + 1) + rest.argCount by omega, ih]
    rfl

theorem argsSubst_inner {as : Term} (h : IsArgs as) : ∀ (σ σ' : Nat → Term) (i : Nat), i < as.argCount → argsSubst as σ i = argsSubst as σ' i := by
  induction h with
  | done => intro _ _ i hi; cases hi
  | @arg _ a rest hrest ih =>
    intro σ σ' i hi
    show argsSubst rest (cons a σ) i = argsSubst rest (cons a σ') i
    by_cases h : i < rest.argCount
    · exact ih _ _ i h
    · have hi : i < rest.argCount + 1 := hi
      obtain rfl : i = 0 + rest.argCount := by omega
      rw [argsSubst_outer hrest, argsSubst_outer hrest]
      rfl

theorem Fits.scope {T as B : Term} {σ τ : Nat → Term} (h : Inputs T σ as τ B) : ∀ {Γ : Ctx}, Fits Γ σ → Fits (scope T Γ) τ := by
  induction h with
  | done => exact fun f => by unfold Typekernel.scope; exact f
  | arg hP ha _ ih => exact fun f => ih (f.cons ⟨_, hP, fun _ => ha⟩ (fun _ h => by cases h) rfl)

theorem TotalType.ending {T : Term} (h : TotalType T) : ∃ b, T.ending = some (b, T.pis) := by
  induction h with
  | ret | all => exact ⟨_, rfl⟩
  | pi _ ih => obtain ⟨b, h⟩ := ih; exact ⟨b, ending_pi h⟩

theorem TotalType.rename {T : Term} (h : TotalType T) : ∀ ξ, TotalType (T.rename ξ) := by
  induction h with
  | ret => exact fun _ => .ret
  | all => exact fun _ => .all
  | pi _ ih => exact fun _ => .pi (ih _)

theorem TotalType.addLast {T : Term} (h : TotalType T) (π : Count) (S : Term) : TotalType (addLast π S T) := by
  induction h with
  | ret => exact .pi .ret
  | all => exact .pi .all
  | pi _ ih => exact .pi ih

theorem pis_rename (T : Term) : ∀ ξ, (T.rename ξ).pis = T.pis := by
  induction T with
  | var | atom | node => exact fun _ => rfl
  | bind g A T _ ih => intro ξ; cases g <;> first | rfl | exact congrArg (· + 1) (ih _)

theorem TotalType.pis_addLast {T : Term} (h : TotalType T) (π : Count) (S : Term) : (Typekernel.addLast π S T).pis = T.pis + 1 := by
  induction h with
  | ret | all => rfl
  | pi _ ih => exact congrArg (· + 1) ih

theorem selfType_total {T : Term} (h : TotalType T) (o : Order) (m : Term) : TotalType (selfType o m T) := (h.rename _).addLast _ _

theorem selfType_pis {T : Term} (h : TotalType T) (o : Order) (m : Term) : (selfType o m T).pis = T.pis + 1 := by
  exact ((h.rename (· + T.pis)).pis_addLast .erased _).trans (congrArg (· + 1) (pis_rename T _))

/-- To belong to a total function type, show it for each list of arguments. -/
theorem calls_intro {T : Term} (ht : TotalType T) : ∀ {σ : Nat → Term} {R : CallMeaning} {k : Term → Term}, Calls (T.subst σ) R →
    (∀ as τ B, Inputs T σ as τ B → ∀ P, Means (B.subst τ) P → P (k as)) → R k := by
  induction ht with
  | @ret B r =>
    intro σ R k h hk
    obtain ⟨l, h⟩ := h
    obtain ⟨P, hP, rfl⟩ := Interp.retTotal_inv h
    exact hk _ _ _ .done P ⟨l, hP⟩
  | @all B r =>
    intro σ R k h hk
    obtain ⟨l, h⟩ := h
    obtain ⟨P, hP, rfl⟩ := Interp.all_inv h
    exact hk _ _ _ .done P ⟨l, hP⟩
  | pi _ ih =>
    intro σ R k h hk
    refine Calls.pi_intro h fun P hP a ha R' hR' => ?_
    rw [subst_cons] at hR'
    exact ih hR' fun as τ B hi => hk _ _ _ (.arg hP ha hi)

theorem calls_elim {T as B : Term} {σ τ : Nat → Term} (hi : Inputs T σ as τ B) (ht : TotalType T) : ∀ {R : CallMeaning} {k : Term → Term},
    Calls (T.subst σ) R → R k → ∃ P, Means (B.subst τ) P ∧ P (k as) := by
  induction hi with
  | done =>
    intro R k h hk
    obtain ⟨l, h⟩ := h
    cases ht with
    | ret => obtain ⟨P, hP, rfl⟩ := Interp.retTotal_inv h; exact ⟨P, ⟨l, hP⟩, hk⟩
    | all => obtain ⟨P, hP, rfl⟩ := Interp.all_inv h; exact ⟨P, ⟨l, hP⟩, hk⟩
  | arg hP ha _ ih =>
    intro R k h hk
    cases ht with
    | pi ht =>
      obtain ⟨R', hR', mem, _⟩ := Calls.pi_elim h hP ha
      rw [subst_cons] at hR'
      exact ih ht hR' (mem k hk)

/-! ## One more argument -/

theorem Inputs.add {T as B S s : Term} {σ τ : Nat → Term} {π : Count} {Q : Meaning} (h : Inputs T σ as τ B) (hQ : Means (S.subst τ) Q) (hs : Q s) :
    Inputs (addLast π S T) σ (snoc π s as) (cons s τ) (B.shift 1) := by
  induction h with
  | done => exact .arg hQ hs .done
  | arg hP ha _ ih => exact .arg hP ha (ih hQ)

theorem Inputs.added {T : Term} (ht : TotalType T) {S : Term} {π : Count} : ∀ {σ τ' : Nat → Term} {cs B' : Term}, Inputs (addLast π S T) σ cs τ' B' →
    ∃ as τ s B Q, cs = snoc π s as ∧ τ' = cons s τ ∧ B' = B.shift 1 ∧ Inputs T σ as τ B ∧ Means (S.subst τ) Q ∧ Q s := by
  induction ht with
  | ret | all =>
    intro σ τ' cs B' h
    cases h with
    | arg hQ hs h => cases h; exact ⟨Term.done, σ, _, _, _, rfl, rfl, rfl, .done, hQ, hs⟩
  | pi _ ih =>
    intro σ τ' cs B' h
    cases h with
    | arg hP ha h =>
      obtain ⟨as, τ, s, B, Q, rfl, rfl, rfl, hi, hQ, hs⟩ := ih h
      exact ⟨_, τ, s, B, Q, rfl, rfl, rfl, .arg hP ha hi, hQ, hs⟩

/-- The type of the last parameter has a meaning if the whole function type has one. -/
theorem last_means {T as B S : Term} {σ τ : Nat → Term} {π : Count} (hi : Inputs T σ as τ B) : ∀ {R : CallMeaning},
    Calls ((addLast π S T).subst σ) R → ∃ Q, Means (S.subst τ) Q := by
  induction hi with
  | done =>
    rintro R ⟨l, h⟩
    obtain ⟨P, _, hP, _⟩ := h.pi_inv
    exact ⟨P, l, hP⟩
  | arg hP ha _ ih =>
    intro R h
    obtain ⟨R', hR', _⟩ := Calls.pi_elim h hP ha
    rw [subst_cons] at hR'
    exact ih hR'

/-- The same arguments, for a type whose variables were renamed. -/
theorem Inputs.renamed (T : Term) : ∀ {ξ : Nat → Nat} {σ τ : Nat → Term} {as B : Term}, Inputs (T.rename ξ) σ as τ B →
    ∃ τ' B', Inputs T (fun i => σ (ξ i)) as τ' B' ∧ B.subst τ = B'.subst τ' := by
  induction T with
  | var | atom => intro _ _ _ _ _ h; cases h
  | node g B r _ _ => intro ξ σ τ as B' h; cases h; exact ⟨_, _, .done, subst_rename _ _ _⟩
  | bind g A T _ ih =>
    intro ξ σ τ as B h
    cases h with
    | @arg _ _ _ _ a _ _ _ _ hP ha h =>
      obtain ⟨τ', B', h, e⟩ := ih h
      rw [subst_rename] at hP
      have : (fun i => cons a σ (liftName ξ i)) = cons a (fun i => σ (ξ i)) := by funext i; cases i <;> rfl
      rw [this] at h
      exact ⟨τ', B', .arg hP ha h, e⟩

/-! ## Something gets smaller -/

theorem Order.Fits.subst {o : Order} {A : Term} (h : Order.Fits o A) (σ : Nat → Term) : Order.Fits o (A.subst σ) := by
  induction h with
  | data hp => exact .data (hp.subst σ)
  | nullable _ ih => exact .nullable ih
  | ints => exact .ints

theorem Order.Fits.holdsData {A : Term} (h : Order.Fits .parts A) : HoldsData A := by
  generalize ho : Order.parts = o at h
  induction h with
  | data hp => exact .data (.refl _) hp
  | nullable _ ih => exact .nullable (.refl _) (ih ho)
  | ints => cases ho

/-- What the order says about terms. -/
def Order.Less : Order → Term → Term → Prop
  | .parts, y, x => PartOf y x
  | .ints, y, x => ∃ m n : Int, Steps y (lit (.int m)) ∧ Steps x (lit (.int n)) ∧ 0 ≤ m ∧ m < n

theorem lit_steps {t : Term} {l l' : Lit} (h : Steps t (lit l)) (h' : Steps t (lit l')) : l = l' := by
  obtain ⟨d, h1, h2⟩ := h.meet h'
  have := h1.atom_inv.symm.trans h2.atom_inv
  simpa using this

theorem Order.ends {o : Order} {A x : Term} {P : Meaning} (h : Order.Fits o A) (hP : Means A P) (hx : P x) : Acc (Order.Less o) x := by
  cases o with
  | parts => exact parts_end hP h.holdsData hx
  | ints =>
    cases h
    rw [hP.base_inv] at hx
    obtain ⟨n, hn⟩ := hx
    have := ints_end n
    induction this generalizing x with
    | intro n _ ih =>
      refine .intro x fun y hy => ?_
      obtain ⟨m, n', hm, hn', h0, hlt⟩ := hy
      cases lit_steps hn hn'
      exact ih m ⟨h0, hlt⟩ hm

/-- A proof of the statement is right. -/
theorem Order.smaller_right {o : Order} {A y x q : Term} {P P' Q : Meaning} {σ : Nat → Term} (h : Order.Fits o A) {A' : Term} (h' : Order.Fits o A')
    (hP : Means A P) (hy : P (y.subst σ)) (hP' : Means A' P') (hx : P' (x.subst σ)) (hQ : Means ((o.smaller y x).subst σ) Q) (hq : Q q) :
    o.Less (y.subst σ) (x.subst σ) := by
  cases o with
  | parts =>
    rw [hQ.unique ⟨0, .part _ _⟩] at hq
    exact hq
  | ints =>
    cases h
    cases h'
    rw [hP.base_inv] at hy
    rw [hP'.base_inv] at hx
    obtain ⟨m, hm⟩ := hy
    obtain ⟨n, hn⟩ := hx
    rw [hQ.unique ⟨0, .eq _ _ _⟩] at hq
    refine ⟨m, n, hm, hn, ?_⟩
    have test (a b : Term) (i j : Int) (ha : Steps a (lit (.int i))) (hb : Steps b (lit (.int j))) :
        Steps (app (prim .less) (arg .many a (arg .many b done))) (lit (.bool (decide (i < j)))) :=
      (Steps.node (.refl _) (steps_args ha (steps_args hb (.refl _)))).trans (.one (.less i j))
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
    have := bool_eq go hq
    by_cases h : m < 0
    · rw [ite_eq_left h] at this; cases this
    · rw [ite_eq_right h] at this
      exact ⟨by omega, by simpa using this⟩

/-! ## Results -/

theorem takeArgs_snoc {as : Term} (h : IsArgs as) (π : Count) (a : Term) : (snoc π a as).takeArgs as.argCount = as := by
  induction h with
  | done => rfl
  | arg _ ih => exact congrArg _ ih

section
variable {Γ : Ctx} {T F m A : Term} {o : Order} {σ : Nat → Term} (ht : TotalType T) (fits : Order.Fits o A)
  (hm : ∀ as τ B, Inputs T σ as τ B → ∃ P, Means (A.subst τ) P ∧ P (m.subst τ))
include ht fits hm

/-- What the arguments of a call of itself are. The last one is a proof, so the call is a smaller one. -/
theorem self_inputs {as B : Term} {τ : Nat → Term} (hi : Inputs T σ as τ B) {cs B' : Term} {τ' : Nat → Term} (hcs : Inputs (selfType o m T) τ cs τ' B') :
    ∃ bs τ2 B2 q, cs = snoc .erased q bs ∧ Inputs T σ bs τ2 B2 ∧ B'.subst τ' = B2.subst τ2 ∧ o.Less (m.subst τ2) (m.subst τ) := by
  obtain ⟨bs, τ1, q, B1, Q, rfl, rfl, rfl, h1, hQ, hq⟩ := Inputs.added (ht.rename _) hcs
  obtain ⟨τ2, B2, h2, e⟩ := Inputs.renamed T h1
  have outer (i : Nat) : τ (i + T.pis) = σ i := by rw [hi.values, ← hi.count, argsSubst_outer hi.isArgs]
  have : (fun i => τ (i + T.pis)) = σ := funext outer
  rw [this] at h2
  refine ⟨bs, τ2, B2, q, rfl, h2, by rw [shift_cons, shift_zero, e], ?_⟩
  have count := h2.count
  have hy : (m.rename (skipName T.pis)).subst τ1 = m.subst τ2 := by
    rw [subst_rename]
    congr
    funext i
    rw [h1.values, h2.values]
    unfold skipName
    split
    · rename_i h; exact argsSubst_inner h2.isArgs _ _ i (by rw [count]; exact h)
    · rename_i h
      obtain ⟨j, rfl⟩ : ∃ j, i = j + bs.argCount := ⟨i - bs.argCount, by omega⟩
      rw [← count, argsSubst_outer h2.isArgs (i := j + bs.argCount), argsSubst_outer h2.isArgs, count]
      exact outer j
  have hx : (m.shift T.pis).subst τ1 = m.subst τ := by
    unfold shift
    rw [subst_rename]
    congr
    funext i
    rw [h1.values, ← count, argsSubst_outer h2.isArgs]
  obtain ⟨P, hP, my⟩ := hm _ _ _ h2
  obtain ⟨P', hP', mx⟩ := hm _ _ _ hi
  have := Order.smaller_right (σ := τ1) (fits.subst _) (fits.subst _) hP (hy ▸ my) hP' (hx ▸ mx) hQ hq
  rwa [hy, hx] at this

variable {R : CallMeaning} (hR : Calls ((addLast .many (selfType o m T) T).subst σ) R) (hF : R fun cs => app F cs)
include hR hF

/-- **Each call of a function that calls itself has a result.** -/
theorem fix_call : ∀ as τ B, Inputs T σ as τ B → ∃ P, Means (B.subst τ) P ∧ P (app (fix T.pis F) as) := by
  have go (x : Term) (hx : Acc o.Less x) : ∀ as τ B, Inputs T σ as τ B → m.subst τ = x → ∃ P, Means (B.subst τ) P ∧ P (app (fix T.pis F) as) := by
    induction hx with
    | intro x _ ih =>
      intro as τ B hi e
      subst e
      obtain ⟨Q, hQ⟩ := last_means hi hR
      obtain ⟨b, hb⟩ := (selfType_total ht o m).ending
      obtain ⟨RS, hRS, rfl⟩ := hQ.function_inv (ending_subst hb)
      have self : (Meaning.function b (selfType o m T).pis RS) (again T.pis F) := by
        refine ⟨fun _ => ⟨_, .refl _, rfl⟩, calls_intro (selfType_total ht o m) hRS fun cs τ' B' hcs P hP => ?_⟩
        obtain ⟨bs, τ2, B2, q, rfl, h2, e, less⟩ := self_inputs ht fits hm hi hcs
        obtain ⟨P', hP', mem⟩ := ih _ less _ _ _ h2 rfl
        rw [e] at hP
        cases hP.unique hP'
        have step := Par.again (n := T.pis) (h2.isArgs.snoc .erased q) (.refl F) (.refl _)
        rw [← h2.count, takeArgs_snoc h2.isArgs] at step
        rw [← h2.count]
        rw [← h2.count] at mem
        exact hP'.respects mem (Join.one step).symm
      obtain ⟨P, hP, mem⟩ := calls_elim (hi.add hQ self) (ht.addLast _ _) hR hF
      rw [shift_cons, shift_zero] at hP
      exact ⟨P, hP, hP.respects mem (Join.one (.fix hi.isArgs (.refl _) (.refl _))).symm⟩
  intro as τ B hi
  obtain ⟨P, hP, mem⟩ := hm _ _ _ hi
  exact go _ (Order.ends (fits.subst _) hP mem) as τ B hi rfl

theorem fix_member {RT : CallMeaning} (hRT : Calls (T.subst σ) RT) : RT fun as => app (fix T.pis F) as :=
  calls_intro ht hRT fun as τ B hi P hP => by
    obtain ⟨P', hP', mem⟩ := fix_call ht fits hm hR hF as τ B hi
    cases hP.unique hP'
    exact mem

/-- The function as its own body sees it. -/
theorem self_member {as B : Term} {τ : Nat → Term} (hi : Inputs T σ as τ B) {Q : Meaning} (hQ : Means ((selfType o m T).subst τ) Q) :
    Q (again T.pis F) := by
  obtain ⟨b, hb⟩ := (selfType_total ht o m).ending
  obtain ⟨RS, hRS, rfl⟩ := hQ.function_inv (ending_subst hb)
  refine ⟨fun _ => ⟨_, .refl _, rfl⟩, calls_intro (selfType_total ht o m) hRS fun cs τ' B' hcs P hP => ?_⟩
  obtain ⟨bs, τ2, B2, q, rfl, h2, e, _⟩ := self_inputs ht fits hm hi hcs
  obtain ⟨P', hP', mem⟩ := fix_call ht fits hm hR hF _ _ _ h2
  rw [e] at hP
  cases hP.unique hP'
  have step := Par.again (n := T.pis) (h2.isArgs.snoc .erased q) (.refl F) (.refl _)
  rw [← h2.count, takeArgs_snoc h2.isArgs] at step
  rw [← h2.count]
  rw [← h2.count] at mem
  exact hP'.respects mem (Join.one step).symm
end

end Typekernel
