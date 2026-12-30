import Typekernel.Running

/-!
# Running functions that call themselves

At run time, `fix n F` calls the value of `F` with one more argument, the function itself. That argument is right for fewer steps than the call
has left, so the proof is an induction on the steps.
-/

namespace Typekernel

set_option linter.unusedSectionVars false

variable [Decls]

open Term Stage

/-- As `Inputs`, with the values `vs` that stand for the arguments at the stage `t`. -/
inductive RealInputs (t : Stage) : Term → (Nat → Term) → Term → List Value → (Nat → Term) → Term → Prop where
  | done {g B r σ} : RealInputs t (node g B r) σ done [] σ B
  | arg {π A T σ a as v vs τ B P} : Means (A.subst σ) P → P a → P.Passed π t a v → RealInputs t T (cons a σ) as vs τ B →
      RealInputs t (pi π A T) σ (arg π a as) (v :: vs) τ B

theorem Meaning.Passed.mono {A : Term} {P : Meaning} (hP : Means A P) {π : Count} {s t : Stage} {a : Term} {v : Value} (h : P.Passed π s a v)
    (ht : t ≤ s) : P.Passed π t a v := h.imp id fun h => ⟨h.1, h.2.mono (hP.lasting a v) ht⟩

theorem RealInputs.inputs {t : Stage} {T as B : Term} {vs : List Value} {σ τ : Nat → Term} (h : RealInputs t T σ as vs τ B) : Inputs T σ as τ B := by
  induction h with
  | done => exact .done
  | arg hP ha _ _ ih => exact .arg hP ha ih

theorem RealInputs.length {t : Stage} {T as B : Term} {vs : List Value} {σ τ : Nat → Term} (h : RealInputs t T σ as vs τ B) : vs.length = T.pis := by
  induction h with
  | done => rfl
  | arg _ _ _ _ ih => exact congrArg (· + 1) ih

theorem RealInputs.mono {s t : Stage} (ht : t ≤ s) {T as B : Term} {vs : List Value} {σ τ : Nat → Term} (h : RealInputs s T σ as vs τ B) :
    RealInputs t T σ as vs τ B := by
  induction h with
  | done => exact .done
  | arg hP ha hv _ ih => exact .arg hP ha (hv.mono hP ht) ih

theorem RealInputs.add {t : Stage} {T as B S s : Term} {vs : List Value} {v : Value} {σ τ : Nat → Term} {π : Count} {Q : Meaning}
    (h : RealInputs t T σ as vs τ B) (hQ : Means (S.subst τ) Q) (hs : Q s) (hv : Q.Passed π t s v) :
    RealInputs t (addLast π S T) σ (snoc π s as) (vs ++ [v]) (cons s τ) (B.shift 1) := by
  induction h with
  | done => exact .arg hQ hs hv .done
  | arg hP ha hv' _ ih => exact .arg hP ha hv' (ih hQ)

theorem RealInputs.added {t : Stage} {T : Term} (ht : TotalType T) {S : Term} {π : Count} : ∀ {σ τ' : Nat → Term} {cs B' : Term} {ws : List Value},
    RealInputs t (addLast π S T) σ cs ws τ' B' → ∃ as τ s B vs v, cs = snoc π s as ∧ ws = vs ++ [v] ∧ RealInputs t T σ as vs τ B := by
  induction ht with
  | ret | all =>
    intro σ τ' cs B' ws h
    cases h with
    | arg _ _ _ h => cases h; exact ⟨Term.done, σ, _, _, [], _, rfl, rfl, .done⟩
  | pi _ ih =>
    intro σ τ' cs B' ws h
    cases h with
    | arg hP ha hv h =>
      obtain ⟨as, τ, s, B, vs, v, rfl, rfl, hi⟩ := ih h
      exact ⟨_, τ, s, B, _, v, rfl, rfl, .arg hP ha hv hi⟩

theorem RealInputs.renamed {t : Stage} (T : Term) : ∀ {ξ : Nat → Nat} {σ τ : Nat → Term} {as B : Term} {vs : List Value},
    RealInputs t (T.rename ξ) σ as vs τ B → ∃ τ' B', RealInputs t T (fun i => σ (ξ i)) as vs τ' B' := by
  induction T with
  | var | atom => intro _ _ _ _ _ _ h; cases h
  | node g B r _ _ => intro ξ σ τ as B' vs h; cases h; exact ⟨_, _, .done⟩
  | bind g A T _ ih =>
    intro ξ σ τ as B vs h
    cases h with
    | @arg _ _ _ _ a _ _ _ _ _ _ hP ha hv h =>
      obtain ⟨τ', B', h⟩ := ih h
      rw [subst_rename] at hP
      have : (fun i => cons a σ (liftName ξ i)) = cons a (fun i => σ (ξ i)) := by funext i; cases i <;> rfl
      rw [this] at h
      exact ⟨τ', B', .arg hP ha hv h⟩

/-- Calls of a total function are right if they are for each list of arguments. -/
theorem real_intro {T : Term} (ht : TotalType T) : ∀ {σ : Nat → Term} {R : CallMeaning} {s : Stage} {k : Term → Term} {c : Comp},
    Calls (T.subst σ) R → (∀ t, t ≤ s → ∀ as vs τ B, RealInputs t T σ as vs τ B → ∀ P, Means (B.subst τ) P → ∀ frames,
      Accepts t frames (P.Total (k as)) → c vs t frames) → R.real s k c := by
  induction ht with
  | @ret B r =>
    intro σ R s k c h hk
    obtain ⟨l, h⟩ := h
    obtain ⟨P, hP, rfl⟩ := Interp.retTotal_inv h
    exact fun t ht frames hf => hk t ht _ _ _ _ .done P ⟨l, hP⟩ frames hf
  | @all B r =>
    intro σ R s k c h hk
    obtain ⟨l, h⟩ := h
    obtain ⟨P, hP, rfl⟩ := Interp.all_inv h
    exact fun t ht frames hf => hk t ht _ _ _ _ .done P ⟨l, hP⟩ frames hf
  | pi _ ih =>
    intro σ R s k c h hk
    refine Calls.pi_intro_real h fun P hP a ha R' hR' t ht v hv => ?_
    rw [subst_cons] at hR'
    exact ih hR' fun u hu as vs τ B hi => hk u (le_trans hu ht) _ _ _ _ (.arg hP ha (hv.mono hP hu) hi)

theorem real_elim {t : Stage} {T as B : Term} {vs : List Value} {σ τ : Nat → Term} (hi : RealInputs t T σ as vs τ B) (ht : TotalType T) :
    ∀ {R : CallMeaning} {s : Stage} {k : Term → Term} {c : Comp}, Calls (T.subst σ) R → R.real s k c → t ≤ s →
      ∃ P, Means (B.subst τ) P ∧ ∀ frames, Accepts t frames (P.Total (k as)) → c vs t frames := by
  induction hi with
  | done =>
    intro R s k c h hk hle
    obtain ⟨l, h⟩ := h
    cases ht with
    | ret => obtain ⟨P, hP, rfl⟩ := Interp.retTotal_inv h; exact ⟨P, ⟨l, hP⟩, hk t hle⟩
    | all => obtain ⟨P, hP, rfl⟩ := Interp.all_inv h; exact ⟨P, ⟨l, hP⟩, hk t hle⟩
  | arg hP ha hv _ ih =>
    intro R s k c h hk hle
    cases ht with
    | pi ht =>
      obtain ⟨R', hR', _, real⟩ := Calls.pi_elim h hP ha
      rw [subst_cons] at hR'
      exact ih ht hR' (real s k c hk t hle _ hv) (le_refl t)

section
variable {T F m A : Term} {o : Order} {σ : Nat → Term} (ht : TotalType T) (fits : Order.Fits o A)
  (hm : ∀ as τ B, Inputs T σ as τ B → ∃ P, Means (A.subst τ) P ∧ P (m.subst τ))
  {R : CallMeaning} (hR : Calls ((addLast .many (selfType o m T) T).subst σ) R) (hF : R fun cs => app F cs)
  {s : Stage} (hg : s.Good) {f : Value} (real : R.real s (fun cs => app F cs) (Meaning.callOf f))
include ht fits hm hR hF hg real

/-- One round: the function gets its arguments and itself. -/
theorem fix_round : ∀ n t, t.steps = n → t ≤ s → ∀ as vs τ B, RealInputs t T σ as vs τ B → ∀ P, Means (B.subst τ) P → ∀ frames,
    Accepts t frames (P.Total (app (fix T.pis F) as)) → ∀ (_ : Control) (heap : List Value), t.Fine heap →
    OutSafe t.steps (.next { control := .value f, frames := .tied (vs ++ [.again T.pis f]) :: frames, heap := heap } : Outcome) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro t hn hts as vs τ B hi P hP frames hf c heap hh
    have hgt := hg.mono hts
    refine outSafe_next.mpr (Accepts.value (Q := fun _ v => v = f) (hf.push hgt (fun _ => rfl) fun u hu hs frames hf v heap c hh hv => ?_) hh fun _ _ => rfl)
    subst hv
    obtain ⟨Q, hQ⟩ := last_means hi.inputs hR
    have mem := self_member ht fits hm hR hF hi.inputs hQ
    obtain ⟨b, hb⟩ := (selfType_total ht o m).ending
    obtain ⟨RS, hRS, rfl⟩ := hQ.function_inv (ending_subst hb)
    have passed : (Meaning.function b (selfType o m T).pis RS).Passed .many u (again T.pis F) (.again T.pis v) := by
      refine .inr ⟨by decide, fun k hk => ⟨⟨_, _, .refl _, rfl, rfl⟩, by rw [selfType_pis ht]; rfl, ?_⟩⟩
      refine real_intro (selfType_total ht o m) hRS fun w hw cs ws τ' B' hcs P hP frames hf c heap checked hh => ?_
      obtain ⟨bs, τ1, q, B1, vs', v', rfl, rfl, h1⟩ := RealInputs.added (ht.rename _) hcs
      obtain ⟨τ2, B2, h2⟩ := RealInputs.renamed T h1
      have outer : (fun i => τ (i + T.pis)) = σ := by
        funext i
        rw [hi.inputs.values, ← hi.inputs.count, argsSubst_outer hi.inputs.isArgs]
      rw [outer] at h2
      obtain ⟨bs', τ3, B3, q', e1, h3, e, _⟩ := self_inputs ht fits hm hi.inputs hcs.inputs
      have same : bs' = bs := by
        have h := congrArg (fun as => as.takeArgs bs.argCount) e1
        simp only [takeArgs_snoc h2.inputs.isArgs] at h
        rw [show bs.argCount = bs'.argCount by rw [h2.inputs.count, h3.count], takeArgs_snoc h3.isArgs] at h
        exact h.symm
      subst same
      rw [e] at hP
      have hB : B2.subst τ2 = B3.subst τ3 := by
        have one (T : Term) : ∀ {σ τ τ' : Nat → Term} {as B B' : Term}, Inputs T σ as τ B → Inputs T σ as τ' B' → B.subst τ = B'.subst τ' := by
          induction T with
          | var | atom => intro _ _ _ _ _ _ h; cases h
          | node => intro _ _ _ _ _ _ h h'; cases h; cases h'; rfl
          | bind _ _ _ _ ih => intro _ _ _ _ _ _ h h'; cases h with | arg _ _ h => cases h' with | arg _ _ h' => exact ih h h'
        exact one T h2.inputs h3
      rw [← hB] at hP
      have length : (vs' ++ [v']).length = T.pis + 1 := by simp [h2.length]
      have take : (vs' ++ [v']).take T.pis = vs' := by rw [← h2.length]; simp
      show OutSafe w.steps (if (vs' ++ [v']).length = T.pis + 1 then _ else _)
      rw [ite_eq_left length, take]
      have steps := hw.steps
      have := hu.steps
      simp only [upto] at steps
      refine ih w.steps (by omega) w rfl (le_trans hw (le_trans (upto_le (Nat.le_of_lt hk)) (le_trans hu hts))) _ _ _ _ h2 P hP frames
        (hf.weaken fun x y hy => ?_) c heap hh
      have step := Par.again (n := T.pis) (h2.inputs.isArgs.snoc .erased q) (.refl F) (.refl _)
      rw [← h2.inputs.count, takeArgs_snoc h2.inputs.isArgs] at step
      rw [← h2.inputs.count] at hy ⊢
      exact hP.good.2.1 _ _ _ _ hy (Join.one step).symm
    obtain ⟨P', hP', calls⟩ := real_elim ((hi.mono hu).add hQ mem passed) (ht.addLast _ _) hR real (le_trans hu hts)
    rw [shift_cons, shift_zero] at hP'
    cases hP.unique hP'
    refine calls frames (hf.weaken fun x y hy => ?_) c heap false hh
    exact hP.good.2.1 _ _ _ _ hy (Join.one (.fix hi.inputs.isArgs (.refl _) (.refl _))).symm

/-- **A function that calls itself is right for its type.** -/
theorem fix_real {RT : CallMeaning} (hRT : Calls (T.subst σ) RT) :
    RT.real s (fun as => app (fix T.pis F) as) (Meaning.callOf (.fix T.pis f)) := by
  refine real_intro ht hRT fun t hts as vs τ B hi P hP frames hf c heap checked hh => ?_
  show OutSafe t.steps (if vs.length = T.pis then _ else _)
  rw [ite_eq_left hi.length]
  exact fix_round ht fits hm hR hF hg real _ t rfl hts _ _ _ _ hi P hP frames hf c heap hh
end

end Typekernel
