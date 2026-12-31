import Typekernel.Live.RunData
import Typekernel.Live.RecursionRuns

/-!
# Running programs with typed equality: accepted programs never misuse a value

`works` shows for each rule that running the erased term does not go wrong, and that the pending work gets only values which stand for a term of the right
type. `sound` supplies what the rules rely on: a proof that the test of an `if` succeeded is never a lie.
-/

namespace Typekernel.Core.Live

set_option linter.unusedSectionVars false

variable [Decls]

open Term Stage
open Typekernel.Interp (IsTele)


/-! ## Calls -/

/-- A call of `f` in which the arguments `done` are evaluated already. -/
def callFrom (checked : Bool) (f : Value) (done : List Value) : Comp :=
  fun vs s frames => ∀ c heap, s.Fine heap → OutSafe s.steps (State.call ⟨c, frames, heap⟩ checked f (done ++ vs))

/-- Untyped code may call a value of type `Any` at each type that has only `Any`. -/
theorem AnyTele.calls {T : Term} (h : AnyTele T) (σ : Nat → Term) : T.subst σ = T ∧ FunType .prog T ∧ ∃ R, Calls T R ∧
    ∀ s k c, (∀ t, t ≤ s → ∀ vs : List Value, (∀ x ∈ vs, AnyArg t x) → ∀ frames, Accepts t frames IsAny → c vs t frames) →
      R.real s k c := by
  induction h generalizing σ with
  | ret =>
    refine ⟨rfl, .ret _ _, _, ⟨0, .retProg (.base .any)⟩, fun s k c h t ht frames hf => ?_⟩
    refine h t ht [] (fun x hx => by cases hx) frames (hf.weaken fun u v ⟨a, hv⟩ => ?_)
    obtain ⟨w, s, h1, h2, _⟩ := hv.agrees
    exact ⟨a, ⟨w, s, h1, h2⟩, hv⟩
  | @pi T _ ih =>
    have closed (a : Term) : T.inst a = T := (ih _).1
    obtain ⟨_, prog, R, hR, real⟩ := ih σ
    refine ⟨congrArg (Term.pi .many (base .any)) (ih _).1, .pi prog, .pi .many (baseMeaning .any) fun _ R' => R' = R, ?_, ?_⟩
    · obtain ⟨l, hR⟩ := hR
      exact ⟨l, .pi (.base .any) (fun _ _ => ⟨R, rfl⟩) fun a R' _ h => by rw [closed, h]; exact hR⟩
    · rintro s k c h a R' ha rfl t ht v hv
      refine real t _ _ fun u hu vs hvs frames hf => h u (le_trans hu ht) (v :: vs) (fun x hx => ?_) frames hf
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨a, ha, (hv.later (by decide)).mono (AnyReal.lasting a x) hu⟩
      · exact hvs x hx

theorem any_calls {T : Term} (h : AnyTele T) (σ : Nat → Term) : ∃ R0, Core.Calls (T.subst σ) R0 := by
  induction h generalizing σ with
  | ret => exact ⟨_, 0, .retProg (.base .any)⟩
  | @pi T ht ih =>
    obtain ⟨R, l, hR⟩ := ih σ
    refine ⟨_, l, .pi (F := fun _ R' => R' = R) (.base .any) (fun _ _ => ⟨R, rfl⟩) (fun _ _ _ _ h => h) fun a R' _ h => ?_⟩
    rw [subst_cons, (AnyTele.calls ht _).1, h, ← (AnyTele.calls ht σ).1]
    exact hR

theorem hasBase_real {b : Base} {s : Stage} {a : Term} {v : Value} (h : AnyReal s a v) (hb : State.hasBase b v = true) :
    baseMeaning b a ∧ (baseMeaning b).real s a v := by
  by_cases any : b = .any
  · subst any; exact ⟨h.canon, h⟩
  cases v with
  | lit l =>
    have hl := steps_of_agrees h.agrees
    have holds : b.holds l = true := by cases b <;> first | exact absurd rfl any | exact hb
    have mem := (baseMem_iff any).mpr ⟨l, holds, hl⟩
    exact ⟨mem, baseReal_lit any mem hl⟩
  | _ => cases b <;> first | exact absurd rfl any | cases hb

/-! ## What each judgment promises about runs -/

def Works : Judg → Prop
  | .term p Γ t A ε U => p = .runtime → ∀ s, s.Genuine → ∀ σ ρ, Fits Γ σ → Env s Γ σ ρ U → ∀ P, Means (A.subst σ) P →
      Runs s ρ t.erase (Out ε P (t.subst σ))
  | .lams p Γ t T U => p = .runtime →
      (∃ b k, T.ending = some (b, k) ∧ t.erase.codeArity = some k) ∧ (∀ (s : State) ρ, s.eval ρ t.erase = s.give (.closure ρ t.erase)) ∧
      ∀ s, s.Genuine → ∀ σ ρ, Fits Γ σ → SameCalls (T.subst σ) → Env s Γ σ ρ U → ∀ R, Calls (T.subst σ) R →
        R.real s (fun as => app (t.subst σ) as) (entered ρ t.erase)
  -- `R0` says that the term of the function belongs to its type.
  | .args p Γ as T B ε U => p = .runtime → ∀ s, s.Genuine → ∀ σ ρ, Fits Γ σ → Env s Γ σ ρ U →
      ∀ R, Calls (T.subst σ) R → ∀ R0, Core.Calls (T.subst σ) R0 → ∀ k, R0 k k → ∀ checked f done, R.real s k (callFrom checked f done) →
      ∀ P, Means (B.subst σ) P → ∀ u, u ≤ s → ∀ frames c heap, u.Fine heap → Accepts u frames (Out ε P (k (as.subst σ))) →
        OutSafe u.steps (State.nextArgument ⟨c, frames, heap⟩ checked ρ f done as.erase)
  | .cases p Γ d ps w c cs arms B ε U => p = .runtime → ∀ (i : Nat) (C : Ctor), cs[i]? = some C →
      ∃ T arm, ps.applyType C.ty = some T ∧ arms.nthCase i = some arm ∧ arms.erase.nthCase i = some arm.erase ∧
        ∀ s, s.Genuine → ∀ σ ρ, Fits Γ σ → Env s Γ σ ρ U →
          ∃ R, Calls ((armType ε T w B (app (atom (.ctor d (c + i) C.cells)) ps)).subst σ) R ∧ R.real s (fun as => app (arm.subst σ) as) (entered ρ arm.erase) ∧
            (ε = .total → ∃ R0, Core.Calls ((armType ε T w B (app (atom (.ctor d (c + i) C.cells)) ps)).subst σ) R0 ∧
              R0 (fun as => app (arm.subst σ) as) fun as => app (arm.subst σ) as)
  | .arms p Γ hs B U => p = .runtime → ∀ s, s.Genuine → ∀ σ ρ, Fits Γ σ → Env s Γ σ ρ U → ∀ P, Means (B.subst σ) P → ∀ body done,
      (∀ arm ∈ done, ArmOk s ρ (B.subst σ) P arm) → Same (B.subst σ) (B.subst σ) → Runs s ρ body P.Prog → ∀ u, u ≤ s → ∀ frames c heap, u.Fine heap →
        Accepts u frames P.Prog → OutSafe u.steps (State.startHandler ⟨c, frames, heap⟩ ρ body done hs.erase)
  | _ => True

/-- One more argument for a function that belongs to its type. -/
theorem next_member {π : Count} {A T a : Term} {R0 : CallRel} {k : Term → Term} {P : Meaning} (hR : Core.Calls (pi π A T) R0) (hk : R0 k k) (hP : Means A P)
    (ha : P a) : ∃ S0, Core.Calls (T.inst a) S0 ∧ S0 (fun as => k (arg π a as)) fun as => k (arg π a as) := by
  obtain ⟨Q, hQ, exist, _, elim⟩ := hR.pi
  have ha := (hP.mem hQ a).mp ha
  obtain ⟨S0, hS⟩ := exist a ha
  exact ⟨S0, hS, elim _ _ hk a a S0 ha hS⟩

theorem test_true {v : Value} (h : State.truthy v = true) (s : State) (ρ : List Value) (A t B u : Term) :
    s.resume v (.test ρ (node .branches (.bind .branch A t) (.bind .branch B u))) = .next { s with control := .eval (.hole :: ρ) t } := by
  simp [State.resume, h]

theorem test_false {v : Value} (h : State.truthy v = false) (s : State) (ρ : List Value) (A t B u : Term) :
    s.resume v (.test ρ (node .branches (.bind .branch A t) (.bind .branch B u))) = .next { s with control := .eval (.hole :: ρ) u } := by
  simp [State.resume, h]

theorem same_type_cons (B a : Term) (σ : Nat → Term) : (B.shift 1).subst (cons a σ) = B.subst σ := by rw [shift_cons, shift_zero]

theorem join_modes {δ ε : Mode} (h : δ.join ε = .total) : δ = .total ∧ ε = .total := by
  cases δ <;> cases ε <;> first | exact ⟨rfl, rfl⟩ | cases h

/-- **Running what a rule accepts does not go wrong.** -/
theorem works {M : Module} (ready : Ready M) {j : Judg} (h : Ok M j) : Works j := by
  have hdata := ready.facts
  have go {p : Place} {Γ : Ctx} {t A : Term} {ε : Mode} {U : Uses} (h : Ok M (.term p Γ t A ε U)) (w : Works (.term p Γ t A ε U)) (hp : p = .runtime)
      (s : Stage) (hg : s.Genuine) (σ : Nat → Term) (ρ : List Value) (f : Fits Γ σ) (r : Env s Γ σ ρ U) :
      ∃ P, Means (A.subst σ) P ∧ Runs s ρ t.erase (Out ε P (t.subst σ)) := by
    obtain ⟨P, hP⟩ := typed hdata h f
    exact ⟨P, hP, w hp s hg σ ρ f r P hP⟩
  have single {Γ : Ctx} {σ : Nat → Term} {π : Count} {A a : Term} {P : Meaning} (f : Fits Γ σ) (hA : Means (A.subst σ) P)
      (same : Same (A.subst σ) (A.subst σ)) (ha : P a) : Fits (⟨π, A, none, false, false⟩ :: Γ) (cons a σ) := f.plain hA same ha
  have known {Γ : Ctx} {σ : Nat → Term} {π : Count} {A t : Term} {P : Meaning} (f : Fits Γ σ) (hA : Means (A.subst σ) P)
      (same : Same (A.subst σ) (A.subst σ)) (ha : P (t.subst σ)) : Fits (⟨π, A, some t, false, false⟩ :: Γ) (cons (t.subst σ) σ) :=
    f.cons hA same (fun _ => ha) (fun _ h => by cases h; exact .refl _) rfl
  have branch {Γ : Ctx} {σ : Nat → Term} {test : Term} {b : Bool} (f : Fits Γ σ) (h : Steps (test.subst σ) (lit (.bool b))) :
      Fits (⟨.erased, eq (base .bool) test (lit (.bool b)), none, false, false⟩ :: Γ) (cons (proof (atom .refl)) σ) := by
    have h0 : Core.Means ((eq (base .bool) test (lit (.bool b))).subst σ) _ := ⟨0, .eq (test.subst σ) (lit (.bool b)) (.base .bool)⟩
    have same := Same.silent h0 h0 (.eq _ _) (.eq _ _)
    obtain ⟨P, hP⟩ := same.shown
    exact single f hP same ((hP.mem h0 _).mpr (flat_iff.mpr (flat_iff.mpr ⟨_, rfl, h, .refl _⟩)))
  -- The value of a new variable that is used.
  have fresh {s : Stage} {Γ : Ctx} {σ : Nat → Term} {ρ : List Value} {U : Uses} {π : Count} {A a : Term} {val : Option Term} {P : Meaning}
      {v : Value} (r : Env s Γ σ ρ U.outside) (hA : Means (A.subst σ) P) (allowed : π.allows (U 0) = true)
      (hv : π ≠ .erased → s.Later fun u => P.real u a v) : Env s (⟨π, A, val, false, false⟩ :: Γ) (cons a σ) (v :: ρ) U :=
    r.cons fun hu => ⟨fun h => (by cases h), fun _ P' hP' => by cases hA.unique hP'; exact hv (allows_used allowed hu)⟩
  have assigned {s : Stage} {Γ : Ctx} {σ : Nat → Term} {ρ : List Value} {U : Uses} {A a : Term} {address : Nat}
      (r : Env s Γ σ ρ U.outside) (hw : s.world[address]? = some (.cell (A.subst σ))) :
      Env s (⟨.many, A, none, true, false⟩ :: Γ) (cons a σ) (.cell address :: ρ) U :=
    r.cons fun _ => ⟨fun _ => ⟨address, rfl, hw⟩, fun h => (by cases h)⟩
  have unknown {Γ : Ctx} {σ : Nat → Term} {A : Term} {P : Meaning} (f : Fits Γ σ) (hA : Means (A.subst σ) P) (same : Same (A.subst σ) (A.subst σ)) :
      Fits (⟨.many, A, none, true, false⟩ :: Γ) (cons hole σ) := f.cons hA same (fun h => (by cases h)) (fun _ h => by cases h) rfl
  -- A variable that is not used, such as the proof in a branch.
  have hidden {s : Stage} {Γ : Ctx} {σ : Nat → Term} {ρ : List Value} {U : Uses} {e : Entry} {a : Term} {v : Value}
      (r : Env s Γ σ ρ U.outside) (hU : U 0 = .erased) : Env s (e :: Γ) (cons a σ) (v :: ρ) U := r.cons fun hu => absurd hU hu
  -- Total terms belong to the meaning of their type.
  have member {p : Place} {Γ : Ctx} {t A : Term} {ε : Mode} {U : Uses} {σ : Nat → Term} {P : Meaning} (h : Ok M (.term p Γ t A ε U))
      (f : Fits Γ σ) (hP : Means (A.subst σ) P) (hε : ε = .total) : P (t.subst σ) := by subst hε; exact member hdata h f hP
  have self {p : Place} {Γ : Ctx} {A : Term} {s : Level} {U : Uses} {σ : Nat → Term} (h : Ok M (.term p Γ A (sort s) .total U)) (f : Fits Γ σ) :
      Same (A.subst σ) (A.subst σ) := same_sort hdata h f
  induction h with
  | @var p Γ i e hi hl =>
    intro hp s hg σ ρ f r P hP
    subst hp
    obtain ⟨e', v, hi', hv, _, real⟩ := r i (by simp [Place.use, Uses.one])
    rw [hi] at hi'
    cases hi'
    have real := real hl P hP
    refine .first hg fun u hu hs frames heap hh hf => ?_
    have agrees := hP.agrees (real u.steps hs)
    have : State.step ⟨.eval ρ (var i), frames, heap⟩ = State.give ⟨.eval ρ (var i), frames, heap⟩ v := by
      simp only [State.step, State.eval, hv]
      cases v with
      | hole => exact absurd rfl agrees.not_hole
      | cell a => exact absurd rfl (agrees.not_cell a)
      | _ => rfl
    show OutSafe _ (State.step ⟨.eval ρ (var i), frames, heap⟩)
    rw [this]
    exact outSafe_next.mpr (hf.value hh (real.mono (hP.lasting _ _) hu))
  | @late p Γ i e hi hl =>
    -- The address may be without a value still, which is an ordinary error.
    intro hp
    subst hp
    refine fun s hg σ ρ f r P hP => ?_
    obtain ⟨e', v, hi', hv, late, _⟩ := r i (by simp [Place.use, Uses.one])
    rw [hi] at hi'
    cases hi'
    obtain ⟨address, rfl, hw⟩ := late hl
    refine .first hg fun u hu hs frames heap hh hf => ?_
    obtain ⟨x, hx, content⟩ := (hg.mono hu).read hh (lookup hu hw)
    show OutSafe _ (State.step ⟨.eval ρ (var i), frames, heap⟩)
    by_cases hole : x = .hole
    · subst hole
      have : State.step ⟨.eval ρ (var i), frames, heap⟩ =
          State.fail ⟨.eval ρ (var i), frames, heap⟩ "variable used before its definition" := by
        simp only [State.step, State.eval, hv, hx]
      rw [this]
      exact hf.fail hh _ _
    · have : State.step ⟨.eval ρ (var i), frames, heap⟩ = State.give ⟨.eval ρ (var i), frames, heap⟩ x := by
        simp only [State.step, State.eval, hv, hx]
      rw [this]
      exact outSafe_next.mpr (hf.value hh ((content.resolve_left hole).prog hP))
  | @prim _ _ g =>
    intro _ s hg σ ρ _ _ P hP
    rw [prim_subst] at hP
    obtain ⟨_, R, _, hR, rfl⟩ := hP.function_inv (prim_ending g)
    exact .value hg (v := .prim g) (fun _ => rfl) fun u hu _ => ⟨⟨_, _, .refl _, rfl, rfl⟩, rfl, prim_real g hR (hg.mono hu)⟩
  | @lit _ _ l =>
    intro _ s hg σ ρ _ _ P hP
    rw [show l.ty.subst σ = l.ty by cases l <;> rfl] at hP
    exact .value hg (v := .lit l) (fun _ => rfl) fun u _ _ => lit_real hP u
  | sort | base | falsum | data | boxOf | nullable | such | passes | equalOfTest | testOfEqual | partType | partField | partRead | partNullable | partTrans | effect | resumption | eqType | refl | proof | tele => intro hp; cases hp
  | lam hT ht _ iht =>
    intro hp s hg σ ρ f r P hP
    obtain ⟨⟨b, k, hb, hk⟩, value, real⟩ := iht hp
    obtain ⟨_, R, _, hR, rfl⟩ := hP.function_inv (ending_subst hb)
    refine .value hg (value · ρ) fun u hu _ => ⟨⟨_, _, .refl _, (sound hdata ht σ σ f.suits.fits).1, rfl⟩, hk, ?_⟩
    exact hR.weaken (real u (hg.mono hu) σ ρ f ((sound hdata hT).2 σ σ f.suits.fits).calls (r.mono hu) R hR) fun _ _ _ _ => entered_call
  | @lamsBody p Γ δ ε t B U ht fits ih =>
    intro hp
    refine ⟨⟨_, _, rfl, rfl⟩, fun _ _ => rfl, fun s hg σ ρ f _ r R hR => ?_⟩
    obtain ⟨P, hP, run⟩ := go ht ih hp s hg σ ρ f r
    have mem := member ht f hP
    cases ε with
    | prog =>
      obtain ⟨P', hP', rfl⟩ := Calls.retProg hR
      cases hP.unique hP'
      exact fun u hu frames hf => ⟨_, _, rfl, fun heap hh => run u hu frames heap hh (hf.weaken fun _ _ hv => hv.prog mem)⟩
    | total =>
      cases δ with
      | prog => cases fits
      | total =>
        obtain ⟨P', hP', rfl⟩ := Calls.retTotal hR
        cases hP.unique hP'
        refine fun u hu frames hf => ⟨_, _, rfl, fun heap hh => run u hu frames heap hh (hf.weaken fun _ _ hv => ?_)⟩
        exact hP.good.2.1 _ _ _ _ hv (Join.one (.body (.refl _))).symm
  | lamsProof ht ih =>
    intro hp
    refine ⟨⟨_, _, rfl, rfl⟩, fun _ _ => rfl, fun s hg σ ρ f _ r R hR => ?_⟩
    obtain ⟨P, hP, run⟩ := go ht ih hp s hg σ ρ f r
    obtain ⟨P', hP', rfl⟩ := Calls.all hR
    cases hP.unique hP'
    refine fun u hu frames hf => ⟨_, _, rfl, fun heap hh => run u hu frames heap hh (hf.weaken fun _ _ hv => ?_)⟩
    exact hP.good.2.1 _ _ _ _ hv (Join.one (.body (.refl _))).symm
  | @lamsLam p Γ π A t T U _ allowed ih =>
    intro hp
    obtain ⟨⟨b, k, hb, hk⟩, _, real⟩ := ih hp
    refine ⟨⟨b, k + 1, ending_pi hb, ?_⟩, fun _ _ => rfl, fun s hg σ ρ f same r R hR => ?_⟩
    · show (t.erase.codeArity).map (· + 1) = _
      rw [hk]
      rfl
    refine Calls.pi_intro_real hR fun P hP a ha R' hR' t ht v hv => ?_
    obtain ⟨sameA, sameT⟩ := SameCalls.pi (A := A.subst σ) (T := T.subst (liftSubst σ)) same
    have sameT := sameT P a hP ha
    rw [subst_cons] at hR' sameT
    have inner := real t (hg.mono ht) _ _ (single f hP sameA ha) sameT (fresh (r.mono ht) hP allowed fun hπ => hv.later hπ) R' hR'
    refine hR'.weaken (hR'.real_join inner fun as => ?_) fun vs u frames _ h => h
    rw [← subst_cons]
    exact (Join.one (.param (.refl _) (.refl _) (.refl _))).symm
  | @app p Γ f as T B δ ε U V hf has hr ihf ihas _ =>
    intro hp s hg σ ρ fit r P hP
    subst hp
    obtain ⟨PF, hPF, run⟩ := go hf ihf rfl s hg σ ρ fit r.left
    have args := sound hdata has
    have tele := isTele_subst args.1 σ
    obtain ⟨R, hR, real⟩ := hPF.head tele
    obtain ⟨PF0, hPF0⟩ := hPF.known
    obtain ⟨_, R0, hR0, e⟩ := Core.Means.head hPF0 tele
    have mem (g : Term) (hg : PF g) : R0 (fun as => app g as) fun as => app g as := by
      have := (hPF.mem hPF0 g).mp hg
      rw [e] at this
      exact (flat_iff.mp this).2
    refine push_run hg (frame := .callee false ρ as.erase) (fun _ _ => rfl) (fun _ => rfl) run fun u hu _ frames hframes v heap c hh hv => ?_
    obtain ⟨g, hg', hv, same⟩ := hv.elim (member hf fit hPF)
    have call := hR.weaken (c' := callFrom false v []) (real _ g v hv) fun vs t frames _ h c heap => h c heap false
    refine ihas rfl u (hg.mono hu) σ ρ fit (r.right.mono hu) R hR R0 hR0 _ (mem g hg') false v [] call P hP u (le_refl u) frames c heap hh
      (hframes.weaken fun j x hx => ?_)
    cases h : δ.join ε with
    | total =>
      obtain ⟨rfl, rfl⟩ := join_modes h
      rw [same rfl] at hx
      exact hx
    | prog =>
      refine hx.prog fun hε => ?_
      obtain ⟨P', hP', h⟩ := args.2 hε σ σ fit.suits.fits R0 hR0 _ _ (mem g hg')
      exact (hP.mem hP' _).mpr h
  | @argsDone p Γ ε B =>
    intro _ s hg σ ρ f _ R hR _ _ k _ checked g done real P hP u hu frames c heap hh hf
    show OutSafe u.steps (State.call _ checked g done)
    rw [← List.append_nil done]
    cases ε with
    | total =>
      obtain ⟨P', hP', rfl⟩ := Calls.retTotal hR
      cases hP.unique hP'
      exact real u hu frames hf c heap hh
    | prog =>
      obtain ⟨P', hP', rfl⟩ := Calls.retProg hR
      cases hP.unique hP'
      exact real u hu frames hf c heap hh
  | argsProof =>
    intro _ s hg σ ρ f _ R hR _ _ k _ checked g done real P hP u hu frames c heap hh hf
    show OutSafe u.steps (State.call _ checked g done)
    rw [← List.append_nil done]
    obtain ⟨P', hP', rfl⟩ := Calls.all hR
    cases hP.unique hP'
    exact real u hu frames hf c heap hh
  | @argsErased p Γ a as A T B ε V ha _ _ ih =>
    intro hp s hg σ ρ f r R hR R0 hR0 k hk checked g done real P hP u hu frames c heap hh hf
    obtain ⟨PA, hPA⟩ := typed hdata ha f
    have ha := member ha f hPA rfl
    obtain ⟨R', hR', hr⟩ := Calls.pi_elim hR hPA ha
    obtain ⟨S0, hS0, hk'⟩ := next_member hR0 hk hPA ha
    rw [← inst_subst] at hR' hS0
    refine ih hp s hg σ ρ f r R' hR' S0 hS0 _ hk' checked g (done ++ [.hole]) ?_ P hP u hu frames c heap hh hf
    refine hR'.weaken (hr s k _ real s (le_refl s) .hole (.inl ⟨rfl, rfl⟩)) fun vs t frames _ h c heap hh => ?_
    have := h c heap hh
    simpa using this
  | @argsTotal p Γ π a as A T B ε U V hπ ha _ iha ih =>
    intro hp s hg σ ρ f r R hR R0 hR0 k hk checked g done real P hP u hu frames c heap hh hf
    subst hp
    rw [erase_arg hπ] at ⊢
    have next : State.nextArgument ⟨c, frames, heap⟩ checked ρ g done (arg π a.erase as.erase) =
        .next ⟨.eval ρ a.erase, .argument checked ρ g done as.erase :: frames, heap⟩ := by
      cases π <;> first | exact absurd rfl hπ | rfl
    rw [next]
    obtain ⟨PA, hPA, run⟩ := go ha iha rfl s hg σ ρ f (r.left.inside hπ)
    have ha := member ha f hPA rfl
    obtain ⟨R', hR', hr⟩ := Calls.pi_elim hR hPA ha
    obtain ⟨S0, hS0, hk'⟩ := next_member hR0 hk hPA ha
    rw [← inst_subst] at hR' hS0
    refine outSafe_next.mpr (run u hu _ heap hh (hf.push (hg.mono hu) (fun _ => rfl) fun w hw _ frames hf v heap c hh hv => ?_))
    have hws := le_trans hw hu
    refine ih rfl w (hg.mono hws) σ ρ f (r.right.mono hws) R' hR' S0 hS0 _ hk' checked g (done ++ [v]) ?_ P hP w (le_refl w) frames c
      heap hh hf
    refine hR'.weaken (hr s k _ real w hws v (.inr ⟨hπ, (hPA.lasting _ v).later hv⟩)) fun vs t frames _ h c heap hh => ?_
    have := h c heap hh
    simpa using this
  | @argsProg p Γ π a as A T B ε U V hπ ha has iha ih =>
    intro hp s hg σ ρ f r R hR R0 hR0 k hk checked g done real P hP u hu frames c heap hh hf
    subst hp
    rw [erase_arg hπ] at ⊢
    have next : State.nextArgument ⟨c, frames, heap⟩ checked ρ g done (arg π a.erase as.erase) =
        .next ⟨.eval ρ a.erase, .argument checked ρ g done as.erase :: frames, heap⟩ := by
      cases π <;> first | exact absurd rfl hπ | rfl
    rw [next]
    obtain ⟨PA, hPA, run⟩ := go ha iha rfl s hg σ ρ f (r.left.inside hπ)
    refine outSafe_next.mpr (run u hu _ heap hh (hf.push (hg.mono hu) (fun _ => rfl) fun w hw _ frames hf v heap c hh hv => ?_))
    obtain ⟨b, hb, hv⟩ := hv
    obtain ⟨R', hR', hr⟩ := Calls.pi_elim hR hPA hb
    obtain ⟨S0, hS0, hk'⟩ := next_member hR0 hk hPA hb
    rw [subst_cons, same_type_cons] at hR' hS0
    have hws := le_trans hw hu
    refine ih rfl w (hg.mono hws) σ ρ f (r.right.mono hws) R' hR' S0 hS0 _ hk' checked g (done ++ [v]) ?_ P hP w (le_refl w) frames c
      heap hh (hf.weaken fun j x hx => hx.prog fun hε => ?_)
    · refine hR'.weaken (hr s k _ real w hws v (.inr ⟨hπ, (hPA.lasting _ v).later hv⟩)) fun vs t frames _ h c heap hh => ?_
      have := h c heap hh
      simpa using this
    · obtain ⟨P', hP', h⟩ := (sound hdata has).2 hε σ σ f.suits.fits S0 hS0 _ _ hk'
      exact (hP.mem hP' _).mpr h
  | @letErased p Γ A t u B s ε V hA ht _ hV _ _ ih =>
    intro hp s hg σ ρ f r P hP
    obtain ⟨PA, hPA⟩ := typed hdata ht f
    rw [inst_cons] at hP
    have run := ih hp s hg _ (.hole :: ρ) (known f hPA (self hA f) (member ht f hPA rfl)) (hidden r hV) P hP
    refine .first hg fun u hu _ frames heap hh hf => ?_
    refine outSafe_next.mpr (run u hu frames heap hh (hf.weaken fun _ _ hv => hv.join hP ?_))
    rw [← subst_cons]
    exact (Join.one (.letIn (.refl _) (.refl _))).symm
  | @letTotal p Γ π A t u B l ε U V hπ hA ht _ allowed _ iht ih =>
    intro hp
    subst hp
    rw [erase_letIn hπ, erase_letVar] at ⊢
    refine fun s hg σ ρ f r P hP => ?_
    obtain ⟨PA, hPA, run⟩ := go ht iht rfl s hg σ ρ f (r.left.inside hπ)
    have ht := member ht f hPA rfl
    rw [inst_cons] at hP
    refine push_run hg (frame := .letIn false ρ u.erase) (fun _ _ => by cases π <;> first | exact absurd rfl hπ | rfl) (fun _ => rfl) run
      fun w hle _ frames hf v heap c hh hv => ?_
    have env := fresh (val := some t) (r.right.mono hle) hPA allowed fun _ => (hPA.lasting _ v).later hv
    refine outSafe_next.mpr (ih rfl w (hg.mono hle) _ (v :: ρ) (known f hPA (self hA f) ht) env P hP w (le_refl w) frames heap hh
      (hf.weaken fun _ _ hv => hv.join hP ?_))
    rw [← subst_cons]
    exact (Join.one (.letIn (.refl _) (.refl _))).symm
  | @letProg p Γ π A t u B l ε U V hπ hA ht hbody allowed hr _ iht ih _ =>
    intro hp
    subst hp
    rw [erase_letIn hπ, erase_letVar] at ⊢
    refine fun s hg σ ρ f r P hP => ?_
    obtain ⟨PA, hPA, run⟩ := go ht iht rfl s hg σ ρ f (r.left.inside hπ)
    refine push_run hg (frame := .letIn false ρ u.erase) (fun _ _ => by cases π <;> first | exact absurd rfl hπ | rfl) (fun _ => rfl) run
      fun w hle _ frames hf v heap c hh ⟨a, ha, hv⟩ => ?_
    have env := fresh (val := none) (r.right.mono hle) hPA allowed fun _ => (hPA.lasting _ v).later hv
    rw [← same_type_cons B a σ] at hP
    exact outSafe_next.mpr (ih rfl w (hg.mono hle) _ (v :: ρ) (single f hPA (self hA f) ha) env P hP w (le_refl w) frames heap hh
      (hf.weaken fun _ _ hv => hv.prog (member hbody (single f hPA (self hA f) ha) hP)))
  | @letAssigned p Γ A t u B l δ ε U V hA ht hbody hr _ iht ih _ =>
    intro hp
    subst hp
    refine fun s hg σ ρ f r P hP => ?_
    obtain ⟨PA, hPA, run⟩ := go ht iht rfl s hg σ ρ f (r.left.inside (by decide))
    refine push_run hg (frame := .letIn true ρ u.erase) (fun _ _ => rfl) (fun _ => rfl) run fun w hw _ frames hf v heap c hh hv => ?_
    -- The new address holds the value.
    have hgw := hg.mono hw
    let slot : Slot := .cell (A.subst σ)
    have hle := w.grow_le slot
    have fine := hgw.add hh (slot := slot) (.inr (hPA.holds (hv.prog (member ht f hPA))))
    have env := assigned (a := hole) (r.right.mono (le_trans hle hw)) (hgw.new hh slot)
    have f' := unknown f hPA (self hA f)
    rw [← same_type_cons B hole σ] at hP
    exact outSafe_next.mpr (ih rfl _ (hgw.mono hle) _ _ f' env P hP _ (le_refl _) frames _ fine
      ((hf.mono hle).weaken fun _ _ hv => hv.prog (member hbody f' hP)))
  | @letRec p Γ A t u B l δ ε U V hA ht hbody hr _ iht ih _ =>
    intro hp
    subst hp
    refine fun s hg σ ρ f r P hP => ?_
    obtain ⟨PA, hPA⟩ := (self hA f).shown
    refine .first hg fun w hw _ frames heap hh hf => ?_
    -- The address is there before the value, since the value can mention it.
    have hgw := hg.mono hw
    let slot : Slot := .cell (A.subst σ)
    have hle := w.grow_le slot
    have fine := hgw.add hh (slot := slot) (v := .hole) (.inl rfl)
    have new := hgw.new hh slot
    have r := r.mono (le_trans hle hw)
    have f' := unknown f hPA (self hA f)
    have hPA' := hPA
    rw [← same_type_cons A hole σ] at hPA'
    rw [← same_type_cons B hole σ] at hP
    have hgn := hgw.mono hle
    have envt := assigned (a := hole) (U := U) (r.left.inside (by decide)) new
    have envu := assigned (a := hole) (U := V) r.right new
    have run := iht rfl _ hgn _ _ f' envt PA hPA'
    refine outSafe_next.mpr (run _ (le_refl _) (.recIn heap.length (.cell heap.length :: ρ) u.erase :: frames) _ fine
      ((hf.mono hle).push hgn (fun _ => rfl) fun x hx _ frames hf v heap' c hh' hv => ?_))
    have fine' := (hgn.mono hx).write hh' (lookup hx new) (.inr (hPA.holds (hv.prog (member ht f' hPA'))))
    show OutSafe _ (State.put ⟨c, frames, heap'⟩ heap.length v (.eval (.cell heap.length :: ρ) u.erase))
    rw [(hgn.mono hx).put hh' (lookup hx new)]
    exact outSafe_next.mpr (ih rfl x (hgn.mono hx) _ _ f' (envu.mono hx) P hP x (le_refl x) frames _ fine'
      (hf.weaken fun _ _ hv => hv.prog (member hbody f' hP)))
  | @declare p Γ A u B l ε V hA hbody hr _ ih _ =>
    intro hp
    subst hp
    refine fun s hg σ ρ f r P hP => ?_
    obtain ⟨PA, hPA⟩ := (self hA f).shown
    refine .first hg fun w hw _ frames heap hh hf => ?_
    have hgw := hg.mono hw
    let slot : Slot := .cell (A.subst σ)
    have hle := w.grow_le slot
    have fine := hgw.add hh (slot := slot) (v := .hole) (.inl rfl)
    have env := assigned (a := hole) (r.mono (le_trans hle hw)) (hgw.new hh slot)
    have f' := unknown f hPA (self hA f)
    rw [← same_type_cons B hole σ] at hP
    exact outSafe_next.mpr (ih rfl _ (hgw.mono hle) _ _ f' env P hP _ (le_refl _) frames _ fine
      ((hf.mono hle).weaken fun _ _ hv => hv.prog (member hbody f' hP)))
  | @assign p Γ i a δ U e hi hl ha iha =>
    intro hp
    subst hp
    refine fun s hg σ ρ f r P hP => ?_
    obtain ⟨e', v, hi', hv, late, _⟩ := r.left i (by simp [Place.use, Uses.one])
    rw [hi] at hi'
    cases hi'
    obtain ⟨address, rfl, hw⟩ := late hl
    obtain ⟨PA, hPA, run⟩ := go ha iha rfl s hg σ ρ f r.right
    refine push_run hg (frame := .assign address) (fun frames heap => ?_) (fun _ => rfl) run fun w hle _ frames hf v heap c hh hv => ?_
    · show State.step ⟨.eval ρ (node .assign (var i) a.erase), frames, heap⟩ = _
      simp only [State.step, State.eval, hv]
    have fine := (hg.mono hle).write hh (lookup hle hw) (.inr (hPA.holds (hv.prog (member ha f hPA))))
    rw [Means.base_inv (b := .void) hP] at hf
    show OutSafe _ (State.put ⟨c, frames, heap⟩ address v (.value (.lit .void)))
    rw [(hg.mono hle).put hh (lookup hle hw)]
    exact outSafe_next.mpr (hf.value fine fun _ _ => ⟨lit .void, .refl _, .refl _, _, .refl _, rfl⟩)
  | @perform p Γ f a Q R δ ε U V hf ha hr ihf iha _ =>
    intro hp
    subst hp
    refine fun s hg σ ρ fit r P hP => ?_
    obtain ⟨PE, hPE, run⟩ := go hf ihf rfl s hg σ ρ fit r.left
    obtain ⟨PQ, hPQ, runA⟩ := go ha iha rfl s hg σ ρ fit r.right
    refine push_run hg (frame := .performed ρ a.erase) (fun _ _ => rfl) (fun _ => rfl) run fun u hu _ frames hframes v heap c hh hv => ?_
    obtain ⟨e, _, hv⟩ := hv.prog (member hf fit hPE)
    rw [hPE.unique ⟨0, .effect _ _⟩] at hv
    obtain ⟨n, Q', R', _, rfl, hslot, sameE⟩ := hv
    obtain ⟨jQ, jR⟩ := sameE.of_effect
    refine outSafe_next.mpr (runA u hu (.request (.effect n) :: frames) heap hh
      (hframes.push (hg.mono hu) (fun _ => rfl) fun w hw _ frames hframes v heap c hh hv => ?_))
    obtain ⟨b, hb, hv⟩ := hv.prog (member ha fit hPQ)
    -- The type of the answer does not mention the request.
    have plain : Join (answerTo ((constant Q R).subst σ) b) (R.subst σ) := by
      have e : ((R.shift 1).subst (liftSubst σ)).inst b = R.subst σ := by rw [subst_cons, same_type_cons]
      refine (Join.one (.param (.refl _) (.refl _) (.refl _))).trans ((Join.one (.body (.refl _))).trans ?_)
      show Join (((R.shift 1).subst (liftSubst σ)).inst b) _
      rw [e]
      exact .refl _
    exact hframes.performs (hg.mono (le_trans hw hu)) hh c (lookup hw hslot) ⟨PQ, hPQ.same jQ, hb, (hPQ.lasting b _).later hv⟩
      ((hP.join plain.symm).same (jR _ b b hPQ.known.choose_spec ((hPQ.mem hPQ.known.choose_spec b).mp hb))) fun _ _ h => h
  | @performFor p Γ f a Q F δ U V hf ha hr ihf iha _ =>
    intro hp
    subst hp
    refine fun s hg σ ρ fit r P hP => ?_
    obtain ⟨PE, hPE, run⟩ := go hf ihf rfl s hg σ ρ fit r.left
    obtain ⟨PQ, hPQ, runA⟩ := go ha iha rfl s hg σ ρ fit r.right
    refine push_run hg (frame := .performed ρ a.erase) (fun _ _ => rfl) (fun _ => rfl) run fun u hu _ frames hframes v heap c hh hv => ?_
    obtain ⟨e, _, hv⟩ := hv.prog (member hf fit hPE)
    rw [hPE.unique ⟨0, .effect _ _⟩] at hv
    obtain ⟨n, Q', R', _, rfl, hslot, sameE⟩ := hv
    obtain ⟨jQ, jR⟩ := sameE.of_effect
    refine outSafe_next.mpr (runA u hu (.request (.effect n) :: frames) heap hh
      (hframes.push (hg.mono hu) (fun _ => rfl) fun w hw _ frames hframes v heap c hh hv => ?_))
    have hv : PQ.real w (a.subst σ) v := hv
    have hP : Means (answerTo (F.subst σ) (a.subst σ)) P := hP
    exact hframes.performs (hg.mono (le_trans hw hu)) hh c (lookup hw hslot) ⟨PQ, hPQ.same jQ, member ha fit hPQ rfl, (hPQ.lasting _ _).later hv⟩
      (hP.same (jR _ _ _ hPQ.known.choose_spec ((hPQ.mem hPQ.known.choose_spec _).mp (member ha fit hPQ rfl)))) fun _ _ h => h
  | @handle p Γ t hs B ε U V ht harms hr iht iharms _ =>
    intro hp
    subst hp
    refine fun s hg σ ρ fit r P hP => ?_
    have r := r.inside (by decide)
    have run := iht rfl s hg σ ρ fit r.left P hP
    refine .first hg fun u hu _ frames heap hh hframes => ?_
    exact iharms rfl s hg σ ρ fit r.right P hP t.erase [] (fun _ h => by cases h) (same_type hdata ht fit) (run.weaken fun _ _ hv => hv.prog (member ht fit hP)) u hu frames
      _ heap hh hframes
  | armsDone =>
    intro _ s hg σ ρ _ _ P hP body done ok _ run u hu frames c heap hh hframes
    exact outSafe_next.mpr (run u hu _ heap hh (hframes.handler hP (hg.mono hu) fun arm ha => (ok arm ha).mono hu))
  | @armsArm p Γ π f Q F S K t rest l ε U V W B hf hS hK hKt ht allowed _ ihf _ iht ihrest =>
    intro hp s hg σ ρ fit r P hP work done ok sameB run u hu frames c heap hh hframes
    subst hp hK
    obtain ⟨PE, hPE, runE⟩ := go hf ihf rfl s hg σ ρ fit r.left.left
    refine outSafe_next.mpr (runE u hu (.arms ρ t.erase rest.erase work done :: frames) heap hh
      (hframes.push (hg.mono hu) (fun _ => rfl) fun w hw _ frames hframes v heap c hh hv => ?_))
    have hws := le_trans hw hu
    obtain ⟨e, _, hv⟩ := hv.prog (member hf fit hPE)
    rw [hPE.unique ⟨0, .effect _ _⟩] at hv
    obtain ⟨n, Q', R', _, rfl, hslot, sameE⟩ := hv
    obtain ⟨jQ, jR⟩ := sameE.of_effect
    refine ihrest rfl w (hg.mono hws) σ ρ fit (r.right.mono hws) P hP work (done ++ [(n, t.erase)]) (fun arm ha => ?_)
      sameB (fun x hx => run x (le_trans hx hws)) w (le_refl w) frames c heap hh hframes
    rcases List.mem_append.mp ha with ha | ha
    · exact (ok arm ha).mono hws
    cases List.mem_singleton.mp ha
    refine ⟨Q', R', hslot, fun x hx q v inner used hreq hused continues => ?_⟩
    obtain ⟨PQ, hPQ, hq, later⟩ := hreq
    have hPQ : Means (Q.subst σ) PQ := hPQ.same jQ.symm
    have fit1 := single (π := .many) fit hPQ jQ.left hq
    obtain ⟨Q0, hQ0⟩ := hPQ.known
    -- The continuation as a value of the type `K`.
    have sameK := self hKt fit1
    obtain ⟨PK, hPK⟩ := sameK.shown
    have form : (resumption S (B.shift 1)).subst (cons q σ) = resumption (S.subst (cons q σ)) (B.subst σ) := by
      show resumption _ ((B.shift 1).subst (cons q σ)) = _
      rw [same_type_cons]
    have same : PK = .resumption (S.subst (cons q σ)) (B.subst σ) := (form ▸ hPK).unique ⟨0, .resumption _ _⟩
    subst same
    have answer : Same (S.subst (cons q σ)) (answerTo R' q) := by
      have h : Join _ (answerTo ((F.shift 1).subst (cons q σ)) q) := hS.join fit1.fills
      rw [same_type_cons] at h
      exact (jR Q0 q q hQ0 ((hPQ.mem hQ0 q).mp hq)).join h.symm (.refl _)
    have memK : (Meaning.resumption (S.subst (cons q σ)) (B.subst σ)) (address used) := ⟨used, .refl _⟩
    have realK : x.Later fun y => (Meaning.resumption (S.subst (cons q σ)) (B.subst σ)).real y (address used) (.resume inner used) :=
      fun j hj => ⟨inner, used, answerTo R' q, B.subst σ, .refl _, rfl, hused, answer, sameB, continues j hj⟩
    have env1 := fresh (U := V.outside) (π := .many) (val := none) (v := v) (r.left.right.mono (le_trans hx hws)) hPQ rfl fun _ => later
    have env2 := fresh (U := V) (π := π) (val := none) (v := .resume inner used) env1 hPK allowed fun _ => realK
    have fit2 := single (π := π) fit1 hPK sameK memK
    have hP' : Means ((B.shift 2).subst (cons (address used) (cons q σ))) P := by rw [shift_cons, shift_cons, shift_zero]; exact hP
    exact (iht rfl x (hg.mono (le_trans hx hws)) _ _ fit2 env2 P hP').weaken fun _ _ hv => hv.prog (member ht fit2 hP')
  | @iteTotal p Γ b _ _ t u B ε U V W hb hP hQ ht hV hel hW hr ihb iht ihu _ =>
    subst hP hQ
    intro hp
    refine fun s hg σ ρ f r P hP => ?_
    obtain ⟨PB, hPB, run⟩ := go hb ihb hp s hg σ ρ f r.left
    refine push_run hg (frame := .test ρ (node .branches (.bind .branch hole t.erase) (.bind .branch hole u.erase))) (fun _ _ => rfl) (fun _ => rfl) run fun w hle _ frames hf v heap c hh hv => ?_
    have hv : PB.real w (b.subst σ) v := hv
    have mem := member hb f hPB rfl
    have agrees := hPB.agrees hv
    rw [Means.base_inv (b := .bool) hPB] at mem
    obtain ⟨x, hx⟩ := mem
    cases lit_of_agrees agrees hx
    have start (branches : Term) := Join.node (g := .ite) ⟨_, hx, .refl _⟩ (.refl branches)
    have r := r.right.mono hle
    cases x with
    | true =>
      rw [test_true rfl]
      rw [← same_type_cons B (proof (atom .refl)) σ] at hP
      refine outSafe_next.mpr (iht hp w (hg.mono hle) _ (.hole :: ρ) (branch f hx) (hidden r.first hV) P hP w (le_refl w) frames heap hh
        (hf.weaken fun _ _ hv => hv.join hP ?_))
      rw [← subst_cons]
      exact ((start _).trans (.one (.iteTrue rfl rfl (.refl _)))).symm
    | false =>
      rw [test_false rfl]
      rw [← same_type_cons B (proof (atom .refl)) σ] at hP
      refine outSafe_next.mpr (ihu hp w (hg.mono hle) _ (.hole :: ρ) (branch f hx) (hidden r.second hW) P hP w (le_refl w) frames heap hh
        (hf.weaken fun _ _ hv => hv.join hP ?_))
      rw [← subst_cons]
      exact ((start _).trans (.one (.iteFalse rfl rfl (.refl _)))).symm
  | @iteTruthy p Γ b A _ _ t u B ε U V W hA hb hP hQ ht hV hel hW hr _ ihb iht ihu _ =>
    subst hP hQ
    intro hp
    refine fun s hg σ ρ f r P hP => ?_
    obtain ⟨PB, hPB, run⟩ := go hb ihb hp s hg σ ρ f r.left
    refine push_run hg (frame := .test ρ (node .branches (.bind .branch hole t.erase) (.bind .branch hole u.erase))) (fun _ _ => rfl) (fun _ => rfl) run fun w hle _ frames hf v heap c hh hv => ?_
    have hv : PB.real w (b.subst σ) v := hv
    obtain ⟨y, z, hy, hz, shape⟩ := hPB.agrees hv
    have result := typedTest_result (f := .truthy) (A := A.subst σ) hy hz rfl
    have start (branches : Term) := Join.node (g := .ite) ⟨_, hy, .refl _⟩ (.refl branches)
    have r := r.right.mono hle
    have same := value_truthy shape
    cases hT : z.truthy with
    | true =>
      rw [hT] at result same
      rw [test_true same]
      rw [← same_type_cons B (proof (atom .refl)) σ] at hP
      refine outSafe_next.mpr (iht hp w (hg.mono hle) _ (.hole :: ρ) (branch f result) (hidden r.first hV) P hP w (le_refl w) frames heap hh
        (hf.weaken fun _ _ hv => hv.join hP ?_))
      rw [← subst_cons]
      exact ((start _).trans (.one (.iteTrue hz hT (.refl _)))).symm
    | false =>
      rw [hT] at result same
      rw [test_false same]
      rw [← same_type_cons B (proof (atom .refl)) σ] at hP
      refine outSafe_next.mpr (ihu hp w (hg.mono hle) _ (.hole :: ρ) (branch f result) (hidden r.second hW) P hP w (le_refl w) frames heap hh
        (hf.weaken fun _ _ hv => hv.join hP ?_))
      rw [← subst_cons]
      exact ((start _).trans (.one (.iteFalse hz hT (.refl _)))).symm
  | @iteProg p Γ b A _ t u B ε U V W hb hP ht hV hel hW hr ihb iht ihu _ =>
    subst hP
    intro hp
    refine fun s hg σ ρ f r P hP => ?_
    obtain ⟨PB, hPB, run⟩ := go hb ihb hp s hg σ ρ f r.left
    refine push_run hg (frame := .test ρ (node .branches (.bind .branch hole t.erase) (.bind .branch hole u.erase))) (fun _ _ => rfl) (fun _ => rfl) run fun w hle _ frames hf v heap c hh _ => ?_
    have r := r.right.mono hle
    have f' := branch (test := yes) (b := true) f (.refl _)
    rw [← same_type_cons B (proof (atom .refl)) σ] at hP
    cases hT : State.truthy v with
    | true =>
      rw [test_true hT]
      exact outSafe_next.mpr (iht hp w (hg.mono hle) _ (.hole :: ρ) f' (hidden r.first hV) P hP w (le_refl w) frames heap hh
        (hf.weaken fun _ _ hv => hv.prog (member ht f' hP)))
    | false =>
      rw [test_false hT]
      exact outSafe_next.mpr (ihu hp w (hg.mono hle) _ (.hole :: ρ) f' (hidden r.second hW) P hP w (le_refl w) frames heap hh
        (hf.weaken fun _ _ hv => hv.prog (member hel f' hP)))
  | absurd hA hq _ _ => exact fun _ s hg σ ρ f _ _ _ => (no_absurd hdata hq f).elim
  | ctor h hC =>
    intro _ s hg σ ρ _ _ P hP
    have facts := (hdata _ _ h).ctors _ _ hC
    rw [facts.closed.subst_eq] at hP
    exact .value hg (v := .ctor _ _ _) (fun _ => rfl) fun u hu _ => ready.ctor _ _ h _ _ hC P hP u (hg.mono hu)
  | @isData _ _ d =>
    intro _ s hg σ ρ _ _ P hP
    obtain ⟨_, R, _, hR, rfl⟩ := hP.function_inv (b := false) (n := 1) rfl
    exact .value hg (v := .isData d) (fun _ => rfl) fun u _ _ => ⟨⟨_, _, .refl _, rfl, rfl⟩, rfl, isData_real d hR u⟩
  | casesDone => intro _ i C h; simp at h
  | @casesCase p Γ d ps w c C cs T arm rest B s ε U V hT hA hl _ _ ih ihs =>
    intro hp i C' h
    cases i with
    | zero =>
      cases h
      refine ⟨_, _, hT, rfl, rfl, fun s hg σ ρ f r => ?_⟩
      have tele := (sound hdata hA).2 σ σ f.suits.fits
      have same := tele.calls
      obtain ⟨_, _, R0, hR0, _, both, _⟩ := tele
      obtain ⟨R, hR⟩ := same.shown ⟨_, hR0⟩
      exact ⟨R, hR, (ih hp).2.2 s hg σ ρ f same r.first R hR, fun _ => ⟨R0, ⟨_, hR0⟩, (sound hdata hl σ σ f.suits.fits).2.2 R0 both⟩⟩
    | succ i =>
      obtain ⟨T, arm, h1, h2, h2', h3⟩ := ihs hp i C' h
      refine ⟨T, arm, h1, h2, h2', fun s hg σ ρ f r => ?_⟩
      have := h3 s hg σ ρ f r.second
      rwa [Nat.add_assoc, Nat.add_comm 1 i] at this
  | @matchTotal p Γ v d ps arms B _ ε U V D hD frozen hv hs hB _ ihv ihs _ _ =>
    intro hp s hg σ ρ f r PB hPB
    subst hp
    obtain ⟨P, hP, run⟩ := go hv ihv rfl s hg σ ρ f r.left
    refine push_run hg (frame := .cases ps.argCount ρ arms.erase) (fun _ _ => rfl) (fun _ => rfl) run
      fun u hu _ frames hf x heap c hh hx => ?_
    refine run_match (hdata _ _ hD) (ε := ε) (w := some v) hP hPB (hg.mono hu) hx (fun i C hC => ?_)
      (fun w hw => by cases hw; exact ⟨frozen, rfl, member hv f hP rfl⟩) hf (fun i C arm rs fs harm hrs hn hfs h _ t y hy => ?_) c hh
    · obtain ⟨T, arm, h1, h2, h2', h3⟩ := ihs rfl i C hC
      rw [Nat.zero_add] at h3
      exact ⟨T, arm, h1, h2, h2', h3 u (hg.mono hu) σ ρ f (r.right.mono hu)⟩
    · refine Out.join hPB hy (Join.symm ?_)
      have := (Join.node (g := .mat ps.argCount) ⟨_, h frozen, .refl _⟩ (.refl (arms.subst σ))).trans
        (.one (.caseOf (n := ps.argCount) (append_isArgs hrs hfs) (nthCase_subst σ harm) (.refl _) (.refl _)))
      rw [← hn, append_drop hrs, hn] at this
      exact this
  | @matchProg p Γ v d ps arms B δ ε U V D hD hv hs hr ihv ihs _ =>
    intro hp s hg σ ρ f r PB hPB
    subst hp
    obtain ⟨P, hP, run⟩ := go hv ihv rfl s hg σ ρ f r.left
    refine push_run hg (frame := .cases ps.argCount ρ arms.erase) (fun _ _ => rfl) (fun _ => rfl) run
      fun u hu _ frames hf x heap c hh hx => ?_
    obtain ⟨b, _, hx⟩ := hx.prog (member hv f hP)
    refine run_match (hdata _ _ hD) (ε := ε) (w := none) hP hPB (hg.mono hu) hx (fun i C hC => ?_) (fun w hw => by cases hw) hf
      (fun i C arm rs fs harm hrs hn hfs h mem t y hy => hy.prog mem) c hh
    obtain ⟨T, arm, h1, h2, h2', h3⟩ := ihs rfl i C hC
    rw [Nat.zero_add] at h3
    exact ⟨T, arm, h1, h2, h2', h3 u (hg.mono hu) σ ρ f (r.right.mono hu)⟩
  | @field p Γ v d ps T i π A _ U D C hD hC hv hT hA erased cell _ ihv _ =>
    intro hp s hg σ ρ f r Q hQ
    subst hp
    have hπ : π ≠ .erased := fun h => by cases erased h
    obtain ⟨P, hP, run⟩ := go hv ihv rfl s hg σ ρ f r
    obtain ⟨Q', hQ', hle, real⟩ := field_value (hdata _ _ hD) hC hT hA cell hP (member hv f hP rfl)
    cases hQ.unique hQ'
    refine push_run hg (frame := .field i) (fun _ _ => rfl) (fun _ => rfl) run fun u hu _ frames hf x heap c hh hx => ?_
    obtain ⟨parts, rfl, later⟩ := real u (hg.mono hu) x hx
    refine read_field hf hh c hle fun hs => ?_
    obtain ⟨y, hy, hv⟩ := later 0 hs
    have agrees := hQ.agrees (hv.resolve_left fun h => hπ h.1).2
    refine ⟨y, contents_get heap agrees.not_cell hy, agrees.not_hole, fun k hk => ?_⟩
    obtain ⟨z, hz, hv⟩ := later k hk
    rw [hy] at hz
    cases hz
    exact (hv.resolve_left fun h => hπ h.1).2
  | @fieldProg p Γ v d ps T i π A δ U D C hD hC hv hT hA hπ _ hr ihv _ =>
    intro hp
    subst hp
    refine fun s hg σ ρ f r Q hQ => ?_
    obtain ⟨P, hP, run⟩ := go hv ihv rfl s hg σ ρ f r
    obtain ⟨hle, real⟩ := plain_field_value (hdata _ _ hD) hC hT hA hP
    refine push_run hg (frame := .field i) (fun _ _ => rfl) (fun _ => rfl) run fun u hu _ frames hf x heap c hh hx => ?_
    have hg := hg.mono hu
    obtain ⟨parts, rfl, here⟩ := real u hg x (hx.prog (member hv f hP))
    refine read_field hf hh c hle fun hs => ?_
    rcases here hs with ⟨_, y, Q', hy, hQ', later⟩ | ⟨_, m, B, hm, hw, j⟩
    · cases hQ.unique hQ'
      have later := later hπ
      obtain ⟨a, _, hv⟩ := later 0 hs
      have agrees := hQ.agrees hv
      exact ⟨y, contents_get heap agrees.not_cell hy, agrees.not_hole, later⟩
    · obtain ⟨y, hy, a, ha, later⟩ := read_slot hg hh hw j hQ
      exact ⟨y, contents_get_cell hy hm, (hQ.agrees (later 0 hs)).not_hole, fun k hk => ⟨a, ha, later k hk⟩⟩
  | @setField p Γ v a d ps T i π A δ ε U V D C hD hC hv hT hA hcell ha ihv iha =>
    intro hp
    subst hp
    refine fun s hg σ ρ f r Q hQ => ?_
    obtain ⟨P, hP, run⟩ := go hv ihv rfl s hg σ ρ f r.left
    obtain ⟨hle, real⟩ := plain_field_value (hdata _ _ hD) hC hT hA hP
    refine push_run hg (frame := .setField i ρ a.erase) (fun _ _ => rfl) (fun _ => rfl) run fun u hu _ frames hf x heap c hh hx => ?_
    have hgu := hg.mono hu
    obtain ⟨PA, hPA, runA⟩ := go ha iha rfl u hgu σ ρ f ((r.right.inside (by decide)).mono hu)
    have hx := hx.prog (member hv f hP)
    -- The new value arrives when the struct is known.
    refine outSafe_next.mpr (runA u (le_refl u) (.store i x :: frames) heap hh (hf.push hgu (fun _ => rfl) fun w hw _ frames hf y heap c hh hy => ?_))
    have hgw := hgu.mono hw
    obtain ⟨parts, rfl, here⟩ := real w hgw x (hP.prog_lasting x _ _ hx hw)
    rcases Nat.eq_zero_or_pos w.steps with hs | hs
    · rw [hs]; trivial
    rcases here hs with ⟨h, _⟩ | ⟨_, m, B, hm, hslot, j⟩
    · exact absurd hcell h
    have at_i : (List.replicate ps.argCount Value.hole ++ parts)[i]? = some (.cell m) := by
      rw [List.getElem?_append_right (by simpa using hle)]
      simpa using hm
    have step : State.resume ⟨c, frames, heap⟩ y (.store i (.data d 0 (List.replicate ps.argCount .hole ++ parts))) =
        if State.isLocked heap m then State.fail ⟨c, frames, heap⟩ "immutable" else State.put ⟨c, frames, heap⟩ m y (.value (.lit .void)) := by
      simp only [State.resume, at_i]
    rw [step]
    split
    · exact hf.fail hh c "immutable"
    have fine := hgw.write hh hslot (.inr ((hPA.same j).holds (hy.prog (member ha f hPA))))
    rw [Means.base_inv (b := .void) hQ] at hf
    rw [hgw.put hh hslot]
    exact outSafe_next.mpr (hf.value fine fun _ _ => ⟨lit .void, .refl _, .refl _, _, .refl _, rfl⟩)
  | @downData p Γ x q d ps U D hD hT hx hq hr ihx _ _ =>
    intro hp
    refine fun s hg σ ρ f r Q hQ => ?_
    obtain ⟨P, hP, run⟩ := go hx ihx hp s hg σ ρ f r
    have hq := test_join hdata hq f
    refine run.weakenFrom fun u v hu hv => ?_
    rw [Means.base_inv (b := .any) hP] at hv
    obtain ⟨args, closed⟩ := anyArgs_closed hT
    have hQ : Means (dataType d (ps.subst σ)) Q := hQ
    rw [closed] at hQ
    exact any_data (hdata _ _ hD) hT args (hg.mono hu) hv hq hQ
  | asProg ht hr iht _ =>
    intro hp
    refine fun s hg σ ρ f r P hP => ?_
    exact (iht hp s hg σ ρ f r P hP).weaken fun _ _ hv => hv.prog (member ht f hP)
  | @fix p Γ F T m A o _ U hT total ho hm hF _ _ ihF =>
    intro hp s hg σ ρ f r P hP
    obtain ⟨PF, hPF, run⟩ := go hF ihF hp s hg σ ρ f (r.inside (by decide))
    refine push_run hg (frame := .fix T.pis) (fun _ _ => rfl) (fun _ => rfl) run fun w hle _ frames hf v heap c hh hv => ?_
    have mem := member hF f hPF rfl
    obtain ⟨b, hb⟩ := (total.addLast .many (selfType o A m T)).ending
    obtain ⟨PF0, RF, hPF0, hRF, rfl⟩ := hPF.function_inv (ending_subst hb)
    obtain ⟨R0, hR0, rfl⟩ := hPF0.function_inv (ending_subst hb)
    obtain ⟨b', hbT⟩ := total.ending
    obtain ⟨_, RT, _, hRT, rfl⟩ := hP.function_inv (ending_subst hbT)
    obtain ⟨_, _, _, _, _, both, _⟩ := (sound hdata hT).2 σ σ f.suits.fits
    have hgw := hg.mono hle
    refine outSafe_next.mpr (hf.value hh fun k hk => ⟨⟨_, _, .refl _, rfl, rfl⟩, rfl, ?_⟩)
    have hle := upto_le (s := w) (Nat.le_of_lt hk)
    refine fix_real total ho (fun as bs σ' τ' B hi => ?_) hR0 (flat_iff.mp mem).2 hRF (hgw.mono hle) (hRF.real_mono hv.2.2 hle) hRT
    obtain ⟨P, h1, _, h3⟩ := sound hdata hm rfl _ _ (hi.scope f.suits.fits both)
    exact ⟨P, h1, h3⟩
  | @cast p Γ t q A a b _ ε U B ht hq hb hB iht _ _ _ =>
    intro hp s hg σ ρ f r Q hQ
    have hP : Means ((B.inst a).subst σ) Q := by
      obtain ⟨E, hE, _, eq⟩ := sound hdata hq rfl σ σ f.suits.fits
      obtain ⟨PA, hA, e⟩ := Core.Means.eq_inv (A := A.subst σ) (a := a.subst σ) (b := b.subst σ) hE
      have := (sound hdata hB rfl _ _ (f.suits.fits.cons hA hA (e.mp eq))).sort.same
      rw [inst_cons] at hQ ⊢
      exact hQ.same this.symm
    exact (iht hp s hg σ ρ f r Q hP).weaken fun _ _ hv => Out.join hQ hv (Join.one (.down (.refl _))).symm
  | convSame _ e iht _ =>
    intro hp s hg σ ρ f r P hP
    exact iht hp s hg σ ρ f r P (hP.same (sound hdata e σ σ f.suits.fits).sort.same.symm)
  | conv _ e hB iht _ =>
    intro hp
    refine fun s hg σ ρ f r P hP => ?_
    exact iht hp s hg σ ρ f r P (hP.join (e.join f.fills).symm)
  | the _ _ iht _ =>
    intro hp
    refine fun s hg σ ρ f r P hP => ?_
    exact (iht hp s hg σ ρ f r P hP).weakenFrom fun _ _ _ hv => Out.join hP hv (Join.one (.the (.refl _))).symm
  | @up p Γ t A B _ ε U ht hs hB iht _ _ =>
    intro hp
    refine fun s hg σ ρ f r Q hQ => ?_
    obtain ⟨P, hP, run⟩ := go ht iht hp s hg σ ρ f r
    have fits := fitting ready hs σ f P Q hP hQ
    have mem := member ht f hP
    refine run.weakenFrom fun i v hi hv => ?_
    have hi := hg.mono hi
    refine Out.join hQ ?_ (Join.one (.up (.refl _))).symm
    cases ε with
    | total => exact fits i _ v hi (mem rfl) hv
    | prog => obtain ⟨a, ha, hv⟩ := hv; exact ⟨a, wider hdata hs f hP hQ ha, fits i a v hi ha hv⟩
  | @widen p Γ t A B _ ε U ht hw hB iht _ _ =>
    intro hp
    refine fun s hg σ ρ f r Q hQ => ?_
    obtain ⟨P, hP, run⟩ := go ht iht hp s hg σ ρ f r
    refine run.weakenFrom fun i v hi hv => ?_
    have move := fitting ready hw (i.steps + 1) σ f P Q hP hQ
    obtain ⟨a, ha, hv⟩ : P.Prog i v := by
      cases ε with
      | total => exact ⟨_, member ht f hP rfl, hv⟩
      | prog => exact hv
    obtain ⟨hb, move⟩ := move a ha
    exact ⟨a, hb, move i v (hg.mono hi) (Nat.lt_succ_self _) hv⟩
  | down hx narrows hq _ ihx _ _ =>
    intro hp s hg σ ρ f r Q hQ
    obtain ⟨P, hP, run⟩ := go hx ihx hp s hg σ ρ f r
    have real := narrows_real (narrows.subst σ) hP hQ (member hx f hP rfl) (test_join hdata hq f)
    exact run.weaken fun i v hv => Out.join (ε := .total) hQ (real i v hv) (Join.one (.down (.refl _))).symm
  | @guard p Γ t h B δ ε U V ht hh' hr iht ihh _ =>
    intro hp
    refine fun s hg σ ρ f r P hP => ?_
    have run := iht hp s hg σ ρ f r.left P hP
    refine .first hg fun w hw _ frames heap hh hf => ?_
    refine outSafe_next.mpr (run w hw (.guard ρ h.erase :: frames) heap hh
      (Accepts.extend (fun _ => rfl) (fun x hx k hk frames hf heap hh => ⟨fun c e he => ?_, fun v hv => ?_⟩) hf))
    · -- An error goes to the handler.
      obtain ⟨b, he⟩ := he
      have hany : Means ((base .any).subst σ) (baseMeaning .any) := ⟨0, .base .any⟩
      obtain ⟨y, z, h1, h2, _⟩ := he.agrees
      have hb : baseMeaning .any b := ⟨y, z, h1, h2⟩
      have f' := single (π := .many) f hany (Same.base .any) hb
      have hxs := le_trans hx hw
      have env := fresh (π := .many) (val := none) (v := e) (r.right.mono hxs) hany rfl fun _ => (AnyReal.lasting b e).after hk he
      rw [← same_type_cons B b σ] at hP
      exact outSafe_next.mpr (ihh hp x (hg.mono hxs) _ (e :: ρ) f' env P hP x (le_refl x) frames heap hh
        (hf.weaken fun _ _ hv => hv.prog (member hh' f' hP)))
    · have hle : k ≤ x.steps := by omega
      refine .of_step fun m hm => ?_
      cases hk.symm.trans hm
      exact outSafe_next.mpr ((hf.mono (upto_le hle)).value ((hg.mono (le_trans hx hw)).pass hh hle)
        ((hP.prog_lasting v).later (hv.prog (member ht f hP))))
  | @assert p Γ t A b ε U ht hs iht _ =>
    intro hp
    refine fun s hg σ ρ f r P hP => ?_
    obtain ⟨PA, hPA, run⟩ := go ht iht hp s hg σ ρ f r
    have fits := fitting ready hs σ f PA _ hPA ⟨0, .base .any⟩
    refine push_run hg (frame := .assert b) (fun _ _ => rfl) (fun _ => rfl) run fun u hu _ frames hf v heap c hh hv => ?_
    obtain ⟨a, ha, hv⟩ := hv.prog (member ht f hPA)
    have any : AnyReal u a v := fits _ a v (hg.mono hu) ha hv
    show OutSafe u.steps (if State.hasBase b v then _ else _)
    split
    · rename_i hb
      obtain ⟨h1, h2⟩ := hasBase_real any hb
      rw [Means.base_inv (b := b) hP] at hf
      exact outSafe_next.mpr (hf.value hh (((Means.prog_lasting ⟨0, .base b⟩ v)).later ⟨a, h1, h2⟩))
    · exact hf.fail hh c _
  | @appAny p Γ f as T δ ε U V hf hT has ihf ihas =>
    intro hp
    subst hp
    refine fun s hg σ ρ fit r P hP => ?_
    obtain ⟨PF, hPF, run⟩ := go hf ihf rfl s hg σ ρ fit r.left
    obtain ⟨closed, prog, R, hR, real⟩ := AnyTele.calls hT σ
    rw [← closed] at hR
    obtain ⟨R0, l0, hR0⟩ : ∃ R0, Core.Calls (T.subst σ) R0 := any_calls hT σ
    have mem (k : Term → Term) : R0 k k := hR0.prog_all (prog.subst σ) k k
    refine push_run hg (frame := .callee true ρ as.erase) (fun _ _ => rfl) (fun _ => rfl) run fun u hu _ frames hframes v heap c hh hv => ?_
    obtain ⟨g, _, hv⟩ := hv.prog (member hf fit hPF)
    rw [Means.base_inv (b := .any) hPF] at hv
    have call : R.real u (fun as => app g as) (callFrom true v []) :=
      real u _ _ fun t ht vs hvs frames hf c heap hh => (anyReal_iff.mp hv).2.2.2 t ht vs hvs frames hf c heap hh
    refine ihas rfl u (hg.mono hu) σ ρ fit (r.right.mono hu) R hR R0 ⟨l0, hR0⟩ _ (mem _) true v [] call P hP u (le_refl u) frames c heap hh
      (hframes.weaken fun j x hx => hx.prog fun hε => ?_)
    obtain ⟨P', hP', h⟩ := (sound hdata has).2 hε σ σ fit.suits.fits R0 ⟨l0, hR0⟩ _ _ (mem fun as => app g as)
    exact (hP.mem hP' _).mpr h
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

end Typekernel.Core.Live
