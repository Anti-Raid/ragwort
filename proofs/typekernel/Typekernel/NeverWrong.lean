import Typekernel.RunData
import Typekernel.Declared
import Typekernel.RecursionRuns

/-!
# Accepted programs never misuse a value

`works` shows for each rule that running the erased term does not go wrong, and that the pending work gets only values which stand for a
term of the right type. `sound` supplies what the rules rely on: a proof that the test of an `if` succeeded is never a lie.

`RunData.lean` has the steps for data, and `Effects.lean` those for handlers.
-/

namespace Typekernel

set_option linter.unusedSectionVars false

variable [Decls]

open Term Stage
open Interp (IsTele)

/-! ## Calls -/

/-- A call of `f` in which the arguments `done` are evaluated already. -/
def callFrom (checked : Bool) (f : Value) (done : List Value) : Comp :=
  fun vs s frames => ∀ c heap, s.Fine heap → OutSafe s.steps (State.call ⟨c, frames, heap⟩ checked f (done ++ vs))

/-- Untyped code may call a value of type `Any` at each type that has only `Any`. -/
theorem AnyTele.calls {T : Term} (h : AnyTele T) (σ : Nat → Term) : T.subst σ = T ∧ ∃ R, Calls T R ∧ (∀ k, R k) ∧
    ∀ s k c, (∀ t, t ≤ s → ∀ vs : List Value, (∀ x ∈ vs, AnyArg t x) → ∀ frames, Accepts t frames IsAny → c vs t frames) →
      R.real s k c := by
  induction h generalizing σ with
  | ret =>
    refine ⟨rfl, _, ⟨0, .retProg (.base .any)⟩, fun _ => trivial, fun s k c h t ht frames hf => ?_⟩
    refine h t ht [] (fun x hx => by cases hx) frames (hf.weaken fun u v ⟨a, hv⟩ => ?_)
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
    · rintro s k c h a R' ha rfl t ht v hv
      refine real t _ _ fun u hu vs hvs frames hf => h u (le_trans hu ht) (v :: vs) (fun x hx => ?_) frames hf
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨a, ha, (hv.later (by decide)).mono (AnyReal.lasting a x) hu⟩
      · exact hvs x hx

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
  | .term p Γ t A ε U => p = .runtime → (∀ σ, Fits Γ σ → ∃ P, Means (A.subst σ) P) ∧
      ∀ s, s.Good → ∀ σ ρ, Fits Γ σ → Env s Γ σ ρ U → ∀ P, Means (A.subst σ) P → Runs s ρ t.erase (Out ε P (t.subst σ))
  | .lams p Γ t T U => p = .runtime →
      (∃ b k, T.ending = some (b, k) ∧ t.erase.codeArity = some k) ∧ (∀ (s : State) ρ, s.eval ρ t.erase = s.give (.closure ρ t.erase)) ∧
      ∀ s, s.Good → ∀ σ ρ, Fits Γ σ → Env s Γ σ ρ U → ∀ R, Calls (T.subst σ) R → R.real s (fun as => app (t.subst σ) as) (entered ρ t.erase)
  | .args p Γ as T B ε U => p = .runtime → ∀ s, s.Good → ∀ σ ρ, Fits Γ σ → Env s Γ σ ρ U →
      ∀ R, Calls (T.subst σ) R → ∀ k, R k → ∀ checked f done, R.real s k (callFrom checked f done) → ∀ P, Means (B.subst σ) P →
      ∀ u, u ≤ s → ∀ frames c heap, u.Fine heap → Accepts u frames (Out ε P (k (as.subst σ))) →
        OutSafe u.steps (State.nextArgument ⟨c, frames, heap⟩ checked ρ f done as.erase)
  | .cases p Γ d ps w c cs arms B ε U => p = .runtime → ∀ (i : Nat) (C : Ctor), cs[i]? = some C →
      ∃ T arm, ps.applyType (C.ty.shift Γ.length) = some T ∧ arms.nthCase i = some arm ∧ arms.erase.nthCase i = some arm.erase ∧
        ∀ s, s.Good → ∀ σ ρ, Fits Γ σ → Env s Γ σ ρ U →
          ∀ R, Calls ((armType ε T w B (app (atom (.ctor d (c + i) C.cells)) ps)).subst σ) R →
            R.real s (fun as => app (arm.subst σ) as) (entered ρ arm.erase)
  | .arms p Γ hs B U => p = .runtime → ∀ s, s.Good → ∀ σ ρ, Fits Γ σ → Env s Γ σ ρ U → ∀ P, Means (B.subst σ) P → ∀ body done,
      (∀ arm ∈ done, ArmOk s ρ (B.subst σ) P arm) → Runs s ρ body P.Prog → ∀ u, u ≤ s → ∀ frames c heap, u.Fine heap → Accepts u frames P.Prog →
        OutSafe u.steps (State.startHandler ⟨c, frames, heap⟩ ρ body done hs.erase)
  | _ => True

theorem Works.run {p : Place} {Γ : Ctx} {t A : Term} {ε : Mode} {U : Uses} (w : Works (.term p Γ t A ε U)) (hp : p = .runtime)
    (s : Stage) (hg : s.Good) (σ : Nat → Term) (ρ : List Value) (f : Fits Γ σ) (r : Env s Γ σ ρ U) :
    ∃ P, Means (A.subst σ) P ∧ Runs s ρ t.erase (Out ε P (t.subst σ)) := by
  obtain ⟨P, hP⟩ := (w hp).1 σ f
  exact ⟨P, hP, (w hp).2 s hg σ ρ f r P hP⟩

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
theorem works {M : Module} (hdata : M.Facts) {j : Judg} (h : Ok M j) : Works j := by
  have single {Γ : Ctx} {σ : Nat → Term} {π : Count} {A a : Term} {P : Meaning} (f : Fits Γ σ) (hA : Means (A.subst σ) P) (ha : P a) :
      Fits (⟨π, A, none, false, false⟩ :: Γ) (cons a σ) := f.cons ⟨P, hA, fun _ => ha⟩ (fun _ h => by cases h) rfl
  have known {Γ : Ctx} {σ : Nat → Term} {π : Count} {A t : Term} {P : Meaning} (f : Fits Γ σ) (hA : Means (A.subst σ) P) (ha : P (t.subst σ)) :
      Fits (⟨π, A, some t, false, false⟩ :: Γ) (cons (t.subst σ) σ) :=
    f.cons ⟨P, hA, fun _ => ha⟩ (fun _ h => by cases h; exact .refl _) rfl
  have branch {Γ : Ctx} {σ : Nat → Term} {test : Term} {b : Bool} (f : Fits Γ σ) (h : Steps (test.subst σ) (lit (.bool b))) :
      Fits (⟨.erased, eq (base .bool) test (lit (.bool b)), none, false, false⟩ :: Γ) (cons (proof (atom .refl)) σ) :=
    single f ⟨0, .eq _ _ _⟩ ⟨_, h, .refl _⟩
  -- The value of a new variable that is used.
  have fresh {s : Stage} {Γ : Ctx} {σ : Nat → Term} {ρ : List Value} {U : Uses} {π : Count} {A a : Term} {val : Option Term} {P : Meaning}
      {v : Value} (r : Env s Γ σ ρ U.outside) (hA : Means (A.subst σ) P) (allowed : π.allows (U 0) = true)
      (hv : π ≠ .erased → s.Later fun u => P.real u a v) : Env s (⟨π, A, val, false, false⟩ :: Γ) (cons a σ) (v :: ρ) U :=
    r.cons fun hu => ⟨fun h => (by cases h), fun _ P' hP' => by cases hA.unique hP'; exact hv (allows_used allowed hu)⟩
  -- A variable that is not used, such as the proof in a branch.
  have assigned {s : Stage} {Γ : Ctx} {σ : Nat → Term} {ρ : List Value} {U : Uses} {A a : Term} {address : Nat}
      (r : Env s Γ σ ρ U.outside) (hw : s.world[address]? = some (.cell (A.subst σ))) :
      Env s (⟨.many, A, none, true, false⟩ :: Γ) (cons a σ) (.cell address :: ρ) U :=
    r.cons fun _ => ⟨fun _ => ⟨address, rfl, hw⟩, fun h => (by cases h)⟩
  have unknown {Γ : Ctx} {σ : Nat → Term} {A : Term} {P : Meaning} (f : Fits Γ σ) (hA : Means (A.subst σ) P) :
      Fits (⟨.many, A, none, true, false⟩ :: Γ) (cons hole σ) := f.cons ⟨P, hA, fun h => (by cases h)⟩ (fun _ h => by cases h) rfl
  have hidden {s : Stage} {Γ : Ctx} {σ : Nat → Term} {ρ : List Value} {U : Uses} {e : Entry} {a : Term} {v : Value}
      (r : Env s Γ σ ρ U.outside) (hU : U 0 = .erased) : Env s (e :: Γ) (cons a σ) (v :: ρ) U := r.cons fun hu => absurd hU hu
  -- Total terms belong to the meaning of their type.
  have member {p : Place} {Γ : Ctx} {t A : Term} {ε : Mode} {U : Uses} {σ : Nat → Term} {P : Meaning} (h : Ok M (.term p Γ t A ε U))
      (f : Fits Γ σ) (hP : Means (A.subst σ) P) (hε : ε = .total) : P (t.subst σ) := by
    obtain ⟨P', hP', ht⟩ := sound hdata h hε σ f
    cases hP.unique hP'
    exact ht
  have ofSort {Γ : Ctx} {A : Term} {s : Level} {U : Uses} {σ : Nat → Term} (h : Ok M (.term .erased Γ A (sort s) .total U)) (f : Fits Γ σ) :
      ∃ P, Means (A.subst σ) P := (SemType.of (sound hdata h rfl σ f)).means
  induction h with
  | @var p Γ i e hi hl =>
    intro hp
    subst hp
    refine ⟨fun σ f => (f.typed i e hi).imp fun _ h => h.1, fun s hg σ ρ f r P hP => ?_⟩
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
    refine ⟨fun σ f => (f.typed i e hi).imp fun _ h => h.1, fun s hg σ ρ f r P hP => ?_⟩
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
  | prim =>
    rename_i g
    intro _
    obtain ⟨_, _, _, R, hR, _⟩ := prim_type g
    have hT : Means g.ty (.function false g.arity R) := .function (prim_ending g) ⟨_, hR⟩
    refine ⟨fun σ _ => ⟨_, by rw [prim_subst]; exact hT⟩, fun s hg σ ρ _ _ P hP => ?_⟩
    rw [prim_subst] at hP
    cases hP.unique hT
    exact .value hg (v := .prim g) (fun _ => rfl) fun u hu _ => ⟨⟨_, _, .refl _, rfl, rfl⟩, rfl, prim_real g ⟨_, hR⟩ (hg.mono hu)⟩
  | @lit _ _ l =>
    intro _
    have closed (σ : Nat → Term) : l.ty.subst σ = l.ty := by cases l <;> rfl
    refine ⟨fun σ _ => ?_, fun s hg σ ρ _ _ P hP => ?_⟩
    · rw [closed]
      obtain ⟨P, hP, _⟩ := lit_member l
      exact ⟨P, hP⟩
    · rw [closed] at hP
      exact .value hg (v := .lit l) (fun _ => rfl) fun u _ _ => lit_real hP u
  | sort | base | falsum | data | boxOf | nullable | such | passes | partType | partField | partTrans | effect | resumption | eqType | refl | proof | tele => intro hp; cases hp
  | lam hT ht _ iht =>
    intro hp
    obtain ⟨⟨b, k, hb, hk⟩, value, real⟩ := iht hp
    refine ⟨fun σ f => ((sound hdata hT).2 σ f).type.means, fun s hg σ ρ f r P hP => ?_⟩
    obtain ⟨R, hR, rfl⟩ := hP.function_inv (ending_subst hb)
    refine .value hg (value · ρ) fun u hu _ => ⟨⟨_, _, .refl _, (sound hdata ht σ f).1, rfl⟩, hk, ?_⟩
    exact hR.weaken (real u (hg.mono hu) σ ρ f (r.mono hu) R hR) fun _ _ _ _ => entered_call
  | @lamsBody p Γ δ ε t B U ht fits ih =>
    intro hp
    refine ⟨⟨_, _, rfl, rfl⟩, fun _ _ => rfl, fun s hg σ ρ f r R hR => ?_⟩
    obtain ⟨P, hP, run⟩ := Works.run ih hp s hg σ ρ f r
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
  | lamsProof _ ih =>
    intro hp
    refine ⟨⟨_, _, rfl, rfl⟩, fun _ _ => rfl, fun s hg σ ρ f r R hR => ?_⟩
    obtain ⟨P, hP, run⟩ := Works.run ih hp s hg σ ρ f r
    obtain ⟨P', hP', rfl⟩ := Calls.all hR
    cases hP.unique hP'
    refine fun u hu frames hf => ⟨_, _, rfl, fun heap hh => run u hu frames heap hh (hf.weaken fun _ _ hv => ?_)⟩
    exact hP.good.2.1 _ _ _ _ hv (Join.one (.body (.refl _))).symm
  | @lamsLam p Γ π A t T U _ allowed ih =>
    intro hp
    obtain ⟨⟨b, k, hb, hk⟩, _, real⟩ := ih hp
    refine ⟨⟨b, k + 1, ending_pi hb, ?_⟩, fun _ _ => rfl, fun s hg σ ρ f r R hR => ?_⟩
    · show (t.erase.codeArity).map (· + 1) = _
      rw [hk]
      rfl
    refine Calls.pi_intro_real hR fun P hP a ha R' hR' t ht v hv => ?_
    rw [subst_cons] at hR'
    have inner := real t (hg.mono ht) _ _ (single f hP ha) (fresh (r.mono ht) hP allowed fun hπ => hv.later hπ) R' hR'
    refine hR'.weaken (hR'.real_join inner fun as => ?_) fun vs u frames _ h => h
    rw [← subst_cons]
    exact (Join.one (.param (.refl _) (.refl _) (.refl _))).symm
  | @app p Γ f as T B δ ε U V hf has hr ihf ihas _ =>
    intro hp
    subst hp
    refine ⟨fun σ fit => ?_, fun s hg σ ρ fit r P hP => ?_⟩
    · cases h : δ.join ε with
      | total => obtain ⟨P, hP, _⟩ := sound hdata (.app hf has hr) h σ fit; exact ⟨P, hP⟩
      | prog => exact sound hdata hr h σ fit
    obtain ⟨PF, hPF, run⟩ := Works.run ihf rfl s hg σ ρ fit r.left
    have args := sound hdata has
    obtain ⟨R, hR, mem, real⟩ := hPF.head (isTele_subst args.1 σ)
    refine push_run hg (frame := .callee false ρ as.erase) (fun _ _ => rfl) (fun _ => rfl) run fun u hu _ frames hframes v heap c hh hv => ?_
    obtain ⟨g, hg', hv, same⟩ := hv.elim (member hf fit hPF)
    have call := hR.weaken (c' := callFrom false v []) (real _ g v hv) fun vs t frames _ h c heap => h c heap false
    refine ihas rfl u (hg.mono hu) σ ρ fit (r.right.mono hu) R hR _ (mem g hg') false v [] call P hP u (le_refl u) frames c heap hh
      (hframes.weaken fun j x hx => ?_)
    cases h : δ.join ε with
    | total =>
      obtain ⟨rfl, rfl⟩ := join_modes h
      rw [same rfl] at hx
      exact hx
    | prog =>
      refine hx.prog fun hε => ?_
      obtain ⟨P', hP', h⟩ := args.2 hε σ fit R hR _ (mem g hg')
      cases hP.unique hP'
      exact h
  | @argsDone p Γ ε B =>
    intro _ s hg σ ρ f _ R hR k _ checked g done real P hP u hu frames c heap hh hf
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
    intro _ s hg σ ρ f _ R hR k _ checked g done real P hP u hu frames c heap hh hf
    show OutSafe u.steps (State.call _ checked g done)
    rw [← List.append_nil done]
    obtain ⟨P', hP', rfl⟩ := Calls.all hR
    cases hP.unique hP'
    exact real u hu frames hf c heap hh
  | @argsErased p Γ a as A T B ε V ha _ _ ih =>
    intro hp s hg σ ρ f r R hR k hk checked g done real P hP u hu frames c heap hh hf
    obtain ⟨PA, hPA, ha⟩ := sound hdata ha rfl σ f
    obtain ⟨R', hR', mem, hr⟩ := Calls.pi_elim hR hPA ha
    rw [← inst_subst] at hR'
    refine ih hp s hg σ ρ f r R' hR' _ (mem k hk) checked g (done ++ [.hole]) ?_ P hP u hu frames c heap hh hf
    refine hR'.weaken (hr s k _ real s (le_refl s) .hole (.inl ⟨rfl, rfl⟩)) fun vs t frames _ h c heap hh => ?_
    have := h c heap hh
    simpa using this
  | @argsTotal p Γ π a as A T B ε U V hπ ha _ iha ih =>
    intro hp s hg σ ρ f r R hR k hk checked g done real P hP u hu frames c heap hh hf
    subst hp
    rw [erase_arg hπ] at ⊢
    have next : State.nextArgument ⟨c, frames, heap⟩ checked ρ g done (arg π a.erase as.erase) =
        .next ⟨.eval ρ a.erase, .argument checked ρ g done as.erase :: frames, heap⟩ := by
      cases π <;> first | exact absurd rfl hπ | rfl
    rw [next]
    obtain ⟨PA, hPA, run⟩ := Works.run iha rfl s hg σ ρ f (r.left.inside hπ)
    obtain ⟨PA', hPA', ha⟩ := sound hdata ha rfl σ f
    cases hPA.unique hPA'
    obtain ⟨R', hR', mem, hr⟩ := Calls.pi_elim hR hPA ha
    rw [← inst_subst] at hR'
    refine outSafe_next.mpr (run u hu _ heap hh (hf.push (hg.mono hu) (fun _ => rfl) fun w hw _ frames hf v heap c hh hv => ?_))
    have hws := le_trans hw hu
    refine ih rfl w (hg.mono hws) σ ρ f (r.right.mono hws) R' hR' _ (mem k hk) checked g (done ++ [v]) ?_ P hP w (le_refl w) frames c
      heap hh hf
    refine hR'.weaken (hr s k _ real w hws v (.inr ⟨hπ, (hPA.lasting _ v).later hv⟩)) fun vs t frames _ h c heap hh => ?_
    have := h c heap hh
    simpa using this
  | @argsProg p Γ π a as A T B ε U V hπ ha has iha ih =>
    intro hp s hg σ ρ f r R hR k hk checked g done real P hP u hu frames c heap hh hf
    subst hp
    rw [erase_arg hπ] at ⊢
    have next : State.nextArgument ⟨c, frames, heap⟩ checked ρ g done (arg π a.erase as.erase) =
        .next ⟨.eval ρ a.erase, .argument checked ρ g done as.erase :: frames, heap⟩ := by
      cases π <;> first | exact absurd rfl hπ | rfl
    rw [next]
    obtain ⟨PA, hPA, run⟩ := Works.run iha rfl s hg σ ρ f (r.left.inside hπ)
    refine outSafe_next.mpr (run u hu _ heap hh (hf.push (hg.mono hu) (fun _ => rfl) fun w hw _ frames hf v heap c hh hv => ?_))
    obtain ⟨b, hb, hv⟩ := hv
    obtain ⟨R', hR', mem, hr⟩ := Calls.pi_elim hR hPA hb
    rw [subst_cons, same_type_cons] at hR'
    have hws := le_trans hw hu
    refine ih rfl w (hg.mono hws) σ ρ f (r.right.mono hws) R' hR' _ (mem k hk) checked g (done ++ [v]) ?_ P hP w (le_refl w) frames c
      heap hh (hf.weaken fun j x hx => hx.prog fun hε => ?_)
    · refine hR'.weaken (hr s k _ real w hws v (.inr ⟨hπ, (hPA.lasting _ v).later hv⟩)) fun vs t frames _ h c heap hh => ?_
      have := h c heap hh
      simpa using this
    · obtain ⟨P', hP', h⟩ := (sound hdata has).2 hε σ f R' hR' _ (mem k hk)
      cases hP.unique hP'
      exact h
  | @letErased p Γ A t u B s ε V _ ht _ hV _ _ ih =>
    intro hp
    refine ⟨fun σ f => ?_, fun s hg σ ρ f r P hP => ?_⟩ <;> obtain ⟨PA, hPA, ht⟩ := sound hdata ht rfl σ f
    · rw [inst_cons]
      exact (ih hp).1 _ (known f hPA ht)
    rw [inst_cons] at hP
    have run := (ih hp).2 s hg _ (.hole :: ρ) (known f hPA ht) (hidden r hV) P hP
    refine .first hg fun u hu _ frames heap hh hf => ?_
    refine outSafe_next.mpr (run u hu frames heap hh (hf.weaken fun _ _ hv => hv.join hP ?_))
    rw [← subst_cons]
    exact (Join.one (.letIn (.refl _) (.refl _))).symm
  | @letTotal p Γ π A t u B l ε U V hπ _ ht _ allowed _ iht ih =>
    intro hp
    subst hp
    rw [erase_letIn hπ, erase_letVar] at ⊢
    refine ⟨fun σ f => ?_, fun s hg σ ρ f r P hP => ?_⟩
    · obtain ⟨PA, hPA, ht⟩ := sound hdata ht rfl σ f
      rw [inst_cons]
      exact (ih rfl).1 _ (known f hPA ht)
    obtain ⟨PA, hPA, run⟩ := Works.run iht rfl s hg σ ρ f (r.left.inside hπ)
    have ht := member ht f hPA rfl
    rw [inst_cons] at hP
    refine push_run hg (frame := .letIn false ρ u.erase) (fun _ _ => by cases π <;> first | exact absurd rfl hπ | rfl) (fun _ => rfl) run
      fun w hle _ frames hf v heap c hh hv => ?_
    have env := fresh (val := some t) (r.right.mono hle) hPA allowed fun _ => (hPA.lasting _ v).later hv
    refine outSafe_next.mpr ((ih rfl).2 w (hg.mono hle) _ (v :: ρ) (known f hPA ht) env P hP w (le_refl w) frames heap hh
      (hf.weaken fun _ _ hv => hv.join hP ?_))
    rw [← subst_cons]
    exact (Join.one (.letIn (.refl _) (.refl _))).symm
  | @letProg p Γ π A t u B l ε U V hπ _ _ hbody allowed hr _ iht ih _ =>
    intro hp
    subst hp
    rw [erase_letIn hπ, erase_letVar] at ⊢
    refine ⟨sound hdata hr rfl, fun s hg σ ρ f r P hP => ?_⟩
    obtain ⟨PA, hPA, run⟩ := Works.run iht rfl s hg σ ρ f (r.left.inside hπ)
    refine push_run hg (frame := .letIn false ρ u.erase) (fun _ _ => by cases π <;> first | exact absurd rfl hπ | rfl) (fun _ => rfl) run
      fun w hle _ frames hf v heap c hh ⟨a, ha, hv⟩ => ?_
    have env := fresh (val := none) (r.right.mono hle) hPA allowed fun _ => (hPA.lasting _ v).later hv
    rw [← same_type_cons B a σ] at hP
    exact outSafe_next.mpr ((ih rfl).2 w (hg.mono hle) _ (v :: ρ) (single f hPA ha) env P hP w (le_refl w) frames heap hh
      (hf.weaken fun _ _ hv => hv.prog (member hbody (single f hPA ha) hP)))
  | @letAssigned p Γ A t u B l δ ε U V _ ht hbody hr _ iht ih _ =>
    intro hp
    subst hp
    refine ⟨sound hdata hr rfl, fun s hg σ ρ f r P hP => ?_⟩
    obtain ⟨PA, hPA, run⟩ := Works.run iht rfl s hg σ ρ f (r.left.inside (by decide))
    refine push_run hg (frame := .letIn true ρ u.erase) (fun _ _ => rfl) (fun _ => rfl) run fun w hw _ frames hf v heap c hh hv => ?_
    -- The new address holds the value.
    have hgw := hg.mono hw
    let slot : Slot := .cell (A.subst σ)
    have hle := w.grow_le slot
    have fine := hgw.add hh (slot := slot) (.inr (hPA.holds (hv.prog (member ht f hPA))))
    have env := assigned (a := hole) (r.right.mono (le_trans hle hw)) (hgw.new hh slot)
    have f' := unknown f hPA
    rw [← same_type_cons B hole σ] at hP
    exact outSafe_next.mpr ((ih rfl).2 _ (hgw.mono hle) _ _ f' env P hP _ (le_refl _) frames _ fine
      ((hf.mono hle).weaken fun _ _ hv => hv.prog (member hbody f' hP)))
  | @letRec p Γ A t u B l δ ε U V hA ht hbody hr _ iht ih _ =>
    intro hp
    subst hp
    refine ⟨sound hdata hr rfl, fun s hg σ ρ f r P hP => ?_⟩
    obtain ⟨PA, hPA⟩ := ofSort hA f
    refine .first hg fun w hw _ frames heap hh hf => ?_
    -- The address is there before the value, since the value can mention it.
    have hgw := hg.mono hw
    let slot : Slot := .cell (A.subst σ)
    have hle := w.grow_le slot
    have fine := hgw.add hh (slot := slot) (v := .hole) (.inl rfl)
    have new := hgw.new hh slot
    have r := r.mono (le_trans hle hw)
    have f' := unknown f hPA
    have hPA' := hPA
    rw [← same_type_cons A hole σ] at hPA'
    rw [← same_type_cons B hole σ] at hP
    have hgn := hgw.mono hle
    have envt := assigned (a := hole) (U := U) (r.left.inside (by decide)) new
    have envu := assigned (a := hole) (U := V) r.right new
    have run := (iht rfl).2 _ hgn _ _ f' envt PA hPA'
    refine outSafe_next.mpr (run _ (le_refl _) (.recIn heap.length (.cell heap.length :: ρ) u.erase :: frames) _ fine
      ((hf.mono hle).push hgn (fun _ => rfl) fun x hx _ frames hf v heap' c hh' hv => ?_))
    have fine' := (hgn.mono hx).write hh' (lookup hx new) (.inr (hPA.holds (hv.prog (member ht f' hPA'))))
    exact outSafe_next.mpr ((ih rfl).2 x (hgn.mono hx) _ _ f' (envu.mono hx) P hP x (le_refl x) frames _ fine'
      (hf.weaken fun _ _ hv => hv.prog (member hbody f' hP)))
  | @declare p Γ A u B l ε V hA hbody hr _ ih _ =>
    intro hp
    subst hp
    refine ⟨sound hdata hr rfl, fun s hg σ ρ f r P hP => ?_⟩
    obtain ⟨PA, hPA⟩ := ofSort hA f
    refine .first hg fun w hw _ frames heap hh hf => ?_
    have hgw := hg.mono hw
    let slot : Slot := .cell (A.subst σ)
    have hle := w.grow_le slot
    have fine := hgw.add hh (slot := slot) (v := .hole) (.inl rfl)
    have env := assigned (a := hole) (r.mono (le_trans hle hw)) (hgw.new hh slot)
    have f' := unknown f hPA
    rw [← same_type_cons B hole σ] at hP
    exact outSafe_next.mpr ((ih rfl).2 _ (hgw.mono hle) _ _ f' env P hP _ (le_refl _) frames _ fine
      ((hf.mono hle).weaken fun _ _ hv => hv.prog (member hbody f' hP)))
  | @assign p Γ i a δ U e hi hl ha iha =>
    intro hp
    subst hp
    refine ⟨fun σ _ => ⟨_, 0, .base .void⟩, fun s hg σ ρ f r P hP => ?_⟩
    obtain ⟨e', v, hi', hv, late, _⟩ := r.left i (by simp [Place.use, Uses.one])
    rw [hi] at hi'
    cases hi'
    obtain ⟨address, rfl, hw⟩ := late hl
    obtain ⟨PA, hPA, run⟩ := Works.run iha rfl s hg σ ρ f r.right
    refine push_run hg (frame := .assign address) (fun frames heap => ?_) (fun _ => rfl) run fun w hle _ frames hf v heap c hh hv => ?_
    · show State.step ⟨.eval ρ (node .assign (var i) a.erase), frames, heap⟩ = _
      simp only [State.step, State.eval, hv]
    have fine := (hg.mono hle).write hh (lookup hle hw) (.inr (hPA.holds (hv.prog (member ha f hPA))))
    rw [Means.base_inv (b := .void) hP] at hf
    exact outSafe_next.mpr (hf.value fine fun _ _ => ⟨lit .void, .refl _, .refl _, _, .refl _, rfl⟩)
  | @perform p Γ f a Q R δ ε U V hf ha hr ihf iha _ =>
    intro hp
    subst hp
    refine ⟨sound hdata hr rfl, fun s hg σ ρ fit r P hP => ?_⟩
    obtain ⟨PE, hPE, run⟩ := Works.run ihf rfl s hg σ ρ fit r.left
    obtain ⟨PQ, hPQ, runA⟩ := Works.run iha rfl s hg σ ρ fit r.right
    refine push_run hg (frame := .performed ρ a.erase) (fun _ _ => rfl) (fun _ => rfl) run fun u hu _ frames hframes v heap c hh hv => ?_
    obtain ⟨e, _, hv⟩ := hv.prog (member hf fit hPE)
    rw [hPE.unique ⟨0, .effect _ _⟩] at hv
    obtain ⟨n, Q', R', _, rfl, hslot, jQ, jR⟩ := hv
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
    exact hframes.performs (hg.mono (le_trans hw hu)) hh c (lookup hw hslot) ⟨PQ, hPQ.join jQ, hb, (hPQ.lasting b _).later hv⟩
      (hP.join (plain.symm.trans (jR.node (.refl _)))) fun _ _ h => h
  | @performFor p Γ f a Q F δ U V hf ha hr ihf iha _ =>
    intro hp
    subst hp
    refine ⟨sound hdata hr rfl, fun s hg σ ρ fit r P hP => ?_⟩
    obtain ⟨PE, hPE, run⟩ := Works.run ihf rfl s hg σ ρ fit r.left
    obtain ⟨PQ, hPQ, runA⟩ := Works.run iha rfl s hg σ ρ fit r.right
    refine push_run hg (frame := .performed ρ a.erase) (fun _ _ => rfl) (fun _ => rfl) run fun u hu _ frames hframes v heap c hh hv => ?_
    obtain ⟨e, _, hv⟩ := hv.prog (member hf fit hPE)
    rw [hPE.unique ⟨0, .effect _ _⟩] at hv
    obtain ⟨n, Q', R', _, rfl, hslot, jQ, jR⟩ := hv
    refine outSafe_next.mpr (runA u hu (.request (.effect n) :: frames) heap hh
      (hframes.push (hg.mono hu) (fun _ => rfl) fun w hw _ frames hframes v heap c hh hv => ?_))
    have hv : PQ.real w (a.subst σ) v := hv
    have hP : Means (answerTo (F.subst σ) (a.subst σ)) P := hP
    exact hframes.performs (hg.mono (le_trans hw hu)) hh c (lookup hw hslot) ⟨PQ, hPQ.join jQ, member ha fit hPQ rfl, (hPQ.lasting _ _).later hv⟩
      (hP.join (jR.node (.refl _))) fun _ _ h => h
  | @handle p Γ t hs B ε U V ht harms hr iht iharms _ =>
    intro hp
    subst hp
    refine ⟨sound hdata hr rfl, fun s hg σ ρ fit r P hP => ?_⟩
    have r := r.inside (by decide)
    have run := (iht rfl).2 s hg σ ρ fit r.left P hP
    refine .first hg fun u hu _ frames heap hh hframes => ?_
    exact iharms rfl s hg σ ρ fit r.right P hP t.erase [] (fun _ h => by cases h) (run.weaken fun _ _ hv => hv.prog (member ht fit hP)) u hu frames
      _ heap hh hframes
  | armsDone =>
    intro _ s hg σ ρ _ _ P hP body done ok run u hu frames c heap hh hframes
    exact outSafe_next.mpr (run u hu _ heap hh (hframes.handler hP (hg.mono hu) fun arm ha => (ok arm ha).mono hu))
  | @armsArm p Γ π f Q F S K t rest l ε U V W B hf hS hK hKt ht allowed _ ihf _ iht ihrest =>
    intro hp s hg σ ρ fit r P hP work done ok run u hu frames c heap hh hframes
    subst hp hK
    obtain ⟨PE, hPE, runE⟩ := Works.run ihf rfl s hg σ ρ fit r.left.left
    refine outSafe_next.mpr (runE u hu (.arms ρ t.erase rest.erase work done :: frames) heap hh
      (hframes.push (hg.mono hu) (fun _ => rfl) fun w hw _ frames hframes v heap c hh hv => ?_))
    have hws := le_trans hw hu
    obtain ⟨e, _, hv⟩ := hv.prog (member hf fit hPE)
    rw [hPE.unique ⟨0, .effect _ _⟩] at hv
    obtain ⟨n, Q', R', _, rfl, hslot, jQ, jR⟩ := hv
    refine ihrest rfl w (hg.mono hws) σ ρ fit (r.right.mono hws) P hP work (done ++ [(n, t.erase)]) (fun arm ha => ?_)
      (fun x hx => run x (le_trans hx hws)) w (le_refl w) frames c heap hh hframes
    rcases List.mem_append.mp ha with ha | ha
    · exact (ok arm ha).mono hws
    cases List.mem_singleton.mp ha
    refine ⟨Q', R', hslot, fun x hx q v inner used hreq hused continues => ?_⟩
    obtain ⟨PQ, hPQ, hq, later⟩ := hreq
    have hPQ : Means (Q.subst σ) PQ := hPQ.join jQ.symm
    have fit1 := single (π := .many) fit hPQ hq
    -- The continuation as a value of the type `K`.
    obtain ⟨PK, hPK⟩ := ofSort hKt fit1
    have form : (resumption S (B.shift 1)).subst (cons q σ) = resumption (S.subst (cons q σ)) (B.subst σ) := by
      show resumption _ ((B.shift 1).subst (cons q σ)) = _
      rw [same_type_cons]
    have same : PK = .resumption (S.subst (cons q σ)) (B.subst σ) := (form ▸ hPK).unique ⟨0, .resumption _ _⟩
    subst same
    have answer : Join (S.subst (cons q σ)) (answerTo R' q) := by
      have h : Join _ (answerTo ((F.shift 1).subst (cons q σ)) q) := hS.join fit1.fills
      rw [same_type_cons] at h
      exact h.trans (jR.node (.refl _))
    have memK : (Meaning.resumption (S.subst (cons q σ)) (B.subst σ)) (address used) := ⟨used, .refl _⟩
    have realK : x.Later fun y => (Meaning.resumption (S.subst (cons q σ)) (B.subst σ)).real y (address used) (.resume inner used) :=
      fun j hj => ⟨inner, used, answerTo R' q, B.subst σ, .refl _, rfl, hused, answer, .refl _, continues j hj⟩
    have env1 := fresh (U := V.outside) (π := .many) (val := none) (v := v) (r.left.right.mono (le_trans hx hws)) hPQ rfl fun _ => later
    have env2 := fresh (U := V) (π := π) (val := none) (v := .resume inner used) env1 hPK allowed fun _ => realK
    have fit2 := single (π := π) fit1 hPK memK
    have hP' : Means ((B.shift 2).subst (cons (address used) (cons q σ))) P := by rw [shift_cons, shift_cons, shift_zero]; exact hP
    exact ((iht rfl).2 x (hg.mono (le_trans hx hws)) _ _ fit2 env2 P hP').weaken fun _ _ hv => hv.prog (member ht fit2 hP')
  | @iteTotal p Γ b _ _ t u B ε U V W hb hP hQ ht hV hel hW hr ihb iht ihu _ =>
    subst hP hQ
    intro hp
    refine ⟨fun σ f => ?_, fun s hg σ ρ f r P hP => ?_⟩
    · cases ε with
      | total => obtain ⟨P, hP, _⟩ := sound hdata (.iteTotal hb rfl rfl ht hV hel hW hr) rfl σ f; exact ⟨P, hP⟩
      | prog => exact sound hdata hr rfl σ f
    obtain ⟨PB, hPB, run⟩ := Works.run ihb hp s hg σ ρ f r.left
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
      refine outSafe_next.mpr ((iht hp).2 w (hg.mono hle) _ (.hole :: ρ) (branch f hx) (hidden r.first hV) P hP w (le_refl w) frames heap hh
        (hf.weaken fun _ _ hv => hv.join hP ?_))
      rw [← subst_cons]
      exact ((start _).trans (.one (.iteTrue rfl rfl (.refl _)))).symm
    | false =>
      rw [test_false rfl]
      rw [← same_type_cons B (proof (atom .refl)) σ] at hP
      refine outSafe_next.mpr ((ihu hp).2 w (hg.mono hle) _ (.hole :: ρ) (branch f hx) (hidden r.second hW) P hP w (le_refl w) frames heap hh
        (hf.weaken fun _ _ hv => hv.join hP ?_))
      rw [← subst_cons]
      exact ((start _).trans (.one (.iteFalse rfl rfl (.refl _)))).symm
  | @iteTruthy p Γ b A _ _ t u B ε U V W hA hb hP hQ ht hV hel hW hr _ ihb iht ihu _ =>
    subst hP hQ
    intro hp
    refine ⟨fun σ f => ?_, fun s hg σ ρ f r P hP => ?_⟩
    · cases ε with
      | total => obtain ⟨P, hP, _⟩ := sound hdata (.iteTruthy hA hb rfl rfl ht hV hel hW hr) rfl σ f; exact ⟨P, hP⟩
      | prog => exact sound hdata hr rfl σ f
    obtain ⟨PB, hPB, run⟩ := Works.run ihb hp s hg σ ρ f r.left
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
      refine outSafe_next.mpr ((iht hp).2 w (hg.mono hle) _ (.hole :: ρ) (branch f result) (hidden r.first hV) P hP w (le_refl w) frames heap hh
        (hf.weaken fun _ _ hv => hv.join hP ?_))
      rw [← subst_cons]
      exact ((start _).trans (.one (.iteTrue hz hT (.refl _)))).symm
    | false =>
      rw [hT] at result same
      rw [test_false same]
      rw [← same_type_cons B (proof (atom .refl)) σ] at hP
      refine outSafe_next.mpr ((ihu hp).2 w (hg.mono hle) _ (.hole :: ρ) (branch f result) (hidden r.second hW) P hP w (le_refl w) frames heap hh
        (hf.weaken fun _ _ hv => hv.join hP ?_))
      rw [← subst_cons]
      exact ((start _).trans (.one (.iteFalse hz hT (.refl _)))).symm
  | @iteProg p Γ b A _ t u B ε U V W _ hP ht hV hel hW hr ihb iht ihu _ =>
    subst hP
    intro hp
    refine ⟨sound hdata hr rfl, fun s hg σ ρ f r P hP => ?_⟩
    obtain ⟨PB, hPB, run⟩ := Works.run ihb hp s hg σ ρ f r.left
    refine push_run hg (frame := .test ρ (node .branches (.bind .branch hole t.erase) (.bind .branch hole u.erase))) (fun _ _ => rfl) (fun _ => rfl) run fun w hle _ frames hf v heap c hh _ => ?_
    have r := r.right.mono hle
    have f' := branch (test := yes) (b := true) f (.refl _)
    rw [← same_type_cons B (proof (atom .refl)) σ] at hP
    cases hT : State.truthy v with
    | true =>
      rw [test_true hT]
      exact outSafe_next.mpr ((iht hp).2 w (hg.mono hle) _ (.hole :: ρ) f' (hidden r.first hV) P hP w (le_refl w) frames heap hh
        (hf.weaken fun _ _ hv => hv.prog (member ht f' hP)))
    | false =>
      rw [test_false hT]
      exact outSafe_next.mpr ((ihu hp).2 w (hg.mono hle) _ (.hole :: ρ) f' (hidden r.second hW) P hP w (le_refl w) frames heap hh
        (hf.weaken fun _ _ hv => hv.prog (member hel f' hP)))
  | absurd hA hq _ _ =>
    intro _
    refine ⟨fun σ f => ofSort hA f, fun s hg σ ρ f _ _ _ => ?_⟩
    obtain ⟨P, hP, hq⟩ := sound hdata hq rfl σ f
    rw [hP.unique ⟨0, .falsum⟩] at hq
    exact hq.elim
  | ctor h hC =>
    intro _
    have facts := (hdata _ _ h).ctors _ _ hC
    obtain ⟨P', hP', _, real⟩ := facts.typed
    refine ⟨fun σ _ => ⟨P', by rw [facts.closed.shift_eq, facts.closed.subst_eq]; exact hP'⟩, fun s hg σ ρ _ _ P hP => ?_⟩
    rw [facts.closed.shift_eq, facts.closed.subst_eq] at hP
    cases hP.unique hP'
    exact .value hg (v := .ctor _ _ _) (fun _ => rfl) fun u hu _ => real u (hg.mono hu)
  | @isData _ _ d =>
    intro _
    obtain ⟨R, hR⟩ := isData_type
    have hT : Means (pi .many (base .any) (ret .total (base .bool))) (.function false 1 R) := ⟨0, .function rfl hR⟩
    refine ⟨fun σ _ => ⟨_, hT⟩, fun s hg σ ρ _ _ P hP => ?_⟩
    cases Means.unique hP hT
    exact .value hg (v := .isData d) (fun _ => rfl) fun u _ _ => ⟨⟨_, _, .refl _, rfl, rfl⟩, rfl, isData_real d ⟨0, hR⟩ u⟩
  | casesDone => intro _ i C h; simp at h
  | casesCase hT _ _ ih ihs =>
    intro hp i C h
    cases i with
    | zero => cases h; exact ⟨_, _, hT, rfl, rfl, fun s hg σ ρ f r => (ih hp).2.2 s hg σ ρ f r.first⟩
    | succ i =>
      obtain ⟨T, arm, h1, h2, h2', h3⟩ := ihs hp i C h
      refine ⟨T, arm, h1, h2, h2', fun s hg σ ρ f r => ?_⟩
      have := h3 s hg σ ρ f r.second
      rwa [Nat.add_assoc, Nat.add_comm 1 i] at this
  | @matchTotal p Γ v d ps arms B _ ε U V D hD frozen hv hs hB _ ihv ihs _ _ =>
    intro hp
    subst hp
    refine ⟨fun σ f => ofSort hB f, fun s hg σ ρ f r PB hPB => ?_⟩
    obtain ⟨P, hP, run⟩ := Works.run ihv rfl s hg σ ρ f r.left
    refine push_run hg (frame := .cases ps.argCount ρ arms.erase) (fun _ _ => rfl) (fun _ => rfl) run
      fun u hu _ frames hf x heap c hh hx => ?_
    refine run_match (hdata _ _ hD) (n := Γ.length) (ε := ε) (w := some v) hP hPB (hg.mono hu) hx (fun i C hC => ?_) (.inr ⟨frozen, fun made j w hw => by cases hw; exact j⟩) hf
      (fun i C arm as fs harm hps has drop h mem t y hy => ?_) c hh
    · obtain ⟨T, arm, h1, h2, h2', h3⟩ := ihs rfl i C hC
      obtain ⟨T', arm', h1', h2'', h4⟩ := sound hdata hs i C hC
      rw [h1] at h1'
      cases h1'
      rw [h2] at h2''
      cases h2''
      rw [Nat.zero_add] at h3 h4
      exact ⟨T, arm, h1, h2, h2', fun R hR => ⟨h4 σ f R hR, h3 u (hg.mono hu) σ ρ f (r.right.mono hu) R hR⟩⟩
    · refine Out.join hPB hy (Join.symm ?_)
      have := (Join.node (g := .mat ps.argCount) ⟨_, h, .refl _⟩ (.refl (arms.subst σ))).trans
        (.one (.caseOf (n := ps.argCount) has (nthCase_subst σ harm) (.refl _) (.refl _)))
      rwa [drop frozen] at this
  | @matchProg p Γ v d ps arms B δ ε U V D hD hv hs hr ihv ihs _ =>
    intro hp
    subst hp
    refine ⟨sound hdata hr rfl, fun s hg σ ρ f r PB hPB => ?_⟩
    obtain ⟨P, hP, run⟩ := Works.run ihv rfl s hg σ ρ f r.left
    refine push_run hg (frame := .cases ps.argCount ρ arms.erase) (fun _ _ => rfl) (fun _ => rfl) run
      fun u hu _ frames hf x heap c hh hx => ?_
    obtain ⟨b, _, hx⟩ := hx.prog (member hv f hP)
    refine run_match (hdata _ _ hD) (n := Γ.length) (ε := ε) (w := none) hP hPB (hg.mono hu) hx (fun i C hC => ?_) (.inl fun made w hw => by cases hw) hf
      (fun i C arm as fs harm hps has drop h mem t y hy => hy.prog mem) c hh
    obtain ⟨T, arm, h1, h2, h2', h3⟩ := ihs rfl i C hC
    obtain ⟨T', arm', h1', h2'', h4⟩ := sound hdata hs i C hC
    rw [h1] at h1'
    cases h1'
    rw [h2] at h2''
    cases h2''
    rw [Nat.zero_add] at h3 h4
    exact ⟨T, arm, h1, h2, h2', fun R hR => ⟨h4 σ f R hR, h3 u (hg.mono hu) σ ρ f (r.right.mono hu) R hR⟩⟩
  | @field p Γ v d ps C T i π A U D hD hC hv hT hA erased cell ihv =>
    intro hp
    subst hp
    have hπ : π ≠ .erased := fun h => by cases erased h
    have value {σ : Nat → Term} (f : Fits Γ σ) {P : Meaning} (hP : Means ((dataType d ps).subst σ) P) :=
      field_value (hdata _ _ hD) hC hT hA cell hP (member hv f hP rfl)
    refine ⟨fun σ f => ?_, fun s hg σ ρ f r Q hQ => ?_⟩
    · obtain ⟨P, hP, _⟩ := sound hdata hv rfl σ f
      obtain ⟨Q, hQ, _⟩ := value f hP
      exact ⟨Q, hQ⟩
    obtain ⟨P, hP, run⟩ := Works.run ihv rfl s hg σ ρ f r
    obtain ⟨Q', hQ', _, hle, real⟩ := value f hP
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
  | @fieldProg p Γ v d ps C T i π A δ U D hD hC hv hT hA hπ _ hr ihv _ =>
    intro hp
    subst hp
    refine ⟨sound hdata hr rfl, fun s hg σ ρ f r Q hQ => ?_⟩
    obtain ⟨P, hP, run⟩ := Works.run ihv rfl s hg σ ρ f r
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
  | @setField p Γ v a d ps C T i π A δ ε U V D hD hC hv hT hA hcell ha ihv iha =>
    intro hp
    subst hp
    refine ⟨fun σ _ => ⟨_, 0, .base .void⟩, fun s hg σ ρ f r Q hQ => ?_⟩
    obtain ⟨P, hP, run⟩ := Works.run ihv rfl s hg σ ρ f r.left
    obtain ⟨hle, real⟩ := plain_field_value (hdata _ _ hD) hC hT hA hP
    refine push_run hg (frame := .setField i ρ a.erase) (fun _ _ => rfl) (fun _ => rfl) run fun u hu _ frames hf x heap c hh hx => ?_
    have hgu := hg.mono hu
    obtain ⟨PA, hPA, runA⟩ := Works.run iha rfl u hgu σ ρ f ((r.right.inside (by decide)).mono hu)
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
        if State.isLocked heap m then State.fail ⟨c, frames, heap⟩ "immutable" else .next ⟨.value (.lit .void), frames, heap.set m y⟩ := by
      simp only [State.resume, at_i]
    rw [step]
    split
    · exact hf.fail hh c "immutable"
    have fine := hgw.write hh hslot (.inr ((hPA.join j).holds (hy.prog (member ha f hPA))))
    rw [Means.base_inv (b := .void) hQ] at hf
    exact outSafe_next.mpr (hf.value fine fun _ _ => ⟨lit .void, .refl _, .refl _, _, .refl _, rfl⟩)
  | @downData p Γ x q d ps U D hD hT hx hq hr ihx _ _ =>
    intro hp
    refine ⟨sound hdata hr rfl, fun s hg σ ρ f r Q hQ => ?_⟩
    obtain ⟨P, hP, run⟩ := Works.run ihx hp s hg σ ρ f r
    obtain ⟨E, hE, hq⟩ := sound hdata hq rfl σ f
    rw [hE.unique ⟨0, .eq _ _ _⟩] at hq
    refine run.weakenFrom fun u v hu hv => ?_
    rw [Means.base_inv (b := .any) hP] at hv
    obtain ⟨args, closed⟩ := anyArgs_closed hT
    have hQ : Means (dataType d (ps.subst σ)) Q := hQ
    rw [closed] at hQ
    exact any_data (hdata _ _ hD) hT args (hg.mono hu) hv hq hQ
  | asProg ht hr iht _ =>
    intro hp
    refine ⟨sound hdata hr rfl, fun s hg σ ρ f r P hP => ?_⟩
    exact ((iht hp).2 s hg σ ρ f r P hP).weaken fun _ _ hv => hv.prog (member ht f hP)
  | @fix p Γ F T measure A o _ U hT total fits hmeasure hF _ _ ihF =>
    intro hp
    refine ⟨fun σ f => (sound hdata (.fix hT total fits hmeasure hF) rfl σ f).imp fun _ h => h.1, fun s hg σ ρ f r P hP => ?_⟩
    obtain ⟨PF, hPF, run⟩ := Works.run ihF hp s hg σ ρ f (r.inside (by decide))
    refine push_run hg (frame := .fix T.pis) (fun _ _ => rfl) (fun _ => rfl) run fun w hle _ frames hf v heap c hh hv => ?_
    have mem := member hF f hPF rfl
    obtain ⟨b, hb⟩ := (total.addLast .many (selfType o measure T)).ending
    obtain ⟨RF, hRF, rfl⟩ := hPF.function_inv (ending_subst hb)
    obtain ⟨b', hbT⟩ := total.ending
    obtain ⟨RT, hRT, rfl⟩ := hP.function_inv (ending_subst hbT)
    have hgw := hg.mono hle
    refine outSafe_next.mpr (hf.value hh fun k hk => ⟨⟨_, _, .refl _, rfl, rfl⟩, rfl, ?_⟩)
    have hle := upto_le (s := w) (Nat.le_of_lt hk)
    exact fix_real total fits (fun as τ B hi => sound hdata hmeasure rfl τ (Fits.scope hi f)) hRF mem.2 (hgw.mono hle)
      (hRF.real_mono hv.2.2 hle) hRT
  | @cast p Γ t q A a b _ ε U B ht hq hB iht _ _ =>
    intro hp
    refine ⟨fun σ f => ofSort hB f, fun s hg σ ρ f r Q hQ => ?_⟩
    obtain ⟨E, hE, eq⟩ := sound hdata hq rfl σ f
    rw [hE.unique ⟨0, .eq _ _ _⟩] at eq
    have eq : Join (a.subst σ) (b.subst σ) := eq
    have hP : Means ((B.inst a).subst σ) Q := by
      rw [inst_subst] at hQ ⊢
      exact hQ.join (join_inst (B.subst (liftSubst σ)) eq).symm
    exact ((iht hp).2 s hg σ ρ f r Q hP).weaken fun _ _ hv => Out.join hQ hv (Join.one (.down (.refl _))).symm
  | conv _ e hB iht _ =>
    intro hp
    refine ⟨fun σ f => ofSort hB f, fun s hg σ ρ f r P hP => ?_⟩
    exact (iht hp).2 s hg σ ρ f r P (hP.join (e.join f.fills).symm)
  | @up p Γ t A B _ ε U ht hs hB iht _ _ =>
    intro hp
    refine ⟨fun σ f => ofSort hB f, fun s hg σ ρ f r Q hQ => ?_⟩
    obtain ⟨P, hP, run⟩ := Works.run iht hp s hg σ ρ f r
    have fits := sound hdata hs σ f P Q hP hQ
    have mem := member ht f hP
    refine run.weakenFrom fun i v hi hv => ?_
    have hi := hg.mono hi
    refine Out.join hQ ?_ (Join.one (.up (.refl _))).symm
    cases ε with
    | total => exact fits.2 i _ v hi (mem rfl) hv
    | prog => obtain ⟨a, ha, hv⟩ := hv; exact ⟨a, fits.1 a ha, fits.2 i a v hi ha hv⟩
  | @widen p Γ t A B _ ε U ht hw hB iht _ _ =>
    intro hp
    refine ⟨fun σ f => ofSort hB f, fun s hg σ ρ f r Q hQ => ?_⟩
    obtain ⟨P, hP, run⟩ := Works.run iht hp s hg σ ρ f r
    refine run.weakenFrom fun i v hi hv => ?_
    have move := sound hdata hw (i.steps + 1) σ f P Q hP hQ
    obtain ⟨a, ha, hv⟩ : P.Prog i v := by
      cases ε with
      | total => exact ⟨_, member ht f hP rfl, hv⟩
      | prog => exact hv
    obtain ⟨b, hb, move⟩ := move a ha
    exact ⟨b, hb, move i v (hg.mono hi) (Nat.lt_succ_self _) hv⟩
  | down hx narrows hq ihx _ =>
    intro hp
    refine ⟨fun σ f => ?_, fun s hg σ ρ f r Q hQ => ?_⟩
    · obtain ⟨Q, hQ, _⟩ := sound hdata (.down hx narrows hq) rfl σ f
      exact ⟨Q, hQ⟩
    obtain ⟨P, hP, run⟩ := Works.run ihx hp s hg σ ρ f r
    obtain ⟨E, hE, hq⟩ := sound hdata hq rfl σ f
    rw [hE.unique ⟨0, .eq _ _ _⟩] at hq
    obtain ⟨Q', hQ', _, real⟩ := (narrows.subst σ).sound hP (member hx f hP rfl) hq
    cases hQ.unique hQ'
    exact run.weaken fun i v hv => Out.join (ε := .total) hQ (real i v hv) (Join.one (.down (.refl _))).symm
  | @guard p Γ t h B δ ε U V ht hh' hr iht ihh _ =>
    intro hp
    refine ⟨sound hdata hr rfl, fun s hg σ ρ f r P hP => ?_⟩
    have run := (iht hp).2 s hg σ ρ f r.left P hP
    refine .first hg fun w hw _ frames heap hh hf => ?_
    refine outSafe_next.mpr (run w hw (.guard ρ h.erase :: frames) heap hh
      (Accepts.extend (fun _ => rfl) (fun x hx k hk frames hf heap hh => ⟨fun c e he => ?_, fun v hv => ?_⟩) hf))
    · -- An error goes to the handler.
      obtain ⟨b, he⟩ := he
      have hany : Means ((base .any).subst σ) (baseMeaning .any) := ⟨0, .base .any⟩
      obtain ⟨y, z, h1, h2, _⟩ := he.agrees
      have hb : baseMeaning .any b := ⟨y, z, h1, h2⟩
      have f' := single (π := .many) f hany hb
      have hxs := le_trans hx hw
      have env := fresh (π := .many) (val := none) (v := e) (r.right.mono hxs) hany rfl fun _ => (AnyReal.lasting b e).after hk he
      rw [← same_type_cons B b σ] at hP
      exact outSafe_next.mpr ((ihh hp).2 x (hg.mono hxs) _ (e :: ρ) f' env P hP x (le_refl x) frames heap hh
        (hf.weaken fun _ _ hv => hv.prog (member hh' f' hP)))
    · have hle : k ≤ x.steps := by omega
      refine .of_step fun m hm => ?_
      cases hk.symm.trans hm
      exact outSafe_next.mpr ((hf.mono (upto_le hle)).value ((hg.mono (le_trans hx hw)).pass hh hle)
        ((hP.prog_lasting v).later (hv.prog (member ht f hP))))
  | @assert p Γ t A b ε U ht hs iht _ =>
    intro hp
    refine ⟨fun σ _ => ⟨_, 0, .base b⟩, fun s hg σ ρ f r P hP => ?_⟩
    obtain ⟨PA, hPA, run⟩ := Works.run iht hp s hg σ ρ f r
    have fits := sound hdata hs σ f PA _ hPA ⟨0, .base .any⟩
    refine push_run hg (frame := .assert b) (fun _ _ => rfl) (fun _ => rfl) run fun u hu _ frames hf v heap c hh hv => ?_
    obtain ⟨a, ha, hv⟩ := hv.prog (member ht f hPA)
    have any : AnyReal u a v := fits.2 _ a v (hg.mono hu) ha hv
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
    refine ⟨fun σ _ => ⟨_, 0, .base .any⟩, fun s hg σ ρ fit r P hP => ?_⟩
    obtain ⟨PF, hPF, run⟩ := Works.run ihf rfl s hg σ ρ fit r.left
    obtain ⟨closed, R, hR, mem, real⟩ := hT.calls σ
    rw [← closed] at hR
    refine push_run hg (frame := .callee true ρ as.erase) (fun _ _ => rfl) (fun _ => rfl) run fun u hu _ frames hframes v heap c hh hv => ?_
    obtain ⟨g, _, hv⟩ := hv.prog (member hf fit hPF)
    rw [Means.base_inv (b := .any) hPF] at hv
    have call : R.real u (fun as => app g as) (callFrom true v []) :=
      real u _ _ fun t ht vs hvs frames hf c heap hh => (anyReal_iff.mp hv).2.2.2 t ht vs hvs frames hf c heap hh
    refine ihas rfl u (hg.mono hu) σ ρ fit (r.right.mono hu) R hR _ (mem _) true v [] call P hP u (le_refl u) frames c heap hh
      (hframes.weaken fun j x hx => hx.prog fun hε => ?_)
    obtain ⟨P', hP', h⟩ := (sound hdata has).2 hε σ fit R hR _ (mem fun as => app g as)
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

end Typekernel

namespace Typekernel

open Term Stage

/-- **S1 and S3.** An accepted program never uses a value against its type, and never reads anything erased. This
covers all rules. `Modules.lean` adds definitions. -/
theorem never_wrong {M : Module} (hM : M.Good) {t A : Term} {ε : Mode} {U : Uses}
    (h : Ok M (.term .runtime [] t A ε U)) (n : Nat) : t.run n ≠ .wrong := by
  let _ : Decls := ⟨M.data⟩
  let s := start (n + 1)
  have env : Env s [] var [] U := fun i hi => absurd (scoped_of_ok h i (Nat.zero_le i)) hi
  obtain ⟨P, _, run⟩ := Works.run (works (facts_of_good hM (fun _ _ h => h) hM.wide) h) rfl s (start_good _) var [] (.nil _) env
  exact run s (le_refl s) [] [] (start_fine _) (accepts_nil s _) n (Nat.lt_succ_self n)

end Typekernel
