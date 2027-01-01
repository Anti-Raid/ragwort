import Typekernel.Live.Wide

/-!
# Running programs with typed equality: values of a wider type

`sound` says for `sub` that the terms of a type are terms of the wider one. This file says the same about the values at run time, and what may enter `Any`.
-/

namespace Typekernel.Core.Live

set_option linter.unusedSectionVars false

variable [Decls]

open Term Stage
open Typekernel.Interp (IsTele)

/-- What running a program needs to know about the declarations. -/
structure Ready (M : Module) : Prop where
  facts : Facts M
  /-- All declarations say the truth about parameters that may get wider. -/
  wide : CovariantDecls
  /-- A type that claims to be safe is safe if its parameters are. -/
  safe : ∀ d D, M.data d = some D → D.safe = true → ∀ n ps, IsArgs ps → SafeList n D.exact ps → SafeBelow n (dataType d ps)
  /-- A constructor makes values of its data type. -/
  ctor : ∀ d D, M.data d = some D → ∀ (c : Nat) (C : Ctor), D.ctors[c]? = some C → ∀ P, Means C.ty P → ∀ s : Stage, s.Genuine →
    P.real s (atom (.ctor d c C.cells)) (.ctor d c C.cells)

/-- What a judgment about wider types says at run time. -/
def Promise : Judg → Prop
  | .sub Γ A B => ∀ σ, Fits Γ σ → ∀ P Q, Means (A.subst σ) P → Means (B.subst σ) Q → ∀ s a v, s.Genuine → P a → P.real s a v → Q.real s a v
  | .subTele Γ T T' => ∃ n, T.ending = some (false, n) ∧ T'.ending = some (false, n) ∧
      ∀ σ, Fits Γ σ → ∀ R0 R R', Core.Calls (T.subst σ) R0 → Calls (T.subst σ) R → Calls (T'.subst σ) R' → ∀ k, R0 k k → ∀ s c, s.Genuine →
        R.real s k c → R'.real s k c
  | .wide Γ A B => ∀ n σ, Fits Γ σ → Widens n (A.subst σ) (B.subst σ)
  | .wideArgs Γ covariant as bs => IsArgs as ∧ IsArgs bs ∧ ∀ n σ, Fits Γ σ → Similar n (.args covariant (as.subst σ) (bs.subst σ))
  | .wideTele Γ T T' => FunType .prog T ∧ FunType .prog T' ∧ (∃ e, T.ending = some e ∧ T'.ending = some e) ∧ ∀ n σ, Fits Γ σ →
      ∀ R R', Calls (T.subst σ) R → Calls (T'.subst σ) R' → ∀ s k k' c, s.Genuine → s.steps < n → R.real s k c → R'.real s k' c
  | .anySafe Γ A => ∀ n σ, Fills Γ σ → SafeVars n Γ σ → SafeBelow n (A.subst σ)
  | .safeArgs Γ exact as => IsArgs as ∧ ∀ n σ, Fills Γ σ → SafeVars n Γ σ → SafeList n exact (as.subst σ)
  | _ => True

/-- Programs are not compared in types. -/
theorem prog_members {T : Term} (hT : FunType .prog T) {P : Core.Meaning} (hP : Core.Means T P) {a : Term} (ha : IsFunction a) : P a a := by
  obtain ⟨n, hb⟩ := hT.ending
  obtain ⟨R, ⟨l, hR⟩, rfl⟩ := hP.function_inv hb
  exact flat_iff.mpr ⟨fun _ => ⟨ha, ha⟩, hR.prog_all hT _ _⟩

theorem SafeBelow.nullable {n : Nat} {A : Term} (h : SafeBelow n A) : SafeBelow n (nullable A) := by
  refine ⟨fun P ⟨l, hP⟩ a ha => ?_, fun P hP s a v hg hs _ hv => ?_, .none fun T' h => by obtain ⟨_, _, rfl, _, _⟩ := Steps.node_inv rfl h; rfl, .none fun T' h => by obtain ⟨_, _, rfl, _, _⟩ := Steps.node_inv rfl h; rfl⟩
  · obtain ⟨Q, hQ, rfl⟩ := hP.nullable_inv
    rcases ha with ha | ha
    · exact ⟨_, _, ha, rfl⟩
    · exact h.canon Q ⟨l, hQ⟩ a ha
  obtain ⟨l, hP⟩ := hP
  obtain ⟨Q, hQ, rfl⟩ := hP.nullable_inv
  rcases hv with ⟨ha, rfl⟩ | ⟨ha, hv⟩
  · exact (anyReal_lit s .nil).join ⟨_, .refl _, ha⟩
  · exact h.enters Q ⟨l, hQ⟩ s a v hg hs ha hv

theorem SafeBelow.box (n : Nat) : SafeBelow n (boxOf (base .any)) := by
  refine ⟨fun P hP a ha => by rw [hP.unique ⟨0, .boxOf _ _⟩] at ha; obtain ⟨_, ha⟩ := ha; exact ⟨_, _, ha, rfl⟩, fun P hP s a v _ _ _ hv => ?_, .none fun T' h => by obtain ⟨_, _, rfl, _, _⟩ := Steps.node_inv rfl h; rfl, .none fun T' h => by obtain ⟨_, _, rfl, _, _⟩ := Steps.node_inv rfl h; rfl⟩
  rw [hP.unique ⟨0, .boxOf _ _⟩] at hv
  obtain ⟨_, _, h, rfl, hw, j⟩ := hv
  refine anyReal_iff.mpr ⟨⟨_, _, h, rfl, rfl⟩, fun _ _ _ h => (by cases h),
    ⟨fun _ h => (by cases h; exact ⟨_, hw, j.of_base⟩), fun _ h => (by cases h), fun _ _ _ h => (by cases h)⟩, fun t _ vs _ frames hf c heap hh => ?_⟩
  obtain ⟨message, hm⟩ := wrong_count ⟨c, frames, heap⟩ (v := .box _) (vs := vs) (by simp [Value.arity])
  rw [hm]
  exact hf.fail hh c message

theorem SafeVars.next {n : Nat} {Γ : Ctx} {σ : Nat → Term} {e : Entry} (f : SafeVars n Γ σ) {a : Term} (ha : e.safe = true → SafeBelow n a) :
    SafeVars n (e :: Γ) (cons a σ) := by
  intro i e' hi hs hv
  cases i with
  | zero => cases hi; exact ha hs
  | succ i => exact f i e' hi hs hv

/-- A term of a type is a term of each wider type. -/
theorem wider {M : Module} (hM : Facts M) {Γ : Ctx} {A B : Term} (h : Ok M (.sub Γ A B)) {σ : Nat → Term} (f : Fits Γ σ) {P Q : Meaning}
    (hP : Means (A.subst σ) P) (hQ : Means (B.subst σ) Q) {a : Term} (ha : P a) : Q a := by
  obtain ⟨P0, h0⟩ := hP.known
  obtain ⟨Q0, h1⟩ := hQ.known
  exact (hQ.mem h1 a).mpr (sound hM h σ f.suits.fits P0 Q0 h0 h1 a a ((hP.mem h0 a).mp ha))

/-- **A value of a type is a value of each wider type.** -/
theorem fitting {M : Module} (hM : Ready M) {j : Judg} (h : Ok M j) : Promise j := by
  have wider {Γ : Ctx} {A B : Term} (h : Ok M (.sub Γ A B)) {σ : Nat → Term} (f : Fits Γ σ) {P Q : Meaning} (hP : Means (A.subst σ) P)
      (hQ : Means (B.subst σ) Q) {a : Term} (ha : P a) : Q a := wider hM.facts h f hP hQ ha
  induction h with
  | subEqual e =>
    intro σ f P Q hP hQ
    cases (hP.join (e.join f.fills)).unique hQ
    exact fun _ _ _ _ _ h => h
  | subSame h =>
    intro σ f P Q hP hQ
    cases (same_means hM.facts h f hP).unique hQ
    exact fun _ _ _ _ _ h => h
  | subTrans hB h1 _ _ ih1 ih2 =>
    intro σ f P Q hP hQ s a v hs ha hv
    obtain ⟨P', hP'⟩ := of_sort hM.facts hB f
    exact ih2 σ f _ _ hP' hQ s a v hs (wider h1 f hP hP' ha) (ih1 σ f _ _ hP hP' s a v hs ha hv)
  | subNever =>
    intro σ f P Q hP _ _ _ _ _ h
    rw [Means.base_inv (b := .never) hP] at h
    exact h.elim
  | @subBase _ a b h =>
    intro σ f P Q hP hQ n x v _ hx hv
    rw [Means.base_inv (b := a) hP] at hx hv
    rw [Means.base_inv (b := b) hQ]
    have ha : a ≠ .any := by rintro rfl; cases h
    have hb : b ≠ .any := by rintro rfl; cases a <;> cases h
    have mem : baseMem b x := by
      obtain ⟨l, hl, hx⟩ := (baseMem_iff ha).mp hx
      exact (baseMem_iff hb).mpr ⟨l, Base.within_holds h hl, hx⟩
    have : ∃ l, Steps x (lit l) ∧ v = .lit l := by cases a <;> first | exact absurd rfl ha | exact hv.2
    cases b <;> first | exact absurd rfl hb | exact ⟨mem, this⟩
  | subNil =>
    intro σ f P Q hP hQ n a v _ ha hv
    rw [Means.base_inv (b := .nil) hP] at ha hv
    obtain ⟨_, hQ⟩ := hQ
    obtain ⟨_, _, rfl⟩ := hQ.nullable_inv
    obtain ⟨_, l, hl, rfl⟩ := hv
    exact .inl ⟨ha, lit_of_agrees ⟨_, _, hl, rfl, rfl⟩ ha⟩
  | subSuch =>
    intro σ f P Q ⟨l, hP⟩ hQ
    obtain ⟨P', hP', rfl⟩ := hP.such_inv
    cases Means.unique ⟨l, hP'⟩ hQ
    exact fun _ _ _ _ _ h => h.2
  | subSome =>
    intro σ f P Q hP hQ
    obtain ⟨_, hQ⟩ := hQ
    obtain ⟨Q, hQ', rfl⟩ := hQ.nullable_inv
    cases hP.unique ⟨_, hQ'⟩
    exact fun _ _ _ _ ha h => .inr ⟨ha, h⟩
  | @subResumption Γ R B =>
    intro σ f P Q hP hQ s a v hs _ hv
    rw [hP.unique ⟨0, .resumption _ _⟩] at hv
    obtain ⟨_, C, _, hC, rfl⟩ := hQ.function_inv (b := false) (n := 1) rfl
    obtain ⟨inner, used, R', B', ha, rfl, hw, jR, jB, go⟩ := hv
    refine ⟨⟨_, _, ha, rfl, rfl⟩, rfl, hC.pi_intro_real fun P1 hP1 b hb C1 h t ht x hx => ?_⟩
    obtain ⟨P2, hP2, rfl⟩ := h.retProg
    have hP2 : Means (((B.shift 1).subst (liftSubst σ)).inst b) P2 := hP2
    rw [subst_cons, shift_cons, shift_zero] at hP2
    intro u hu outer ho c heap checked hh
    have hgu := hs.mono (Stage.le_trans hu ht)
    refine go u (Stage.le_trans hu ht) used (Stage.lookup (Stage.le_trans hu ht) hw) x ?_ outer (ho.answered hgu (Stage.le_refl u) (hP2.same jB)) c heap
      checked hh
    exact hgu.value.mpr ⟨P1, b, hP1.same jR, hb, ((hx.resolve_left fun h => by cases h.1).2).mono (hP1.good.2.2 b x) hu⟩
  | subNullable h ih =>
    intro σ f P Q hP hQ n a v hn _ hv
    obtain ⟨_, hP⟩ := hP
    obtain ⟨_, hQ⟩ := hQ
    obtain ⟨P, hP', rfl⟩ := hP.nullable_inv
    obtain ⟨Q, hQ', rfl⟩ := hQ.nullable_inv
    exact hv.imp id fun hv => ⟨wider h f ⟨_, hP'⟩ ⟨_, hQ'⟩ hv.1, ih σ f P Q ⟨_, hP'⟩ ⟨_, hQ'⟩ n a v hn hv.1 hv.2⟩
  | subNested =>
    intro σ f P Q hP hQ n a v hn _ hv
    obtain ⟨_, hP⟩ := hP
    obtain ⟨_, hQ⟩ := hQ
    obtain ⟨_, inner, rfl⟩ := hP.nullable_inv
    obtain ⟨_, innermost, rfl⟩ := inner.nullable_inv
    obtain ⟨_, other, rfl⟩ := hQ.nullable_inv
    cases Means.unique ⟨_, innermost⟩ ⟨_, other⟩
    exact hv.elim .inl fun hv => hv.2
  | @subLevel _ l m hlm =>
    intro σ f P Q hP hQ n a v _ _ hv
    obtain ⟨_, hP⟩ := hP
    obtain ⟨_, _, rfl⟩ := hP.silent_inv (.sort _)
    exact hv.elim
  | subFunction _ ih =>
    intro σ f P Q hP hQ n a v hn ha hv
    obtain ⟨k, hT, hT', ih⟩ := ih
    obtain ⟨P', R, hP', hR, rfl⟩ := hP.function_inv (ending_subst hT)
    obtain ⟨_, R', _, hR', rfl⟩ := hQ.function_inv (ending_subst hT')
    obtain ⟨R0, hR0, rfl⟩ := hP'.function_inv (ending_subst hT)
    exact ⟨hv.1, hv.2.1, ih σ f R0 R R' hR0 hR hR' _ (flat_iff.mp ha).2 n _ hn hv.2.2⟩
  | @subRet _ δ ε _ _ fits h ih =>
    refine ⟨_, rfl, rfl, fun σ f R0 R R' hR0 hR hR' k hk n c hn hc => ?_⟩
    cases ε with
    | prog =>
      obtain ⟨Q, hQ, rfl⟩ := Calls.retProg hR'
      refine fun j hj frames hf => ?_
      cases δ with
      | prog =>
        obtain ⟨P, hP, rfl⟩ := Calls.retProg hR
        exact hc j hj frames (hf.weakenFrom fun i v hi ⟨a, ha, hv⟩ => ⟨a, wider h f hP hQ ha, ih σ f P Q hP hQ i a v (hn.mono (Stage.le_trans hi hj)) ha hv⟩)
      | total =>
        obtain ⟨P, hP, rfl⟩ := Calls.retTotal hR
        obtain ⟨P0, hP0, rfl⟩ := Core.Calls.retTotal hR0
        have hk := (hP.mem hP0 _).mpr hk
        exact hc j hj frames (hf.weakenFrom fun i v hi hv => ⟨_, wider h f hP hQ hk, ih σ f P Q hP hQ i _ v (hn.mono (Stage.le_trans hi hj)) hk hv⟩)
    | total =>
      cases δ with
      | prog => cases fits
      | total =>
        obtain ⟨P, hP, rfl⟩ := Calls.retTotal hR
        obtain ⟨Q, hQ, rfl⟩ := Calls.retTotal hR'
        obtain ⟨P0, hP0, rfl⟩ := Core.Calls.retTotal hR0
        have hk := (hP.mem hP0 _).mpr hk
        exact fun j hj frames hf => hc j hj frames (hf.weakenFrom fun i v hi hv => ih σ f P Q hP hQ i _ v (hn.mono (Stage.le_trans hi hj)) hk hv)
  | @subPi _ π _ _ _ _ _ hA' hA _ _ ihA ihT =>
    obtain ⟨n, hT, hT', ihT⟩ := ihT
    refine ⟨_, ending_pi hT, ending_pi hT', fun σ f R0 R R' hR0 hR hR' k hk n c hn hc => Calls.pi_intro_real hR' fun P hP a ha S' hS' m hm v hv => ?_⟩
    obtain ⟨Q, hQ⟩ : ∃ Q, Means _ Q := let ⟨l, h⟩ := hR; let ⟨Q, _, hQ, _⟩ := h.pi_inv; ⟨Q, l, hQ⟩
    have ha' := wider hA f hP hQ ha
    obtain ⟨S, hS, hr⟩ := Calls.pi_elim hR hQ ha'
    obtain ⟨Q0, hQ0, exist, _, elim⟩ := Core.Calls.pi hR0
    have ha0 := (hQ.mem hQ0 a).mp ha'
    obtain ⟨S0, hS0⟩ := exist a ha0
    have h := elim _ _ hk a a S0 ha0 hS0
    rw [subst_cons] at hS hS' hS0
    refine ihT _ (f.plain hP (same_sort hM.facts hA' f) ha) S0 S S' hS0 hS hS' _ h m _ (hn.mono hm) (hr n k c hc m hm v ?_)
    exact hv.imp id fun hv => ⟨hv.1, fun k hk => ihA σ f P Q hP hQ _ a v ((hn.mono hm).mono (Stage.upto_le (Nat.le_of_lt hk))) ha (hv.2 k hk)⟩
  | subAny _ _ _ ihs =>
    intro σ f P Q hP hQ n a v hn ha hv
    rw [Means.base_inv (b := .any) hQ]
    exact (ihs (n.steps + 1) σ f.fills (f.safeVars _)).enters _ hP n a v hn (Nat.lt_succ_self _) ha hv
  | @safeBase _ b =>
    intro _ σ _ _
    refine ⟨fun P hP a ha => ?_, fun P hP n a v hn _ _ hv => ?_, .none fun T' h => by rw [h.atom_inv]; rfl, .none fun T' h => by rw [h.atom_inv]; rfl⟩
    · rw [Means.base_inv (b := b) hP] at ha
      by_cases hb : b = .any
      · subst hb; exact ha
      · obtain ⟨l, _, h⟩ := (baseMem_iff hb).mp ha; exact ⟨_, _, h, rfl⟩
    rw [Means.base_inv (b := b) hP] at hv
    cases b with
    | any => exact hv
    | _ =>
      obtain ⟨_, l, hl, rfl⟩ := hv
      exact (anyReal_lit n l).join ⟨_, .refl _, hl⟩
  | safeEqual e _ ih =>
    intro n σ f g
    exact (ih n σ f g).join (e.join f)
  | safeSuch _ ih =>
    intro n σ f g
    have h := ih n σ f g
    have plain {A test : Term} : ∀ T', Steps (such A test) T' → T'.ending = none := fun T' h => by obtain ⟨_, _, rfl, _, _⟩ := Steps.bind_inv h; rfl
    refine ⟨fun P ⟨l, hP⟩ a ha => ?_, fun P ⟨l, hP⟩ s a v hg hs ha hv => ?_, .none plain, .none plain⟩ <;> obtain ⟨Q, hQ, rfl⟩ := hP.such_inv
    · exact h.canon Q ⟨l, hQ⟩ a ha.1
    · exact h.enters Q ⟨l, hQ⟩ s a v hg hs ha.1 hv.2
  | safeNullable _ ih => exact fun n σ f g => (ih n σ f g).nullable
  | safeBox => exact fun n _ _ _ => .box n
  | safeEffect =>
    intro _ σ _ _
    refine ⟨fun P hP a ha => by rw [hP.unique ⟨0, .effect _ _⟩] at ha; obtain ⟨_, ha⟩ := ha; exact ⟨_, _, ha, rfl⟩,
      fun P hP n a v _ _ _ hv => ?_, .none fun T' h => by obtain ⟨_, _, rfl, _, _⟩ := Steps.node_inv rfl h; rfl, .none fun T' h => by obtain ⟨_, _, rfl, _, _⟩ := Steps.node_inv rfl h; rfl⟩
    rw [hP.unique ⟨0, .effect _ _⟩] at hv
    obtain ⟨_, _, _, h, rfl, hw, same⟩ := hv
    obtain ⟨jQ, jR⟩ := any_effect same
    refine anyReal_iff.mpr ⟨⟨_, _, h, rfl, rfl⟩, fun _ _ _ h => (by cases h),
      ⟨fun _ h => (by cases h), fun _ h => (by cases h; exact ⟨_, _, hw, jQ, jR⟩), fun _ _ _ h => (by cases h)⟩, fun t _ vs _ frames hf c heap hh => ?_⟩
    obtain ⟨message, hm⟩ := wrong_count ⟨c, frames, heap⟩ (v := .effect _) (vs := vs) (by simp [Value.arity])
    rw [hm]
    exact hf.fail hh c message
  | @safeRet Γ B _ ih =>
    intro m σ f g
    have calls : AnyCalls m ((ret .prog B).subst σ) := by
      intro R hR T' b k hT hb n q c hn hs hc j hj vs hk hvs frames hf
      obtain ⟨_, _, rfl, _, _⟩ := Steps.node_inv rfl hT
      cases hb
      cases List.length_eq_zero_iff.mp hk
      obtain ⟨P, hP, rfl⟩ := Calls.retProg hR
      exact hc j hj frames (hf.weakenFrom fun i v hi ⟨a, ha, hv⟩ => ⟨a, (ih m σ f g).enters P hP i a v (hn.mono (Stage.le_trans hi hj)) (Nat.lt_of_le_of_lt (Stage.le_trans hi hj).steps hs) ha hv⟩)
    have proof : NotProof ((ret .prog B).subst σ) := fun T' k hT he => by
      obtain ⟨_, _, rfl, _, _⟩ := Steps.node_inv rfl hT
      cases he
    exact ⟨fun P hP a ha => proof.shown trivial hP ha, fun P hP n a v hn hs _ hv => calls.real trivial hP hn hs hv, calls, proof⟩
  | @safePi Γ T _ ih =>
    intro m σ f g
    have calls : AnyCalls m ((pi .many (base .any) T).subst σ) := by
      intro R hR T' b k hT hb n q c hn hs hc j hj vs hk hvs frames hf
      obtain ⟨_, T', rfl, _, hT⟩ := hT.bind_inv
      obtain ⟨b, k, hb', h⟩ := ending_pi_inv hb
      cases h
      match vs, hk with
      | v :: vs, hk =>
        obtain ⟨a, ha, hv⟩ := hvs v (List.mem_cons_self ..)
        have ha : baseMeaning .any a := ha
        obtain ⟨R', hR', hr⟩ := Calls.pi_elim hR ⟨0, .base .any⟩ ha
        have inner := (ih m _ (fills_next f a fun _ h => by cases h) (g.next fun h => by cases h)).calls
        rw [← subst_cons] at inner
        exact inner R' hR' _ b k (hT.inst a) (ending_subst hb') j _ _ (hn.mono hj) (Nat.lt_of_le_of_lt hj.steps hs) (hr n q c hc j hj v (.inr ⟨by decide, hv⟩)) j (Stage.le_refl j) vs
          (Nat.succ.inj hk) (fun x hx => hvs x (List.mem_cons_of_mem _ hx)) frames hf
    have proof : NotProof ((pi .many (base .any) T).subst σ) := fun S k hT he => by
      obtain ⟨_, T', rfl, _, hT⟩ := hT.bind_inv
      obtain ⟨b, k, hb, h⟩ := ending_pi_inv he
      cases h
      have inner := (ih m _ (fills_next f (lit .nil) fun _ h => by cases h) (g.next fun h => by cases h)).notProof
      rw [← subst_cons] at inner
      exact inner _ k (hT.inst _) (ending_subst hb)
    exact ⟨fun P hP a ha => proof.shown trivial hP ha, fun P hP n a v hn hs _ hv => calls.real trivial hP hn hs hv, calls, proof⟩
  | wideSub h ih =>
    intro n σ f P Q hP hQ a ha
    exact ⟨wider h f hP hQ ha, fun s v hg _ hv => ih σ f P Q hP hQ s a v hg ha hv⟩
  | wideTrans hB _ _ _ ih1 ih2 =>
    intro n σ f P Q hP hQ a ha
    obtain ⟨P', hP'⟩ := of_sort hM.facts hB f
    obtain ⟨hb, h1⟩ := ih1 n σ f P P' hP hP' a ha
    obtain ⟨hc, h2⟩ := ih2 n σ f P' Q hP' hQ a hb
    exact ⟨hc, fun s v hg hs hv => h2 s v hg hs (h1 s v hg hs hv)⟩
  | wideNullable _ ih =>
    intro n σ f P Q ⟨l, hP⟩ ⟨m, hQ⟩ a ha
    obtain ⟨P', hP', rfl⟩ := hP.nullable_inv
    obtain ⟨Q', hQ', rfl⟩ := hQ.nullable_inv
    have move := ih n σ f P' Q' ⟨l, hP'⟩ ⟨m, hQ'⟩ a
    exact ⟨ha.imp id fun ha => (move ha).1, fun s v hg hs hv => hv.imp id fun hv => ⟨(move hv.1).1, (move hv.1).2 s v hg hs hv.2⟩⟩
  | wideData hD wide _ ih =>
    intro n σ f
    exact similar_widens hM.wide (.data (.refl _) (.refl _) (hM.facts _ _ hD).declared wide (ih.1.subst σ) (ih.2.1.subst σ) (ih.2.2 n σ f))
  | wideArgsDone => exact ⟨.done, .done, fun _ _ _ => .argsDone⟩
  | wideArgsSame e _ ih => exact ⟨.arg ih.1, .arg ih.2.1, fun n σ f => .argsSame (e.join f.fills) (ih.2.2 n σ f)⟩
  | wideArgsWide hu _ _ ihw ih => exact ⟨.arg ih.1, .arg ih.2.1, fun n σ f => .argsWide hu (.known (ihw n σ f)) (ih.2.2 n σ f)⟩
  | wideFunction _ ih =>
    intro n σ f P Q hP hQ a ha
    obtain ⟨prog, prog', ⟨⟨b, k⟩, h1, h2⟩, real⟩ := ih
    obtain ⟨P', R, hP', hR, rfl⟩ := hP.function_inv (ending_subst h1)
    obtain ⟨Q', R', hQ', hR', rfl⟩ := hQ.function_inv (ending_subst h2)
    refine ⟨?_, fun s v hg hs hv => ⟨hv.1, hv.2.1, real n σ f R R' hR hR' s _ _ _ hg hs hv.2.2⟩⟩
    obtain ⟨_, hb⟩ := prog.ending
    rw [h1] at hb
    cases hb
    obtain ⟨_, _, rfl⟩ := hP'.function_inv (ending_subst h1)
    exact prog_members (prog'.subst σ) hQ' ((flat_iff.mp ha).1 rfl).1
  | wideRet _ ih =>
    refine ⟨.ret _ _, .ret _ _, ⟨_, rfl, rfl⟩, fun n σ f R R' hR hR' s k k' c hg hs hc => ?_⟩
    obtain ⟨P, hP, rfl⟩ := Calls.retProg hR
    obtain ⟨Q, hQ, rfl⟩ := Calls.retProg hR'
    intro t ht frames hf
    refine hc t ht frames (hf.weakenFrom fun u v hu ⟨a, ha, hv⟩ => ?_)
    have hu := Stage.le_trans hu ht
    obtain ⟨hb, move⟩ := ih n σ f P Q hP hQ a ha
    exact ⟨a, hb, move u v (hg.mono hu) (Nat.lt_of_le_of_lt hu.steps hs) hv⟩
  | @widePi Γ π A A' T T' _ _ ihA ih =>
    obtain ⟨prog, prog', ⟨⟨b, k⟩, h1, h2⟩, real⟩ := ih
    have shift {T : Term} (h : FunType .prog T) : FunType .prog (T.shift 1) := by
      unfold Term.shift; rw [rename_eq_subst]; exact h.subst _
    have ending {T : Term} {e : Bool × Nat} (h : T.ending = some e) : (T.shift 1).ending = some e := by
      unfold Term.shift; rw [rename_eq_subst]; exact ending_subst h
    refine ⟨.pi (shift prog), .pi (shift prog'), ⟨_, ending_pi (ending h1), ending_pi (ending h2)⟩, fun n σ f R R' hR hR' s k k' c hg hs hc => ?_⟩
    refine Calls.pi_intro_real (A := A'.subst σ) hR' fun P' hP' a' ha' S' hS' t ht v hv => ?_
    obtain ⟨_, ⟨l, hP⟩⟩ : ∃ P, Means (A.subst σ) P := by
      obtain ⟨l, hR⟩ := hR
      obtain ⟨P, _, hP, _⟩ := hR.pi_inv
      exact ⟨P, l, hP⟩
    obtain ⟨ha, move⟩ := ihA n σ f P' _ hP' ⟨l, hP⟩ a' ha'
    obtain ⟨S, hS, hr⟩ := Calls.pi_elim hR ⟨l, hP⟩ ha
    rw [subst_cons, shift_cons, shift_zero] at hS hS'
    refine real n σ f S S' hS hS' t _ _ _ (hg.mono ht) (Nat.lt_of_le_of_lt ht.steps hs) (hr s k c hc t ht v (hv.imp id fun hv => ⟨hv.1, fun j hj => ?_⟩))
    have hj' := Stage.upto_le (Nat.le_of_lt hj)
    exact move _ v ((hg.mono ht).mono hj') (Nat.lt_trans hj (Nat.lt_of_le_of_lt ht.steps hs)) (hv.2 j hj)
  | safeArgsDone => exact ⟨.done, fun _ _ _ _ => trivial⟩
  | safeArgsArg _ he _ iha ih => exact ⟨.arg ih.1, fun n σ f g => ⟨rfl, iha n σ f g, fun h => (he h).join f, ih.2 n σ f g⟩⟩
  | safeData h hs _ ih => exact fun n σ f g => hM.safe _ _ h hs n _ (ih.1.subst σ) (ih.2 n σ f g)
  | safeVar hi hs hv => exact fun n σ _ g => g _ _ hi hs hv
  | _ => trivial

end Typekernel.Core.Live
