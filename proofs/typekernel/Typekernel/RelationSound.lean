import Typekernel.RelationRecursion

/-!
# Equality that knows types: each rule respects the meanings

`sound` shows for each rule: with equal values for the variables, a total term gives equal results.
-/

namespace Typekernel.Core

set_option linter.unusedSectionVars false

variable [Decls]

open Term
open Typekernel.Interp (IsTele)

/-! ## The proof -/

theorem Related.eqType {σ τ : Nat → Term} {A a b : Term} {l : Nat} (hA : Related σ τ A A (Term.sort (.type l))) (ha : Related σ τ a a A) (hb : Related σ τ b b A) :
    SameType (.prop l) ((eq A a b).subst σ) ((eq A a b).subst τ) := by
  obtain ⟨P, h1, h2, _⟩ := hA.sort
  obtain ⟨Q, h3, h4, ha⟩ := ha
  obtain ⟨Q', h5, _, hb⟩ := hb
  cases Means.unique ⟨_, h1⟩ h3
  cases h3.unique h5
  have good := h3.good
  have same : P (a.subst τ) (b.subst τ) = P (a.subst σ) (b.subst σ) :=
    propext ⟨fun h => good.2.1 _ _ _ ha (good.2.1 _ _ _ h (good.1 _ _ hb)), fun h => good.2.1 _ _ _ (good.1 _ _ ha) (good.2.1 _ _ _ h hb)⟩
  have right : At l ((eq A a b).subst τ) (.type (flat fun _ _ => P (a.subst τ) (b.subst τ))) := .eq _ _ h2
  rw [same] at right
  exact ⟨_, .eq _ _ h1, right, fun _ _ _ _ h => flat_iff.mpr (flat_iff.mp h), .silent (.eq _ _ h1) right (.eq _ _) (.eq _ _)⟩

/-- A branch runs with a proof of what the test gave. -/
theorem Fits.learn {Γ : Ctx} {σ τ : Nat → Term} (f : Fits Γ σ τ) {test : Term} {c : Bool} (h : Steps (test.subst σ) (lit (.bool c)))
    (h' : Steps (test.subst τ) (lit (.bool c))) :
    Fits (⟨.erased, eq (base .bool) test (lit (.bool c)), none, false, false⟩ :: Γ) (Typekernel.cons (proof (atom .refl)) σ) (Typekernel.cons (proof (atom .refl)) τ) := by
  have means {σ : Nat → Term} (h : Steps (test.subst σ) (lit (.bool c))) : Means ((eq (base .bool) test (lit (.bool c))).subst σ) (flat fun _ _ => True) := by
    have e : (fun _ _ : Term => (flat (baseRel .bool)).rel (test.subst σ) (lit (.bool c))) = fun _ _ => True := by
      funext _ _; exact propext ⟨fun _ => trivial, fun _ => flat_iff.mpr ⟨_, rfl, h, .refl _⟩⟩
    rw [← e]
    exact ⟨0, .eq _ _ (.base .bool)⟩
  exact f.cons (means h) (means h') (flat_iff.mpr trivial)

/-- Both sides of an `if` take the same branch. -/
theorem ite_related {σ τ : Nat → Term} {b P Q t u B : Term} (h : Alike (b.subst σ) (b.subst τ))
    (ht : ∀ v w s, Steps (b.subst σ) v → Steps (b.subst τ) w → v.shape = some s → w.shape = some s → s.truthy = true →
      Related (cons (proof (atom .refl)) σ) (cons (proof (atom .refl)) τ) t t (B.shift 1))
    (hu : ∀ v w s, Steps (b.subst σ) v → Steps (b.subst τ) w → v.shape = some s → w.shape = some s → s.truthy = false →
      Related (cons (proof (atom .refl)) σ) (cons (proof (atom .refl)) τ) u u (B.shift 1)) : Related σ τ (ite b P t Q u) (ite b P t Q u) B := by
  obtain ⟨v, w, s, h1, h2, h3, h4⟩ := h
  have start {σ : Nat → Term} {v : Term} (h : Steps (b.subst σ) v) := Join.node (g := .ite) ⟨_, h, .refl _⟩
    (.refl ((node .branches (bind .branch P t) (bind .branch Q u)).subst σ))
  cases hs : s.truthy with
  | true =>
    obtain ⟨P', h5, h6, h⟩ := ht v w s h1 h2 h3 h4 hs
    rw [shift_cons, shift_zero] at h5 h6
    refine ⟨P', h5, h6, h5.good.join h ?_ ?_⟩
    · rw [← subst_cons]; exact ((start h1).trans (.one (.iteTrue h3 hs (.refl _)))).symm
    · rw [← subst_cons]; exact ((start h2).trans (.one (.iteTrue h4 hs (.refl _)))).symm
  | false =>
    obtain ⟨P', h5, h6, h⟩ := hu v w s h1 h2 h3 h4 hs
    rw [shift_cons, shift_zero] at h5 h6
    refine ⟨P', h5, h6, h5.good.join h ?_ ?_⟩
    · rw [← subst_cons]; exact ((start h1).trans (.one (.iteFalse h3 hs (.refl _)))).symm
    · rw [← subst_cons]; exact ((start h2).trans (.one (.iteFalse h4 hs (.refl _)))).symm

theorem down_join {σ : Nat → Term} (B x q : Term) : Join (x.subst σ) ((down B x q).subst σ) := (Join.one (.down (.refl _))).symm

/-- If the test really gives this result, then equal terms are equal at the narrower type. -/
theorem narrows_related {σ τ : Nat → Term} {A B x test v q : Term} (n : Narrows A B x test v) (hx : Related σ τ x x A) (hB : ∃ P, Means (B.subst σ) P ∧ Means (B.subst τ) P)
    (h : baseRel .bool (test.subst σ) (v.subst σ)) (h' : baseRel .bool (test.subst τ) (v.subst τ)) : Related σ τ (down B x q) (down B x q) B := by
  suffices h : Related σ τ x x B from h.join (down_join _ _ _) (down_join _ _ _)
  obtain ⟨P, h1, h2, hx⟩ := hx
  cases n with
  | @anyBase b _ hb =>
    obtain ⟨w, w', s, h3, h4, h5, h6⟩ : Alike _ _ := (base_inv (b := .any) h1).mp hx
    have h := test_join (c := true) h
    refine ⟨_, Means.base b, Means.base b, flat_iff.mpr ((baseRel_iff hb).mpr ?_)⟩
    cases s with
    | lit l =>
      cases lit_of_shape h5
      cases lit_of_shape h6
      exact ⟨l, bool_eq (test_result (f := .is b) h3 h5 rfl) ⟨_, h, .refl _⟩, h3, h4⟩
    | _ => cases bool_eq (test_result (f := .is b) h3 h5 rfl) ⟨_, h, .refl _⟩
  | @base a b _ ha hb =>
    obtain ⟨l, _, h3, h4⟩ := (baseRel_iff ha).mp ((base_inv (b := a) h1).mp hx)
    have h := test_join (c := true) h
    refine ⟨_, Means.base b, Means.base b, flat_iff.mpr ((baseRel_iff hb).mpr ⟨l, ?_, h3, h4⟩)⟩
    exact bool_eq (test_result (f := .is b) (Steps.head (.up (.refl _)) h3) rfl rfl) ⟨_, h, .refl _⟩
  | such A test x =>
    obtain ⟨P', h3, h4⟩ := hB
    refine ⟨P', h3, h4, ?_⟩
    rw [inst_subst] at h h'
    obtain ⟨l, h3⟩ := h3
    obtain ⟨m, h4⟩ := h4
    obtain ⟨Q, hQ, e⟩ := h3.such_inv
    obtain ⟨Q', hQ', e'⟩ := h4.such_inv
    cases h1.unique ⟨_, hQ⟩
    cases h2.unique ⟨_, hQ'⟩
    have good := h1.good
    have right : P' (x.subst τ) (x.subst τ) := by
      rw [e']; exact such_iff.mpr ⟨good.right hx, ⟨_, test_join (c := true) h', .refl _⟩, ⟨_, test_join (c := true) h', .refl _⟩⟩
    rw [e] at right ⊢
    exact such_iff.mpr ⟨hx, ⟨_, test_join (c := true) h, .refl _⟩, (such_iff.mp right).2.1⟩
  | notNil =>
    obtain ⟨l, h1⟩ := h1
    obtain ⟨m, h2⟩ := h2
    obtain ⟨Q, hQ, rfl⟩ := h1.nullable_inv
    obtain ⟨Q', hQ', e⟩ := h2.nullable_inv
    obtain ⟨P', h3, h4⟩ := hB
    cases Means.unique ⟨_, hQ⟩ h3
    refine ⟨Q, h3, h4, (nullable_iff.mp hx).resolve_left fun hx => ?_⟩
    cases bool_eq (typedTest_result (f := .isNil) (b := true) hx.1 rfl rfl) ⟨_, test_join (c := false) h, .refl _⟩

theorem true_part {A y B x : Term} {P Q : Meaning} (hP : Means A P) (hQ : Means B Q) (h : Smaller P y Q x) : Means (partOf A y B x) (flat fun _ _ => True) := by
  obtain ⟨l, hP⟩ := hP
  obtain ⟨m, hQ⟩ := hQ
  have e : (fun _ _ : Term => Smaller P y Q x) = fun _ _ => True := by funext _ _; exact propext ⟨fun _ => trivial, fun _ => h⟩
  rw [← e]
  exact ⟨max l m, .part _ _ (hP.mono (Nat.le_max_left l m)) (hQ.mono (Nat.le_max_right l m))⟩

/-- A family of types, as for the answers of an effect, gives equal types for equal requests. -/
theorem family_twin {Q F F' : Term} {P PQ : Meaning} (h : Means (pi .many Q (ret .total type0)) P) (hF : P F F') (hQ : At 0 Q (.type PQ)) {a b : Term} (hab : PQ a b) :
    TwinAt 0 (.type (answerTo F a) (answerTo F' b)) := by
  obtain ⟨R, hR, rfl⟩ := h.function_inv (b := false) (n := 1) rfl
  obtain ⟨P2, hP2, exist, _, elim⟩ := hR.pi
  cases hP2.unique ⟨_, hQ⟩
  obtain ⟨R', hR'⟩ := exist a (hP2.good.left hab)
  have h := elim _ _ (flat_iff.mp hF).2 a b R' hab hR'
  obtain ⟨S, hS, rfl⟩ := Calls.retTotal (B := type0) hR'
  exact (SameType.of hS h).choose_spec.2.2.2

/-- **Each rule respects the meanings.** -/
theorem sound {M : Module} (hM : Facts M) {j : Judg} (h : Ok M j) : Sem j := by
  induction h with
  | late | asProg | downData | matchProg | fieldProg | setField | letProg | letAssigned | letRec | declare | assign | widen | iteProg | perform | performFor | handle
  | guard | assert | appAny => intro h; cases h
  | wideSub | wideTrans | wideNullable | wideFunction | wideRet | widePi | safeBase | safeEqual | safeNullable
  | safeSuch | safeBox | safeEffect | safeRet | safeVar | safePi | armsDone | armsArm | wideData | wideArgsDone | wideArgsSame | wideArgsWide | safeData
  | safeArgsDone | safeArgsArg => trivial
  | var hi hl => intro _ σ τ f; obtain ⟨P, h1, h2, h3⟩ := f.typed _ _ hi; exact ⟨P, h1, h2, h3 hl⟩
  | prim =>
    rename_i f
    intro _ σ τ _
    obtain ⟨s, hs, ⟨_, hb, _⟩, _, R, hR, _⟩ := prim_tele f
    rw [hs] at hb
    unfold Related
    rw [prim_subst]
    exact ⟨_, ⟨_, .function hb hR⟩, by rw [prim_subst]; exact ⟨_, .function hb hR⟩,
      flat_iff.mpr ⟨fun _ => ⟨⟨_, .refl _, rfl⟩, ⟨_, .refl _, rfl⟩⟩, prim_rel f ⟨_, hR⟩⟩⟩
  | lit =>
    rename_i l
    intro _ σ τ _
    obtain ⟨P, h, hP⟩ := lit_rel l
    have closed (σ : Nat → Term) : l.ty.subst σ = l.ty := by cases l <;> rfl
    exact ⟨P, by rwa [closed], by rwa [closed], hP⟩
  | @sort _ s => exact fun _ σ τ _ => SameType.related (A := Term.sort s) (B := Term.sort s) ⟨_, .sort (Nat.lt_succ_self _), .sort (Nat.lt_succ_self _), trivial, .sort (Nat.lt_succ_self _)⟩
  | @base _ b => exact fun _ σ τ _ => SameType.related (A := Term.base b) (B := Term.base b) ⟨_, .base b, .base b, fun a a' h => baseRel_alike (flat_iff.mp h), .base _ _⟩
  | falsum => exact fun _ σ τ _ => SameType.related (A := atom .false) (B := atom .false) ⟨_, .falsum, .falsum, fun _ _ _ _ h => (flat_iff.mp h).elim, .silent .falsum .falsum .falsum .falsum⟩
  | tele _ ih => exact fun _ σ τ f => SameType.related (SameTele.type (ih.2 σ τ f))
  | teleRet _ ih | teleRetProof _ ih =>
    refine ⟨⟨_, rfl⟩, fun σ τ f => ?_⟩
    obtain ⟨P, h1, h2, _, twin⟩ := (ih rfl σ τ f).sort
    exact sameRet _ h1 h2 twin
  | teleAll _ ih =>
    refine ⟨⟨_, rfl⟩, fun σ τ f => ?_⟩
    obtain ⟨P, h1, h2, extra, twin⟩ := (ih rfl σ τ f).sort
    exact ⟨⟨_, rfl, rfl⟩, .of ⟨_, _, .refl _, .refl _, .all twin⟩, _, .all h1, .all h2, .all ⟨_, h1⟩ ⟨_, h2⟩, fun _ _ _ _ _ h => extra _ _ _ _ h⟩
  | telePi _ _ ihA ihT | telePiProof _ _ ihA ihT =>
    obtain ⟨⟨n, hb⟩, ihT⟩ := ihT
    refine ⟨⟨n + 1, by rw [above_proofs]; exact ending_pi hb⟩, fun σ τ f => ?_⟩
    obtain ⟨P, h1, h2, _, twin⟩ := (ihA rfl σ τ f).sort
    refine samePi h1 h2 ⟨n, ending_subst hb, ending_subst hb⟩ twin fun a b hab => ?_
    rw [subst_cons, subst_cons]
    exact ihT _ _ (f.cons ⟨_, h1⟩ ⟨_, h2⟩ hab)
  | @boxOf _ A l _ ih =>
    refine fun _ σ τ f => SameType.related (s := .type l) ⟨flat Addresses, .boxOf _ _, .boxOf _ _, ?_, ?_⟩
    · cases l <;> first | exact fun _ _ h => addresses_alike (flat_iff.mp h) | trivial
    · exact .box (ih rfl σ τ f).sort.choose_spec.2.2.2
  | @resumption _ _ _ l _ _ ihR ihB =>
    refine fun _ σ τ f => SameType.related (s := .type l) ⟨flat Addresses, .resumption _ _, .resumption _ _, ?_, ?_⟩
    · cases l <;> first | exact fun _ _ h => addresses_alike (flat_iff.mp h) | trivial
    · exact .resumption ((ihR rfl σ τ f).sort.choose_spec.2.2.2.mono (Nat.zero_le l)) (ihB rfl σ τ f).sort.choose_spec.2.2.2
  | effect _ _ ihQ ihF =>
    refine fun _ σ τ f => SameType.related ⟨flat Addresses, .effect _ _, .effect _ _, fun _ _ h => addresses_alike (flat_iff.mp h), ?_⟩
    obtain ⟨P, hP, _, hF⟩ := ihF rfl σ τ f
    exact .effect (ihQ rfl σ τ f).sort.choose_spec.2.2.2 fun Q a b hQ hab => family_twin hP hF hQ hab
  | @nullable _ A l _ ih =>
    intro _ σ τ f
    obtain ⟨P, h1, h2, extra, twin⟩ := (ih rfl σ τ f).sort
    refine SameType.related ⟨_, .nullable h1, .nullable h2, ?_, .nullable twin⟩
    cases l with
    | zero => exact fun a b h => (nullable_iff.mp h).elim (fun h => ⟨_, _, _, h.1, h.2, rfl, rfl⟩) (extra a b)
    | succ => trivial
  | @such _ A test l _ _ ih iht =>
    intro _ σ τ f
    obtain ⟨P, h1, h2, extra, twin⟩ := (ih rfl σ τ f).sort
    have good := h1.good (univ_good _)
    -- Both tests give the same for each member.
    have same (a : Term) (ha : P a a) : Join ((test.subst (liftSubst σ)).inst a) yes ↔ Join ((test.subst (liftSubst τ)).inst a) yes := by
      obtain ⟨Q, h3, _, h⟩ := iht rfl _ _ (f.cons ⟨_, h1⟩ ⟨_, h2⟩ ha)
      obtain ⟨c, h5, h6⟩ := bool_steps ((base_inv (b := .bool) h3).mp h)
      rw [subst_cons, subst_cons]
      exact ⟨fun j => by cases bool_eq h5 j; exact ⟨_, h6, .refl _⟩, fun j => by cases bool_eq h6 j; exact ⟨_, h5, .refl _⟩⟩
    have e : P.such (test.subst (liftSubst σ)) = P.such (test.subst (liftSubst τ)) := by
      refine Meaning.ext ?_
      funext n a b
      refine propext ⟨fun ⟨h, ha, hb⟩ => ?_, fun ⟨h, ha, hb⟩ => ?_⟩
      · exact ⟨h, (same a (good.left ⟨n, h⟩)).mp ha, (same b (good.right ⟨n, h⟩)).mp hb⟩
      · exact ⟨h, (same a (good.left ⟨n, h⟩)).mpr ha, (same b (good.right ⟨n, h⟩)).mpr hb⟩
    have h2' : At l (Term.such (A.subst τ) (test.subst (liftSubst τ))) (.type (P.such (test.subst (liftSubst σ)))) := by rw [e]; exact .such h2
    refine SameType.related ⟨P.such (test.subst (liftSubst σ)), .such h1, h2', ?_, .of ⟨⟨_, .such h1, h2'⟩, _, _, _, .refl _, .refl _, .such twin⟩⟩
    cases l with
    | zero => exact fun a b h => extra a b (such_iff.mp h).1
    | succ => trivial
  | eqType _ _ _ ihA iha ihb => exact fun _ σ τ f => (Related.eqType (ihA rfl σ τ f) (iha rfl σ τ f) (ihb rfl σ τ f)).related
  | lam _ _ ihT ih =>
    intro _ σ τ f
    obtain ⟨n, hb⟩ := ihT.1
    obtain ⟨_, _, R, h1, h2, both, _⟩ := ihT.2 σ τ f
    obtain ⟨hs, hs', h⟩ := ih σ τ f
    exact ⟨_, ⟨_, .function (ending_subst hb) h1⟩, ⟨_, .function (ending_subst hb) h2⟩,
      flat_iff.mpr ⟨fun _ => ⟨⟨_, .refl _, hs⟩, ⟨_, .refl _, hs'⟩⟩, h R both⟩⟩
  | @lamsBody _ _ δ ε t B _ _ fits ih =>
    refine fun σ τ f => ⟨rfl, rfl, fun R hR => ?_⟩
    cases ε with
    | prog => cases (hR : Both (node (.ret .prog) _ _) (node (.ret .prog) _ _) R); trivial
    | total =>
      cases δ with
      | prog => cases fits
      | total =>
        cases (hR : Both (node (.ret .total) (B.subst σ) _) (node (.ret .total) (B.subst τ) _) R) with
        | total hP _ =>
          obtain ⟨Q, h1, _, h3⟩ := ih rfl σ τ f
          cases hP.unique h1
          exact h1.good.join h3 (Join.one (.body (.refl _))).symm (Join.one (.body (.refl _))).symm
  | @lamsProof _ _ _ B _ _ ih =>
    refine fun σ τ f => ⟨rfl, rfl, fun R hR => ?_⟩
    cases (hR : Both (node .all (B.subst σ) _) (node .all (B.subst τ) _) R) with
    | all hP _ =>
      obtain ⟨Q, h1, _, h3⟩ := ih rfl σ τ f
      cases hP.unique h1
      exact h1.good.join h3 (Join.one (.body (.refl _))).symm (Join.one (.body (.refl _))).symm
  | @lamsLam _ Γ π A t T _ _ _ ih =>
    refine fun σ τ f => ⟨rfl, rfl, fun R hR => ?_⟩
    cases (hR : Both (Term.pi π (A.subst σ) (T.subst (liftSubst σ))) (Term.pi π (A.subst τ) (T.subst (liftSubst τ))) R) with
    | pi h1 h2 _ _ hT =>
      intro a b R' _ hab hR'
      have both := hT a b R' hab hR'
      rw [subst_cons, subst_cons] at both
      have h := (ih _ _ (f.cons h1 h2 hab)).2.2 R' both
      have good := both.good
      refine good.1 _ _ (good.2.2 _ _ _ (good.1 _ _ (good.2.2 _ _ _ h fun as => ?_)) fun as => ?_)
      · rw [← subst_cons]; exact (Join.one (.param (.refl _) (.refl _) (.refl _))).symm
      · rw [← subst_cons]; exact (Join.one (.param (.refl _) (.refl _) (.refl _))).symm
  | @app _ _ _ _ _ _ δ ε _ _ _ _ _ ihf ihas ihB =>
    intro h σ τ f
    have ⟨h1, h2⟩ : δ = .total ∧ ε = .total := by cases δ <;> cases ε <;> first | exact ⟨rfl, rfl⟩ | cases h
    subst h1 h2
    obtain ⟨P, h1, _, h3⟩ := ihf rfl σ τ f
    obtain ⟨_, R, hR, rfl⟩ := h1.head (isTele_subst ihas.1 σ)
    obtain ⟨Q, hQ, h⟩ := ihas.2 rfl σ τ f R hR _ _ (flat_iff.mp h3).2
    obtain ⟨Q', h4, h5⟩ := ihB σ τ f
    cases hQ.unique h4
    exact ⟨Q, h4, h5, h⟩
  | argsDone =>
    refine ⟨trivial, fun h σ τ f R hR k k' hk => ?_⟩
    subst h
    obtain ⟨P, hP, rfl⟩ := Calls.retTotal hR
    exact ⟨P, hP, hk⟩
  | argsProof =>
    refine ⟨trivial, fun _ σ τ f R hR k k' hk => ?_⟩
    obtain ⟨P, hP, rfl⟩ := Calls.all hR
    exact ⟨P, hP, hk⟩
  | argsErased _ _ iha ihas =>
    refine ⟨trivial, fun h σ τ f R hR k k' hk => ?_⟩
    obtain ⟨P, hP, hT, _, elim⟩ := Calls.pi hR
    obtain ⟨Q, h1, _, h3⟩ := iha rfl σ τ f
    cases hP.unique h1
    obtain ⟨R', hR'⟩ := hT _ (hP.good.left h3)
    have hk := elim _ _ hk _ _ R' h3 hR'
    rw [← inst_subst] at hR'
    exact ihas.2 h σ τ f R' hR' _ _ hk
  | argsTotal _ _ _ iha ihas =>
    refine ⟨trivial, fun h σ τ f R hR k k' hk => ?_⟩
    obtain ⟨P, hP, hT, _, elim⟩ := Calls.pi hR
    obtain ⟨Q, h1, _, h3⟩ := iha rfl σ τ f
    cases hP.unique h1
    obtain ⟨R', hR'⟩ := hT _ (hP.good.left h3)
    have hk := elim _ _ hk _ _ R' h3 hR'
    rw [← inst_subst] at hR'
    exact ihas.2 h σ τ f R' hR' _ _ hk
  | argsProg => exact ⟨trivial, fun h => by cases h⟩
  | runsTotal _ ih | runsProg _ ih => exact fun σ τ f => (ih rfl σ τ f).means
  | letErased _ _ _ _ _ iht ihu =>
    intro h σ τ f
    obtain ⟨P, h1, h2, ht⟩ := iht rfl σ τ f
    obtain ⟨Q, h3, h4, hu⟩ := ihu h _ _ (f.add h1 h2 (fun _ => ht) (fun _ h => by cases h; exact .refl _) fun _ h => by cases h; exact .refl _)
    refine ⟨Q, by rw [inst_cons]; exact h3, by rw [inst_cons]; exact h4, h3.good.join hu ?_ ?_⟩
    · rw [← subst_cons]; exact (Join.one (.letIn (.refl _) (.refl _))).symm
    · rw [← subst_cons]; exact (Join.one (.letIn (.refl _) (.refl _))).symm
  | letTotal _ _ _ _ _ _ iht ihu =>
    intro h σ τ f
    obtain ⟨P, h1, h2, ht⟩ := iht rfl σ τ f
    obtain ⟨Q, h3, h4, hu⟩ := ihu h _ _ (f.add h1 h2 (fun _ => ht) (fun _ h => by cases h; exact .refl _) fun _ h => by cases h; exact .refl _)
    refine ⟨Q, by rw [inst_cons]; exact h3, by rw [inst_cons]; exact h4, h3.good.join hu ?_ ?_⟩
    · rw [← subst_cons]; exact (Join.one (.letIn (.refl _) (.refl _))).symm
    · rw [← subst_cons]; exact (Join.one (.letIn (.refl _) (.refl _))).symm
  | iteTotal _ hP hQ _ _ _ _ _ ihb iht ihu _ =>
    subst hP hQ
    intro h σ τ f
    obtain ⟨P, h1, _, hb⟩ := ihb rfl σ τ f
    have hb := (base_inv (b := .bool) h1).mp hb
    obtain ⟨c, h3, h4⟩ := bool_steps hb
    have which {v : Term} {s : Shape} (hv : Steps _ v) (hs : v.shape = some s) : s = .lit (.bool c) := (shape_unique h3 hv rfl hs).symm
    refine ite_related (baseRel_alike hb) (fun v w s hv hw hs _ ht => ?_) fun v w s hv hw hs _ ht => ?_
    · cases which hv hs; cases c <;> cases ht; exact iht h _ _ (f.learn h3 h4)
    · cases which hv hs; cases c <;> cases ht; exact ihu h _ _ (f.learn h3 h4)
  | @iteTruthy _ _ _ A _ _ _ _ _ _ _ _ _ _ _ hP hQ _ _ _ _ _ ihA ihb iht ihu _ =>
    subst hP hQ
    intro h σ τ f
    obtain ⟨P, h1, h2, extra, _⟩ := (ihA rfl σ τ f).sort
    obtain ⟨P', h3, _, hb⟩ := ihb rfl σ τ f
    cases Means.unique ⟨_, h1⟩ h3
    refine ite_related (extra _ _ hb) (fun v w s hv hw hs hs' ht => ?_) fun v w s hv hw hs hs' ht => ?_
    · have h3 := typedTest_result (f := .truthy) (A := A.subst σ) hv hs rfl
      have h4 := typedTest_result (f := .truthy) (A := A.subst τ) hw hs' rfl
      rw [ht] at h3 h4
      exact iht h _ _ (f.learn h3 h4)
    · have h3 := typedTest_result (f := .truthy) (A := A.subst σ) hv hs rfl
      have h4 := typedTest_result (f := .truthy) (A := A.subst τ) hw hs' rfl
      rw [ht] at h3 h4
      exact ihu h _ _ (f.learn h3 h4)
  | refl _ _ ihE ih =>
    intro _ σ τ f
    obtain ⟨P, h1, h2⟩ := (ihE rfl σ τ f).means
    obtain ⟨Q, hQ, e⟩ := Means.eq_inv h1
    obtain ⟨Q', h3, _, h⟩ := ih σ σ f.left
    cases hQ.unique h3
    exact ⟨_, h1, h2, e.mpr h⟩
  | proof _ _ ihq ihP =>
    intro _ σ τ f
    obtain ⟨P, h1, h2, extra, _⟩ := (ihP rfl σ τ f).sort
    obtain ⟨Q, h3, _, h⟩ := ihq rfl σ τ f
    cases Means.unique ⟨_, h1⟩ h3
    exact ⟨P, ⟨_, h1⟩, ⟨_, h2⟩, extra _ _ _ _ h⟩
  | @passes Γ A w test _ ih =>
    intro _ σ τ f
    obtain ⟨P, ⟨l, h1⟩, ⟨m, h2⟩, hw⟩ := ih rfl σ τ f
    obtain ⟨Q, _, e⟩ := Interp.such_inv h1
    obtain ⟨Q', _, e'⟩ := Interp.such_inv h2
    have left : Steps ((test.inst w).subst σ) yes := by
      rw [e] at hw; rw [inst_subst]; exact test_join (c := true) (rel_of_join (such_iff.mp hw).2.1)
    have right : Steps ((test.inst w).subst τ) yes := by
      rw [e'] at hw; rw [inst_subst]; exact test_join (c := true) (rel_of_join (such_iff.mp hw).2.2)
    have fits := f.learn (test := test.inst w) (c := true) left right
    obtain ⟨P, h1, h2, h3⟩ := fits.typed 0 _ rfl
    rw [shift_cons, shift_zero] at h1 h2
    obtain ⟨Q, _, same⟩ := Means.eq_inv h1
    exact ⟨P, h1, h2, same.mpr (same.mp (h3 rfl))⟩
  | @cast _ Γ t q A a b s ε U B _ _ _ _ iht ihq ihb ihB =>
    intro h σ τ f
    obtain ⟨E, hE, _, hq⟩ := ihq rfl σ τ f
    obtain ⟨Q, hQ, e⟩ := Means.eq_inv hE
    have eq := e.mp hq
    obtain ⟨Q', h1, h2, hb⟩ := ihb rfl σ τ f
    cases hQ.unique h1
    obtain ⟨P, h3, _, ht⟩ := iht h σ τ f
    -- `B` is the same type for `a` and `b`, since they are equal.
    obtain ⟨P1, h4, h5⟩ := (ihB rfl _ _ (f.left.cons h1 h1 eq)).means
    obtain ⟨P2, h6, h7⟩ := (ihB rfl _ _ (f.cons h1 h2 hb)).means
    rw [inst_cons] at h3
    cases h3.unique h4
    cases h5.unique h6
    exact ⟨P, by rw [inst_cons]; exact h5, by rw [inst_cons]; exact h7, h3.good.join ht (down_join _ _ _) (down_join _ _ _)⟩
  | absurd _ _ _ ihq =>
    intro _ σ τ f
    obtain ⟨P, ⟨l, h⟩, _, hq⟩ := ihq rfl σ τ f
    rcases h.atom_inv with ⟨_, h, _⟩ | ⟨_, rfl⟩ | ⟨_, h, _⟩
    · cases h
    · exact (flat_iff.mp hq).elim
    · cases h
  | data h =>
    intro _ σ τ _
    obtain ⟨P, hP, h'⟩ := (hM _ _ h).typed
    exact ⟨P, by rwa [(hM _ _ h).closed.subst_eq], by rwa [(hM _ _ h).closed.subst_eq], h'⟩
  | ctor h hC =>
    intro _ σ τ _
    have facts := (hM _ _ h).ctors _ _ hC
    obtain ⟨P, hP, h'⟩ := facts.typed
    exact ⟨P, by rwa [facts.closed.subst_eq], by rwa [facts.closed.subst_eq], h'⟩
  | @isData _ _ d => intro _ σ τ _; obtain ⟨P, hP, h⟩ := isData_rel d; exact ⟨P, hP, hP, h⟩
  | matchTotal h frozen _ _ _ _ ihv ihs ihB _ =>
    intro e σ τ f
    subst e
    obtain ⟨P, hP, _, hv⟩ := ihv rfl σ τ f
    obtain ⟨PB, hB, hB'⟩ := (ihB rfl σ τ f).means
    refine ⟨PB, hB, hB', (hM _ _ h).arms frozen hP hv hB fun i C hC => ?_⟩
    obtain ⟨T, arm, s, h1, h2, h3⟩ := ihs rfl i C hC
    rw [Nat.zero_add] at h3
    exact ⟨T, arm, s, h1, h2, h3 σ τ f⟩
  | casesDone => exact fun _ i C h => by simp at h
  | casesCase hT _ _ _ ihT iharm ih =>
    intro e i C' hC'
    cases i with
    | zero =>
      cases hC'
      exact ⟨_, _, _, hT, rfl, fun σ τ f => ⟨ihT.2 σ τ f, (iharm σ τ f).2.2⟩⟩
    | succ i =>
      obtain ⟨T, arm, s, h1, h2, h3⟩ := ih e i C' hC'
      refine ⟨T, arm, s, h1, h2, ?_⟩
      rwa [Nat.add_assoc, Nat.add_comm 1 i] at h3
  | field h hC _ hT hA _ cell _ ihv ihA =>
    intro _ σ τ f
    obtain ⟨P, h1, _, n, hv⟩ := ihv rfl σ τ f
    obtain ⟨Q, k, hQ, hq, _⟩ := (hM _ _ h).field hC hT hA cell h1 hv
    obtain ⟨Q', h7, h8⟩ := (ihA rfl σ τ f).means
    cases hQ.unique h7
    exact ⟨Q, h7, h8, k, hq⟩
  | @fix _ Γ F T m A o s _ _ ht ho _ _ ihT ihm ihF =>
    intro _ σ τ f
    obtain ⟨_, ihT⟩ := ihT
    obtain ⟨_, _, RT, hRT, hRT', both, _⟩ := ihT σ τ f
    obtain ⟨b, hb⟩ := ht.ending
    obtain ⟨P, hP, _, hF⟩ := ihF rfl σ τ f
    obtain ⟨b', hb'⟩ := (ht.addLast .many (selfType o A m T)).ending
    obtain ⟨R, hR, rfl⟩ := hP.function_inv (ending_subst hb')
    refine ⟨_, ⟨_, .function (ending_subst hb) hRT⟩, ⟨_, .function (ending_subst hb) hRT'⟩,
      flat_iff.mpr ⟨fun _ => ⟨⟨_, .refl _, rfl⟩, ⟨_, .refl _, rfl⟩⟩, ?_⟩⟩
    refine fix_member (τ := τ) (F := F.subst σ) (G := F.subst τ) (m := m) (o := o) ht ho (fun as bs σ' τ' B hi => ?_) hR (flat_iff.mp hF).2 ⟨_, hRT⟩
    obtain ⟨P, h1, _, h3⟩ := ihm rfl _ _ (hi.scope f both)
    exact ⟨P, h1, h3⟩
  | @partType Γ y x A B l m _ _ _ _ ihA ihy ihB ihx =>
    intro _ σ τ f
    obtain ⟨P, h1, h2, _⟩ := (ihA rfl σ τ f).sort
    obtain ⟨Q, h3, h4, _⟩ := (ihB rfl σ τ f).sort
    obtain ⟨P', h5, _, hy⟩ := ihy rfl σ τ f
    obtain ⟨Q', h6, _, hx⟩ := ihx rfl σ τ f
    cases Means.unique ⟨_, h1⟩ h5
    cases Means.unique ⟨_, h3⟩ h6
    have e : Smaller P (y.subst σ) Q (x.subst σ) = Smaller P (y.subst τ) Q (x.subst τ) := by
      have over {P : Meaning} (g : Graded P) {a b : Term} {n : Nat} : P a b → P.sized n a a → P.sized n b b := fun ⟨k, hk⟩ h => by
        cases (g.trans h hk).1; exact g.right hk
      have g := h5.graded
      have g' := h6.graded
      exact propext ⟨fun ⟨m, n, h1, h2, h⟩ => ⟨m, n, over g hy h1, over g' hx h2, h⟩,
        fun ⟨m, n, h1, h2, h⟩ => ⟨m, n, over g (h5.good.1 _ _ hy) h1, over g' (h6.good.1 _ _ hx) h2, h⟩⟩
    have left := Interp.part (y.subst σ) (x.subst σ) (h1.mono (Nat.le_max_left l m)) (h3.mono (Nat.le_max_right l m))
    have right := Interp.part (y.subst τ) (x.subst τ) (h2.mono (Nat.le_max_left l m)) (h4.mono (Nat.le_max_right l m))
    rw [← e] at right
    exact SameType.related (s := .prop (max l m)) ⟨_, left, right, fun _ _ _ _ h => flat_iff.mpr (flat_iff.mp h), .silent left right (.part _ _) (.part _ _)⟩
  | partField h frozen hC _ hT hp _ ihq ihP =>
    intro _ σ τ f
    obtain ⟨E, hE, _, hq⟩ := ihq rfl σ τ f
    obtain ⟨P, hP, e⟩ := hE.eq_inv
    obtain ⟨Q, k, n, hQ, hk, hn, less⟩ := (hM _ _ h).part frozen hC hT hp hP (e.mp hq)
    obtain ⟨S, h1, h2⟩ := (ihP rfl σ τ f).means
    obtain ⟨Q', P', h3, h4, e⟩ := Means.part_inv h1
    cases h3.unique hQ
    cases h4.unique hP
    exact ⟨S, h1, h2, e.mpr ⟨k, n, hk, hn, less⟩⟩
  | partRead h hC _ hT hA cell _ ihv ihP =>
    intro _ σ τ f
    obtain ⟨P, hP, _, hv⟩ := ihv rfl σ σ f.left
    obtain ⟨n, hv⟩ := hv
    obtain ⟨Q, k, hQ, hk, less⟩ := (hM _ _ h).field hC hT hA cell hP hv
    obtain ⟨S, h1, h2⟩ := (ihP rfl σ τ f).means
    obtain ⟨Q', P', h3, h4, e⟩ := Means.part_inv h1
    cases h3.unique hQ
    cases h4.unique hP
    exact ⟨S, h1, h2, e.mpr ⟨k, n, hk, hv, less⟩⟩
  | partTrans _ _ ihq ihr =>
    intro _ σ τ f
    obtain ⟨S, h1, h2, hq⟩ := ihq rfl σ τ f
    obtain ⟨S', h3, h4, hr⟩ := ihr rfl σ τ f
    have go {A B C x y z : Term} {S S' : Meaning} {a b a' b' : Term} (h1 : Means (partOf A z B y) S) (hq : S a b) (h3 : Means (partOf B y C x) S') (hr : S' a' b') :
        Means (partOf A z C x) (flat fun _ _ => True) := by
      obtain ⟨P, Q, hP, hQ, e⟩ := h1.part_inv
      obtain ⟨Q', R, hQ', hR, e'⟩ := h3.part_inv
      cases hQ.unique hQ'
      obtain ⟨k, m, hk, hm, less⟩ := e.mp hq
      obtain ⟨m', n, hm', hn, less'⟩ := e'.mp hr
      cases (hQ.graded.trans hm hm').1
      exact true_part hP hR ⟨k, n, hk, hn, Nat.lt_trans less less'⟩
    exact ⟨_, go h1 hq h3 hr, go h2 hq h4 hr, flat_iff.mpr trivial⟩
  | partNullable _ ihq =>
    intro _ σ τ f
    obtain ⟨S, h1, h2, hq⟩ := ihq rfl σ τ f
    have go {A B x y : Term} {S : Meaning} {a b : Term} (h1 : Means (partOf A y B x) S) (hq : S a b) : Means (partOf A y (nullable B) x) (flat fun _ _ => True) := by
      obtain ⟨P, Q, hP, ⟨l, hQ⟩, e⟩ := h1.part_inv
      obtain ⟨k, m, hk, hm, less⟩ := e.mp hq
      exact true_part hP ⟨l, .nullable hQ⟩ ⟨k, m, hk, .inr hm, less⟩
    exact ⟨_, go h1 hq, go h2 hq, flat_iff.mpr trivial⟩
  | convSame _ _ iht ih =>
    intro h σ τ f
    obtain ⟨P, h1, _, h3⟩ := iht h σ τ f
    obtain ⟨P1, h4, h5⟩ := (ih σ σ f.left).means
    obtain ⟨P2, h6, h7⟩ := (ih σ τ f).means
    cases h1.unique h4
    cases h1.unique h6
    exact ⟨P, h5, h7, h3⟩
  | conv _ e _ iht _ =>
    intro h σ τ f
    obtain ⟨P, h1, h2, h3⟩ := iht h σ τ f
    exact ⟨P, h1.join (e.join f.fills), h2.join (e.join f.fills'), h3⟩
  | up _ _ _ iht ihs ihB =>
    intro h σ τ f
    obtain ⟨P, h1, h2, h3⟩ := iht h σ τ f
    obtain ⟨Q, h4, h5⟩ := (ihB rfl σ τ f).means
    exact ⟨Q, h4, h5, h4.good.join (ihs σ f.left P Q h1 h4 _ _ h3) (Join.one (.up (.refl _))).symm (Join.one (.up (.refl _))).symm⟩
  | down _ n _ _ ihx ihq ihB =>
    intro _ σ τ f
    obtain ⟨E, hE, hE', hq⟩ := ihq rfl σ τ f
    exact narrows_related n (ihx rfl σ τ f) (ihB rfl σ τ f).means (test_inv hE hq) (test_inv hE' hq)
  | subEqual e =>
    intro σ f P Q hP hQ
    cases (hP.join (e.join f.fills)).unique hQ
    exact fun _ _ h => h
  | subSame _ ih =>
    intro σ f P Q hP hQ
    obtain ⟨P', h1, h2⟩ := (ih σ σ f).means
    cases hP.unique h1
    cases hQ.unique h2
    exact fun _ _ h => h
  | subTrans _ _ _ ihB ih1 ih2 =>
    intro σ f P Q hP hQ
    obtain ⟨P', hP', _⟩ := (ihB rfl σ σ f).means
    exact fun a b h => ih2 σ f _ _ hP' hQ a b (ih1 σ f _ _ hP hP' a b h)
  | subNever => exact fun σ f P Q hP _ a b h => ((base_inv (b := .never) hP).mp h).elim
  | @subBase _ a b h =>
    intro σ f P Q hP hQ x y hx
    have ha : a ≠ .any := by rintro rfl; cases h
    have hb : b ≠ .any := by rintro rfl; cases a <;> cases h
    obtain ⟨l, hl, h1, h2⟩ := (baseRel_iff ha).mp ((base_inv (b := a) hP).mp hx)
    exact (base_inv (b := b) hQ).mpr ((baseRel_iff hb).mpr ⟨l, Base.within_holds h hl, h1, h2⟩)
  | subNil =>
    intro σ f P Q hP ⟨_, hQ⟩ a b h
    obtain ⟨_, _, rfl⟩ := Interp.nullable_inv hQ
    obtain ⟨l, hl, h1, h2⟩ := (baseRel_iff (by decide)).mp ((base_inv (b := .nil) hP).mp h)
    cases l <;> cases hl
    exact nullable_iff.mpr (.inl ⟨h1, h2⟩)
  | subSuch =>
    intro σ f P Q ⟨l, hP⟩ hQ a b h
    obtain ⟨P', hP', rfl⟩ := Interp.such_inv hP
    cases Means.unique ⟨l, hP'⟩ hQ
    exact (such_iff.mp h).1
  | subSome =>
    intro σ f P Q hP ⟨_, hQ⟩ a b h
    obtain ⟨Q, hQ', rfl⟩ := Interp.nullable_inv hQ
    cases hP.unique ⟨_, hQ'⟩
    exact nullable_iff.mpr (.inr h)
  | subNullable _ ih =>
    intro σ f P Q ⟨_, hP⟩ ⟨_, hQ⟩ a b h
    obtain ⟨P, hP', rfl⟩ := Interp.nullable_inv hP
    obtain ⟨Q, hQ', rfl⟩ := Interp.nullable_inv hQ
    exact nullable_iff.mpr ((nullable_iff.mp h).imp id (ih σ f P Q ⟨_, hP'⟩ ⟨_, hQ'⟩ a b))
  | @subLevel _ l m hlm =>
    intro σ f P Q hP hQ A B h
    obtain ⟨S, h1, h2, extra, twin⟩ := SameType.of hP h
    obtain ⟨Q', hQ', h⟩ := SameType.member (s := .type m) (A := A) (B := B) ⟨S, h1.mono hlm, h2.mono hlm, (by
      cases m with
      | zero => cases Nat.le_zero.mp hlm; exact extra
      | succ => trivial), twin.mono hlm⟩
    cases hQ.unique hQ'
    exact h
  | subFunction _ ih =>
    intro σ f P Q hP hQ a b h
    obtain ⟨n, hT, hT', ih⟩ := ih
    obtain ⟨R, hR, rfl⟩ := hP.function_inv (ending_subst hT)
    obtain ⟨R', hR', rfl⟩ := hQ.function_inv (ending_subst hT')
    have h := flat_iff.mp h
    exact flat_iff.mpr ⟨h.1, ih σ f R R' hR hR' _ _ h.2⟩
  | @subRet _ δ ε _ _ fits _ ih =>
    refine ⟨_, rfl, rfl, fun σ f R R' hR hR' k k' hk => ?_⟩
    cases ε with
    | prog => exact Calls.program hR' _ _
    | total =>
      cases δ with
      | prog => cases fits
      | total =>
        obtain ⟨P, hP, rfl⟩ := Calls.retTotal hR
        obtain ⟨Q, hQ, rfl⟩ := Calls.retTotal hR'
        exact ih σ f P Q hP hQ _ _ hk
  | subResumption =>
    intro σ f P Q hP hQ a b h
    rw [hP.unique ⟨0, .resumption _ _⟩, flat_iff] at h
    obtain ⟨n, h1, h2⟩ := h
    obtain ⟨R, hR, rfl⟩ := hQ.function_inv (b := false) (n := 1) rfl
    exact flat_iff.mpr ⟨fun _ => ⟨⟨_, h1, rfl⟩, ⟨_, h2, rfl⟩⟩, Calls.pi_intro hR fun _ _ _ _ _ _ h => Calls.program h _ _⟩
  | subPi _ _ _ _ ihA ihT =>
    obtain ⟨n, hT, hT', ihT⟩ := ihT
    refine ⟨_, ending_pi hT, ending_pi hT', fun σ f R R' hR hR' k k' hk => Calls.pi_intro hR' fun P hP a b hab S' hS' => ?_⟩
    obtain ⟨Q, hQ, exist, _, elim⟩ := Calls.pi hR
    have hab' := ihA σ f P Q hP hQ a b hab
    obtain ⟨S, hS⟩ := exist a (hQ.good.left hab')
    have h := elim _ _ hk a b S hab' hS
    rw [subst_cons] at hS hS'
    exact ihT _ (f.cons hP hP (hP.good.left hab)) S S' hS hS' _ _ h
  | subAny _ _ ihA _ =>
    intro σ f P Q hP hQ a b h
    obtain ⟨P', h1, _, extra, _⟩ := (ihA rfl σ σ f).sort
    cases hP.unique ⟨_, h1⟩
    exact (base_inv (b := .any) hQ).mpr (extra a b h)
  | sameRuns _ _ e iha ihb =>
    intro σ τ f
    exact (ihb rfl σ τ f).join (e.join f.fills).symm (.refl _)
  | sameSymm _ ih =>
    intro σ τ f
    obtain ⟨P, h1, h2, h3⟩ := ih τ σ f.symm
    exact ⟨P, h2, h1, h1.good.1 _ _ h3⟩
  | sameTrans _ _ ih ih' =>
    intro σ τ f
    obtain ⟨P, h1, h2, h3⟩ := ih σ τ f
    obtain ⟨Q, h4, _, h6⟩ := ih' τ τ f.right
    cases h2.unique h4
    exact ⟨P, h1, h2, h1.good.2.1 _ _ _ h3 h6⟩
  | sameConv _ _ iht ih =>
    intro σ τ f
    obtain ⟨P, h1, _, h3⟩ := iht σ τ f
    obtain ⟨P1, h4, h5⟩ := (ih σ σ f.left).means
    obtain ⟨P2, h6, h7⟩ := (ih σ τ f).means
    cases h1.unique h4
    cases h1.unique h6
    exact ⟨P, h5, h7, h3⟩
  | sameInside _ _ iha iht =>
    intro σ τ f
    obtain ⟨P, h1, h2, h3⟩ := iha σ τ f
    obtain ⟨P', h1', _, h3'⟩ := iha τ τ f.right
    cases h2.unique h1'
    obtain ⟨Q, h4, _, h6⟩ := iht rfl _ _ (f.cons h1 h2 h3)
    -- The type is seen with `a` on both sides.
    obtain ⟨Q1, h7, h8, _⟩ := iht rfl _ _ (f.cons h1 h2 (h1.good.2.1 _ _ _ h3 (h1.good.1 _ _ h3')))
    cases h4.unique h7
    exact ⟨Q, by rw [inst_cons]; exact h4, by rw [inst_cons]; exact h8, by rw [inst_cons, inst_cons]; exact h6⟩
  | @sameEta Γ g T s _ _ ihT ihf =>
    intro σ τ f
    obtain ⟨⟨n, hb⟩, ihT⟩ := ihT
    obtain ⟨P, h1, h2, h3⟩ := ihf rfl σ τ f
    obtain ⟨R, hR, rfl⟩ := h1.function_inv (ending_subst hb)
    have h3 := flat_iff.mp h3
    refine ⟨_, h1, h2, flat_iff.mpr ⟨fun e => ⟨(h3.1 e).1, ?_⟩, ?_⟩⟩
    · rw [expand_subst hb .done]; exact ⟨_, .refl _, expand_shape (ending_subst hb) _ _⟩
    · rw [expand_subst hb .done]; exact expand_calls (f := g.subst σ) hb .done .done hR h3.2
  | @sameCalls Γ g h T s _ _ _ _ ihT ihg ihh ih =>
    intro σ τ f
    obtain ⟨⟨n, hb⟩, ihT⟩ := ihT
    obtain ⟨_, _, R, hR, hR', both, _⟩ := ihT σ τ f
    obtain ⟨P, h1, _, h3⟩ := ihg rfl σ τ f
    obtain ⟨Q, h4, _, h6⟩ := ihh rfl σ τ f
    cases h1.unique ⟨_, .function (ending_subst hb) hR⟩
    cases h4.unique ⟨_, .function (ending_subst hb) hR⟩
    exact ⟨_, h1, ⟨_, .function (ending_subst hb) hR'⟩, flat_iff.mpr ⟨fun e => ⟨((flat_iff.mp h3).1 e).1, ((flat_iff.mp h6).1 e).2⟩, ih .done σ τ f R both⟩⟩
  | @callsPi Γ g h as π A T _ ih =>
    intro has σ τ f R hR
    cases (hR : Both (Term.pi π (A.subst σ) (T.subst (liftSubst σ))) (Term.pi π (A.subst τ) (T.subst (liftSubst τ))) R) with
    | pi h1 h2 _ _ hT =>
      intro a b R' _ hab hR'
      have both := hT a b R' hab hR'
      rw [subst_cons, subst_cons] at both
      have := ih (snoc_isArgs (isArgs_shift has 1) _ _) _ _ (f.cons h1 h2 hab) R' both
      simpa only [snoc_subst (isArgs_shift has 1), shift_cons, shift_zero, append_snoc (has.subst _), Term.subst, Typekernel.cons] using this
  | @callsTotal Γ _ _ as B _ ih =>
    intro has σ τ f R hR
    cases (hR : Both (node (.ret .total) (B.subst σ) _) (node (.ret .total) (B.subst τ) _) R) with
    | total hP _ =>
      obtain ⟨Q, h1, _, h3⟩ := ih σ τ f
      cases hP.unique h1
      show (fun x y => Meaning.rel _ x y) (app _ (append _ done)) (app _ (append _ done))
      rw [append_done (has.subst σ), append_done (has.subst τ)]
      exact h3
  | @callsProof Γ _ _ as B _ ih =>
    intro has σ τ f R hR
    cases (hR : Both (node .all (B.subst σ) _) (node .all (B.subst τ) _) R) with
    | all hP _ =>
      obtain ⟨Q, h1, _, h3⟩ := ih σ τ f
      cases hP.unique h1
      show (fun x y => Meaning.rel _ x y) (app _ (append _ done)) (app _ (append _ done))
      rw [append_done (has.subst σ), append_done (has.subst τ)]
      exact h3
  | sameFields h hC frozen _ _ hT _ iha ihb ih =>
    intro σ τ f
    obtain ⟨P, h1, h2, ha⟩ := iha rfl σ τ f
    obtain ⟨Q, h1', _, hb⟩ := ihb rfl σ τ f
    cases h1.unique h1'
    have good := h1.good
    exact ⟨P, h1, h2, (hM _ _ h).extensional hC frozen hT h1 (good.left ha) (good.right hb) (ih σ τ f)⟩
  | partsDone =>
    intro σ τ _ l R hR fs gs h h' _ _
    cases Interp.fieldsEnd_inv hR
    exact flat_iff.mpr ⟨(flat_iff.mp h).1, (flat_iff.mp h').1⟩
  | @partsField _ _ _ _ π A T _ _ ih ihs =>
    intro σ τ f l R hR fs gs h h' ha hb
    obtain ⟨P, F, hP, _, one, moves, hT, rfl⟩ := Interp.fieldsPi_inv (A := A.subst σ) hR
    obtain ⟨x, _, m, _, R1, rfl, e, hx, hR1, h⟩ := consRel_iff.mp h
    cases e
    obtain ⟨y, _, n, _, R2, rfl, e, _, hR2, h'⟩ := consRel_iff.mp h'
    cases e
    obtain ⟨Q, h1, _, h3⟩ := ih σ τ f
    cases Means.unique ⟨_, hP⟩ h1
    have hxy := h1.good.join h3 ha.first hb.first
    cases one _ _ _ (moves _ _ _ hxy hR1) hR2
    have next := At.inst_join (hT x R1 hx hR1) ha.first.symm
    exact consRel_iff.mpr ⟨x, y, m, n, R1, rfl, rfl, hxy, hR1, ihs σ τ f l R1 (by rw [inst_subst]; exact next) m n h h' ha.rest hb.rest⟩
  | sameProofs _ _ _ ihP ihp ihq =>
    intro σ τ f
    obtain ⟨P, h1, h2, extra, _⟩ := (ihP rfl σ τ f).sort
    obtain ⟨Q, h3, _, h⟩ := ihp rfl σ τ f
    cases Means.unique ⟨_, h1⟩ h3
    exact ⟨P, ⟨_, h1⟩, ⟨_, h2⟩, extra _ _ _ _ h⟩

end Typekernel.Core
