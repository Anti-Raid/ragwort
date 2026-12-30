import Typekernel.Consistent

/-!
# Accepted declarations

`facts_of_simple` proves the facts about data types that `sound` needs. It goes through the types in the order of their numbers, since a
declaration may use only earlier types.
-/

namespace Typekernel

set_option linter.unusedSectionVars false

variable [Decls]

open Term Stage

/-! ## Lists of parameters -/

/-- The parameters `as` and then `rest`. -/
def argsOf : List Term → Term → Term
  | [], rest => rest
  | a :: as, rest => arg .erased a (argsOf as rest)

/-- The values of the variables after the parameters `as`. -/
def envOf : List Term → (Nat → Term) → Nat → Term
  | [], σ => σ
  | a :: as, σ => envOf as (cons a σ)

theorem argsOf_add (as : List Term) (a rest : Term) : argsOf (as ++ [a]) rest = argsOf as (arg .erased a rest) := by
  induction as with
  | nil => rfl
  | cons _ _ ih => exact congrArg _ ih

theorem envOf_add (as : List Term) (a : Term) : ∀ σ, envOf (as ++ [a]) σ = cons a (envOf as σ) := by
  induction as with
  | nil => exact fun _ => rfl
  | cons _ _ ih => exact fun _ => ih _

theorem argsOf_isArgs (as : List Term) : IsArgs (argsOf as done) := by
  induction as with
  | nil => exact .done
  | cons _ _ ih => exact .arg ih

theorem argsOf_count (as : List Term) : (argsOf as done).argCount = as.length := by
  induction as with
  | nil => rfl
  | cons _ _ ih => exact congrArg (· + 1) ih

theorem argsOf_subst (as : List Term) : ∀ σ, argsSubst (argsOf as done) σ = envOf as σ := by
  induction as with
  | nil => exact fun _ => rfl
  | cons _ _ ih => exact fun _ => ih _

theorem argsOf_splits (as : List Term) (fs : Term) : Splits (argsOf as done) (argsOf as fs) fs := by
  induction as with
  | nil => exact .done _
  | cons _ _ ih => exact .arg (.refl _) ih

theorem envOf_skip (as : List Term) : ∀ σ i, envOf as σ (as.length + i) = σ i := by
  induction as with
  | nil => intro σ i; exact congrArg σ (Nat.zero_add i)
  | cons a as ih =>
    intro σ i
    show envOf as (cons a σ) (as.length + 1 + i) = _
    rw [show as.length + 1 + i = as.length + (i + 1) by omega, ih]
    rfl

theorem ownParams_env (as : List Term) : ∀ σ, (ownParams as.length 0).subst (envOf as σ) = argsOf as done := by
  induction as with
  | nil => exact fun _ => rfl
  | cons a as ih =>
    intro σ
    show arg .erased (envOf as (cons a σ) (0 + as.length)) ((ownParams as.length 0).subst (envOf as (cons a σ))) = _
    rw [ih, Nat.zero_add, show envOf as (cons a σ) as.length = a from envOf_skip as (cons a σ) 0]
    rfl

theorem ownParams_shift (n k : Nat) (a : Term) (σ : Nat → Term) :
    (ownParams n (k + 1)).subst (cons a σ) = (ownParams n k).subst σ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show arg .erased (cons a σ (k + 1 + n)) _ = arg .erased (σ (k + n)) _
    rw [ih, show k + 1 + n = k + n + 1 by omega]
    rfl

theorem peel_next {π : Count} {A T' : Term} : ∀ {n : Nat} {T : Term}, peel n T = pi π A T' → peel (n + 1) T = T' := by
  intro n
  induction n with
  | zero => intro T h; subst h; rfl
  | succ n ih =>
    intro T h
    cases T with
    | bind _ _ T => exact ih (T := T) h
    | _ => cases h

/-! ## Fields -/

/-- As `SimpleFields`, without what only the kernel needs. -/
inductive FieldList (M : Module) (d params l : Nat) : Ctx → Nat → Term → List Bool → Prop where
  | done {Γ fields} : FieldList M d params l Γ fields (ret .total (dataType d (ownParams params fields))) []
  | field {Γ fields π A T s cells} : Ok M (.term .erased Γ A (sort s) .total Uses.none) → s.number ≤ l →
      FieldList M d params l (⟨π, A, none, false, false⟩ :: Γ) (fields + 1) T cells →
      FieldList M d params l Γ fields (pi π A T) (false :: cells)

theorem SimpleFields.list {M : Module} {d params l fields : Nat} {safe : Bool} {Γ Δ : Ctx} {T : Term} {cells : List Bool}
    (h : SimpleFields M d safe params l Γ Δ fields T cells) : FieldList M d params l Γ fields T cells := by
  induction h with
  | done => exact .done
  | proof hA hm _ ih | erased hA hm _ ih | field hA hm _ _ ih => exact .field hA hm ih

section
variable {M : Module} (hs : ∀ j, Ok M j → Sem j) {d n l : Nat}
include hs

theorem fits_next {Γ : Ctx} {σ : Nat → Term} {π : Count} {A a : Term} {P : Meaning} (f : Fits Γ σ) (hA : Means (A.subst σ) P) (ha : P a) :
    Fits (⟨π, A, none, false, false⟩ :: Γ) (cons a σ) := f.cons ⟨P, hA, fun _ => ha⟩ (fun _ h => by cases h) rfl

theorem FieldList.shape {Γ : Ctx} {k : Nat} {T : Term} {cells : List Bool} (h : FieldList M d n l Γ k T cells) :
    Telescope T ∧ T.ending = some (false, cells.length) ∧ ∀ (i : Nat) (b : Bool), cells[i]? = some b → b = false := by
  induction h with
  | done => exact ⟨.ret _ _ _, rfl, fun i b h => by simp at h⟩
  | field _ _ _ ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨.pi h1, ending_pi h2, fun i b h => ?_⟩
    cases i with
    | zero => cases h; rfl
    | succ i => exact h3 i b h

theorem FieldList.means {Γ : Ctx} {k : Nat} {T : Term} {cells : List Bool} (h : FieldList M d n l Γ k T cells) :
    ∀ σ, Fits Γ σ → ∃ R, At l (T.subst σ) (.fields R) := by
  induction h with
  | done => exact fun _ _ => ⟨_, .fieldsEnd _ _ _⟩
  | @field Γ k π A T s cells hA hm _ ih =>
    intro σ f
    obtain ⟨P, hP, _⟩ := SemType.of (hs _ hA rfl σ f)
    refine ⟨_, .fieldsPi (F := fun a R => At l ((T.subst (liftSubst σ)).inst a) (.fields R)) (hP.mono hm) (fun a ha => ?_) fun _ _ _ h => h⟩
    rw [subst_cons]
    exact ih _ (fits_next hs f ⟨_, hP⟩ ha)

/-- The type of a constructor, after its parameters. -/
theorem FieldList.type {Γ : Ctx} {k : Nat} {T : Term} {cells : List Bool} (h : FieldList M d n l Γ k T cells) :
    ∀ σ, Fits Γ σ → SemType (.type l) (dataType d ((ownParams n k).subst σ)) → SemTele (.type l) (T.subst σ) := by
  induction h with
  | done => intro σ _ ⟨P, hP, _⟩; exact semRet _ hP
  | @field Γ k π A T s cells hA hm rest ih =>
    intro σ f h
    obtain ⟨P, hP, _⟩ := SemType.of (hs _ hA rfl σ f)
    obtain ⟨_, hb, _⟩ := rest.shape hs
    have := semPi (l := l) (s := .type l) (π := π) (hP.mono hm) ⟨_, ending_subst (σ := liftSubst σ) hb⟩ fun a ha => by
      rw [subst_cons]
      exact ih _ (fits_next hs f ⟨_, hP⟩ ha) (by rw [ownParams_shift]; exact h)
    rwa [show (Level.type l).above l = .type l from congrArg Level.type (Nat.max_self l)] at this

/-- Something that makes a right value of right fields has the type of the constructor. -/
theorem FieldList.make {Γ : Ctx} {k : Nat} {T : Term} {cells : List Bool} (h : FieldList M d n l Γ k T cells) :
    ∀ {σ : Nat → Term} {l' : Nat} {R : FieldMeaning} {P : Meaning}, Fits Γ σ → At l' (T.subst σ) (.fields R) →
    Means (dataType d ((ownParams n k).subst σ)) P → ∀ R', Calls (T.subst σ) R' → ∀ q : Term → Term, (∀ fs, R fs → P (q fs)) →
    R' q ∧ ∀ s c, (∀ t, t ≤ s → ∀ fs parts, R fs → t.Later (fun u => R.real u fs parts) → parts.length = cells.length → ∀ frames,
      Accepts t frames (P.Total (q fs)) → c parts t frames) → R'.real s q c := by
  induction h with
  | done =>
    intro σ l' R P _ hR hP R' hR' q hq
    obtain ⟨P', hP', rfl⟩ := Calls.retTotal hR'
    cases hP.unique hP'
    have hR : At l' (node (.ret .total) _ _) (.fields R) := hR
    cases hR.fieldsEnd_inv
    exact ⟨hq Term.done rfl, fun s c h t ht frames hf => h t ht Term.done [] rfl (fun _ _ => ⟨rfl, rfl⟩) rfl frames hf⟩
  | @field Γ k π A T s cells hA hm _ ih =>
    intro σ l' R P f hR hP R' hR' q hq
    obtain ⟨PA, F, hPA, hF, hT, rfl⟩ := hR.fieldsPi_inv
    have next (a : Term) (ha : PA a) (R2 : CallMeaning) (hR2 : Calls ((T.subst (liftSubst σ)).inst a) R2) :
        ∃ Ra, F a Ra ∧ R2 (fun as => q (arg π a as)) ∧ ∀ (s : Stage) (c : Comp), (∀ t, t ≤ s → ∀ (fs : Term) (parts : List Value), Ra fs →
          t.Later (fun u => Ra.real u fs parts) → parts.length = cells.length → ∀ frames, Accepts t frames (P.Total (q (arg π a fs))) →
            c parts t frames) → R2.real s (fun as => q (arg π a as)) c := by
      obtain ⟨Ra, hRa⟩ := hF a ha
      have hT' := hT a Ra ha hRa
      rw [subst_cons] at hT' hR2
      exact ⟨Ra, hRa, ih (fits_next hs f ⟨_, hPA⟩ ha) hT' (by rw [ownParams_shift]; exact hP) R2 hR2 (fun as => q (arg π a as))
        fun fs hfs => hq _ ⟨a, fs, Ra, rfl, ha, hRa, hfs⟩⟩
    refine ⟨Calls.pi_intro hR' fun P' hP' a ha R2 hR2 => ?_, fun s c h => Calls.pi_intro_real hR' fun P' hP' a ha R2 hR2 t ht v hv => ?_⟩
    · cases hP'.unique ⟨_, hPA⟩
      obtain ⟨_, _, h, _⟩ := next a ha R2 hR2
      exact h
    · cases hP'.unique ⟨_, hPA⟩
      obtain ⟨Ra, hRa, _, h2⟩ := next a ha R2 hR2
      refine h2 t _ fun t' ht' fs parts hfs later length frames hf => ?_
      refine h t' (le_trans ht' ht) (arg π a fs) (v :: parts) ⟨a, fs, Ra, rfl, ha, hRa, hfs⟩ (fun u hu => ?_) (congrArg (· + 1) length) frames hf
      refine ⟨a, fs, Ra, v, parts, rfl, ha, hRa, rfl, ?_, later u hu⟩
      exact hv.imp id fun hv => ⟨hv.1, (hv.2.mono (Means.good ⟨_, hPA⟩ |>.2.2 a v) ht') u hu⟩

/-! ## The type -/

theorem params_type {Γ : Ctx} {K : Term} (h : SimpleParams M Γ K) :
    (∃ m, K.ending = some (false, m)) ∧ ∃ L, ∀ σ, Fits Γ σ → SemTele (.type L) (K.subst σ) := by
  induction h with
  | @done Γ l => exact ⟨⟨_, rfl⟩, l + 1, fun σ _ => semRet _ (.sort (s := .type l) (Nat.lt_succ_self l))⟩
  | @param Γ P K s hP _ ih =>
    obtain ⟨⟨m, hb⟩, L, ih⟩ := ih
    refine ⟨⟨_, ending_pi hb⟩, max s.number L, fun σ f => ?_⟩
    obtain ⟨PP, hPP, _⟩ := SemType.of (hs _ hP rfl σ f)
    refine semPi (l := s.number) (s := .type L) hPP ⟨m, ending_subst hb⟩ fun a ha => ?_
    rw [subst_cons]
    exact ih _ (fits_next hs f ⟨_, hPP⟩ ha)

/-- Parameters that fit make a type. -/
theorem type_member {D : Data} (hD : Decls.data d = some D) {safe : Bool} {Γ : Ctx} {K : Term} (h : SimpleParams M Γ K) :
    ∀ as : List Term, Fits Γ (envOf as var) → D.ty.pis = as.length + K.pis →
    (∀ (c : Nat) (C : Ctor), D.ctors[c]? = some C → ∃ Δ cells, SimpleCtor M d safe as.length Γ Δ K (peel as.length C.ty) cells) →
    ∀ R, Calls (K.subst (envOf as var)) R → R fun rest => app (atom (.data d)) (argsOf as rest) := by
  induction h with
  | @done Γ l =>
    intro as f count ctors R hR
    obtain ⟨P, hP, rfl⟩ := Calls.retTotal (B := sort (.type l)) hR
    have all : ∀ c : Nat, ∃ R : FieldMeaning, ∀ C : Ctor, D.ctors[c]? = some C → At l (C.fieldsFor (argsOf as done)) (.fields R) := by
      intro c
      cases hC : D.ctors[c]? with
      | none => exact ⟨.nil, fun C h => by cases h⟩
      | some C =>
        obtain ⟨Δ, cells, hc⟩ := ctors c C hC
        cases hc with
        | fields hf =>
          obtain ⟨R, hR⟩ := hf.list.means hs _ f
          refine ⟨R, fun C' h => ?_⟩
          cases h
          unfold Ctor.fieldsFor
          rw [argsOf_count, argsOf_subst]
          exact hR
    obtain ⟨F, hF⟩ := Classical.axiomOfChoice all
    have : SemType (.type l) (dataType d (argsOf as done)) := by
      refine ⟨_, .data (R := F) hD (argsOf_isArgs as) (by rw [argsOf_count]; exact count) hF, ?_⟩
      cases l with
      | zero => rintro v ⟨_, _, _, _, _, h, _⟩; exact ⟨_, _, h, rfl⟩
      | succ => trivial
    obtain ⟨P', hP', h⟩ := this.member
    cases hP.unique hP'
    exact h
  | @param Γ P K s hP _ ih =>
    intro as f count ctors R hR
    refine Calls.pi_intro hR fun PP hPP a ha R' hR' => ?_
    rw [subst_cons, ← envOf_add] at hR'
    have := ih (as ++ [a]) (by rw [envOf_add]; exact fits_next hs f hPP ha) (by
      rw [count, List.length_append]
      show as.length + (K.pis + 1) = as.length + 1 + K.pis
      omega) (fun c C hC => ?_) R' hR'
    · simp only [argsOf_add] at this
      exact this
    · obtain ⟨Δ, cells, hc⟩ := ctors c C hC
      generalize hT : peel as.length C.ty = T at hc
      cases hc with
      | param hc => exact ⟨_, _, by rw [List.length_append, show as.length + [a].length = as.length + 1 from rfl, peel_next hT]; exact hc⟩

/-! ## Constructors -/

theorem ctor_type {safe : Bool} {Γ : Ctx} {K : Term} (h : SimpleParams M Γ K) : ∀ {n : Nat} {Δ : Ctx} {T : Term} {cells : List Bool},
    SimpleCtor M d safe n Γ Δ K T cells → Telescope T ∧ T.ending = some (false, cells.length) ∧
    (∀ (i : Nat) (b : Bool), cells[i]? = some b → b = false) ∧
    ∃ L, ∀ as : List Term, as.length = n → Fits Γ (envOf as var) → ∀ RK, Calls (K.subst (envOf as var)) RK →
      (RK fun rest => app (atom (.data d)) (argsOf as rest)) → SemTele (.type L) (T.subst (envOf as var)) := by
  induction h with
  | @done Γ l =>
    intro n Δ T cells hc
    cases hc with
    | fields hf =>
      obtain ⟨h1, h2, h3⟩ := hf.list.shape hs
      refine ⟨h1, h2, h3, l, fun as len f RK hRK mem => ?_⟩
      subst len
      obtain ⟨P, hP, rfl⟩ := Calls.retTotal (B := sort (.type l)) hRK
      refine hf.list.type hs _ f ?_
      rw [ownParams_env]
      exact .of ⟨P, hP, mem⟩
  | @param Γ P K s hP _ ih =>
    intro n Δ T cells hc
    cases hc with
    | param hc =>
      obtain ⟨h1, h2, h3, L, h4⟩ := ih hc
      refine ⟨.pi h1, ending_pi h2, fun i b h => ?_, max s.number L, fun as len f RK hRK mem => ?_⟩
      · cases i with
        | zero => cases h; rfl
        | succ i => exact h3 i b h
      obtain ⟨PP, hPP, _⟩ := SemType.of (hs _ hP rfl _ f)
      refine semPi (l := s.number) (s := .type L) hPP ⟨_, ending_subst h2⟩ fun a ha => ?_
      obtain ⟨R', hR', mem', _⟩ := Calls.pi_elim hRK ⟨_, hPP⟩ ha
      rw [subst_cons, ← envOf_add] at hR' ⊢
      refine h4 (as ++ [a]) (by simp [len]) (by rw [envOf_add]; exact fits_next hs f ⟨_, hPP⟩ ha) R' hR' ?_
      simp only [argsOf_add]
      exact mem' _ mem
end

/-- Without mutable fields, a constructor takes no space in the heap. -/
theorem allocate_frozen (heap : List Value) : ∀ (vs : List Value) (cells : List Bool), vs.length = cells.length →
    (∀ (i : Nat) (b : Bool), cells[i]? = some b → b = false) → State.allocate heap vs cells = (vs, heap) := by
  intro vs
  induction vs with
  | nil => intro cells _ _; simp [State.allocate]
  | cons v vs ih =>
    intro cells len frozen
    cases cells with
    | nil => cases len
    | cons b cells =>
      cases frozen 0 b rfl
      simp only [State.allocate]
      rw [ih cells (Nat.succ.inj len) fun i b h => frozen (i + 1) b h]

section
variable {M : Module} (hs : ∀ j, Ok M j → Sem j) {d : Nat}
include hs

/-- What a constructor needs to be used at its type. -/
theorem ctor_member {D : Data} (hD : Decls.data d = some D) {c : Nat} {C : Ctor} (hC : D.ctors[c]? = some C)
    (frozen : ∀ (i : Nat) (b : Bool), C.cells[i]? = some b → b = false) {safe : Bool} {Γ : Ctx} {K : Term} (h : SimpleParams M Γ K) :
    ∀ {Δ : Ctx} {cells : List Bool} (as : List Term), SimpleCtor M d safe as.length Γ Δ K (peel as.length C.ty) cells →
    C.cells.length = as.length + cells.length → Fits Γ (envOf as var) → ∀ RK, Calls (K.subst (envOf as var)) RK →
    (RK fun rest => app (atom (.data d)) (argsOf as rest)) → ∀ R', Calls ((peel as.length C.ty).subst (envOf as var)) R' →
    (R' fun rest => app (atom (.ctor d c C.cells)) (argsOf as rest)) ∧
      ∀ s, R'.real s (fun rest => app (atom (.ctor d c C.cells)) (argsOf as rest))
        fun vs => Meaning.callOf (.ctor d c C.cells) (List.replicate as.length .hole ++ vs) := by
  induction h with
  | @done Γ l =>
    intro Δ cells as hc len f RK hRK mem R' hR'
    cases hc with
    | fields hf =>
      obtain ⟨P, hP, rfl⟩ := Calls.retTotal (B := sort (.type l)) hRK
      obtain ⟨Q, hQ, _⟩ := SemType.of ⟨P, hP, mem⟩
      obtain ⟨D', R, hD', _, hR, rfl⟩ := hQ.data_inv (argsOf_isArgs as)
      rw [hD] at hD'
      cases hD'
      have hR := hR c C hC
      have e : C.fieldsFor (argsOf as done) = (peel as.length C.ty).subst (envOf as var) := by
        unfold Ctor.fieldsFor
        rw [argsOf_count, argsOf_subst]
      rw [e] at hR
      have made := hf.list.make hs f hR (P := .data d D (argsOf as done) R) (by rw [ownParams_env]; exact ⟨_, hQ⟩) R' hR'
        (fun rest => app (atom (.ctor d c C.cells)) (argsOf as rest)) fun fs hfs => ⟨c, C, _, fs, hC, .refl _, argsOf_splits as fs, hfs⟩
      refine ⟨made.1, fun s => made.2 s _ fun t _ fs parts hfs later length frames hf => ?_⟩
      intro c' heap checked hh
      have length : (List.replicate as.length Value.hole ++ parts).length = C.cells.length := by simp [length, len]
      have : State.call ⟨c', frames, heap⟩ checked (.ctor d c C.cells) (List.replicate as.length .hole ++ parts) =
          .next ⟨.value (.data d c (List.replicate as.length .hole ++ parts)), frames, heap⟩ := by
        simp only [State.call, length, ite_true]
        rw [allocate_frozen heap _ _ length frozen]
      rw [this]
      refine outSafe_next.mpr (hf.value hh fun u hu => ⟨c, C, _, fs, parts, hC, .refl _, argsOf_splits as fs, hfs, by rw [argsOf_count], ?_⟩)
      exact later.mono ((At.respects hR).2.2 fs parts) (upto_le (Nat.le_of_lt hu))
  | @param Γ P K s hP _ ih =>
    intro Δ cells as hc len f RK hRK mem R' hR'
    generalize hT : peel as.length C.ty = T at hc hR'
    cases hc with
    | @param _ _ _ _ _ T cells hc =>
      obtain ⟨PP, hPP, _⟩ := SemType.of (hs _ hP rfl _ f)
      have next (a : Term) (ha : PP a) (R2 : CallMeaning) (hR2 : Calls ((T.subst (liftSubst (envOf as var))).inst a) R2) :
          (R2 fun rest => app (atom (.ctor d c C.cells)) (argsOf as (arg .erased a rest))) ∧
            ∀ s, R2.real s (fun rest => app (atom (.ctor d c C.cells)) (argsOf as (arg .erased a rest)))
              fun vs => Meaning.callOf (.ctor d c C.cells) (List.replicate as.length .hole ++ .hole :: vs) := by
        obtain ⟨R3, hR3, mem', _⟩ := Calls.pi_elim hRK ⟨_, hPP⟩ ha
        rw [subst_cons, ← envOf_add] at hR3 hR2
        have size : (as ++ [a]).length = as.length + 1 := by simp
        have hc : SimpleCtor M d safe (as ++ [a]).length (⟨.erased, P, none, false, false⟩ :: Γ) (⟨.erased, P, none, false, true⟩ :: Δ) K
            (peel (as ++ [a]).length C.ty) cells := by rw [size, peel_next hT]; exact hc
        have := ih (as ++ [a]) hc (by rw [len, size]; simp only [List.length_cons]; omega) (by rw [envOf_add]; exact fits_next hs f ⟨_, hPP⟩ ha)
          R3 hR3 (by simp only [argsOf_add]; exact mem' _ mem) R2 (by rw [size, peel_next hT]; exact hR2)
        simp only [argsOf_add, size, List.replicate_succ', List.append_assoc, List.singleton_append] at this
        exact this
      refine ⟨Calls.pi_intro hR' fun P' hP' a ha R2 hR2 => ?_, fun s => Calls.pi_intro_real hR' fun P' hP' a ha R2 hR2 t _ v hv => ?_⟩
      · cases hP'.unique ⟨_, hPP⟩
        exact (next a ha R2 hR2).1
      · cases hP'.unique ⟨_, hPP⟩
        have := (next a ha R2 hR2).2 t
        obtain ⟨_, rfl⟩ := hv.resolve_right fun h => h.1 rfl
        exact this

/-- The facts about a type, if the module of the earlier types is right. -/
theorem data_facts {D : Data} (hD : Decls.data d = some D) (closed : D.ty.Closed) (params : SimpleParams M [] D.ty)
    (ctors : ∀ C ∈ D.ctors, C.ty.Closed ∧ SimpleCtor M d D.safe 0 [] [] D.ty C.ty C.cells) : DataFacts d D := by
  obtain ⟨_, L, type⟩ := params_type hs params
  obtain ⟨⟨m, hb⟩, RK, hRK, _⟩ := type var (.nil _)
  have mem := type_member hs hD (safe := D.safe) params [] (.nil _) (Nat.zero_add _).symm
    (fun c C hC => ⟨[], C.cells, (ctors C (List.mem_of_getElem? hC)).2⟩) RK ⟨_, hRK⟩
  refine ⟨hD, closed, ?_, fun c C hC => ?_⟩
  · refine ⟨_, ⟨L, .function (by rw [closed.subst_eq] at hb; exact hb) (by rw [closed.subst_eq] at hRK; exact hRK)⟩, fun _ => ?_, mem⟩
    exact ⟨_, .refl _, rfl⟩
  · obtain ⟨hclosed, hc⟩ := ctors C (List.mem_of_getElem? hC)
    obtain ⟨tele, hend, frozen, L', ctype⟩ := ctor_type hs params hc
    obtain ⟨_, R, hR, _⟩ := ctype [] rfl (.nil _) RK ⟨_, hRK⟩ mem
    have made := ctor_member hs hD hC frozen params [] hc (Nat.zero_add _).symm (.nil _) RK ⟨_, hRK⟩ mem R ⟨_, hR⟩
    have hR : At L' C.ty (.call R) := by rw [← hclosed.subst_eq (envOf [] var)]; exact hR
    refine ⟨hclosed, tele, frozen, _, ⟨L', .function hend hR⟩, ⟨fun _ => ⟨_, .refl _, rfl⟩, made.1⟩, fun s => ⟨⟨_, _, .refl _, rfl, rfl⟩, rfl, made.2 s⟩⟩
end

/-! ## Modules -/

/-- **Accepted declarations are right.** -/
theorem facts_of_simple {M : Module} (hd : ∀ c, M.defn c = none) (hM : M.Simple) (all : ∀ d D, M.data d = some D → Decls.data d = some D) :
    M.Facts := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro D hD
    obtain ⟨closed, params, ctors⟩ := hM d D hD
    have earlier : (M.before d).Facts := by
      intro e E hE
      simp only [Module.before] at hE
      split at hE
      · rename_i he; exact ih e he E hE
      · cases hE
    exact data_facts (fun _ h => sound (M := M.before d) hd earlier h) (all d D hD) closed params ctors

end Typekernel

namespace Typekernel

open Term

/-- **S2, for modules without definitions and without data types that contain themselves.** No total term proves the statement without a
proof. -/
theorem no_proof_of_false_plain {M : Module} (hd : ∀ c, M.defn c = none) (hM : M.Simple) (t : Term) (U : Uses) :
    ¬ Ok M (.term .erased [] t (atom .false) .total U) := by
  let _ : Decls := ⟨M.data⟩
  intro h
  obtain ⟨P, hP, ht⟩ := sound hd (facts_of_simple hd hM fun _ _ h => h) h rfl var (.nil _)
  rw [hP.unique ⟨0, .falsum⟩] at ht
  exact ht

/-- A module without data types. -/
theorem Module.Simple.of_none {M : Module} (h : ∀ d, M.data d = none) : M.Simple := fun d D hD => by rw [h d] at hD; cases hD

end Typekernel
