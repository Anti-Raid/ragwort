import Typekernel.Model

/-!
# Nothing proves `False`

`sound` shows that each rule respects the meanings of `Model.lean`: a total term belongs to the meaning of its type, for all values of its
variables. `False` means no terms, so no total term has that type.

This covers modules without definitions and without data types.
-/

namespace Typekernel

open Term
open Interp (IsTele)

/-! ## Values for the variables -/

/-- Adds the value of the innermost variable. -/
def cons (a : Term) (σ : Nat → Term) : Nat → Term
  | 0 => a
  | i + 1 => σ i

theorem subst_cons (t a : Term) (σ : Nat → Term) : (t.subst (liftSubst σ)).inst a = t.subst (cons a σ) := by
  simp only [inst, subst_subst]
  congr
  funext i
  cases i with
  | zero => rfl
  | succ i => simp only [liftSubst, subst_rename, cons]; exact subst_var (σ i)

theorem inst_cons (t a : Term) (σ : Nat → Term) : (t.inst a).subst σ = t.subst (cons (a.subst σ) σ) := by
  rw [inst_subst, subst_cons]

theorem shift_cons (t a : Term) (i : Nat) (σ : Nat → Term) : (t.shift (i + 1)).subst (cons a σ) = (t.shift i).subst σ := by
  simp only [shift, subst_rename]
  rfl

theorem shift_zero (t : Term) : t.shift 0 = t := rename_id t

/-- Each variable has a value of its type. A variable with a known value has that value. -/
structure Fits (Γ : Ctx) (σ : Nat → Term) : Prop where
  typed : ∀ i (e : Entry), Γ[i]? = some e → ∃ P, Means ((e.ty.shift (i + 1)).subst σ) P ∧ (e.late = false → P (σ i))
  fills : Fills Γ σ
  /-- Only declarations of data types have such parameters. -/
  notSafe : ∀ (i : Nat) (e : Entry), Γ[i]? = some e → e.safe = false

theorem Fits.nil (σ : Nat → Term) : Fits [] σ := ⟨fun _ _ h => (by cases h), fun _ _ _ h => (by cases h), fun _ _ h => (by cases h)⟩

theorem Fits.cons {Γ : Ctx} {σ : Nat → Term} {e : Entry} {a : Term} (h : Fits Γ σ)
    (typed : ∃ P, Means (e.ty.subst σ) P ∧ (e.late = false → P a)) (known : ∀ v, e.val = some v → Join a (v.subst σ))
    (hs : e.safe = false) : Fits (e :: Γ) (cons a σ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i e' hi
    rw [shift_cons]
    cases i with
    | zero => cases hi; rw [shift_zero]; exact typed
    | succ i => exact h.typed i e' hi
  · intro i e' v hi hv
    rw [shift_cons]
    cases i with
    | zero => cases hi; rw [shift_zero]; exact known v hv
    | succ i => exact h.fills i e' v hi hv
  · intro i e' hi
    cases i with
    | zero => cases hi; exact hs
    | succ i => exact h.notSafe i e' hi

/-! ## Types of a sort -/

/-- Whether the members of the types of this sort are proofs. -/
def Level.proofs : Level → Bool
  | .type _ => false
  | .prop _ => true

/-- `A` is a type of sort `s`. -/
def SemType (s : Level) (A : Term) : Prop := ∃ P, At s.number A (.type P) ∧ Extra s P

/-- `T` is a function type of sort `s`. -/
def SemTele (s : Level) (T : Term) : Prop :=
  (∃ n, T.ending = some (s.proofs, n)) ∧ ∃ R, At s.number T (.call R) ∧ (s.proofs = true → ∀ k k', R k → R k')

theorem SemType.member {s : Level} {A : Term} (h : SemType s A) : ∃ P, Means (sort s) P ∧ P A := by
  obtain ⟨P, hP, extra⟩ := h
  exact ⟨_, Means.sort s, Univ.intro hP extra⟩

theorem SemType.of {s : Level} {A : Term} : (∃ P, Means (sort s) P ∧ P A) → SemType s A :=
  fun ⟨_, h, hA⟩ => h.sort_member hA

theorem SemType.means {s : Level} {A : Term} : SemType s A → ∃ P, Means A P := fun ⟨P, h, _⟩ => ⟨P, _, h⟩

theorem IsFunction.canon {v : Term} : IsFunction v → Canon v := fun ⟨w, h, hw⟩ => ⟨w, _, h, hw⟩

theorem SemTele.type {s : Level} {T : Term} (h : SemTele s T) : SemType s T := by
  obtain ⟨⟨n, hb⟩, R, hR, same⟩ := h
  refine ⟨_, .function hb hR, ?_⟩
  match s with
  | .type 0 => exact fun v h => (h.1 rfl).canon
  | .type (_ + 1) => trivial
  | .prop _ => exact fun v w h => ⟨fun h => (by cases h), same rfl _ _ h.2⟩

theorem semRet {l : Nat} {B : Term} {P : Meaning} (ε : Mode) (h : At l B (.type P)) : SemTele (.type l) (ret ε B) := by
  refine ⟨⟨_, rfl⟩, ?_⟩
  cases ε with
  | total => exact ⟨_, .retTotal h, fun h => by cases h⟩
  | prog => exact ⟨_, .retProg h, fun h => by cases h⟩

theorem semAll {l : Nat} {B : Term} (h : SemType (.prop l) B) : SemTele (.prop l) (all B) := by
  obtain ⟨P, hP, same⟩ := h
  exact ⟨⟨_, rfl⟩, _, .all hP, fun _ k k' h => same _ _ h⟩

theorem above_proofs (s : Level) (l : Nat) : (s.above l).proofs = s.proofs := by cases s <;> rfl
theorem above_number (s : Level) (l : Nat) : (s.above l).number = max l s.number := by cases s <;> rfl

theorem semPi {l : Nat} {s : Level} {π : Count} {A T : Term} {P : Meaning} (hA : At l A (.type P)) (hb : ∃ n, T.ending = some (s.proofs, n))
    (hT : ∀ a, P a → SemTele s (T.inst a)) : SemTele (s.above l) (pi π A T) := by
  refine ⟨by rw [above_proofs]; obtain ⟨n, hb⟩ := hb; exact ⟨_, ending_pi hb⟩, ?_⟩
  rw [above_proofs, above_number]
  refine ⟨_, .pi (F := fun a R => At (max l s.number) (T.inst a) (.call R) ∧ (s.proofs = true → ∀ k k', R k → R k'))
    (hA.mono (Nat.le_max_left _ _)) ?_ fun a R _ h => h.1, ?_⟩
  · intro a ha
    obtain ⟨_, R, hR, same⟩ := hT a ha
    exact ⟨R, hR.mono (Nat.le_max_right _ _), same⟩
  · intro hs k k' h a R ha hR
    exact hR.2 hs _ _ (h a R ha hR)

theorem semBase (b : Base) : SemType (.type 0) (base b) := by
  refine ⟨_, .base b, ?_⟩
  intro v h
  cases b with
  | any => exact h
  | never => exact h.elim
  | int | number | string | bool => obtain ⟨_, h⟩ := h; exact ⟨_, _, h, rfl⟩
  | void | nil | none => exact ⟨_, _, h, rfl⟩

theorem semSort (s : Level) : SemType (.type (s.number + 1)) (sort s) := ⟨_, .sort (Nat.lt_succ_self _), trivial⟩

theorem semEmpty {g : Tag} (hg : g = .boxOf ∨ g = .effect) (l : Nat) (A r : Term) : SemType (.type l) (node g A r) := by
  have extra : Extra (.type l) .empty := by cases l <;> first | exact fun _ h => h.elim | trivial
  rcases hg with rfl | rfl
  · exact ⟨_, .boxOf _ _, extra⟩
  · exact ⟨_, .effect _ _, extra⟩

theorem semNullable {l : Nat} {A : Term} (h : SemType (.type l) A) : SemType (.type l) (nullable A) := by
  obtain ⟨P, hP, extra⟩ := h
  refine ⟨_, .nullable hP, ?_⟩
  cases l with
  | zero =>
    rintro v (h | h)
    · exact ⟨_, _, h, rfl⟩
    · exact extra v h
  | succ => trivial

/-! ## Calls -/

theorem Calls.retProg {B : Term} {R : CallMeaning} (h : Calls (ret .prog B) R) : ∃ P, Means B P ∧ R = .retProg P := by
  obtain ⟨_, h⟩ := h
  obtain ⟨P, hP, hR⟩ := h.retProg_inv
  exact ⟨P, ⟨_, hP⟩, hR⟩

/-- Nothing is said about calls of programs in types. -/
theorem Calls.program {B : Term} {R : CallMeaning} (h : Calls (ret .prog B) R) (k : Term → Term) : R k := by
  obtain ⟨P, _, rfl⟩ := h.retProg
  trivial

theorem Calls.retTotal {B : Term} {R : CallMeaning} (h : Calls (ret .total B) R) : ∃ P, Means B P ∧ R = .retTotal P := by
  obtain ⟨_, h⟩ := h
  obtain ⟨P, hP, hR⟩ := h.retTotal_inv
  exact ⟨P, ⟨_, hP⟩, hR⟩

theorem Calls.all {B : Term} {R : CallMeaning} (h : Calls (all B) R) : ∃ P, Means B P ∧ R = .retTotal P := by
  obtain ⟨_, h⟩ := h
  obtain ⟨P, hP, hR⟩ := h.all_inv
  exact ⟨P, ⟨_, hP⟩, hR⟩

/-- To belong to a function type, show it for each argument. -/
theorem Calls.pi_intro {π : Count} {A T : Term} {R : CallMeaning} (h : Calls (pi π A T) R) {k : Term → Term}
    (hk : ∀ P, Means A P → ∀ a, P a → ∀ R', Calls (T.inst a) R' → R' fun as => k (arg π a as)) : R k := by
  obtain ⟨_, h⟩ := h
  obtain ⟨P, F, hP, _, hT, rfl⟩ := h.pi_inv
  exact fun a R' ha hR => hk P ⟨_, hP⟩ a ha R' ⟨_, hT a R' ha hR⟩

/-- The same for values. -/
theorem Calls.pi_intro_real {π : Count} {A T : Term} {R : CallMeaning} (h : Calls (pi π A T) R) {n : Nat} {k : Term → Term} {c : Comp}
    (hk : ∀ P, Means A P → ∀ a, P a → ∀ R', Calls (T.inst a) R' → ∀ m, m ≤ n → ∀ v, P.Passed π m a v →
      R'.real m (fun as => k (arg π a as)) fun vs => c (v :: vs)) : R.real n k c := by
  obtain ⟨_, h⟩ := h
  obtain ⟨P, F, hP, _, hT, rfl⟩ := h.pi_inv
  exact fun a R' ha hR => hk P ⟨_, hP⟩ a ha R' ⟨_, hT a R' ha hR⟩

/-- A function can be called with any argument of the right type. -/
theorem Calls.pi_elim {π : Count} {A T : Term} {R : CallMeaning} (h : Calls (pi π A T) R) {P : Meaning} (hA : Means A P) {a : Term}
    (ha : P a) : ∃ R', Calls (T.inst a) R' ∧ (∀ k, R k → R' fun as => k (arg π a as)) ∧
      ∀ n k c, R.real n k c → ∀ m, m ≤ n → ∀ v, P.Passed π m a v → R'.real m (fun as => k (arg π a as)) fun vs => c (v :: vs) := by
  obtain ⟨_, h⟩ := h
  obtain ⟨P', F, hP, hF, hT, rfl⟩ := h.pi_inv
  cases hA.unique ⟨_, hP⟩
  obtain ⟨R', hR⟩ := hF a ha
  exact ⟨R', ⟨_, hT a R' ha hR⟩, fun _ hk => hk a R' ha hR, fun _ _ _ hk => hk a R' ha hR⟩

theorem Calls.join {T T' : Term} {R : CallMeaning} (h : Calls T R) : Join T T' → Calls T' R := by
  rintro ⟨_, h1, h2⟩
  have fwd : ∀ {A B}, Steps A B → Calls A R → Calls B R := by
    intro A B s
    induction s with
    | refl => exact id
    | head step _ ih => exact fun ⟨l, h⟩ => ih ⟨l, h.forward step⟩
  have bwd : ∀ {A B}, Steps A B → Calls B R → Calls A R := by
    intro A B s
    induction s with
    | refl => exact id
    | head step _ ih => exact fun h => have ⟨l, h⟩ := ih h; ⟨l, .step step h⟩
  exact bwd h2 (fwd h1 h)

/-! ## Primitives -/

theorem steps_args {π : Count} {a a' as as' : Term} (h : Steps a a') (h' : Steps as as') : Steps (arg π a as) (arg π a' as') := h.node h'

theorem type0_member {P : Meaning} (h : Means type0 P) {A : Term} (hA : P A) : ∃ Q, At 0 A (.type Q) ∧ ∀ v, Q v → Canon v :=
  h.sort_member hA

theorem Means.base_inv {b : Base} {P : Meaning} (h : Means (base b) P) : P = baseMeaning b := h.unique ⟨0, .base b⟩

/-- A call of a test ends with a boolean. -/
theorem test_result {f : Prim} {v w : Term} {s : Shape} {b : Bool} (hv : Steps v w) (hw : w.shape = some s) (h : s.test f = some b) :
    Steps (app (prim f) (arg .many v done)) (lit (.bool b)) :=
  (Steps.node (.refl _) (steps_args hv (.refl _))).trans (.one (.test hw h))

theorem typedTest_result {f : Prim} {A v w : Term} {s : Shape} {b : Bool} (hv : Steps v w) (hw : w.shape = some s)
    (h : s.typedTest f = some b) : Steps (app (prim f) (arg .erased A (arg .many v done))) (lit (.bool b)) :=
  (Steps.node (.refl _) (steps_args (.refl _) (steps_args hv (.refl _)))).trans (.one (.typedTest hw h))

theorem prim_type (f : Prim) : ∃ s, s.proofs = false ∧ SemTele s f.ty := by
  have zero {b : Base} {T : Term} (hb : ∃ n, T.ending = some (false, n)) (h : ∀ a, SemTele (.type 0) (T.inst a)) :
      SemTele (.type 0) (pi .many (base b) T) := semPi (l := 0) (s := .type 0) (.base b) hb fun a _ => h a
  have base0 (ε : Mode) (b : Base) : SemTele (.type 0) (ret ε (base b)) := semRet ε (.base b)
  have poly {T : Term} (hb : ∃ n, T.ending = some (false, n)) (h : ∀ A P, At 0 A (.type P) → SemTele (.type 0) (T.inst A)) :
      SemTele (.type 1) (pi .erased type0 T) := by
    refine semPi (l := 1) (s := .type 0) (P := .terms (Univ 1 (.type 0))) (.sort Nat.zero_lt_one) hb fun A hA => ?_
    obtain ⟨P, hP, _⟩ := (univ_iff Nat.zero_lt_one).mp hA
    exact h A P hP
  cases f with
  | add | less => exact ⟨.type 0, rfl, zero ⟨_, rfl⟩ fun _ => zero ⟨_, rfl⟩ fun _ => base0 _ _⟩
  | stringLength | isInt | isString | isNone | raise => exact ⟨.type 0, rfl, zero ⟨_, rfl⟩ fun _ => base0 _ _⟩
  | isNil | truthy =>
    exact ⟨.type 1, rfl, poly ⟨_, rfl⟩ fun A P hA =>
      semPi (s := .type 0) (T := ret .total (base .bool)) hA ⟨_, rfl⟩ fun _ _ => base0 _ _⟩
  | box =>
    exact ⟨.type 1, rfl, poly ⟨_, rfl⟩ fun A P hA => semPi (s := .type 0) hA ⟨_, rfl⟩ fun _ _ => semRet .prog (.boxOf _ _)⟩
  | unbox =>
    exact ⟨.type 1, rfl, poly ⟨_, rfl⟩ fun A P hA =>
      semPi (l := 0) (s := .type 0) (A := boxOf A) (T := ret .prog (A.shift 1)) (.boxOf _ _) ⟨_, rfl⟩ fun _ h => h.elim⟩
  | setBox =>
    exact ⟨.type 1, rfl, poly ⟨_, rfl⟩ fun A P hA =>
      semPi (l := 0) (s := .type 0) (A := boxOf A) (T := pi .many (A.shift 1) (ret .prog (base .void))) (.boxOf _ _) ⟨_, rfl⟩
        fun _ h => h.elim⟩
  | callcc =>
    refine ⟨.type 1, rfl, poly ⟨_, rfl⟩ fun A P hA => ?_⟩
    have result (a : Term) : SemTele (.type 0) ((ret .prog (A.shift 1)).inst a) := by
      have h : (ret .prog (A.shift 1)).inst a = ret .prog A := congrArg (ret .prog) (shift_inst A a)
      rw [h]
      exact semRet .prog hA
    have inner : SemTele (.type 0) (pi .many A (ret .prog (base .never))) := semPi (s := .type 0) hA ⟨_, rfl⟩ fun _ _ => base0 _ _
    obtain ⟨_, hI, _⟩ := inner.type
    have middle : SemTele (.type 0) (pi .many (pi .many A (ret .prog (base .never))) (ret .prog (A.shift 1))) :=
      semPi (s := .type 0) hI ⟨_, rfl⟩ fun _ _ => result _
    obtain ⟨_, hM, _⟩ := middle.type
    exact semPi (s := .type 0) (T := ret .prog (A.shift 1)) hM ⟨_, rfl⟩ fun _ _ => result _
  | makeEffect =>
    refine ⟨.type 1, rfl, semPi (l := 1) (s := .type 1) (P := .terms (Univ 1 (.type 0))) (.sort Nat.zero_lt_one) ⟨_, rfl⟩ fun A _ => ?_⟩
    exact semPi (l := 1) (s := .type 0) (P := .terms (Univ 1 (.type 0))) (.sort Nat.zero_lt_one) ⟨_, rfl⟩ fun _ _ => semRet .prog (.effect _ _)

theorem prim_calls (f : Prim) {R : CallMeaning} (h : Calls f.ty R) : R fun as => app (prim f) as := by
  have bool {R : CallMeaning} (h : Calls (ret .total (base .bool)) R) {k : Term → Term} {b : Bool} (hk : Steps (k done) (lit (.bool b))) :
      R k := by
    obtain ⟨P, hP, rfl⟩ := h.retTotal
    rw [hP.base_inv]
    exact ⟨b, hk⟩
  have int {R : CallMeaning} (h : Calls (ret .total (base .int)) R) {k : Term → Term} {n : Int} (hk : Steps (k done) (lit (.int n))) :
      R k := by
    obtain ⟨P, hP, rfl⟩ := h.retTotal
    rw [hP.base_inv]
    exact ⟨n, hk⟩
  have two {a b : Term} {m n : Int} (ha : Steps a (lit (.int m))) (hb : Steps b (lit (.int n))) (f : Prim) :
      Steps (app (prim f) (arg .many a (arg .many b done))) (app (prim f) (arg .many (lit (.int m)) (arg .many (lit (.int n)) done))) :=
    .node (.refl _) (steps_args ha (steps_args hb (.refl _)))
  cases f with
  | add =>
    refine h.pi_intro fun P hP a ha R h => h.pi_intro fun Q hQ b hb R h => ?_
    rw [hP.base_inv] at ha
    rw [Means.base_inv (b := .int) hQ] at hb
    obtain ⟨m, ha⟩ := ha
    obtain ⟨n, hb⟩ := hb
    exact int h ((two ha hb .add).trans (.one (.add m n)))
  | less =>
    refine h.pi_intro fun P hP a ha R h => h.pi_intro fun Q hQ b hb R h => ?_
    rw [hP.base_inv] at ha
    rw [Means.base_inv (b := .int) hQ] at hb
    obtain ⟨m, ha⟩ := ha
    obtain ⟨n, hb⟩ := hb
    exact bool h ((two ha hb .less).trans (.one (.less m n)))
  | stringLength =>
    refine h.pi_intro fun P hP a ha R h => ?_
    rw [hP.base_inv] at ha
    obtain ⟨t, ha⟩ := ha
    exact int h ((Steps.node (.refl _) (steps_args ha (.refl _))).trans (.one (.stringLength t)))
  | isInt =>
    refine h.pi_intro fun P hP a ha R h => ?_
    rw [hP.base_inv] at ha
    obtain ⟨w, s, hw, hs⟩ := ha
    have ⟨b, hb⟩ : ∃ b, s.test .isInt = some b := by unfold Shape.test; split <;> simp_all
    exact bool h (test_result hw hs hb)
  | isString =>
    refine h.pi_intro fun P hP a ha R h => ?_
    rw [hP.base_inv] at ha
    obtain ⟨w, s, hw, hs⟩ := ha
    have ⟨b, hb⟩ : ∃ b, s.test .isString = some b := by unfold Shape.test; split <;> simp_all
    exact bool h (test_result hw hs hb)
  | isNone =>
    refine h.pi_intro fun P hP a ha R h => ?_
    rw [hP.base_inv] at ha
    obtain ⟨w, s, hw, hs⟩ := ha
    have ⟨b, hb⟩ : ∃ b, s.test .isNone = some b := by unfold Shape.test; split <;> simp_all
    exact bool h (test_result hw hs hb)
  | isNil =>
    refine h.pi_intro fun P hP A hA R h => h.pi_intro fun Q hQ a ha R h => ?_
    obtain ⟨Q', hQ', canon⟩ := type0_member hP hA
    cases hQ.unique ⟨_, hQ'⟩
    obtain ⟨w, s, hw, hs⟩ := canon a ha
    have ⟨b, hb⟩ : ∃ b, s.typedTest .isNil = some b := by unfold Shape.typedTest; split <;> simp_all
    exact bool h (typedTest_result hw hs hb)
  | truthy =>
    refine h.pi_intro fun P hP A hA R h => h.pi_intro fun Q hQ a ha R h => ?_
    obtain ⟨Q', hQ', canon⟩ := type0_member hP hA
    cases hQ.unique ⟨_, hQ'⟩
    obtain ⟨w, s, hw, hs⟩ := canon a ha
    have ⟨b, hb⟩ : ∃ b, s.typedTest .truthy = some b := by unfold Shape.typedTest; split <;> simp_all
    exact bool h (typedTest_result hw hs hb)
  | box | unbox => exact h.pi_intro fun _ _ _ _ _ h => h.pi_intro fun _ _ _ _ _ h => h.program _
  | setBox => exact h.pi_intro fun _ _ _ _ _ h => h.pi_intro fun _ _ _ _ _ h => h.pi_intro fun _ _ _ _ _ h => h.program _
  | raise => exact h.pi_intro fun _ _ _ _ _ h => h.program _
  | callcc | makeEffect => exact h.pi_intro fun _ _ _ _ _ h => h.pi_intro fun _ _ _ _ _ h => h.program _

theorem prim_subst (f : Prim) (σ : Nat → Term) : f.ty.subst σ = f.ty := by cases f <;> rfl

theorem lit_member (l : Lit) : ∃ P, Means l.ty P ∧ P (lit l) := by
  cases l <;> exact ⟨_, ⟨0, .base _⟩, by first | exact ⟨_, .refl _⟩ | exact .refl _⟩

/-! ## Narrowing -/

theorem isData_stuck {d : Nat} {as t : Term} (h : Steps (app (atom (.isData d)) as) t) : ∃ as', t = app (atom (.isData d)) as' := by
  generalize hs : app (atom (.isData d)) as = s at h
  induction h generalizing as with
  | refl => exact ⟨as, hs.symm⟩
  | head step _ ih =>
    subst hs
    cases step with
    | node hf _ => cases hf; exact ih rfl

/-- A test that gives `v` and `b` gives the same twice. -/
theorem bool_eq {t : Term} {b b' : Bool} (h : Steps t (lit (.bool b))) (j : Join t (lit (.bool b'))) : b = b' := by
  obtain ⟨c, h1, h2⟩ := j
  rw [h2.atom_inv] at h1
  obtain ⟨d, h3, h4⟩ := h.meet h1
  have := h3.atom_inv.symm.trans h4.atom_inv
  simpa using this

theorem lit_of_shape {w : Term} {l : Lit} (h : w.shape = some (.lit l)) : w = lit l := by
  unfold Term.shape at h
  split at h <;> simp_all

theorem Narrows.subst {A B x test v : Term} (h : Narrows A B x test v) (σ : Nat → Term) :
    Narrows (A.subst σ) (B.subst σ) (x.subst σ) (test.subst σ) (v.subst σ) := by
  cases h with
  | anyInt => exact .anyInt _
  | numberInt => exact .numberInt _
  | anyString => exact .anyString _
  | anyNone => exact .anyNone _
  | anyData => exact .anyData _ _
  | notNil => exact .notNil _ _

/-- A value that stands for a literal is that literal. -/
theorem lit_of_agrees {a : Term} {v : Value} {l : Lit} (h : Agrees a v) (ha : Steps a (lit l)) : v = .lit l := by
  obtain ⟨w, s, hw, hs, hv⟩ := h
  obtain ⟨d, h1, h2⟩ := hw.meet ha
  cases h2.atom_inv
  have := Par.shapeSteps hs h1
  cases this
  exact lit_of_value_shape hv

/-- If the test really gives this result, then the term and its values really have the narrower type. -/
theorem Narrows.sound {A B x test v : Term} (h : Narrows A B x test v) {P : Meaning} (hP : Means A P) (hx : P x) (j : Join test v) :
    ∃ Q, Means B Q ∧ Q x ∧ ∀ n v, P.real n x v → Q.real n x v := by
  cases h with
  | anyInt =>
    rw [hP.base_inv] at hx ⊢
    obtain ⟨w, s, hw, hs⟩ := hx
    refine ⟨_, ⟨0, .base _⟩, ?_⟩
    match s, hs with
    | .lit (.int k), hs =>
      cases lit_of_shape hs
      exact ⟨⟨k, hw⟩, fun n v hv => ⟨⟨k, hw⟩, _, hw, lit_of_agrees hv.agrees hw⟩⟩
    | .lit (.string _), hs | .lit (.bool _), hs | .lit .void, hs | .lit .nil, hs | .lit .none, hs | .function, hs =>
      cases bool_eq (test_result (b := false) hw hs rfl) j
  | numberInt => rw [hP.base_inv] at hx ⊢; exact ⟨_, ⟨0, .base _⟩, hx, fun _ _ h => h⟩
  | anyString =>
    rw [hP.base_inv] at hx ⊢
    obtain ⟨w, s, hw, hs⟩ := hx
    refine ⟨_, ⟨0, .base _⟩, ?_⟩
    match s, hs with
    | .lit (.string t), hs =>
      cases lit_of_shape hs
      exact ⟨⟨t, hw⟩, fun n v hv => ⟨⟨t, hw⟩, _, hw, lit_of_agrees hv.agrees hw⟩⟩
    | .lit (.int _), hs | .lit (.bool _), hs | .lit .void, hs | .lit .nil, hs | .lit .none, hs | .function, hs =>
      cases bool_eq (test_result (b := false) hw hs rfl) j
  | anyNone =>
    rw [hP.base_inv] at hx ⊢
    obtain ⟨w, s, hw, hs⟩ := hx
    refine ⟨_, ⟨0, .base _⟩, ?_⟩
    match s, hs with
    | .lit .none, hs =>
      cases lit_of_shape hs
      exact ⟨hw, fun n v hv => ⟨hw, _, hw, lit_of_agrees hv.agrees hw⟩⟩
    | .lit (.int _), hs | .lit (.string _), hs | .lit (.bool _), hs | .lit .void, hs | .lit .nil, hs | .function, hs =>
      cases bool_eq (test_result (b := false) hw hs rfl) j
  | anyData =>
    obtain ⟨c, h1, h2⟩ := j
    obtain ⟨_, rfl⟩ := isData_stuck h1
    cases h2.atom_inv
  | notNil =>
    obtain ⟨l, hP⟩ := hP
    obtain ⟨Q, hQ, rfl⟩ := hP.nullable_inv
    have notNil : ¬ Steps x (lit .nil) := fun hx => by cases bool_eq (typedTest_result (b := true) hx rfl rfl) j
    exact ⟨Q, ⟨l, hQ⟩, hx.resolve_left notNil, fun n v hv => (hv.resolve_left fun h => notNil h.1).2⟩

/-! ## Function types that fit `Any` -/

theorem Steps.inst {T T' : Term} (h : Steps T T') (a : Term) : Steps (T.inst a) (T'.inst a) := by
  induction h with
  | refl => exact .refl _
  | head step _ ih => exact .head (step.inst (.refl a)) ih

theorem Steps.ending {T T' : Term} (h : Steps T T') {e : Bool × Nat} (hb : T.ending = some e) : T'.ending = some e := by
  induction h with
  | refl => exact hb
  | head step _ ih => exact ih (step.ending hb)

/-- Functions of type `T` do not go wrong if they get values of type `Any`. -/
def AnyCalls (T : Term) : Prop := ∀ R, Calls T R → ∀ T' b k, Steps T T' → T'.ending = some (b, k) → ∀ n q c, R.real n q c → ∀ j, j ≤ n →
  ∀ vs : List Value, vs.length = k → (∀ x ∈ vs, IsAny j x) → ∀ frames, Accepts j frames IsAny → c vs j frames

theorem AnyCalls.join {T T' : Term} (h : AnyCalls T') (j : Join T T') : AnyCalls T := by
  intro R hR S b k hS hb
  obtain ⟨c, h1, h2⟩ := j
  obtain ⟨d, h3, h4⟩ := h1.meet hS
  exact h R (hR.join ⟨c, h1, h2⟩) d b k (h2.trans h3) (h4.ending hb)

theorem AnyCalls.none {T : Term} (h : ∀ T', Steps T T' → T'.ending = none) : AnyCalls T := by
  intro R _ T' b k hT hb
  rw [h T' hT] at hb
  cases hb

/-- A function is a value of type `Any` if untyped code can call it. -/
theorem AnyCalls.real {T : Term} (h : AnyCalls T) (ht : IsTele T) {P : Meaning} (hP : Means T P) {n : Nat} {f : Term} {v : Value}
    (hv : P.real n f v) : AnyReal n f v := by
  obtain ⟨l, hP⟩ := hP
  obtain ⟨R, b, k, T', hR, rfl, hT, hb⟩ := hP.function_head ht
  obtain ⟨agrees, arity, real⟩ := hv
  refine anyReal_iff.mpr ⟨agrees, fun j hj vs hvs frames hf c heap => ?_⟩
  by_cases hk : v.arity = some vs.length
  · rw [arity] at hk
    cases hk
    exact h R ⟨l, hR⟩ T' b _ hT hb n _ _ real j (Nat.le_of_lt hj) vs rfl hvs frames hf c heap true
  · obtain ⟨message, hm⟩ := wrong_count ⟨c, frames, heap⟩ hk
    rw [hm]
    exact hf.raises.fail c heap message

/-! ## What each judgment means -/

/-- What a judgment says about all values of its variables. Terms that are not total are never evaluated by types, so nothing is said
about them. -/
def Sem : Judg → Prop
  | .term _ Γ t A ε _ => ε = .total → ∀ σ, Fits Γ σ → ∃ P, Means (A.subst σ) P ∧ P (t.subst σ)
  | .lams _ Γ t T _ => ∀ σ, Fits Γ σ → (t.subst σ).shape = some .function ∧ ∀ R, Calls (T.subst σ) R → R fun as => app (t.subst σ) as
  | .tele Γ T s => (∃ n, T.ending = some (s.proofs, n)) ∧ ∀ σ, Fits Γ σ → SemTele s (T.subst σ)
  | .args _ Γ as T B ε _ => IsTele T ∧ (ε = .total → ∀ σ, Fits Γ σ → ∀ R, Calls (T.subst σ) R → ∀ k, R k →
      ∃ P, Means (B.subst σ) P ∧ P (k (as.subst σ)))
  | .runs Γ B ε => ε = .prog → ∀ σ, Fits Γ σ → ∃ P, Means (B.subst σ) P
  | .sub Γ A B => ∀ σ, Fits Γ σ → ∀ P Q, Means (A.subst σ) P → Means (B.subst σ) Q →
      (∀ v, P v → Q v) ∧ ∀ n a v, P a → P.real n a v → Q.real n a v
  | .subTele Γ T T' => ∃ n, T.ending = some (false, n) ∧ T'.ending = some (false, n) ∧
      ∀ σ, Fits Γ σ → ∀ R R', Calls (T.subst σ) R → Calls (T'.subst σ) R' → ∀ k, R k → R' k ∧ ∀ n c, R.real n k c → R'.real n k c
  | .anySafe Γ A => ∀ σ, Fits Γ σ →
      (∀ P, Means (A.subst σ) P → ∀ n a v, P a → P.real n a v → AnyReal n a v) ∧ AnyCalls (A.subst σ)
  | _ => True

theorem Means.head {T : Term} {P : Meaning} (h : Means T P) (ht : IsTele T) :
    ∃ R, Calls T R ∧ (∀ f, P f → R fun as => app f as) ∧ ∀ n f v, P.real n f v → R.real n (fun as => app f as) (Meaning.callOf v) := by
  obtain ⟨l, h⟩ := h
  obtain ⟨R, _, _, _, hR, rfl, _⟩ := h.function_head ht
  exact ⟨R, ⟨l, hR⟩, fun _ h => h.2, fun _ _ _ h => h.2.2⟩

theorem isTele_subst {T : Term} (h : IsTele T) (σ : Nat → Term) : IsTele (T.subst σ) := by
  unfold IsTele at h
  split at h <;> first | trivial | exact h.elim

/-- **Each rule respects the meanings.** -/
theorem sound {M : Module} (hd : ∀ c, M.defn c = none) (hdata : ∀ d, M.data d = none) {j : Judg} (h : Ok M j) : Sem j := by
  have single {Γ : Ctx} {σ : Nat → Term} {π : Count} {A a : Term} {P : Meaning} (f : Fits Γ σ) (hA : Means (A.subst σ) P) (ha : P a) :
      Fits (⟨π, A, none, false, false⟩ :: Γ) (cons a σ) := f.cons ⟨P, hA, fun _ => ha⟩ (fun _ h => by cases h) rfl
  have known {Γ : Ctx} {σ : Nat → Term} {π : Count} {A t : Term} {P : Meaning} (f : Fits Γ σ) (hA : Means (A.subst σ) P) (ha : P (t.subst σ)) :
      Fits (⟨π, A, some t, false, false⟩ :: Γ) (cons (t.subst σ) σ) := f.cons ⟨P, hA, fun _ => ha⟩ (fun _ h => by cases h; exact .refl _) rfl
  -- A branch runs with a proof of what the test gave.
  have branch {Γ : Ctx} {σ : Nat → Term} {test : Term} {b : Bool} (f : Fits Γ σ) (h : Steps (test.subst σ) (lit (.bool b))) :
      Fits (⟨.erased, eq (base .bool) test (lit (.bool b)), none, false, false⟩ :: Γ) (cons (proof (atom .refl)) σ) :=
    single f ⟨0, .eq _ _ _⟩ ⟨_, h, .refl _⟩
  induction h with
  | var hi hl => intro _ σ f; obtain ⟨P, hP, h⟩ := f.typed _ _ hi; exact ⟨P, hP, h hl⟩
  | late | letProg | letAssigned | letRec | assign | iteProg | matchProg | fieldProg | setField | perform | handle | guard | assert
  | appAny => intro h; cases h
  | const hc => rw [hd] at hc; cases hc
  | prim =>
    rename_i f
    intro _ σ _
    rw [prim_subst]
    obtain ⟨s, hs, ⟨_, hb⟩, R, hR, _⟩ := prim_type f
    exact ⟨_, .function hb ⟨_, hR⟩, fun _ => ⟨_, .refl _, rfl⟩, prim_calls f ⟨_, hR⟩⟩
  | lit =>
    rename_i l
    intro _ σ _
    have : l.ty.subst σ = l.ty := by cases l <;> rfl
    rw [this]
    exact lit_member l
  | sort => intro _ σ _; exact (semSort _).member
  | base => intro _ σ _; exact (semBase _).member
  | falsum => intro _ σ _; exact SemType.member (s := .prop 0) ⟨_, .falsum, fun _ _ h => h⟩
  | tele _ ih => intro _ σ f; exact (ih.2 σ f).type.member
  | teleRet _ ih =>
    refine ⟨⟨_, rfl⟩, fun σ f => ?_⟩
    obtain ⟨P, hP, _⟩ := SemType.of (ih rfl σ f)
    exact semRet _ hP
  | teleAll _ ih => exact ⟨⟨_, rfl⟩, fun σ f => semAll (.of (ih rfl σ f))⟩
  | telePi _ _ ihA ihT | telePiProof _ _ ihA ihT =>
    obtain ⟨⟨n, hb⟩, ihT⟩ := ihT
    refine ⟨by rw [above_proofs]; exact ⟨_, ending_pi hb⟩, fun σ f => ?_⟩
    obtain ⟨P, hP, _⟩ := SemType.of (ihA rfl σ f)
    refine semPi hP ⟨_, ending_subst hb⟩ fun a ha => ?_
    rw [subst_cons]
    exact ihT _ (single f ⟨_, hP⟩ ha)
  | boxOf => intro _ σ _; exact (semEmpty (.inl rfl) _ _ _).member
  | nullable _ ih => intro _ σ f; exact (semNullable (.of (ih rfl σ f))).member
  | effect => intro _ σ _; exact (semEmpty (.inr rfl) _ _ _).member
  | eqType => intro _ σ _; exact SemType.member (s := .prop _) ⟨_, .eq _ _ _, fun _ _ h => h⟩
  | lam _ _ ihT iht =>
    intro _ σ f
    obtain ⟨⟨_, hb⟩, R, hR, _⟩ := ihT.2 σ f
    obtain ⟨hs, ht⟩ := iht σ f
    exact ⟨_, .function hb ⟨_, hR⟩, fun _ => ⟨_, .refl _, hs⟩, ht R ⟨_, hR⟩⟩
  | @lamsBody _ _ δ ε t B _ _ fits ih =>
    intro σ f
    refine ⟨rfl, fun R h => ?_⟩
    cases ε with
    | prog => exact Calls.program h _
    | total =>
      cases δ with
      | prog => cases fits
      | total =>
        obtain ⟨P, hP, rfl⟩ := Calls.retTotal h
        obtain ⟨Q, hQ, ht⟩ := ih rfl σ f
        cases hP.unique hQ
        exact hP.respects ht (Join.one (.body (.refl _))).symm
  | lamsProof _ ih =>
    intro σ f
    refine ⟨rfl, fun R h => ?_⟩
    obtain ⟨P, hP, rfl⟩ := Calls.all h
    obtain ⟨Q, hQ, ht⟩ := ih rfl σ f
    cases hP.unique hQ
    exact hP.respects ht (Join.one (.body (.refl _))).symm
  | lamsLam _ _ ih =>
    intro σ f
    refine ⟨rfl, fun R h => Calls.pi_intro h fun P hP a ha R' hR' => ?_⟩
    rw [subst_cons] at hR'
    refine hR'.respects ((ih _ (single f hP ha)).2 R' hR') fun as => ?_
    rw [← subst_cons]
    exact (Join.one (.param (.refl _) (.refl _) (.refl _))).symm
  | @app _ _ _ _ _ _ δ ε _ _ _ _ _ ihf ihas _ =>
    intro h σ f
    have ⟨h1, h2⟩ : δ = .total ∧ ε = .total := by cases δ <;> cases ε <;> first | exact ⟨rfl, rfl⟩ | cases h
    subst h1 h2
    obtain ⟨P, hP, hf⟩ := ihf rfl σ f
    obtain ⟨R, hR, hcall, _⟩ := hP.head (isTele_subst ihas.1 σ)
    exact ihas.2 rfl σ f R hR _ (hcall _ hf)
  | argsDone =>
    refine ⟨trivial, fun h σ f R hR k hk => ?_⟩
    subst h
    obtain ⟨P, hP, rfl⟩ := Calls.retTotal hR
    exact ⟨P, hP, hk⟩
  | argsProof =>
    refine ⟨trivial, fun _ σ f R hR k hk => ?_⟩
    obtain ⟨P, hP, rfl⟩ := Calls.all hR
    exact ⟨P, hP, hk⟩
  | argsErased _ _ iha ihas =>
    refine ⟨trivial, fun h σ f R hR k hk => ?_⟩
    obtain ⟨P, hP, ha⟩ := iha rfl σ f
    obtain ⟨R', hR', hk', _⟩ := Calls.pi_elim hR hP ha
    rw [← inst_subst] at hR'
    exact ihas.2 h σ f R' hR' _ (hk' k hk)
  | argsTotal _ _ _ iha ihas =>
    refine ⟨trivial, fun h σ f R hR k hk => ?_⟩
    obtain ⟨P, hP, ha⟩ := iha rfl σ f
    obtain ⟨R', hR', hk', _⟩ := Calls.pi_elim hR hP ha
    rw [← inst_subst] at hR'
    exact ihas.2 h σ f R' hR' _ (hk' k hk)
  | argsProg => exact ⟨trivial, fun h => by cases h⟩
  | runsTotal => intro h; cases h
  | runsProg _ ih => intro _ σ f; exact (SemType.of (ih rfl σ f)).means
  | letErased _ _ _ _ _ iht ihu =>
    intro h σ f
    obtain ⟨P, hP, ht⟩ := iht rfl σ f
    obtain ⟨Q, hQ, hu⟩ := ihu h _ (known f hP ht)
    rw [inst_cons]
    refine ⟨Q, hQ, hQ.respects hu ?_⟩
    rw [← subst_cons]
    exact (Join.one (.letIn (.refl _) (.refl _))).symm
  | letTotal _ _ _ _ _ _ iht ihu =>
    intro h σ f
    obtain ⟨P, hP, ht⟩ := iht rfl σ f
    obtain ⟨Q, hQ, hu⟩ := ihu h _ (known f hP ht)
    rw [inst_cons]
    refine ⟨Q, hQ, hQ.respects hu ?_⟩
    rw [← subst_cons]
    exact (Join.one (.letIn (.refl _) (.refl _))).symm
  | iteTotal _ hP hQ _ _ _ _ _ ihb iht ihu _ =>
    subst hP hQ
    intro h σ f
    obtain ⟨P, hP, hb⟩ := ihb rfl σ f
    rw [Means.base_inv (b := .bool) hP] at hb
    obtain ⟨b, hb⟩ := hb
    have start (branches : Term) := Join.node (g := .ite) ⟨_, hb, .refl _⟩ (.refl branches)
    cases b with
    | true =>
      obtain ⟨P, hP, ht⟩ := iht h _ (branch f hb)
      rw [shift_cons, shift_zero] at hP
      refine ⟨P, hP, hP.respects ht ?_⟩
      rw [← subst_cons]
      exact ((start _).trans (.one (.iteTrue rfl rfl (.refl _)))).symm
    | false =>
      obtain ⟨P, hP, hu⟩ := ihu h _ (branch f hb)
      rw [shift_cons, shift_zero] at hP
      refine ⟨P, hP, hP.respects hu ?_⟩
      rw [← subst_cons]
      exact ((start _).trans (.one (.iteFalse rfl rfl (.refl _)))).symm
  | iteTruthy _ _ hP hQ _ _ _ _ _ ihA ihb iht ihu _ =>
    subst hP hQ
    intro h σ f
    obtain ⟨P, hP, canon⟩ := SemType.of (ihA rfl σ f)
    obtain ⟨P', hP', hb⟩ := ihb rfl σ f
    cases Means.unique ⟨_, hP⟩ hP'
    obtain ⟨w, s, hw, hs⟩ := canon _ hb
    have start (branches : Term) := Join.node (g := .ite) ⟨_, hw, .refl _⟩ (.refl branches)
    have result (A : Term) := typedTest_result (f := .truthy) (A := A) hw hs rfl
    cases hT : s.truthy with
    | true =>
      simp only [hT] at result
      obtain ⟨P, hP, ht⟩ := iht h _ (branch f (result _))
      rw [shift_cons, shift_zero] at hP
      refine ⟨P, hP, hP.respects ht ?_⟩
      rw [← subst_cons]
      exact ((start _).trans (.one (.iteTrue hs hT (.refl _)))).symm
    | false =>
      simp only [hT] at result
      obtain ⟨P, hP, hu⟩ := ihu h _ (branch f (result _))
      rw [shift_cons, shift_zero] at hP
      refine ⟨P, hP, hP.respects hu ?_⟩
      rw [← subst_cons]
      exact ((start _).trans (.one (.iteFalse hs hT (.refl _)))).symm
  | refl _ e _ => intro _ σ f; exact ⟨_, ⟨0, .eq _ _ _⟩, e.join hd f.fills⟩
  | proof _ _ ihq ihP =>
    intro _ σ f
    obtain ⟨P, hP, same⟩ := SemType.of (ihP rfl σ f)
    obtain ⟨P', hP', hq⟩ := ihq rfl σ f
    cases Means.unique ⟨_, hP⟩ hP'
    exact ⟨P, hP', same _ _ hq⟩
  | absurd _ _ _ ihq =>
    intro _ σ f
    obtain ⟨P, hP, hq⟩ := ihq rfl σ f
    rw [hP.unique ⟨0, .falsum⟩] at hq
    exact hq.elim
  | data h | ctor h | isData h | matchTotal h | field h => rw [hdata] at h; cases h
  | conv _ e _ iht _ =>
    intro h σ f
    obtain ⟨P, hP, ht⟩ := iht h σ f
    exact ⟨P, hP.join (e.join hd f.fills), ht⟩
  | up _ _ _ iht ihs ihB =>
    intro h σ f
    obtain ⟨P, hP, ht⟩ := iht h σ f
    obtain ⟨Q, hQ⟩ := (SemType.of (ihB rfl σ f)).means
    exact ⟨Q, hQ, hQ.respects ((ihs σ f P Q hP hQ).1 _ ht) (Join.one (.up (.refl _))).symm⟩
  | down _ n _ ihx ihq =>
    intro _ σ f
    obtain ⟨P, hP, hx⟩ := ihx rfl σ f
    obtain ⟨E, hE, hq⟩ := ihq rfl σ f
    rw [hE.unique ⟨0, .eq _ _ _⟩] at hq
    obtain ⟨Q, hQ, hx, _⟩ := (n.subst σ).sound hP hx hq
    exact ⟨Q, hQ, hQ.respects hx (Join.one (.down (.refl _))).symm⟩
  | subEqual e =>
    intro σ f P Q hP hQ
    cases (hP.join (e.join hd f.fills)).unique hQ
    exact ⟨fun _ h => h, fun _ _ _ _ h => h⟩
  | subTrans _ _ _ ihB ih1 ih2 =>
    intro σ f P Q hP hQ
    obtain ⟨P', hP'⟩ := (SemType.of (ihB rfl σ f)).means
    have h1 := ih1 σ f _ _ hP hP'
    have h2 := ih2 σ f _ _ hP' hQ
    exact ⟨fun v hv => h2.1 v (h1.1 v hv), fun n a v ha hv => h2.2 n a v (h1.1 a ha) (h1.2 n a v ha hv)⟩
  | subNever =>
    intro σ f P Q hP _
    rw [Means.base_inv (b := .never) hP]
    exact ⟨fun _ h => h.elim, fun _ _ _ h => h.elim⟩
  | subInt =>
    intro σ f P Q hP hQ
    rw [Means.base_inv (b := .int) hP, Means.base_inv (b := .number) hQ]
    exact ⟨fun _ h => h, fun _ _ _ _ h => h⟩
  | subNil =>
    intro σ f P Q hP hQ
    rw [Means.base_inv (b := .nil) hP]
    obtain ⟨_, hQ⟩ := hQ
    obtain ⟨_, _, rfl⟩ := hQ.nullable_inv
    refine ⟨fun _ h => .inl h, fun n a v ha hv => .inl ⟨ha, ?_⟩⟩
    obtain ⟨_, l, hl, rfl⟩ := hv
    exact lit_of_agrees ⟨_, _, hl, rfl, rfl⟩ ha
  | subSome =>
    intro σ f P Q hP hQ
    obtain ⟨_, hQ⟩ := hQ
    obtain ⟨Q, hQ', rfl⟩ := hQ.nullable_inv
    cases hP.unique ⟨_, hQ'⟩
    exact ⟨fun _ h => .inr h, fun _ _ _ ha h => .inr ⟨ha, h⟩⟩
  | subNullable _ ih =>
    intro σ f P Q hP hQ
    obtain ⟨_, hP⟩ := hP
    obtain ⟨_, hQ⟩ := hQ
    obtain ⟨P, hP', rfl⟩ := hP.nullable_inv
    obtain ⟨Q, hQ', rfl⟩ := hQ.nullable_inv
    have h := ih σ f P Q ⟨_, hP'⟩ ⟨_, hQ'⟩
    exact ⟨fun v hv => hv.imp id (h.1 v), fun n a v _ hv => hv.imp id fun hv => ⟨h.1 a hv.1, h.2 n a v hv.1 hv.2⟩⟩
  | @subLevel _ l m hlm =>
    intro σ f P Q hP hQ
    refine ⟨fun v hv => ?_, fun n a v _ hv => ?_⟩
    · obtain ⟨S, hS, extra⟩ := hP.sort_member hv
      rw [hQ.unique (Means.sort _)]
      refine Univ.intro (At.mono hlm hS) ?_
      cases m with
      | zero => cases Nat.le_zero.mp hlm; exact extra
      | succ => trivial
    · rw [hP.unique (Means.sort _)] at hv
      exact hv.elim
  | subFunction _ ih =>
    intro σ f P Q hP hQ
    obtain ⟨n, hT, hT', ih⟩ := ih
    obtain ⟨R, hR, rfl⟩ := hP.function_inv (ending_subst hT)
    obtain ⟨R', hR', rfl⟩ := hQ.function_inv (ending_subst hT')
    refine ⟨fun v hv => ⟨hv.1, (ih σ f R R' hR hR' _ hv.2).1⟩, fun n a v ha hv => ⟨hv.1, hv.2.1, ?_⟩⟩
    exact (ih σ f R R' hR hR' _ ha.2).2 n _ hv.2.2
  | @subRet _ δ ε _ _ fits _ ih =>
    refine ⟨_, rfl, rfl, fun σ f R R' hR hR' k hk => ?_⟩
    cases ε with
    | prog =>
      obtain ⟨Q, hQ, rfl⟩ := Calls.retProg hR'
      refine ⟨trivial, fun n c hc j hj frames hf => ?_⟩
      cases δ with
      | prog =>
        obtain ⟨P, hP, rfl⟩ := Calls.retProg hR
        have h := ih σ f P Q hP hQ
        exact hc j hj frames (hf.weaken fun i v ⟨a, ha, hv⟩ => ⟨a, h.1 a ha, h.2 i a v ha hv⟩)
      | total =>
        obtain ⟨P, hP, rfl⟩ := Calls.retTotal hR
        have h := ih σ f P Q hP hQ
        exact hc j hj frames (hf.weaken fun i v hv => ⟨_, h.1 _ hk, h.2 i _ v hk hv⟩)
    | total =>
      cases δ with
      | prog => cases fits
      | total =>
        obtain ⟨P, hP, rfl⟩ := Calls.retTotal hR
        obtain ⟨Q, hQ, rfl⟩ := Calls.retTotal hR'
        have h := ih σ f P Q hP hQ
        exact ⟨h.1 _ hk, fun n c hc j hj frames hf => hc j hj frames (hf.weaken fun i v hv => h.2 i _ v hk hv)⟩
  | @subPi _ π _ _ _ _ _ _ ihA ihT =>
    obtain ⟨n, hT, hT', ihT⟩ := ihT
    refine ⟨_, ending_pi hT, ending_pi hT', fun σ f R R' hR hR' k hk => ?_⟩
    obtain ⟨l, h⟩ := hR
    obtain ⟨Q, _, hQ, _⟩ := h.pi_inv
    constructor
    · refine Calls.pi_intro hR' fun P hP a ha S' hS' => ?_
      obtain ⟨S, hS, hk', _⟩ := Calls.pi_elim ⟨l, h⟩ ⟨_, hQ⟩ ((ihA σ f P Q hP ⟨_, hQ⟩).1 a ha)
      rw [subst_cons] at hS hS'
      exact (ihT _ (single f hP ha) S S' hS hS' _ (hk' k hk)).1
    · refine fun n c hc => Calls.pi_intro_real hR' fun P hP a ha S' hS' m hm v hv => ?_
      have hA := ihA σ f P Q hP ⟨_, hQ⟩
      obtain ⟨S, hS, hk', hr⟩ := Calls.pi_elim ⟨l, h⟩ ⟨_, hQ⟩ (hA.1 a ha)
      rw [subst_cons] at hS hS'
      refine (ihT _ (single f hP ha) S S' hS hS' _ (hk' k hk)).2 m _ (hr n k c hc m hm v ?_)
      exact hv.imp id fun hv => ⟨hv.1, hA.2 m a v ha hv.2⟩
  | subAny _ _ ihA ihs =>
    intro σ f P Q hP hQ
    obtain ⟨P', hP', canon⟩ := SemType.of (ihA rfl σ f)
    cases hP.unique ⟨_, hP'⟩
    rw [Means.base_inv (b := .any) hQ]
    exact ⟨canon, (ihs σ f).1 _ hP⟩
  | @safeBase _ b =>
    intro σ f
    refine ⟨fun P hP n a v _ hv => ?_, .none fun T' h => by rw [h.atom_inv]; rfl⟩
    rw [Means.base_inv (b := b) hP] at hv
    cases b with
    | any => exact hv
    | _ =>
      obtain ⟨_, l, hl, rfl⟩ := hv
      exact (anyReal_lit n l).join ⟨_, .refl _, hl⟩
  | safeEqual e _ ih =>
    intro σ f
    have j := e.join hd f.fills
    exact ⟨fun P hP => (ih σ f).1 P (hP.join j), (ih σ f).2.join j⟩
  | safeNullable _ ih =>
    intro σ f
    refine ⟨fun P hP n a v _ hv => ?_, .none fun T' h => by obtain ⟨_, _, rfl, _, _⟩ := Steps.node_inv rfl h; rfl⟩
    obtain ⟨l, hP⟩ := hP
    obtain ⟨Q, hQ, rfl⟩ := hP.nullable_inv
    rcases hv with ⟨ha, rfl⟩ | ⟨ha, hv⟩
    · exact (anyReal_lit n .nil).join ⟨_, .refl _, ha⟩
    · exact (ih σ f).1 Q ⟨l, hQ⟩ n a v ha hv
  | safeBox =>
    intro σ f
    refine ⟨fun P hP n a v ha _ => ?_, .none fun T' h => by obtain ⟨_, _, rfl, _, _⟩ := Steps.node_inv rfl h; rfl⟩
    rw [hP.unique ⟨0, .boxOf _ _⟩] at ha
    exact ha.elim
  | safeEffect =>
    intro σ f
    refine ⟨fun P hP n a v ha _ => ?_, .none fun T' h => by obtain ⟨_, _, rfl, _, _⟩ := Steps.node_inv rfl h; rfl⟩
    rw [hP.unique ⟨0, .effect _ _⟩] at ha
    exact ha.elim
  | @safeRet Γ B _ ih =>
    intro σ f
    have calls : AnyCalls ((ret .prog B).subst σ) := by
      intro R hR T' b k hT hb n q c hc j hj vs hk hvs frames hf
      obtain ⟨_, _, rfl, _, _⟩ := Steps.node_inv rfl hT
      cases hb
      cases List.length_eq_zero_iff.mp hk
      obtain ⟨P, hP, rfl⟩ := Calls.retProg hR
      exact hc j hj frames (hf.weaken fun i v ⟨a, ha, hv⟩ => ⟨a, (ih σ f).1 P hP i a v ha hv⟩)
    exact ⟨fun P hP n a v _ hv => calls.real trivial hP hv, calls⟩
  | @safePi Γ T _ ih =>
    intro σ f
    have calls : AnyCalls ((pi .many (base .any) T).subst σ) := by
      intro R hR T' b k hT hb n q c hc j hj vs hk hvs frames hf
      obtain ⟨_, T', rfl, _, hT⟩ := hT.bind_inv
      obtain ⟨b, k, hb', h⟩ := ending_pi_inv hb
      cases h
      match vs, hk with
      | v :: vs, hk =>
        obtain ⟨a, hv⟩ := hvs v (List.mem_cons_self ..)
        obtain ⟨w, s, h1, h2, _⟩ := hv.agrees
        have ha : baseMeaning .any a := ⟨w, s, h1, h2⟩
        obtain ⟨R', hR', _, hr⟩ := Calls.pi_elim hR ⟨0, .base .any⟩ ha
        have inner := (ih _ (single (A := base .any) f ⟨0, .base .any⟩ ha)).2
        rw [← subst_cons] at inner
        exact inner R' hR' _ b k (hT.inst a) (ending_subst hb') j _ _ (hr n q c hc j hj v (.inr ⟨by decide, hv⟩)) j (Nat.le_refl j) vs
          (Nat.succ.inj hk) (fun x hx => hvs x (List.mem_cons_of_mem _ hx)) frames hf
    exact ⟨fun P hP n a v _ hv => calls.real trivial hP hv, calls⟩
  | safeData h => rw [hdata] at h; cases h
  | safeVar hi hs _ => intro σ f; rw [f.notSafe _ _ hi] at hs; cases hs
  | _ => trivial

/-- **S2, for modules without data types and definitions.** No total term proves the statement without a proof. -/
theorem no_proof_of_false_plain {M : Module} (hd : ∀ c, M.defn c = none) (hdata : ∀ d, M.data d = none) (t : Term) (U : Uses) :
    ¬ Ok M (.term .erased [] t (atom .false) .total U) := by
  intro h
  obtain ⟨P, hP, ht⟩ := sound hd hdata h rfl var (.nil _)
  rw [hP.unique ⟨0, .falsum⟩] at ht
  exact ht

end Typekernel
