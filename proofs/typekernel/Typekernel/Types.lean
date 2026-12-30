import Typekernel.Heap

/-!
# Types and their meanings

What the proofs about the rules use: values for the variables, types of a sort, calls, and the types of the primitives.
-/

namespace Typekernel

set_option linter.unusedSectionVars false

variable [Decls]

open Term
open Interp (IsTele)

/-! ## Values for the variables -/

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
  | number | bigInt | float | other => obtain ⟨l, _, h⟩ := h; exact ⟨_, _, h, rfl⟩
  | int | string | bool => obtain ⟨_, h⟩ := h; exact ⟨_, _, h, rfl⟩
  | void | nil | none => exact ⟨_, _, h, rfl⟩

theorem semSort (s : Level) : SemType (.type (s.number + 1)) (sort s) := ⟨_, .sort (Nat.lt_succ_self _), trivial⟩

theorem semBox (l : Nat) (A r : Term) : SemType (.type l) (node .boxOf A r) :=
  ⟨_, .boxOf _ _, by cases l <;> first | exact fun _ ⟨n, h⟩ => ⟨address n, _, h, rfl⟩ | trivial⟩

theorem semEffect (l : Nat) (Q R : Term) : SemType (.type l) (effect Q R) :=
  ⟨_, .effect _ _, by cases l <;> first | exact fun _ ⟨n, h⟩ => ⟨address n, _, h, rfl⟩ | trivial⟩

theorem semResumption (l : Nat) (R B : Term) : SemType (.type l) (resumption R B) :=
  ⟨_, .resumption _ _, by cases l <;> first | exact fun _ ⟨n, h⟩ => ⟨address n, _, h, rfl⟩ | trivial⟩

theorem semSuch {l : Nat} {A : Term} (h : SemType (.type l) A) (test : Term) : SemType (.type l) (such A test) := by
  obtain ⟨P, hP, extra⟩ := h
  refine ⟨_, .such hP, ?_⟩
  cases l with
  | zero => exact fun v h => extra v h.1
  | succ => trivial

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
theorem Calls.pi_intro_real {π : Count} {A T : Term} {R : CallMeaning} (h : Calls (pi π A T) R) {s : Stage} {k : Term → Term} {c : Comp}
    (hk : ∀ P, Means A P → ∀ a, P a → ∀ R', Calls (T.inst a) R' → ∀ t, t ≤ s → ∀ v, P.Passed π t a v →
      R'.real t (fun as => k (arg π a as)) fun vs => c (v :: vs)) : R.real s k c := by
  obtain ⟨_, h⟩ := h
  obtain ⟨P, F, hP, _, hT, rfl⟩ := h.pi_inv
  exact fun a R' ha hR => hk P ⟨_, hP⟩ a ha R' ⟨_, hT a R' ha hR⟩

/-- A function can be called with any argument of the right type. -/
theorem Calls.pi_elim {π : Count} {A T : Term} {R : CallMeaning} (h : Calls (pi π A T) R) {P : Meaning} (hA : Means A P) {a : Term}
    (ha : P a) : ∃ R', Calls (T.inst a) R' ∧ (∀ k, R k → R' fun as => k (arg π a as)) ∧
      ∀ s k c, R.real s k c → ∀ t, t ≤ s → ∀ v, P.Passed π t a v → R'.real t (fun as => k (arg π a as)) fun vs => c (v :: vs) := by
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

theorem hostType_subst (takes : List Base) (gives : Base) : ∀ σ, (hostType takes gives).subst σ = hostType takes gives := by
  induction takes with
  | nil => exact fun _ => rfl
  | cons b takes ih => exact fun σ => congrArg (pi .many (base b)) (ih _)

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
  | add | less | same _ => exact ⟨.type 0, rfl, zero ⟨_, rfl⟩ fun _ => zero ⟨_, rfl⟩ fun _ => base0 _ _⟩
  | host _ takes gives =>
    refine ⟨.type 0, rfl, ?_⟩
    simp only [Prim.ty]
    induction takes with
    | nil => exact base0 _ _
    | cons b takes ih => exact zero ih.1 fun a => by rw [show (hostType takes gives).inst a = hostType takes gives from hostType_subst _ _ _]; exact ih
  | stringLength | is _ | freeze | copyTable | raise => exact ⟨.type 0, rfl, zero ⟨_, rfl⟩ fun _ => base0 _ _⟩
  | read => exact ⟨.type 0, rfl, zero ⟨_, rfl⟩ fun _ => zero ⟨_, rfl⟩ fun _ => base0 _ _⟩
  | write => exact ⟨.type 0, rfl, zero ⟨_, rfl⟩ fun _ => zero ⟨_, rfl⟩ fun _ => zero ⟨_, rfl⟩ fun _ => base0 _ _⟩
  | asBox => exact ⟨.type 0, rfl, zero ⟨_, rfl⟩ fun _ => semRet .prog (.boxOf _ _)⟩
  | asEffect => exact ⟨.type 0, rfl, zero ⟨_, rfl⟩ fun _ => semRet .prog (.effect _ _)⟩
  | isNil | truthy =>
    exact ⟨.type 1, rfl, poly ⟨_, rfl⟩ fun A P hA =>
      semPi (s := .type 0) (T := ret .total (base .bool)) hA ⟨_, rfl⟩ fun _ _ => base0 _ _⟩
  | box =>
    exact ⟨.type 1, rfl, poly ⟨_, rfl⟩ fun A P hA => semPi (s := .type 0) hA ⟨_, rfl⟩ fun _ _ => semRet .prog (.boxOf _ _)⟩
  | unbox =>
    refine ⟨.type 1, rfl, poly ⟨_, rfl⟩ fun A P hA => ?_⟩
    refine semPi (l := 0) (s := .type 0) (A := boxOf A) (T := ret .prog (A.shift 1)) (.boxOf _ _) ⟨_, rfl⟩ fun b _ => ?_
    rw [show (ret .prog (A.shift 1)).inst b = ret .prog A from congrArg (ret .prog) (shift_inst A b)]
    exact semRet .prog hA
  | setBox =>
    refine ⟨.type 1, rfl, poly ⟨_, rfl⟩ fun A P hA => ?_⟩
    refine semPi (l := 0) (s := .type 0) (A := boxOf A) (T := pi .many (A.shift 1) (ret .prog (base .void))) (.boxOf _ _) ⟨_, rfl⟩ fun b _ => ?_
    rw [show (pi .many (A.shift 1) (ret .prog (base .void))).inst b = pi .many A (ret .prog (base .void)) from
      congrArg (pi .many · (ret .prog (base .void))) (shift_inst A b)]
    exact semPi (l := 0) (s := .type 0) hA ⟨_, rfl⟩ fun _ _ => base0 _ _
  | sameBox =>
    refine ⟨.type 1, rfl, poly ⟨_, rfl⟩ fun A P hA => ?_⟩
    refine semPi (l := 0) (s := .type 0) (A := boxOf A) (T := pi .many (boxOf (A.shift 1)) (ret .total (base .bool))) (.boxOf _ _)
      ⟨_, rfl⟩ fun b _ => ?_
    exact semPi (l := 0) (s := .type 0) (A := boxOf ((A.shift 1).inst b)) (T := ret .total (base .bool)) (.boxOf _ _) ⟨_, rfl⟩
      fun _ _ => base0 _ _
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
    refine ⟨.type 1, rfl, semPi (l := 1) (s := .type 1) (P := .terms (Univ 1 (.type 0))) (.sort Nat.zero_lt_one) ⟨_, rfl⟩ fun A hA => ?_⟩
    have hA : ∃ P, At 0 A (.type P) := by
      obtain ⟨P, hP, _⟩ := (univ_iff Nat.zero_lt_one).mp hA
      exact ⟨P, hP⟩
    obtain ⟨P, hP⟩ := hA
    have family : SemTele (.type 1) (pi .many A (ret .total type0)) :=
      semPi (l := 0) (s := .type 1) hP ⟨_, rfl⟩ fun _ _ => semRet .total (.sort Nat.zero_lt_one)
    obtain ⟨Q, hQ, _⟩ := family.type
    exact semPi (l := 1) (s := .type 0) hQ ⟨_, rfl⟩ fun _ _ => semRet .prog (.effect _ _)
  | copy =>
    refine ⟨.type 1, rfl, semPi (l := 1) (s := .type 1) (P := .terms (Univ 1 (.type 0))) (.sort Nat.zero_lt_one) ⟨_, rfl⟩ fun A _ => ?_⟩
    refine semPi (l := 1) (s := .type 0) (P := .terms (Univ 1 (.type 0))) (.sort Nat.zero_lt_one) ⟨_, rfl⟩ fun B _ => ?_
    exact semPi (l := 0) (s := .type 0) (.resumption _ _) ⟨_, rfl⟩ fun _ _ => semRet .prog (.resumption _ _)
  | cancel =>
    refine ⟨.type 1, rfl, semPi (l := 1) (s := .type 1) (P := .terms (Univ 1 (.type 0))) (.sort Nat.zero_lt_one) ⟨_, rfl⟩ fun A _ => ?_⟩
    refine semPi (l := 1) (s := .type 0) (P := .terms (Univ 1 (.type 0))) (.sort Nat.zero_lt_one) ⟨_, rfl⟩ fun B _ => ?_
    exact semPi (l := 0) (s := .type 0) (.resumption _ _) ⟨_, rfl⟩ fun _ _ => semRet .prog (.base .void)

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
  | same kind =>
    have symbol {t : Term} (h : baseMem (.other kind) t) : ∃ n, Steps t (lit (.other kind n)) := by
      obtain ⟨l, hl, h⟩ := h
      cases l <;> first | cases hl | skip
      cases (beq_iff_eq.mp hl)
      exact ⟨_, h⟩
    refine h.pi_intro fun P hP a ha R h => h.pi_intro fun Q hQ b hb R h => ?_
    rw [hP.base_inv] at ha
    rw [Means.base_inv (b := .other kind) hQ] at hb
    obtain ⟨m, ha⟩ := symbol ha
    obtain ⟨n, hb⟩ := symbol hb
    exact bool h ((Steps.node (.refl _) (steps_args ha (steps_args hb (.refl _)))).trans (.one (.same kind m n)))
  | less =>
    refine h.pi_intro fun P hP a ha R h => h.pi_intro fun Q hQ b hb R h => ?_
    rw [hP.base_inv] at ha
    rw [Means.base_inv (b := .int) hQ] at hb
    obtain ⟨m, ha⟩ := ha
    obtain ⟨n, hb⟩ := hb
    exact bool h ((two ha hb .less).trans (.one (.less m n)))
  | sameBox =>
    refine h.pi_intro fun _ _ A _ R h => ?_
    have h : Calls (pi .many (boxOf A) (pi .many (boxOf (A.shift 1)) (ret .total (base .bool)))) R := h
    refine h.pi_intro fun P hP a ha R h => ?_
    have h : Calls (pi .many (boxOf ((A.shift 1).inst a)) (ret .total (base .bool))) R := h
    refine h.pi_intro fun Q hQ b hb R h => ?_
    rw [hP.unique ⟨0, .boxOf _ _⟩] at ha
    rw [hQ.unique ⟨0, .boxOf _ _⟩] at hb
    obtain ⟨m, ha⟩ := ha
    obtain ⟨n, hb⟩ := hb
    have args := steps_args (π := .erased) (.refl A) (steps_args (π := .many) ha (steps_args (π := .many) hb (.refl done)))
    exact bool h ((Steps.node (g := .app .total) (.refl (prim .sameBox)) args).trans (.one (.sameBox m n)))
  | stringLength =>
    refine h.pi_intro fun P hP a ha R h => ?_
    rw [hP.base_inv] at ha
    obtain ⟨t, ha⟩ := ha
    exact int h ((Steps.node (.refl _) (steps_args ha (.refl _))).trans (.one (.stringLength t)))
  | is b =>
    refine h.pi_intro fun P hP a ha R h => ?_
    rw [hP.base_inv] at ha
    obtain ⟨w, s, hw, hs⟩ := ha
    have ⟨b, hb⟩ : ∃ r, s.test (.is b) = some r := by cases s <;> exact ⟨_, rfl⟩
    exact bool h (test_result hw hs hb)
  | host _ takes gives =>
    have go : ∀ (takes : List Base) {R : CallMeaning}, Calls (hostType takes gives) R → ∀ k, R k := by
      intro takes
      induction takes with
      | nil => exact fun h k => h.program k
      | cons b takes ih =>
        intro R h k
        exact h.pi_intro fun _ _ a _ R h => ih (by rwa [show (hostType takes gives).inst a = hostType takes gives from hostType_subst _ _ _] at h) _
    exact go takes h _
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
  | freeze | copyTable | raise | asBox | asEffect => exact h.pi_intro fun _ _ _ _ _ h => h.program _
  | write => exact h.pi_intro fun _ _ _ _ _ h => h.pi_intro fun _ _ _ _ _ h => h.pi_intro fun _ _ _ _ _ h => h.program _
  | callcc | makeEffect | read => exact h.pi_intro fun _ _ _ _ _ h => h.pi_intro fun _ _ _ _ _ h => h.program _
  | copy | cancel => exact h.pi_intro fun _ _ _ _ _ h => h.pi_intro fun _ _ _ _ _ h => h.pi_intro fun _ _ _ _ _ h => h.program _

theorem prim_subst (f : Prim) (σ : Nat → Term) : f.ty.subst σ = f.ty := by
  cases f with
  | host => exact hostType_subst _ _ _
  | _ => rfl

theorem lit_member (l : Lit) : ∃ P, Means l.ty P ∧ P (lit l) := by
  cases l <;> exact ⟨_, ⟨0, .base _⟩, by first | exact ⟨_, .refl _⟩ | exact .refl _ | exact ⟨_, by simp [Base.holds], .refl _⟩⟩

/-! ## Narrowing -/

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
  | anyBase _ hb => exact .anyBase _ hb
  | base _ ha hb => exact .base _ ha hb
  | notNil => exact .notNil _ _
  | such => rw [inst_subst]; exact .such _ _ _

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
  | @anyBase b _ hb =>
    rw [hP.base_inv] at hx ⊢
    obtain ⟨w, s, hw, hs⟩ := hx
    cases s with
    | lit l =>
      cases lit_of_shape hs
      have holds := bool_eq (test_result (f := .is b) hw hs rfl) j
      have mem := (baseMem_iff hb).mpr ⟨l, holds, hw⟩
      refine ⟨_, ⟨0, .base _⟩, mem, fun n v hv => ?_⟩
      cases b <;> first | exact absurd rfl hb | exact ⟨mem, _, hw, lit_of_agrees hv.agrees hw⟩
    | _ => cases bool_eq (test_result (f := .is b) hw hs rfl) j
  | @base a b _ ha hb =>
    rw [hP.base_inv] at hx ⊢
    obtain ⟨l, _, hw⟩ := (baseMem_iff ha).mp hx
    have holds := bool_eq (test_result (f := .is b) (Steps.head (.up (.refl _)) hw) rfl rfl) j
    have mem := (baseMem_iff hb).mpr ⟨l, holds, hw⟩
    refine ⟨_, ⟨0, .base _⟩, mem, fun n v hv => ?_⟩
    have : ∃ l, Steps x (lit l) ∧ v = .lit l := by cases a <;> first | exact absurd rfl ha | exact hv.2
    cases b <;> first | exact absurd rfl hb | exact ⟨mem, this⟩
  | such =>
    obtain ⟨l, hP⟩ := hP
    exact ⟨_, ⟨l, .such hP⟩, ⟨hx, j⟩, fun _ _ hv => ⟨hv, j⟩⟩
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

/-- For less than `n` steps, functions of type `T` do not go wrong if they get values of type `Any`. -/
def AnyCalls (n : Nat) (T : Term) : Prop := ∀ R, Calls T R → ∀ T' b k, Steps T T' → T'.ending = some (b, k) → ∀ s q c, s.Good → s.steps < n →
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
    (hg : s.Good) (hs : s.steps < n) (hv : P.real s f v) : AnyReal s f v := by
  obtain ⟨l, hP⟩ := hP
  obtain ⟨R, b, k, T', hR, rfl, hT, hb⟩ := hP.function_head ht
  obtain ⟨agrees, arity, real⟩ := hv
  refine anyReal_iff.mpr ⟨agrees, fun d c parts e => (by rw [e] at arity; cases arity), .function arity, fun t ht vs hvs frames hf c heap hh => ?_⟩
  by_cases hk : v.arity = some vs.length
  · rw [arity] at hk
    cases hk
    exact h R ⟨l, hR⟩ T' b _ hT hb s _ _ hg hs real t ht vs rfl hvs frames hf c heap true hh
  · obtain ⟨message, hm⟩ := wrong_count ⟨c, frames, heap⟩ hk
    rw [hm]
    exact hf.fail hh c message

/-- `T` is not the type of a function that returns a proof. -/
def NotProof (T : Term) : Prop := ∀ T' k, Steps T T' → T'.ending ≠ some (true, k)

theorem NotProof.none {T : Term} (h : ∀ T', Steps T T' → T'.ending = none) : NotProof T := fun T' k s e => by rw [h T' s] at e; cases e

theorem NotProof.join {T T' : Term} (h : NotProof T') (j : Join T T') : NotProof T := by
  intro S k s e
  obtain ⟨c, h1, h2⟩ := j
  obtain ⟨d, h3, h4⟩ := h1.meet s
  exact h d k (h2.trans h3) (h4.ending e)

theorem NotProof.canon {T : Term} (h : NotProof T) (ht : IsTele T) {P : Meaning} (hP : Means T P) {a : Term} (ha : P a) : Canon a := by
  obtain ⟨l, hP⟩ := hP
  obtain ⟨R, b, k, T', _, rfl, hT, hb⟩ := hP.function_head ht
  cases b with
  | true => exact absurd hb (h T' k hT)
  | false => obtain ⟨w, hw, shape⟩ := ha.1 rfl; exact ⟨w, _, hw, shape⟩

/-- For less than `n` steps, values of type `A` may enter `Any`. The number of steps is there for types that contain themselves. -/
structure SafeBelow (n : Nat) (A : Term) : Prop where
  canon : ∀ P, Means A P → ∀ a, P a → Canon a
  enters : ∀ P, Means A P → ∀ s a v, s.Good → s.steps < n → P a → P.real s a v → AnyReal s a v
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

end Typekernel
