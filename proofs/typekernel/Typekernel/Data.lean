import Typekernel.Types

/-!
# Data types

What constructors, `match` arms and fields mean, given the meaning of the fields of each constructor. `DataFacts` collects what the proofs
about the rules need to know about one declaration. `Declared.lean` proves it for accepted declarations.
-/

namespace Typekernel

set_option linter.unusedSectionVars false

variable [Decls]

open Term Stage

/-! ## Closed terms -/

theorem subst_free (t : Term) : ∀ σ τ : Nat → Term, (∀ i, Free i t → σ i = τ i) → t.subst σ = t.subst τ := by
  induction t with
  | var i => exact fun _ _ h => h i rfl
  | atom => intros; rfl
  | node g a b iha ihb => intro σ τ h; simp only [subst]; rw [iha σ τ fun i h' => h i (.inl h'), ihb σ τ fun i h' => h i (.inr h')]
  | bind g a b iha ihb =>
    intro σ τ h
    simp only [subst]
    rw [iha σ τ fun i h' => h i (.inl h'), ihb (liftSubst σ) (liftSubst τ) fun i h' => ?_]
    cases i with
    | zero => rfl
    | succ i => exact congrArg _ (h i (.inr h'))

theorem Term.Closed.subst_eq {t : Term} (h : t.Closed) (σ : Nat → Term) : t.subst σ = t :=
  (subst_free t σ var fun i h' => absurd h' (h i)).trans (subst_var t)

theorem Term.Closed.shift_eq {t : Term} (h : t.Closed) (n : Nat) : t.shift n = t := by
  unfold shift
  rw [rename_eq_subst]
  exact h.subst_eq _

/-! ## Parameters -/

/-- `ps` fits the first parameters of the function type `T`. -/
inductive Applies : Term → Term → Prop where
  | done {T} : Applies done T
  | arg {a rest π A T} : Applies rest T → Applies (arg .erased a rest) (pi π A T)

theorem Applies.isArgs {ps T : Term} (h : Applies ps T) : IsArgs ps := by
  induction h with
  | done => exact .done
  | arg _ ih => exact .arg ih

theorem Applies.subst {ps T : Term} (h : Applies ps T) (σ : Nat → Term) : Applies (ps.subst σ) T := by
  induction h with
  | done => exact .done
  | arg _ ih => exact .arg ih

/-- The type of a constructor: parameters and fields, and then a result. -/
inductive Telescope : Term → Prop where
  | ret (ε B r) : Telescope (node (.ret ε) B r)
  | pi {π A T} : Telescope T → Telescope (pi π A T)

theorem Telescope.subst {T : Term} (h : Telescope T) : ∀ σ, Telescope (T.subst σ) := by
  induction h with
  | ret => exact fun _ => .ret _ _ _
  | pi _ ih => exact fun σ => .pi (ih _)

theorem Telescope.peel {T : Term} (h : Telescope T) : ∀ n, Telescope (peel n T) := by
  induction h with
  | ret => intro n; cases n <;> exact .ret _ _ _
  | pi h ih => intro n; cases n with | zero => exact .pi h | succ n => exact ih n

theorem applyType_eq {ps : Term} : ∀ {T0 T : Term} {τ : Nat → Term}, Telescope T0 → ps.applyType (T0.subst τ) = some T →
    Applies ps T0 ∧ T = (peel ps.argCount T0).subst (argsSubst ps τ) := by
  induction ps with
  | var => intro T0 T τ _ h; simp [applyType] at h
  | bind => intro T0 T τ _ h; simp [applyType] at h
  | atom a =>
    intro T0 T τ _ h
    cases a <;> simp [applyType] at h
    exact ⟨.done, h.symm⟩
  | node g a rest _ ih =>
    intro T0 T τ ht h
    cases ht with
    | ret => cases g with | arg π => cases π <;> cases h | _ => cases h
    | @pi π A T' ht =>
      cases g with
      | arg ρ =>
        cases ρ with
        | erased =>
          cases π with
          | erased =>
            simp only [Term.subst, applyType] at h
            rw [subst_cons] at h
            obtain ⟨h1, h2⟩ := ih ht h
            exact ⟨.arg h1, h2⟩
          | _ => cases h
        | _ => cases h
      | _ => cases h

theorem argsSubst_subst {ps : Term} (h : IsArgs ps) (σ : Nat → Term) : ∀ τ : Nat → Term,
    argsSubst (ps.subst σ) (fun i => (τ i).subst σ) = fun i => (argsSubst ps τ i).subst σ := by
  induction h with
  | done => intro τ; rfl
  | @arg π a rest _ ih =>
    intro τ
    show argsSubst (rest.subst σ) (cons (a.subst σ) fun i => (τ i).subst σ) = _
    have : cons (a.subst σ) (fun i => (τ i).subst σ) = fun i => (cons a τ i).subst σ := by funext i; cases i <;> rfl
    rw [this, ih]
    rfl

/-- The rest of a closed type depends only on the parameters. -/
theorem peel_subst {ps T : Term} (h : Applies ps T) : ∀ {σ τ : Nat → Term}, T.subst σ = T.subst τ →
    (peel ps.argCount T).subst (argsSubst ps σ) = (peel ps.argCount T).subst (argsSubst ps τ) := by
  induction h with
  | done => exact id
  | @arg a rest π A T _ ih =>
    intro σ τ e
    refine ih (σ := cons a σ) (τ := cons a τ) ?_
    rw [← subst_cons, ← subst_cons]
    exact congrArg (·.inst a) (Term.bind.inj e).2.2

theorem argCount_subst {ps : Term} (h : IsArgs ps) (σ : Nat → Term) : (ps.subst σ).argCount = ps.argCount := by
  induction h with
  | done => rfl
  | arg _ ih => exact congrArg (· + 1) ih

/-! ### Mutable fields

`markCells` turns the declared types into the ones that the proofs use, in which a mutable field is an address. -/

def Frozen (cells : List Bool) : Prop := ∀ (i : Nat) (b : Bool), cells[i]? = some b → b = false

theorem Frozen.tail {b : Bool} {cells : List Bool} (h : Frozen (b :: cells)) : Frozen cells := fun i c hc => h (i + 1) c hc

theorem Frozen.drop {cells : List Bool} (h : Frozen cells) (n : Nat) : Frozen (cells.drop n) :=
  fun i b hb => h (n + i) b (by rwa [List.getElem?_drop] at hb)

theorem mark_nil (T : Term) : markCells [] T = T := by unfold markCells; rfl

theorem mark_ret (cells : List Bool) (ε : Mode) (B r : Term) : markCells cells (node (.ret ε) B r) = node (.ret ε) B r := by
  unfold markCells
  split <;> first | rfl | contradiction

theorem mark_subst {T : Term} (h : Telescope T) : ∀ (cells : List Bool) (σ : Nat → Term),
    (markCells cells T).subst σ = markCells cells (T.subst σ) := by
  induction h with
  | ret => intro cells σ; rw [mark_ret]; exact (mark_ret _ _ _ _).symm
  | pi _ ih =>
    intro cells σ
    cases cells with
    | nil => rw [mark_nil, mark_nil]
    | cons b cells => cases b <;> exact congrArg _ (ih _ _)

theorem mark_frozen {T : Term} (h : Telescope T) : ∀ {cells : List Bool}, Frozen cells → markCells cells T = T := by
  induction h with
  | ret => intro cells _; exact mark_ret _ _ _ _
  | pi _ ih =>
    intro cells hc
    cases cells with
    | nil => exact mark_nil _
    | cons b cells => cases hc 0 b rfl; exact congrArg _ (ih hc.tail)

theorem peel_mark {T : Term} (h : Telescope T) : ∀ (n : Nat) (cells : List Bool), peel n (markCells cells T) = markCells (cells.drop n) (peel n T) := by
  induction h with
  | ret ε B r =>
    intro n cells
    rw [mark_ret]
    cases n <;> exact (mark_ret _ _ _ _).symm
  | pi _ ih =>
    intro n cells
    cases n with
    | zero => rfl
    | succ n =>
      cases cells with
      | nil => rw [mark_nil, List.drop_nil, mark_nil]
      | cons b cells => cases b <;> exact ih n cells

theorem mark_inst {T : Term} (h : Telescope T) (cells : List Bool) (σ : Nat → Term) (a : Term) :
    (markCells cells (T.subst (liftSubst σ))).inst a = markCells cells (T.subst (cons a σ)) := by
  rw [← subst_cons]
  exact mark_subst (h.subst _) cells _

theorem fieldsFor_mark {C : Ctor} (h : Telescope C.ty) (ps : Term) :
    C.fieldsFor ps = markCells (C.cells.drop ps.argCount) ((peel ps.argCount C.ty).subst (argsSubst ps var)) := by
  unfold Ctor.fieldsFor
  rw [peel_mark h, mark_subst (h.peel _)]

/-- A mutable field exists at run time. -/
inductive CellsExist : Term → List Bool → Prop where
  | done {T} : CellsExist T []
  | plain {π A T cells} : CellsExist T cells → CellsExist (pi π A T) (false :: cells)
  | cell {A T cells} : CellsExist T cells → CellsExist (pi .many A T) (true :: cells)

theorem CellsExist.subst {T : Term} {cells : List Bool} (h : CellsExist T cells) : ∀ σ, CellsExist (T.subst σ) cells := by
  induction h with
  | done => exact fun _ => .done
  | plain _ ih => exact fun _ => .plain (ih _)
  | cell _ ih => exact fun _ => .cell (ih _)

theorem CellsExist.peel {T : Term} {cells : List Bool} (h : CellsExist T cells) : ∀ n, CellsExist (peel n T) (cells.drop n) := by
  induction h with
  | done => intro n; rw [List.drop_nil]; exact .done
  | plain h ih => intro n; cases n with | zero => exact .plain h | succ n => exact ih n
  | cell h ih => intro n; cases n with | zero => exact .cell h | succ n => exact ih n

/-- What `applyType` gives for a constructor is the type of its fields. -/
theorem fields_of_apply {C : Ctor} {ps T : Term} {n : Nat} (hc : C.ty.Closed) (ht : Telescope C.ty) (h : ps.applyType (C.ty.shift n) = some T) :
    IsArgs ps ∧ Telescope T ∧ (∀ σ, markCells (C.cells.drop ps.argCount) (T.subst σ) = C.fieldsFor (ps.subst σ)) ∧
      (CellsExist C.ty C.cells → CellsExist T (C.cells.drop ps.argCount)) := by
  rw [hc.shift_eq, ← hc.subst_eq var] at h
  obtain ⟨h1, rfl⟩ := applyType_eq ht h
  refine ⟨h1.isArgs, (ht.peel _).subst _, fun σ => ?_, fun hc => (hc.peel _).subst _⟩
  rw [fieldsFor_mark ht, argCount_subst h1.isArgs, subst_subst, ← argsSubst_subst h1.isArgs]
  have := peel_subst (h1.subst σ) ((hc.subst_eq fun i => (var i).subst σ).trans (hc.subst_eq var).symm)
  rw [argCount_subst h1.isArgs] at this
  rw [this]

/-! ## Lists of arguments -/

theorem Term.IsArgs.snoc {as : Term} (h : IsArgs as) (π : Count) (a : Term) : IsArgs (snoc π a as) := by
  induction h with
  | done => exact .arg .done
  | arg _ ih => exact .arg ih

theorem snoc_subst {as : Term} (h : IsArgs as) (π : Count) (a : Term) (σ : Nat → Term) :
    (snoc π a as).subst σ = snoc π (a.subst σ) (as.subst σ) := by
  induction h with
  | done => rfl
  | arg _ ih => exact congrArg _ ih

theorem isArgs_shift {as : Term} (h : IsArgs as) : IsArgs (as.shift 1) := by unfold shift; rw [rename_eq_subst]; exact h.subst _

theorem append_done {as : Term} (h : IsArgs as) : append as done = as := by
  induction h with
  | done => rfl
  | arg _ ih => exact congrArg _ ih

theorem append_snoc {as : Term} (h : IsArgs as) (π : Count) (a rest : Term) : append (snoc π a as) rest = append as (arg π a rest) := by
  induction h with
  | done => rfl
  | arg _ ih => exact congrArg _ ih

theorem Splits.drop {ps as fs : Term} (h : Splits ps as fs) : as.dropArgs ps.argCount = fs := by
  induction h with
  | done fs => cases fs <;> rfl
  | arg _ _ ih => exact ih

theorem Splits.nth {ps as fs : Term} (h : Splits ps as fs) (i : Nat) : as.nthArg (ps.argCount + i) = fs.nthArg i := by
  induction h with
  | done => show nthArg (0 + i) _ = _; rw [Nat.zero_add]
  | @arg p q ps as fs π _ _ ih =>
    show nthArg (ps.argCount + 1 + i) (Term.arg π q as) = _
    rw [Nat.add_right_comm]
    exact ih

theorem Splits.isArgs {ps as fs : Term} (h : Splits ps as fs) (hf : IsArgs fs) : IsArgs as := by
  induction h with
  | done => exact hf
  | arg _ _ ih => exact .arg (ih hf)

/-! ## Arms -/

theorem shift_subst (t : Term) (σ : Nat → Term) : (t.shift 1).subst (liftSubst σ) = (t.subst σ).shift 1 := by
  simp only [shift, subst_rename, rename_subst]
  rfl

theorem armType_subst {T : Term} (h : Telescope T) (ε : Mode) : ∀ (w : Option Term) (B as : Term) (k : Atom) (σ : Nat → Term), IsArgs as →
    (armType ε T w B (app (atom k) as)).subst σ =
      armType ε (T.subst σ) (w.map (·.subst σ)) (B.subst σ) (app (atom k) (as.subst σ)) := by
  induction h with
  | ret =>
    intro w B as k σ _
    cases w <;> simp only [armType, Term.subst, Option.map, shift_subst]
  | @pi π A T _ ih =>
    intro w B as k σ hs
    show Term.pi π (A.subst σ) ((armType ε T (w.map (·.shift 1)) (B.shift 1) (app (atom k) (snoc π (var 0) (as.shift 1)))).subst (liftSubst σ)) = _
    rw [ih _ _ _ _ _ ((isArgs_shift hs).snoc _ _), snoc_subst (isArgs_shift hs), shift_subst, shift_subst]
    cases w with
    | none => rfl
    | some w => simp only [Option.map, shift_subst]; rfl

theorem armType_inst {T : Term} (h : Telescope T) (ε : Mode) (w : Option Term) (B as : Term) (k : Atom) (π : Count) (σ : Nat → Term) (a : Term)
    (hs : IsArgs as) :
    (armType ε (T.subst (liftSubst σ)) (w.map (·.shift 1)) (B.shift 1) (addField π (app (atom k) as))).inst a =
      armType ε (T.subst (cons a σ)) w B (app (atom k) (snoc π a as)) := by
  have one (t : Term) : (t.shift 1).inst a = t := by
    simp only [inst, shift, subst_rename]
    exact subst_var t
  show (armType ε (T.subst (liftSubst σ)) (w.map (·.shift 1)) (B.shift 1) (app (atom k) (snoc π (var 0) (as.shift 1)))).inst a = _
  unfold inst
  rw [armType_subst (h.subst _) ε _ _ _ _ _ ((isArgs_shift hs).snoc _ _), snoc_subst (isArgs_shift hs)]
  have e1 : (T.subst (liftSubst σ)).subst (single a) = T.subst (cons a σ) := subst_cons T a σ
  have e2 : (B.shift 1).subst (single a) = B := one B
  have e3 : (as.shift 1).subst (single a) = as := one as
  rw [e1, e2, e3]
  cases w with
  | none => rfl
  | some w => rw [show (Option.map (·.subst (single a)) (Option.map (·.shift 1) (some w))) = some w from congrArg some (one w)]; rfl

section
variable {T : Term} {l : Nat} {PB : Meaning} {k : Atom} {ε : Mode}

/-- What the last parameter of an arm says: the value is this constructor with these fields. -/
def Learns (w : Option Term) (made : Term) : Prop := ∀ v, w = some v → Join v made

theorem arm_end {D r B as : Term} {δ : Mode} (w : Option Term) (hB : At l B (.type PB)) :
    ∃ D' x y, armType ε (node (.ret δ) D r) w B (app (atom k) as) = pi .erased (eq D' x y) (ret ε (B.shift 1)) ∧
      (Join x y ↔ Learns w (app (atom k) as)) ∧ ∀ a, At l ((ret ε (B.shift 1)).inst a) (.call (match ε with | .total => .retTotal PB | .prog => .retProg PB)) := by
  have one (a : Term) : (B.shift 1).inst a = B := by
    simp only [inst, shift, subst_rename]
    exact subst_var B
  have result (a : Term) : At l ((ret ε (B.shift 1)).inst a) (.call (match ε with | .total => .retTotal PB | .prog => .retProg PB)) := by
    show At l (ret ε ((B.shift 1).inst a)) _
    rw [one]
    cases ε with
    | total => exact .retTotal hB
    | prog => exact .retProg hB
  cases w with
  | none => exact ⟨_, _, _, rfl, ⟨fun _ _ h => (by cases h), fun _ => .refl _⟩, result⟩
  | some v => exact ⟨_, _, _, rfl, ⟨fun j _ h => (by cases h; exact j), fun h => h v rfl⟩, result⟩

theorem arm_exists (h : Telescope T) : ∀ {σ : Nat → Term} {R : FieldMeaning} {w : Option Term} {B as : Term}, IsArgs as →
    At l (T.subst σ) (.fields R) → At l B (.type PB) → ∃ R', At l (armType ε (T.subst σ) w B (app (atom k) as)) (.call R') := by
  induction h with
  | ret δ D r =>
    intro σ R w B as _ _ hB
    obtain ⟨D', x, y, e, _, result⟩ := arm_end (ε := ε) (k := k) (D := D.subst σ) (r := r.subst σ) (as := as) (δ := δ) w hB
    exact ⟨_, by
      show At l (armType ε (node (.ret δ) (D.subst σ) (r.subst σ)) w B (app (atom k) as)) _
      rw [e]
      exact .pi (F := fun _ R => R = _) (.eq _ _ _) (fun _ _ => ⟨_, rfl⟩) fun a R _ hR => by rw [hR]; exact result a⟩
  | @pi π A T ht ih =>
    intro σ R w B as hs hR hB
    obtain ⟨P, F, hP, hF, hT, rfl⟩ := hR.fieldsPi_inv
    refine ⟨_, .pi (F := fun a R' => At l ((armType ε (T.subst (liftSubst σ)) (w.map (·.shift 1)) (B.shift 1) (addField π (app (atom k) as))).inst a)
      (.call R')) hP (fun a ha => ?_) fun _ _ _ h => h⟩
    obtain ⟨R', hR'⟩ := hF a ha
    have hR' := hT a R' ha hR'
    rw [subst_cons] at hR'
    rw [armType_inst ht ε w B as k π σ a hs]
    exact ih (hs.snoc _ _) hR' hB

/-- Calls of an arm with right fields. -/
theorem arm_calls (h : Telescope T) : ∀ {σ : Nat → Term} {R : FieldMeaning} {w : Option Term} {B as : Term} {R' : CallMeaning}, IsArgs as →
    At l (T.subst σ) (.fields R) → At l B (.type PB) → At l (armType ε (T.subst σ) w B (app (atom k) as)) (.call R') → ∀ fs, R fs →
    Learns w (app (atom k) (append as fs)) → ∀ q : Term → Term,
    (R' q → ε = .total → PB (q (snoc .erased (proof (atom .refl)) fs))) ∧
      ∀ s c parts, R'.real s q c → s.Later (fun u => R.real u fs parts) → 0 < s.steps → ∀ frames,
        Accepts s frames (match ε with | .total => PB.Total (q (snoc .erased (proof (atom .refl)) fs)) | .prog => PB.Prog) →
        c (parts ++ [.hole]) s frames := by
  induction h with
  | ret δ D r =>
    intro σ R w B as R' hs hR hB hR' fs hfs learns q
    obtain ⟨D', x, y, e, same, result⟩ := arm_end (ε := ε) (k := k) (D := D.subst σ) (r := r.subst σ) (as := as) (δ := δ) w hB
    have hR : At l (node (.ret δ) (D.subst σ) (r.subst σ)) (.fields R) := hR
    cases hR.fieldsEnd_inv
    cases (show fs = done from hfs)
    rw [append_done hs] at learns
    have hR' : At l (armType ε (node (.ret δ) (D.subst σ) (r.subst σ)) w B (app (atom k) as)) (.call R') := hR'
    rw [e] at hR'
    have learned := same.mpr learns
    obtain ⟨R2, hR2, mem, real⟩ := Calls.pi_elim ⟨l, hR'⟩ ⟨0, .eq _ _ _⟩ (a := proof (atom .refl)) learned
    cases hR2.unique ⟨l, result _⟩
    refine ⟨fun hq hε => ?_, fun s c parts hc later hs frames hf => ?_⟩
    · subst hε
      exact mem q hq
    · obtain ⟨_, rfl⟩ := later 0 hs
      have := real s q c hc s (le_refl s) .hole (.inl ⟨rfl, rfl⟩)
      cases ε with
      | total => exact this s (le_refl s) frames hf
      | prog => exact this s (le_refl s) frames hf
  | @pi π A T ht ih =>
    intro σ R w B as R' hs hR hB hR' fs hfs learns q
    obtain ⟨P, F, hP, hF, hT, rfl⟩ := hR.fieldsPi_inv
    obtain ⟨a, rest, Ra, rfl, ha, hRa, hrest⟩ := hfs
    have hRa' := hT a Ra ha hRa
    rw [subst_cons] at hRa'
    have hR' : At l (Term.pi π (A.subst σ) (armType ε (T.subst (liftSubst σ)) (w.map (·.shift 1)) (B.shift 1) (addField π (app (atom k) as))))
      (.call R') := hR'
    obtain ⟨R2, ⟨l2, hR2⟩, mem, real⟩ := Calls.pi_elim ⟨l, hR'⟩ ⟨l, hP⟩ ha
    rw [armType_inst ht ε w B as k π σ a hs] at hR2
    obtain ⟨R3, hR3⟩ := arm_exists (ε := ε) (k := k) (w := w) ht (hs.snoc π a) hRa' hB
    cases Calls.unique ⟨l2, hR2⟩ ⟨l, hR3⟩
    have learns : Learns w (app (atom k) (append (snoc π a as) rest)) := by rw [append_snoc hs]; exact learns
    obtain ⟨h1, h2⟩ := ih (hs.snoc π a) hRa' hB hR3 rest hrest learns fun as => q (arg π a as)
    refine ⟨fun hq => h1 (mem q hq), fun s c parts hc later hs frames hf => ?_⟩
    obtain ⟨_, _, _, v, more, _, _, _, rfl, _⟩ := later 0 hs
    have split (u : Stage) (h : (FieldMeaning.cons π P F).real u (arg π a rest) (v :: more)) :
        ((π = .erased ∧ v = .hole) ∨ (π ≠ .erased ∧ P.real u a v)) ∧ Ra.real u rest more := by
      obtain ⟨_, _, Rb, _, _, e, _, hRb, e', hv, hr⟩ := h
      cases e
      cases e'
      have hRb := hT a Rb ha hRb
      rw [subst_cons] at hRb
      cases hRb.unique hRa' trivial
      exact ⟨hv, hr⟩
    refine h2 s (fun vs => c (v :: vs)) more (real s q c hc s (le_refl s) v ?_) (fun u hu => (split _ (later u hu)).2) hs frames hf
    rcases (split _ (later 0 hs)).1 with h | ⟨hπ, _⟩
    · exact .inl h
    · exact .inr ⟨hπ, fun u hu => ((split _ (later u hu)).1.resolve_left fun h => hπ h.1).2⟩
end

/-! ## Fields -/

theorem fields_isArgs {T : Term} (h : Telescope T) : ∀ {l : Nat} {cells : List Bool} {σ : Nat → Term} {R : FieldMeaning},
    At l (markCells cells (T.subst σ)) (.fields R) → ∀ fs, R fs → IsArgs fs := by
  induction h with
  | ret ε D r =>
    intro l cells σ R hR fs hfs
    have hR : At l (markCells cells (node (.ret ε) (D.subst σ) (r.subst σ))) (.fields R) := hR
    rw [mark_ret] at hR
    cases hR.fieldsEnd_inv
    cases (show fs = done from hfs)
    exact .done
  | @pi π A T ht ih =>
    intro l cells σ R hR fs hfs
    have plain {cells : List Bool} (hR : At l (pi π (A.subst σ) (markCells cells (T.subst (liftSubst σ)))) (.fields R)) : IsArgs fs := by
      obtain ⟨P, F, _, _, hT, rfl⟩ := hR.fieldsPi_inv
      obtain ⟨a, rest, Ra, rfl, ha, hRa, hrest⟩ := hfs
      have hRa := hT a Ra ha hRa
      rw [mark_inst ht] at hRa
      exact .arg (ih hRa rest hrest)
    match cells with
    | [] => exact plain (cells := []) (by rw [mark_nil]; rw [mark_nil] at hR; exact hR)
    | false :: cells => exact plain hR
    | true :: cells =>
      obtain ⟨_, R0, _, hT, rfl⟩ := Interp.fieldsCell_inv hR
      obtain ⟨a, rest, rfl, _, hrest⟩ := hfs
      have hRa := hT a
      rw [mark_inst ht] at hRa
      exact .arg (ih hRa rest hrest)

/-- The declared types have a meaning as well. -/
theorem unmarked {T : Term} (h : Telescope T) {l : Nat} : ∀ {cells : List Bool} {σ : Nat → Term} {R : FieldMeaning},
    At l (markCells cells (T.subst σ)) (.fields R) → ∃ R', At l (T.subst σ) (.fields R') := by
  induction h with
  | ret => exact fun _ => ⟨_, .fieldsEnd _ _ _⟩
  | @pi π A T ht ih =>
    intro cells σ R hR
    match cells with
    | [] => rw [mark_nil] at hR; exact ⟨R, hR⟩
    | false :: cells =>
      obtain ⟨P, F, hP, hF, hT, rfl⟩ := Interp.fieldsPi_inv hR
      refine ⟨_, .fieldsPi (F := fun a R => At l ((T.subst (liftSubst σ)).inst a) (.fields R)) hP (fun a ha => ?_) fun _ _ _ h => h⟩
      obtain ⟨Ra, hRa⟩ := hF a ha
      have hRa := hT a Ra ha hRa
      rw [mark_inst ht] at hRa
      rw [subst_cons]
      exact ih hRa
    | true :: cells =>
      obtain ⟨P, R0, hP, hT, rfl⟩ := Interp.fieldsCell_inv hR
      refine ⟨_, .fieldsPi (F := fun a R => At l ((T.subst (liftSubst σ)).inst a) (.fields R)) hP (fun a _ => ?_) fun _ _ _ h => h⟩
      have hRa := hT a
      rw [mark_inst ht] at hRa
      rw [subst_cons]
      exact ih hRa

theorem At.steps {l : Nat} {A B : Term} {S : Sense} (h : Steps A B) (hB : At l B S) : At l A S := by
  induction h with
  | refl => exact hB
  | head step _ ih => exact .step step (ih hB)

theorem Steps.inst_arg (T : Term) {a b : Term} (h : Steps a b) : Steps (T.inst a) (T.inst b) := by
  induction h with
  | refl => exact .refl _
  | head step _ ih => exact .head ((Par.refl T).inst step) ih

/-- What a field holds: the field number `j` of `fs` has the meaning `P`, and so does its value. -/
def Holding (R : FieldMeaning) (fs : Term) (j : Nat) (π : Count) (P : Meaning) : Prop :=
  ∃ a, fs.nthArg j = some a ∧ P a ∧ ∀ s parts, R.real s fs parts → ∃ x, parts[j]? = some x ∧
    ((π = .erased ∧ x = .hole) ∨ (π ≠ .erased ∧ P.real s a x))

theorem Holding.here {π : Count} {P : Meaning} {F : Term → FieldMeaning → Prop} {fs : Term} (h : (FieldMeaning.cons π P F) fs) :
    Holding (.cons π P F) fs 0 π P := by
  obtain ⟨a, rest, _, rfl, ha, _, _⟩ := h
  refine ⟨a, rfl, ha, ?_⟩
  rintro s parts ⟨_, _, _, v, more, e, _, _, rfl, hv, _⟩
  cases e
  exact ⟨v, rfl, hv⟩

theorem Holding.later {ρ π : Count} {P Q : Meaning} {F : Term → FieldMeaning → Prop} {a rest : Term} {Ra : FieldMeaning} {j : Nat}
    (same : ∀ R, F a R → R = Ra) (h : Holding Ra rest j π Q) : Holding (.cons ρ P F) (arg ρ a rest) (j + 1) π Q := by
  obtain ⟨b, hb, hQ, real⟩ := h
  refine ⟨b, hb, hQ, ?_⟩
  rintro s parts ⟨_, _, R, v, more, e, _, hR, rfl, _, hr⟩
  cases e
  cases same R hR
  exact real s more hr

theorem Holding.after_cell {π : Count} {A a rest : Term} {Q : Meaning} {R : FieldMeaning} {j : Nat} (h : Holding R rest j π Q) :
    Holding (.cell A R) (arg .many a rest) (j + 1) π Q := by
  obtain ⟨b, hb, hQ, real⟩ := h
  refine ⟨b, hb, hQ, ?_⟩
  rintro s parts ⟨_, _, _, _, more, e, _, _, _, rfl, hr⟩
  cases e
  exact real s more hr

/-- An immutable field. The earlier immutable ones have to be what reading them gives, since the type can mention them. -/
theorem fieldType_holds {v T A : Term} {n i : Nat} {π : Count} (h : FieldType v n T i π A) (ht : Telescope T) : n ≤ i ∧ ∀ {l cells σ R fs},
    At l (markCells cells (T.subst σ)) (.fields R) → R fs → cells[i - n]? ≠ some true →
    (∀ j a, n + j < i → cells[j]? ≠ some true → fs.nthArg j = some a → Steps (field (n + j) (v.subst σ)) a) →
    ∃ P, At l (A.subst σ) (.type P) ∧ Holding R fs (i - n) π P := by
  induction h with
  | @here n π A T =>
    refine ⟨Nat.le_refl _, fun {l cells σ R fs} hR hfs hc _ => ?_⟩
    rw [Nat.sub_self] at hc ⊢
    have plain {cells : List Bool} (hR : At l (pi π (A.subst σ) (markCells cells (T.subst (liftSubst σ)))) (.fields R)) :
        ∃ P, At l (A.subst σ) (.type P) ∧ Holding R fs 0 π P := by
      obtain ⟨P, F, hP, _, _, rfl⟩ := hR.fieldsPi_inv
      exact ⟨P, hP, .here hfs⟩
    match cells with
    | [] => exact plain (cells := []) (by rw [mark_nil]; rw [mark_nil] at hR; exact hR)
    | false :: cells => exact plain hR
    | true :: cells => exact absurd rfl hc
  | @later n i π π' A A' T _ ih =>
    cases ht with
    | pi ht =>
    obtain ⟨hle, ih⟩ := ih (ht.subst _)
    refine ⟨by omega, fun {l cells σ R fs} hR hfs hc steps => ?_⟩
    have e : (T.inst (field n v)).subst σ = T.subst (cons (field n (v.subst σ)) σ) := inst_cons T (field n v) σ
    have index : i - n = i - (n + 1) + 1 := by omega
    rw [index] at hc ⊢
    have shift {fs : Term} {a : Term} {cells : List Bool} {b : Bool}
        (steps : ∀ j a', n + j < i → (b :: cells)[j]? ≠ some true → (arg π' a fs).nthArg j = some a' → Steps (field (n + j) (v.subst σ)) a') :
        ∀ j a', n + 1 + j < i → cells[j]? ≠ some true → fs.nthArg j = some a' → Steps (field (n + 1 + j) (v.subst σ)) a' := by
      intro j a' hj hcj ha'
      have := steps (j + 1) a' (by omega) hcj ha'
      rwa [show n + (j + 1) = n + 1 + j by omega] at this
    have plain {cells : List Bool} (hR : At l (pi π' (A'.subst σ) (markCells cells (T.subst (liftSubst σ)))) (.fields R))
        (hc : cells[i - (n + 1)]? ≠ some true)
        (steps : ∀ j a, n + j < i → (false :: cells)[j]? ≠ some true → fs.nthArg j = some a → Steps (field (n + j) (v.subst σ)) a) :
        ∃ P, At l (A.subst σ) (.type P) ∧ Holding R fs (i - (n + 1) + 1) π P := by
      obtain ⟨P, F, hP, hF, hT, rfl⟩ := hR.fieldsPi_inv
      obtain ⟨a, rest, Ra, rfl, ha, hRa, hrest⟩ := hfs
      have hRa' := hT a Ra ha hRa
      have first : Steps (field n (v.subst σ)) a := steps 0 a (by omega) (by simp) rfl
      have hRa'' := At.steps (Steps.inst_arg (markCells cells (T.subst (liftSubst σ))) first) hRa'
      rw [mark_inst ht, ← e] at hRa''
      obtain ⟨Q, hQ, holds⟩ := ih hRa'' hrest hc (shift steps)
      exact ⟨Q, hQ, .later (fun R hR => by cases (hT a R ha hR).unique hRa' trivial; rfl) holds⟩
    match cells with
    | [] =>
      refine plain (cells := []) (by rw [mark_nil]; rw [mark_nil] at hR; exact hR) (by simp) fun j a hj _ ha => steps j a hj (by simp) ha
    | false :: cells => exact plain hR hc steps
    | true :: cells =>
      obtain ⟨P, R0, _, hT, rfl⟩ := Interp.fieldsCell_inv hR
      obtain ⟨a, rest, rfl, _, hrest⟩ := hfs
      have hRa := hT (field n (v.subst σ))
      rw [mark_inst ht, ← e] at hRa
      obtain ⟨Q, hQ, holds⟩ := ih hRa hrest hc fun j a' hj hcj ha' => by
        have := steps (j + 1) a' (by omega) hcj ha'
        rwa [show n + (j + 1) = n + 1 + j by omega] at this
      exact ⟨Q, hQ, holds.after_cell⟩

/-- A mutable field: its part is the address of a value of the type `A`. -/
def HoldingCell (R : FieldMeaning) (fs : Term) (j : Nat) (A : Term) : Prop :=
  ∀ s parts, R.real s fs parts → ∃ m B, parts[j]? = some (.cell m) ∧ s.world[m]? = some (.box B) ∧ Join A B

theorem plainFieldType_holds {T A : Term} {n i : Nat} {π : Count} (h : PlainFieldType n T i π A) (ht : Telescope T) : n ≤ i ∧
    ∀ {l cells σ R fs}, At l (markCells cells (T.subst σ)) (.fields R) → R fs →
      (cells[i - n]? ≠ some true ∧ ∃ P, At l (A.subst σ) (.type P) ∧ Holding R fs (i - n) π P) ∨
        (cells[i - n]? = some true ∧ HoldingCell R fs (i - n) (A.subst σ)) := by
  induction h with
  | @here n π A T =>
    refine ⟨Nat.le_refl _, fun {l cells σ R fs} hR hfs => ?_⟩
    rw [Nat.sub_self]
    have plain {cells : List Bool} (hR : At l (pi π (A.subst σ) (markCells cells (T.subst (liftSubst σ)))) (.fields R)) :
        ∃ P, At l (A.subst σ) (.type P) ∧ Holding R fs 0 π P := by
      obtain ⟨P, F, hP, _, _, rfl⟩ := hR.fieldsPi_inv
      exact ⟨P, hP, .here hfs⟩
    match cells with
    | [] => exact .inl ⟨by simp, plain (cells := []) (by rw [mark_nil]; rw [mark_nil] at hR; exact hR)⟩
    | false :: cells => exact .inl ⟨by simp, plain hR⟩
    | true :: cells =>
      refine .inr ⟨rfl, ?_⟩
      obtain ⟨P, R0, _, hT, rfl⟩ := Interp.fieldsCell_inv hR
      rintro s parts ⟨_, _, m, B, _, _, _, hw, j, rfl, _⟩
      exact ⟨m, B, rfl, hw, j⟩
  | @later n i π π' A A' T _ ih =>
    have ht : Telescope T := by
      cases ht with
      | pi ht =>
        have := ht.subst (single hole)
        have e : (T.shift 1).subst (single hole) = T := by simp only [shift, subst_rename]; exact subst_var T
        rwa [e] at this
    obtain ⟨hle, ih⟩ := ih ht
    refine ⟨by omega, fun {l cells σ R fs} hR hfs => ?_⟩
    rw [show i - n = i - (n + 1) + 1 by omega]
    have same (cells : List Bool) (a : Term) : (markCells cells ((T.shift 1).subst (liftSubst σ))).inst a = markCells cells (T.subst σ) := by
      have hs : Telescope (T.shift 1) := by unfold shift; rw [rename_eq_subst]; exact ht.subst _
      rw [mark_inst hs, shift_cons, shift_zero]
    have plain {cells : List Bool} (hR : At l (pi π' (A'.subst σ) (markCells cells ((T.shift 1).subst (liftSubst σ)))) (.fields R)) :
        (cells[i - (n + 1)]? ≠ some true ∧ ∃ P, At l (A.subst σ) (.type P) ∧ Holding R fs (i - (n + 1) + 1) π P) ∨
          (cells[i - (n + 1)]? = some true ∧ HoldingCell R fs (i - (n + 1) + 1) (A.subst σ)) := by
      obtain ⟨P, F, hP, hF, hT, rfl⟩ := hR.fieldsPi_inv
      obtain ⟨a, rest, Ra, rfl, ha, hRa, hrest⟩ := hfs
      have hRa' := hT a Ra ha hRa
      have only : ∀ R, F a R → R = Ra := fun R hR => by cases (hT a R ha hR).unique hRa' trivial; rfl
      rw [same] at hRa'
      rcases ih hRa' hrest with ⟨hc, Q, hQ, holds⟩ | ⟨hc, holds⟩
      · exact .inl ⟨hc, Q, hQ, .later only holds⟩
      · refine .inr ⟨hc, ?_⟩
        rintro s parts ⟨_, _, R, _, more, e, _, hR, rfl, _, hr⟩
        cases e
        cases only R hR
        exact holds s more hr
    match cells with
    | [] => exact .inl ⟨by simp, (plain (cells := []) (by rw [mark_nil]; rw [mark_nil] at hR; exact hR)).elim (·.2) fun h => by simp at h⟩
    | false :: cells => exact plain hR
    | true :: cells =>
      obtain ⟨P, R0, _, hT, rfl⟩ := Interp.fieldsCell_inv hR
      obtain ⟨a, rest, rfl, _, hrest⟩ := hfs
      have hRa := hT a
      rw [same] at hRa
      rcases ih hRa hrest with ⟨hc, Q, hQ, holds⟩ | ⟨hc, holds⟩
      · exact .inl ⟨hc, Q, hQ, holds.after_cell⟩
      · refine .inr ⟨hc, ?_⟩
        rintro s parts ⟨_, _, _, _, more, e, _, _, _, rfl, hr⟩
        cases e
        exact holds s more hr

/-- The first field and the later ones, at each stage. -/
theorem cons_later {π : Count} {P : Meaning} {F : Term → FieldMeaning → Prop} {a rest : Term} {Ra : FieldMeaning} {s : Stage} {parts : List Value}
    (only : ∀ R, F a R → R = Ra) (hs : 0 < s.steps) (later : s.Later fun u => (FieldMeaning.cons π P F).real u (arg π a rest) parts) :
    ∃ v more, parts = v :: more ∧ s.Later (fun u => (π = .erased ∧ v = .hole) ∨ (π ≠ .erased ∧ P.real u a v)) ∧
      s.Later fun u => Ra.real u rest more := by
  obtain ⟨_, _, _, v, more, _, _, _, rfl, _⟩ := later 0 hs
  have both (k : Nat) (hk : k < s.steps) : ((π = .erased ∧ v = .hole) ∨ (π ≠ .erased ∧ P.real (s.upto k) a v)) ∧ Ra.real (s.upto k) rest more := by
    obtain ⟨_, _, R, _, _, e, _, hR, e', hv, hr⟩ := later k hk
    cases e
    cases e'
    cases only R hR
    exact ⟨hv, hr⟩
  exact ⟨v, more, rfl, fun k hk => (both k hk).1, fun k hk => (both k hk).2⟩

/-! ## Declarations -/

/-- What holds for constructor number `c` of the type `d`. -/
structure CtorFacts (d c : Nat) (C : Ctor) : Prop where
  closed : C.ty.Closed
  telescope : Telescope C.ty
  cells : CellsExist C.ty C.cells
  typed : ∃ P, Means C.ty P ∧ P (atom (.ctor d c C.cells)) ∧ ∀ s : Stage, s.Good → P.real s (atom (.ctor d c C.cells)) (.ctor d c C.cells)

/-- The declarations say the truth about which parameters may get wider. -/
def CovariantDecls : Prop := ∀ d D, Decls.data d = some D → D.covariant.any id = true → ∀ C ∈ D.ctors,
  CovariantCtor Decls.data [] D.ty D.covariant C.ty C.cells

/-- What holds for the data type `d`. -/
structure DataFacts (d : Nat) (D : Data) : Prop where
  declared : Decls.data d = some D
  closed : D.ty.Closed
  typed : ∃ P, Means D.ty P ∧ P (atom (.data d))
  ctors : ∀ (c : Nat) (C : Ctor), D.ctors[c]? = some C → CtorFacts d c C
  /-- All declarations say the truth about parameters that may get wider. -/
  wide : CovariantDecls
  safe : D.safe = true → ∀ n ps, IsArgs ps → SafeList n D.exact ps → SafeBelow n (dataType d ps)

theorem frozen_cells {D : Data} (h : D.frozen = true) {c : Nat} {C : Ctor} (hC : D.ctors[c]? = some C) : Frozen C.cells := by
  intro i b hb
  simp only [Data.frozen, List.all_eq_true] at h
  have := h C (List.mem_of_getElem? hC) b (List.mem_of_getElem? hb)
  simpa using this

/-- Every data type of the module is declared, and its declaration is right. -/
def Module.Facts (M : Module) : Prop := ∀ d D, M.data d = some D → DataFacts d D

/-- What a data type means, without knowing that its parameters are a proper list. -/
theorem data_meaning {d : Nat} {ps : Term} {P : Meaning} (h : Means (dataType d ps) P) :
    ∃ qs K, P = .data d qs (fun a => Within K (.term (dataType d qs) a)) ∧ K.None (dataType d qs) := by
  obtain ⟨l, h⟩ := h
  generalize hA : dataType d ps = E at h
  generalize hS : Sense.type P = S at h
  induction h generalizing ps with
  | step s _ ih =>
    subst hA
    cases s with
    | node hf _ => cases hf; exact ih rfl hS
  | data _ _ _ _ closed hJ => cases hA; cases hS; exact ⟨_, _, rfl, (closed.data hJ).1⟩
  | function h => subst hA; cases h
  | fieldsEnd | fieldsPi | fieldsCell => cases hS
  | _ => cases hA

/-- A value of a data type is made by one of the constructors. -/
theorem made_by {d : Nat} {ps : Term} {P : Meaning} (h : Means (dataType d ps) P) {D : Data} (hD : Decls.data d = some D) {v : Term} (hv : P v) :
    ∃ (c : Nat) (C : Ctor), D.ctors[c]? = some C := by
  obtain ⟨qs, K, rfl, none⟩ := data_meaning h
  cases (show Within K (.term (dataType d qs) v) from hv) with
  | leaf hK => exact absurd hK (none _)
  | nil _ j | some _ j => exact absurd j.symm Join.nullable_data
  | function _ j hp | total _ j hp => obtain ⟨_, he⟩ := hp.ending; exact absurd j.symm (ending_not_data he)
  | data _ j _ hD' hC =>
    obtain ⟨rfl, _⟩ := j.data_inv
    rw [hD] at hD'
    cases hD'
    exact ⟨_, _, hC⟩

theorem made_by' {d : Nat} {ps : Term} {P : Meaning} (h : Means (dataType d ps) P) {D : Data} (hD : Decls.data d = some D) {s : Stage} {v : Term}
    {x : Value} (hv : P.real s v x) : ∃ (c : Nat) (C : Ctor), D.ctors[c]? = some C := by
  obtain ⟨_, _, rfl, _⟩ := data_meaning h
  obtain ⟨_, D', c, C, _, _, _, _, hD', hC, _⟩ := hv
  rw [hD] at hD'
  cases hD'
  exact ⟨c, C, hC⟩

end Typekernel
