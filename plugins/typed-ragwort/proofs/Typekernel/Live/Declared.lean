import Typekernel.Live.NeverWrong

/-!
# Running programs with typed equality: declarations

`works` relies on what declarations promise: constructors make right values, and types that claim to be safe may enter `Any`. This file shows that each
accepted module keeps these promises, and that accepted programs never misuse a value.
-/

namespace Typekernel.Core.Live

set_option linter.unusedSectionVars false

variable [Decls]

open Term Stage
open Typekernel.Interp (IsTele)

/-! ## Constructors -/

/-- `Front U cs n T cells`: `T` takes `n` parameters, which are erased, and then it is `U`. The fields of `U` are marked by `cs`. -/
inductive Front (U : Term) (cs : List Bool) : Nat → Term → List Bool → Prop where
  | here : Front U cs 0 U cs
  | param {n P T cells} : Front U cs n T cells → Front U cs (n + 1) (pi .erased P T) (false :: cells)

theorem Front.peel {U T : Term} {cs cells : List Bool} {n : Nat} (h : Front U cs n T cells) : peel n T = U ∧ cells = List.replicate n false ++ cs := by
  induction h with
  | here => exact ⟨by unfold Typekernel.peel; rfl, rfl⟩
  | param _ ih => exact ⟨ih.1, by rw [ih.2]; rfl⟩

theorem Front.ending {U T : Term} {cs cells : List Bool} {n : Nat} (h : Front U cs n T cells) (hU : ∃ m, U.ending = some (false, m)) :
    ∃ m, T.ending = some (false, m) := by
  induction h with
  | here => exact hU
  | param _ ih => obtain ⟨m, h⟩ := ih; exact ⟨_, ending_pi h⟩

/-- A constructor is total only without mutable fields. -/
theorem fields_mode {G : Nat → Option Data} {M : Module} {d params l k : Nat} {D : Data} {Γ Δ : Ctx} {uses cells : List Bool} {mutable : Bool} {T : Term}
    (h : FieldsOk M G d D params l Γ Δ uses k mutable T cells) : ∃ ε, FunType ε T ∧ (ε = .total → mutable = false ∧ Frozen cells) := by
  have falses {cells : List Bool} (h : Frozen cells) : Frozen (false :: cells) := by
    intro i b hb
    cases i with
    | zero => cases hb; rfl
    | succ i => exact h i b hb
  induction h with
  | @done _ _ _ _ mutable ε he =>
    refine ⟨ε, .ret _ _, fun h => ⟨?_, fun i b h => by simp at h⟩⟩
    cases mutable with
    | false => rfl
    | true => rw [h] at he; cases he
  | proof _ _ _ ih | erased _ _ _ ih | field _ _ _ _ ih | recursive _ _ _ ih =>
    obtain ⟨ε, ih, he⟩ := ih
    exact ⟨ε, .pi ih, fun h => ⟨(he h).1, falses (he h).2⟩⟩
  | cell _ _ _ ih =>
    obtain ⟨ε, ih, he⟩ := ih
    exact ⟨ε, .pi ih, fun h => by cases (he h).1⟩

theorem ctor_front {G : Nat → Option Data} {M : Module} {d l n : Nat} {D : Data} {Γ Δ : Ctx} {uses positive cells : List Bool} {K T : Term}
    (h : CtorOk M G d D l n Γ Δ uses K positive T cells) : ∃ U cs ε, Front U cs K.pis T cells ∧ FunType ε U ∧ (ε = .total → Frozen cs) := by
  induction h with
  | fields hf => obtain ⟨ε, h1, h2⟩ := fields_mode hf; exact ⟨_, _, ε, .here, h1, fun h => (h2 h).2⟩
  | fixed _ _ ih | positive _ _ ih => obtain ⟨U, cs, ε, h1, h2⟩ := ih; exact ⟨U, cs, ε, .param h1, h2⟩

/-- At run time, each parameter is a hole. -/
theorem front_real {U T : Term} {cs cells : List Bool} {n : Nat} (h : Front U cs n T cells) : ∀ {σ : Nat → Term} {R' : CallMeaning} {q : Term → Term} {c : Comp}
    {s : Stage}, Calls (T.subst σ) R' → (∀ ps, Applies ps T → ps.argCount = n → ∀ R2, Calls (U.subst (argsSubst ps σ)) R2 → ∀ t, t ≤ s →
      R2.real t (fun as => q (append ps as)) fun vs => c (List.replicate n .hole ++ vs)) → R'.real s q c := by
  induction h with
  | here => exact fun hR hk => hk Term.done .done rfl _ hR _ (le_refl _)
  | @param n P T cells _ ih =>
    intro σ R' q c s hR hk
    refine Calls.pi_intro_real (A := P.subst σ) hR fun _ _ a _ R2 hR2 t ht v hv => ?_
    obtain ⟨_, rfl⟩ := hv.resolve_right fun h => h.1 rfl
    rw [subst_cons] at hR2
    refine ih hR2 fun ps hps count R3 hR3 u hu => ?_
    exact hk (arg .erased a ps) (.arg hps) (congrArg (· + 1) count) R3 hR3 u (le_trans hu ht)

/-- The parameters of a function type can also be seen as the fields of a value. -/
theorem fields_of_calls {T : Term} (h : Telescope T) : ∀ {l : Nat} {σ : Nat → Term} {R' : CallMeaning}, At l (T.subst σ) (.call R') →
    ∃ R, At l (T.subst σ) (.fields R) := by
  induction h with
  | ret => exact fun _ => ⟨_, .fieldsEnd _ _ _⟩
  | @pi π A T _ ih =>
    intro l σ R' hR
    obtain ⟨P, F, hP, hF, hT, _⟩ := Shown.pi_inv (A := A.subst σ) (T := T.subst (liftSubst σ)) hR
    refine ⟨_, .fieldsPi (F := fun a R => At l ((T.subst (liftSubst σ)).inst a) (.fields R)) hP (fun a ha => ?_) fun _ _ _ h => h⟩
    obtain ⟨R2, hR2⟩ := hF a ha
    have := hT a R2 ha hR2
    rw [subst_cons] at this ⊢
    exact ih this

/-- Something that makes a value of the data type from right fields has the type of the constructor, after its parameters. -/
theorem collect {d n k : Nat} {ε : Mode} {T : Term} (h : EndsIn d n k T) : FunType ε T → ∀ {l : Nat} {σ : Nat → Term} {R : FieldMeaning} {R' : CallMeaning}
    {q : Term → Term} {c : Comp} {s : Stage}, At l (T.subst σ) (.fields R) → Calls (T.subst σ) R' →
    (∀ P, Means (dataType d ((ownParams n k).subst σ)) P → ∀ t, t ≤ s → ∀ fs parts, R fs → t.Later (fun u => R.real u fs parts) → parts.length = T.pis →
      ∀ frames, Accepts t frames (Out ε P (q fs)) → c parts t frames) → R'.real s q c := by
  induction h with
  | @done k ε' =>
    intro hf l σ R R' q c s hR hR' hk
    cases hf
    cases Shown.fieldsEnd_inv (ε := ε) (B := (dataType d (ownParams n k)).subst σ) hR
    have hR' : Calls (ret ε (dataType d ((ownParams n k).subst σ))) R' := hR'
    cases ε with
    | total =>
      obtain ⟨P, hP, rfl⟩ := hR'.retTotal
      exact fun t ht frames hf => hk P hP t ht Term.done [] rfl (fun _ _ => ⟨rfl, rfl⟩) rfl frames hf
    | prog =>
      obtain ⟨P, hP, rfl⟩ := hR'.retProg
      exact fun t ht frames hf => hk P hP t ht Term.done [] rfl (fun _ _ => ⟨rfl, rfl⟩) rfl frames hf
  | @pi k π A T _ ih =>
    intro hf l σ R R' q c s hR hR' hk
    cases hf with | pi hf =>
    obtain ⟨PA, F, hPA, hF, hT, rfl⟩ := Shown.fieldsPi_inv (A := A.subst σ) hR
    refine Calls.pi_intro_real (A := A.subst σ) hR' fun P' hP' a ha R2 hR2 t ht v hv => ?_
    cases hP'.unique ⟨_, hPA⟩
    obtain ⟨Ra, hRa⟩ := hF a ha
    have hT' := hT a Ra ha hRa
    rw [subst_cons] at hT' hR2
    refine ih hf hT' hR2 fun P hP t' ht' fs parts hfs later length frames hf => ?_
    rw [ownParams_shift] at hP
    refine hk P hP t' (le_trans ht' ht) (arg π a fs) (v :: parts) ⟨a, fs, Ra, rfl, ha, hRa, hfs⟩ (fun u hu => ?_) (congrArg (· + 1) length) frames hf
    refine ⟨a, fs, Ra, v, parts, rfl, ha, hRa, rfl, ?_, later u hu⟩
    exact hv.imp id fun hv => ⟨hv.1, (hv.2.mono (Means.good ⟨_, hPA⟩ |>.2.2 a v) ht') u hu⟩

theorem twin_pi {π : Count} {A T : Term} : (∃ m, TwinAt m (.fields (pi π A T) (pi π A T))) →
    Same A A ∧ ∀ P a, Means A P → P a → ∃ m, TwinAt m (.fields (T.inst a) (T.inst a)) := by
  rintro ⟨l, h⟩
  obtain ⟨V, V', j, j', i⟩ := h.look
  cases i with
  | ret => exact absurd j Join.pi_ret
  | cell => cases j.bind_inv.1
  | pi hA hT =>
    obtain ⟨rfl, a, u⟩ := j.pi_inv
    obtain ⟨_, a', u'⟩ := j'.pi_inv
    have hA := hA.join (univ_good _) a.symm a'.symm
    refine ⟨⟨l, hA⟩, fun P x hP hx => ⟨l, ?_⟩⟩
    obtain ⟨Q, hQ, _⟩ := hA.means
    exact (hT Q x x (hQ.join (univ_good _) a) ((hP.mem ⟨l, hQ⟩ x).mp hx)).joinFields (u.symm.inst x) (u'.symm.inst x)

theorem twin_cell {A T : Term} : (∃ m, TwinAt m (.fields (bind .cell A T) (bind .cell A T))) →
    Same A A ∧ ∀ a, ∃ m, TwinAt m (.fields (T.inst a) (T.inst a)) := by
  rintro ⟨l, h⟩
  obtain ⟨V, V', j, j', i⟩ := h.look
  cases i with
  | ret => exact absurd j Join.bind_ret
  | pi => cases j.bind_inv.1
  | cell hA hT =>
    obtain ⟨_, a, u⟩ := j.bind_inv
    obtain ⟨_, a', u'⟩ := j'.bind_inv
    exact ⟨⟨l, hA.join (univ_good _) a.symm a'.symm⟩, fun x => ⟨l, (hT x x).joinFields (u.symm.inst x) (u'.symm.inst x)⟩⟩

/-- A constructor puts the mutable fields into the heap. After that, the parts are right for the types with addresses. -/
theorem fill_cells {T : Term} (h : Telescope T) : ∀ {cells : List Bool} {σ : Nat → Term} {l l' : Nat} {R Ru : FieldMeaning} {t : Stage}
    {heap : List Value} {fs : Term} {parts : List Value}, CellsExist T cells → t.Genuine → t.Fine heap → 0 < t.steps → At l (markCells cells (T.subst σ)) (.fields R) →
    At l' (T.subst σ) (.fields Ru) → Ru fs → t.Later (fun u => Ru.real u fs parts) → parts.length = cells.length →
    (∃ m, TwinAt m (.fields (markCells cells (T.subst σ)) (markCells cells (T.subst σ)))) →
    ∃ t', t' ≤ t ∧ t'.steps = t.steps ∧ t'.Fine (State.allocate heap parts cells).2 ∧
      ∃ fs', R fs' ∧ t'.Later fun u => R.real u fs' (State.allocate heap parts cells).1 := by
  induction h with
  | ret ε D r =>
    intro cells σ l l' R Ru t heap fs parts _ _ hh hs hR hRu _ later length _
    have hR : At l (markCells cells (node (.ret ε) (D.subst σ) (r.subst σ))) (.fields R) := hR
    have hRu : At l' (node (.ret ε) (D.subst σ) (r.subst σ)) (.fields Ru) := hRu
    rw [mark_ret] at hR
    cases hR.fieldsEnd_inv
    cases hRu.fieldsEnd_inv
    obtain ⟨_, rfl⟩ := later 0 hs
    refine ⟨t, le_refl t, rfl, ?_, done, rfl, fun _ _ => ⟨rfl, ?_⟩⟩ <;> cases cells <;> first | exact hh | rfl | cases length
  | @pi π A T ht ih =>
    intro cells σ l l' R Ru t heap fs parts hc hg hh hs hR hRu hfs later length twin
    obtain ⟨Pu, Fu, hPu, _, hTu, rfl⟩ := Shown.fieldsPi_inv (π := π) (A := A.subst σ) (T := T.subst (liftSubst σ)) hRu
    obtain ⟨a, rest, Ra, rfl, ha, hRa, hrest⟩ := hfs
    have hRa' := hTu a Ra ha hRa
    obtain ⟨v, more, rfl, hv, hmore⟩ := cons_later (fun R hR => by cases (hTu a R ha hR).unique hRa' trivial; rfl) hs later
    rw [subst_cons] at hRa'
    match cells with
    | [] => cases length
    | false :: cells =>
      have hc : CellsExist T cells := by cases hc with | plain hc => exact hc
      obtain ⟨P, F, hP, hF, hT, rfl⟩ := Shown.fieldsPi_inv (π := π) (A := A.subst σ) hR
      cases Means.unique ⟨l, hP⟩ ⟨l', hPu⟩
      obtain ⟨Rm, hRm⟩ := hF a ha
      have hRm' := hT a Rm ha hRm
      rw [mark_inst ht] at hRm'
      obtain ⟨t', hle, steps, hh', fs', hfs', later'⟩ := ih hc hg hh hs hRm' hRa' hrest hmore (Nat.succ.inj length)
        (by have := (twin_pi (A := A.subst σ) twin).2 _ a ⟨l, hP⟩ ha; rwa [mark_inst ht] at this)
      refine ⟨t', hle, steps, hh', arg π a fs', ⟨a, fs', Rm, rfl, ha, hRm, hfs'⟩, fun u hu => ?_⟩
      refine ⟨a, fs', Rm, v, _, rfl, ha, hRm, rfl, ?_, later' u hu⟩
      have hu' : u < t.steps := by rw [← steps]; exact hu
      exact (hv u hu').imp id fun hv => ⟨hv.1, (Means.good ⟨l, hP⟩).2.2 a v _ _ hv.2 (upto_mono hle (Nat.le_of_lt hu))⟩
    | true :: cells =>
      cases hc with
      | cell hc =>
      obtain ⟨P, Rm, hP, hT, rfl⟩ := Shown.fieldsCell_inv (A := A.subst σ) hR
      cases Means.unique ⟨l, hP⟩ ⟨l', hPu⟩
      have hRm' := hT a
      rw [mark_inst ht] at hRm'
      have content : Slot.MayHold (.box (A.subst σ)) t v :=
        .inr ⟨_, a, ⟨l, hP⟩, ha, fun k hk => ((hv k hk).resolve_left fun h => by cases h.1).2⟩
      have hle := t.grow_le (.box (A.subst σ))
      have new := hg.new hh (.box (A.subst σ))
      obtain ⟨t', hle', steps, hh', fs', hfs', later'⟩ := ih hc (hg.mono hle) (hg.add hh content) hs hRm' hRa' hrest
        (hmore.mono ((At.respects hRa').2.2 rest more) hle) (Nat.succ.inj length)
        (by have := (twin_cell (A := A.subst σ) twin).2 a; rwa [mark_inst ht] at this)
      refine ⟨t', le_trans hle' hle, steps, hh', arg .many (address heap.length) fs', ⟨_, fs', rfl, ⟨_, .refl _⟩, hfs'⟩, fun u hu => ?_⟩
      exact ⟨_, fs', heap.length, _, _, rfl, .refl _, lookup hle' new, (twin_cell (A := A.subst σ) twin).1, rfl, later' u hu⟩

/-- **A constructor makes values of its data type.** -/
theorem ctor_real {M : Module} {G : Nat → Option Data} {l : Nat} {d c : Nat} {D : Data} {C : Ctor} (facts : DataFacts d D) (hC : D.ctors[c]? = some C)
    (h : CtorOk M G d D l 0 [] [] [] D.ty D.positive C.ty C.cells) {P : Meaning} (hP : Means C.ty P) {s : Stage} (hg : s.Genuine) :
    P.real s (atom (.ctor d c C.cells)) (.ctor d c C.cells) := by
  have cf := facts.ctors c C hC
  obtain ⟨U, cs, ε, front, mode, total⟩ := ctor_front h
  obtain ⟨hU, hcells⟩ := front.peel
  have ends := cf.ends
  rw [hU] at ends
  obtain ⟨m, hb⟩ := front.ending mode.ending
  have arity : m = C.cells.length := by
    have : ∀ {T : Term} {b : Bool} {m : Nat}, Telescope T → T.ending = some (b, m) → m = T.pis := by
      intro T b m ht
      induction ht generalizing m with
      | ret => intro h; cases h; rfl
      | pi _ ih => intro h; obtain ⟨_, k, h', e⟩ := ending_pi_inv h; cases e; exact congrArg (· + 1) (ih h')
    rw [cf.length]; exact this cf.telescope hb
  obtain ⟨_, R', _, hR', rfl⟩ := hP.function_inv hb
  refine ⟨⟨_, _, .refl _, rfl, rfl⟩, by rw [arity]; rfl, ?_⟩
  rw [← cf.closed.subst_eq var] at hR'
  refine front_real front hR' fun ps happ count R2 hR2 t ht => ?_
  obtain ⟨l2, hR2⟩ := hR2
  obtain ⟨Ru, hRu⟩ := fields_of_calls ends.telescope hR2
  refine collect ends mode hRu ⟨l2, hR2⟩ fun Q hQ u hu fs parts hfs later length frames hf c' heap checked hh => ?_
  have hps := happ.isArgs
  have own := ownParams_apply happ var
  rw [count] at own
  rw [own] at hQ
  obtain ⟨l3, hQ⟩ := hQ
  obtain ⟨_, _, twin, _⟩ := hQ.data_inv hps
  obtain ⟨D', R, hD', _, hR, member, reals⟩ := data_parts hps hQ
  rw [facts.declared] at hD'
  cases hD'
  have fieldTwin := same_fields facts.declared hps hps twin hC
  have hR := hR c C hC
  have drop : C.cells.drop ps.argCount = cs := by rw [hcells, count, List.drop_left' (by simp)]
  have form : C.fieldsFor ps = markCells cs (U.subst (argsSubst ps var)) := by rw [fieldsFor_mark cf.telescope, count, hU, ← count, drop]
  rw [form] at hR fieldTwin
  have exist : CellsExist U cs := by
    have := cf.cells.peel ps.argCount
    rwa [drop, count, hU] at this
  have hg := hg.mono (le_trans hu ht)
  rcases Nat.eq_zero_or_pos u.steps with hs | hs
  · rw [hs]; trivial
  have sizes : cs.length = U.pis := by
    have h1 := cf.length
    have h2 := happ.pis
    rw [count, hU] at h2
    rw [hcells, h2] at h1
    simpa using h1
  have length : parts.length = cs.length := length.trans sizes.symm
  have size : (List.replicate D.ty.pis Value.hole ++ parts).length = C.cells.length := by rw [hcells]; simp [length]
  have call : State.call ⟨c', frames, heap⟩ checked (.ctor d c C.cells) (List.replicate D.ty.pis .hole ++ parts) =
      .next ⟨.value (.data d c (List.replicate D.ty.pis .hole ++ (State.allocate heap parts cs).1)), frames, (State.allocate heap parts cs).2⟩ := by
    simp only [State.call, size, ite_true]
    rw [hcells, allocate_params]
  show OutSafe u.steps (State.call ⟨c', frames, heap⟩ checked (.ctor d c C.cells) (List.replicate D.ty.pis .hole ++ parts))
  rw [call]
  cases ε with
  | total =>
    have frozen := total rfl
    rw [mark_frozen (ends.telescope.subst _) frozen] at hR
    have same := (hR.mono (Nat.le_max_left l3 l2)).unique (hRu.mono (Nat.le_max_right l3 l2)) trivial
    injection same with same
    rw [allocate_frozen heap _ _ length frozen]
    refine outSafe_next.mpr (hf.value hh fun k hk => (reals _ (hg.mono (upto_le (Nat.le_of_lt hk))) _ _).mpr
      ⟨c, C, _, ps, fs, parts, hC, .refl _, hps, rfl, rfl, by rw [same]; exact hfs, by rw [count], ?_⟩)
    rw [same]
    exact later.mono ((At.respects hRu).2.2 fs parts) (upto_le (Nat.le_of_lt hk))
  | prog =>
    obtain ⟨t', hle, steps, hh', fs', hfs', later'⟩ := fill_cells ends.telescope exist hg hh hs hR hRu hfs later length ⟨_, fieldTwin⟩
    have hg' := hg.mono hle
    have := (hf.mono hle).value hh' fun k hk => (⟨_, (member _).mpr ⟨c, C, _, ps, fs', hC, .refl _, hps, rfl, rfl, hfs'⟩,
      (reals _ (hg'.mono (upto_le (Nat.le_of_lt hk))) _ _).mpr ⟨c, C, _, ps, fs', _, hC, .refl _, hps, rfl, rfl, hfs',
        by rw [count], later'.mono ((At.respects hR).2.2 fs' _) (upto_le (Nat.le_of_lt hk))⟩⟩ : Q.Prog _ _)
    rw [steps] at this
    exact outSafe_next.mpr this

/-! ## Types that claim to be safe -/

section
variable {N : Module}

/-- What a declaration that claims to be safe says about the types in it, for less than `n` steps. `types` is what is known about the data
types of the module, for as many steps. -/
theorem safe_nested {n g m : Nat} (types : ∀ e E, N.data e = some E → E.safe = true → ∀ ps, IsArgs ps → SafeList n E.exact ps → SafeBelow n (dataType e ps))
    (hs : ∀ j, Ok (N.before g) j → Promise j) {D : Data} (safe : D.safe = true) {uses : List Bool} {Γ Δ : Ctx} {nested : Nested}
    (h : Recursive (N.before g) (N.group g) D m uses Γ Δ nested) : ∀ {σ : Nat → Term}, Fills Δ σ → SafeVars n Δ σ →
    (∀ i, uses[i]? = some true → SafeBelow n (σ i)) →
    match nested with
    | .type A => SafeBelow n (A.subst σ)
    | .args _ _ exact ps => IsArgs ps ∧ SafeList n exact (ps.subst σ)
    | _ => True := by
  induction h with
  | plain _ _ hA => exact fun f g _ => hs _ (hA safe) n _ f g
  | var hu => exact fun _ _ u => u _ hu
  | nullable _ ih => exact fun f g u => (ih f g u).nullable
  | program open_ | function open_ => rw [safe] at open_; cases open_
  | boxOf hA => exact fun f _ _ => (SafeBelow.box n).join (((hA safe).join f).node (.refl _))
  | group hE hsafe _ ih => exact fun f g u => types _ _ (group_data hE).2 (hsafe safe) _ ((ih f g u).1.subst _) (ih f g u).2
  | data hE hsafe _ ih => exact fun f g u => types _ _ (before_data hE).2 (hsafe safe) _ ((ih f g u).1.subst _) (ih f g u).2
  | gives | takes | takesPlain | returns | needs => exact fun _ _ _ => trivial
  | done => exact fun _ _ _ => ⟨.done, trivial⟩
  | fixed _ _ hp _ ih =>
    exact fun f g u => ⟨.arg (ih f g u).1, rfl, hs _ (hp safe).1 n _ f g, fun h => ((hp safe).2 h).join f, (ih f g u).2⟩
  | nested _ _ he _ ihp ih => exact fun f g u => ⟨.arg (ih f g u).1, rfl, ihp f g u, fun h => (he safe h).join f, (ih f g u).2⟩

/-- Untyped code may have each field of a type that claims to be safe. -/
theorem safe_fields {n g m params : Nat}
    (types : ∀ e E, N.data e = some E → E.safe = true → ∀ ps, IsArgs ps → SafeList n E.exact ps → SafeBelow n (dataType e ps))
    (hs : ∀ j, Ok (N.before g) j → Promise j) {D : Data} (safe : D.safe = true) {uses : List Bool} {Γ Δ : Ctx} {k : Nat} {mutable : Bool}
    {T : Term} {cells : List Bool} (h : FieldsOk (N.before g) (N.group g) d D params m Γ Δ uses k mutable T cells) :
    ∀ {σ : Nat → Term}, Fills Δ σ → SafeVars n Δ σ → (∀ i, uses[i]? = some true → SafeBelow n (σ i)) →
    ∀ {l : Nat} {R : FieldMeaning}, At l (markCells cells (T.subst σ)) (.fields R) → ∀ {u : Stage}, u.Genuine → u.steps < n → ∀ {fs parts},
    R.real u fs parts → ∀ x ∈ parts, PartOpen u x := by
  -- The step from one field to the later ones.
  have next {Δ : Ctx} {uses cells : List Bool} {σ : Nat → Term} {π : Count} {A T : Term} {e' : Entry} (ht : Telescope T)
      (fΔ : Fills Δ σ) (hΔ : SafeVars n Δ σ) (hu : ∀ i, uses[i]? = some true → SafeBelow n (σ i)) (he' : e'.val = none)
      (hsafe : e'.safe = false) (hA : π ≠ .erased → SafeBelow n (A.subst σ))
      (ih : ∀ {σ : Nat → Term}, Fills (e' :: Δ) σ → SafeVars n (e' :: Δ) σ →
        (∀ i, (false :: uses)[i]? = some true → SafeBelow n (σ i)) →
        ∀ {l : Nat} {R : FieldMeaning}, At l (markCells cells (T.subst σ)) (.fields R) → ∀ {u : Stage}, u.Genuine → u.steps < n → ∀ {fs parts},
        R.real u fs parts → ∀ x ∈ parts, PartOpen u x)
      {l : Nat} {R : FieldMeaning} (hR : At l (markCells (false :: cells) ((pi π A T).subst σ)) (.fields R)) {u : Stage} (hg : u.Genuine)
      (hn : u.steps < n) {fs : Term} {parts : List Value} (hr : R.real u fs parts) : ∀ x ∈ parts, PartOpen u x := by
    obtain ⟨P, F, hP, _, hT, rfl⟩ := Shown.fieldsPi_inv (A := A.subst σ) hR
    obtain ⟨a, rest, R', v, more, _, ha, hF, rfl, hv, hmore⟩ := hr
    have hR' := hT a R' ha hF
    rw [mark_inst ht] at hR'
    intro x hx
    cases hx with
    | head =>
      rcases hv with ⟨_, rfl⟩ | ⟨hπ, hv⟩
      · exact .inl rfl
      · exact .inr (.inr ⟨a, (hA hπ).enters P ⟨l, hP⟩ u a v hg hn ha hv⟩)
    | tail _ hx =>
      refine ih (fills_next fΔ a fun _ h => by rw [he'] at h; cases h) (hΔ.next fun h => by rw [hsafe] at h; cases h) (fun i h => ?_) hR' hg hn hmore x hx
      cases i with
      | zero => cases h
      | succ i => exact hu i h
  induction h with
  | done =>
    intro σ _ _ _ l R hR u _ _ fs parts hr
    rw [mark_nil] at hR
    rw [Shown.fieldsEnd_inv hR] at hr
    rw [hr.2]
    exact fun _ h => by cases h
  | proof _ _ hT ih | erased _ _ hT ih =>
    exact fun fΔ hΔ hu => next hT.telescope fΔ hΔ hu rfl rfl (fun h => absurd rfl h) ih
  | field _ _ hA hT ih =>
    exact fun fΔ hΔ hu => next hT.telescope fΔ hΔ hu rfl rfl (fun _ => hs _ (hA safe) n _ fΔ hΔ) ih
  | recursive _ hA hT ih =>
    exact fun fΔ hΔ hu => next hT.telescope fΔ hΔ hu rfl rfl (fun _ => safe_nested types hs safe hA fΔ hΔ hu) ih
  | @cell Γ Δ uses fields mutable A cells T _ hA hT ih =>
    intro σ fΔ hΔ hu l R hR u hg hn fs parts hr
    obtain ⟨P, R', _, hR', rfl⟩ := Shown.fieldsCell_inv (A := A.subst σ) hR
    obtain ⟨a, rest, m, B, more, _, _, hw, j, rfl, hmore⟩ := hr
    have hR' := hR' a
    rw [mark_inst hT.telescope] at hR'
    intro x hx
    cases hx with
    | head => exact .inr (.inl ⟨m, B, rfl, hw, (j.join ((hA safe).join fΔ) (.refl _)).of_base⟩)
    | tail _ hx =>
      refine ih (fills_next fΔ a fun _ h => by cases h) (hΔ.next fun h => by cases h) (fun i h => ?_) hR' hg hn hmore x hx
      cases i with
      | zero => cases h
      | succ i => exact hu i h

theorem drop_flag (flags : List Bool) (n : Nat) : (flags.drop n).headD false = flags.getD n false := by
  simp [List.headD_eq_head?_getD, List.getD]

theorem safe_ctor {n g m params : Nat}
    (types : ∀ e E, N.data e = some E → E.safe = true → ∀ ps, IsArgs ps → SafeList n E.exact ps → SafeBelow n (dataType e ps))
    (hs : ∀ j, Ok (N.before g) j → Promise j) {D : Data} (safe : D.safe = true) {uses positive : List Bool} {Γ Δ : Ctx} {K T : Term} {cells : List Bool}
    (h : CtorOk (N.before g) (N.group g) d D m params Γ Δ uses K positive T cells) :
    ∀ {σ : Nat → Term} {ps : Term}, IsArgs ps → K.pis = ps.argCount → SafeList n (D.exact.drop params) ps →
    Fills Δ σ → SafeVars n Δ σ → (∀ i, uses[i]? = some true → SafeBelow n (σ i)) →
    ∀ {l : Nat} {R : FieldMeaning}, At l (markCells (cells.drop ps.argCount) ((peel ps.argCount T).subst (argsSubst ps σ))) (.fields R) →
    ∀ {u : Stage}, u.Genuine → u.steps < n → ∀ {fs parts}, R.real u fs parts → ∀ x ∈ parts, PartOpen u x := by
  induction h with
  | fields hf =>
    intro σ ps hps count _ fΔ hΔ hu l R hR
    cases hps with
    | arg => cases count
    | done => exact safe_fields types hs safe hf fΔ hΔ hu hR
  | @fixed params _ _ _ _ _ _ _ _ _ _ ih =>
    intro σ ps hps count list fΔ hΔ hu l R hR
    cases hps with
    | done => cases count
    | @arg π a rest hrest =>
      obtain ⟨_, safeA, exactA, list⟩ := list
      rw [drop_flag] at exactA
      rw [List.tail_drop] at list
      refine ih hrest (Nat.succ.inj count) list (fills_next fΔ a fun v h => ?_) (hΔ.next fun _ => safeA) (fun i h => ?_) hR
      · unfold Entry.param at h
        split at h <;> rename_i he
        · cases h; exact exactA he
        · cases h
      · cases i with
        | zero => cases h
        | succ i => exact hu i h
  | @positive params _ _ _ _ _ _ _ _ _ _ ih =>
    intro σ ps hps count list fΔ hΔ hu l R hR
    cases hps with
    | done => cases count
    | @arg π a rest hrest =>
      obtain ⟨_, safeA, exactA, list⟩ := list
      rw [drop_flag] at exactA
      rw [List.tail_drop] at list
      refine ih hrest (Nat.succ.inj count) list (fills_next fΔ a fun v h => ?_) (hΔ.next fun h => by cases h) (fun i h => ?_) hR
      · unfold Entry.hiddenParam at h
        simp only at h
        split at h <;> rename_i he
        · cases h; exact exactA he
        · cases h
      · cases i with
        | zero => exact safeA
        | succ i => exact hu i h

/-- The arguments of a value in an `Any` get wider if they are all replaced by `Any`. -/
theorem similar_any {n : Nat} {ps : Term} (hp : IsArgs ps) : ∀ {K : Term} {covariant exact : List Bool} {qs : Term}, SafeList n exact ps →
    K.pis = ps.argCount → anyArgs K covariant exact = some qs →
    IsArgs qs ∧ Similar n (.args covariant ps qs) ∧ (covariant.any id = false → Join ps qs) := by
  induction hp with
  | done =>
    intro K covariant exact qs _ count h
    unfold anyArgs at h
    split at h
    · cases count
    · cases h; exact ⟨.done, .argsDone, fun _ => .refl _⟩
    · cases h
  | @arg π a rest hrest ih =>
    intro K covariant exact qs list count h
    unfold anyArgs at h
    split at h
    · split at h
      · rename_i flags
        obtain ⟨qs, hq, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨rfl, safe, isAny, list⟩ := list
        obtain ⟨h1, h2, h3⟩ := ih list (Nat.succ.inj count) hq
        refine ⟨.arg h1, ?_, fun none => ?_⟩
        · by_cases wide : covariant.headD false = true
          · refine .argsWide wide (.known fun P Q hP hQ x hx => ?_) h2
            rw [Means.base_inv (b := .any) hQ]
            exact ⟨safe.canon P hP x hx, fun s v hg hs hv => safe.enters P hP s x v hg hs hx hv⟩
          · exact .argsSame (isAny (((Bool.or_eq_true _ _).mp flags).resolve_left wide)) h2
        · have : covariant.headD false = false ∧ covariant.tail.any id = false := by
            cases covariant with
            | nil => exact ⟨rfl, rfl⟩
            | cons => simpa using none
          exact (isAny (((Bool.or_eq_true _ _).mp flags).resolve_left (by rw [this.1]; decide))).node (h3 this.2)
      · cases h
    · cases count
    · cases h

/-- A value of a data type may enter `Any` if untyped code may have its parts. -/
theorem data_any {d : Nat} {ps a : Term} {P : Meaning} {s : Stage} {v : Value} (hps : IsArgs ps)
    (hP : Means (dataType d ps) P) (hs : s.Genuine) (hv : P.real s a v) (keeps : s.Keeps v) (opens : Opens s v) : AnyReal s a v := by
  obtain ⟨l, hP⟩ := hP
  obtain ⟨D', R, hD', _, _, _, reals⟩ := data_parts hps hP
  obtain ⟨c, C, _, rs, fs, parts, hC, h, _, _, rfl, _, rfl, later⟩ := (reals s hs _ _).mp hv
  refine anyReal_iff.mpr ⟨⟨_, _, h, rfl, rfl⟩, keeps, opens, fun t _ vs _ frames hf c heap hh => ?_⟩
  obtain ⟨message, hm⟩ := wrong_count ⟨c, frames, heap⟩ (v := .data d _ _) (vs := vs) (by simp [Value.arity])
  rw [hm]
  exact hf.fail hh c message

/-- **A type that claims to be safe is safe.** What untyped code reads from a value takes a step, so a type that contains itself is no problem. -/
theorem safe_data (hN : Core.Sound N) (wide : CovariantDecls) (hs : ∀ e E, N.data e = some E → ∀ j, Ok (N.before E.group) j → Promise j) (n : Nat) :
    ∀ e E, N.data e = some E → E.safe = true → ∀ ps, IsArgs ps → SafeList n E.exact ps → SafeBelow n (dataType e ps) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro e E hE safe ps hps list
    have declared := hN.declared e E hE
    refine ⟨fun P ⟨l, hP⟩ a ha => ?_, fun P hP s a v hg hs' ha hv => ?_, .none fun T' h => by obtain ⟨_, rfl, _⟩ := data_steps h; rfl,
      .none fun T' h => by obtain ⟨_, rfl, _⟩ := data_steps h; rfl⟩
    · obtain ⟨_, _, _, _, _, mem, _⟩ := data_parts hps hP
      obtain ⟨c, C, _, _, _, _, h, _⟩ := (mem a).mp ha
      exact ⟨_, _, h, rfl⟩
    have keeps : s.Keeps v := by
      rintro d c parts rfl t ht
      refine (hg.mono ht).claim.mpr fun E' qs hE' hq m Q hQ => ?_
      have real := (Means.good hP).2.2 _ _ _ _ hv ht
      have same : d = e := by
        obtain ⟨l, hP⟩ := hP
        obtain ⟨_, _, _, _, _, _, reals⟩ := data_parts hps hP
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := (reals s hg _ _).mp hv
        cases h
        rfl
      subst same
      rw [declared] at hE'
      cases hE'
      obtain ⟨l, hP'⟩ := hP
      obtain ⟨_, _, hD', count, _⟩ := data_parts hps hP'
      rw [declared] at hD'
      cases hD'
      have steps := Nat.lt_of_le_of_lt ht.steps hs'
      obtain ⟨hqs, sim, equal⟩ := similar_any hps (list.mono hps steps) count hq
      have wider : Widens (t.steps + 1) (dataType d ps) (dataType d qs) := by
        by_cases some : E.covariant.any id = true
        · exact similar_widens wide (.data (.refl _) (.refl _) declared some hps hqs sim)
        · exact .same ((Join.refl _).node (equal (by simpa using some)))
      have real := (wider P Q ⟨l, hP'⟩ ⟨m, hQ⟩ a ha).2 t _ (hg.mono ht) (Nat.lt_succ_self _) real
      obtain ⟨_, R, hD', _, hR, _, reals⟩ := data_parts hqs hQ
      rw [declared] at hD'
      cases hD'
      obtain ⟨c', C, _, _, fs, parts', hC, _, _, _, _, hr, h, later⟩ := (reals t (hg.mono ht) _ _).mp real
      cases h
      exact ⟨_, C, _, fs, parts', hC, hR _ C hC, hr, rfl, later⟩
    refine data_any hps hP hg hv keeps ⟨fun _ h => ?_, fun _ h => ?_, fun d c parts h k hk x hx => ?_⟩
    all_goals
      obtain ⟨l, hP⟩ := hP
      obtain ⟨E', R, hE', count, hR, _, reals⟩ := data_parts hps hP
      rw [declared] at hE'
      cases hE'
      obtain ⟨c', C, _, _, fs, inner, hC, _, _, _, _, _, rfl, later⟩ := (reals s hg _ _).mp hv
      cases h
    rcases List.mem_append.mp hx with hx | hx
    · exact .inl (List.eq_of_mem_replicate hx)
    obtain ⟨_, _, m, _, ctors⟩ := hN.good e E hE
    have hctor := (ctors C (List.mem_of_getElem? hC)).2
    have hR := hR _ C hC
    rw [fieldsFor_mark hctor.telescope] at hR
    exact safe_ctor (ih s.steps hs') (hs e E hE) safe hctor hps count (list.mono hps (Nat.le_of_lt hs')) (fun _ _ _ h => by cases h)
      (fun _ _ h => by cases h) (fun _ h => by simp at h) hR (hg.mono (upto_le (Nat.le_of_lt hk))) hk (later k hk) x hx

end

/-! ## Modules -/

omit [Decls] in
/-- In a program, the declared types are those of its module. -/
theorem _root_.Typekernel.Core.Accepted.wide {M : Module} (hM : Accepted M) : @CovariantDecls ⟨M.data⟩ := by
  let _ : Decls := ⟨M.data⟩
  exact fun d D hD wide C hC => ((hM d D hD).2.1 wide C hC).mono fun _ _ h => (before_data h).2

/-- **Accepted declarations keep their promises.** -/
theorem ready_of_accepted {M : Module} (hM : Accepted M) (all : ∀ d D, M.data d = some D → Decls.data d = some D) (wide : CovariantDecls) : Ready M := by
  have groups : ∀ g, Ready (M.before g) := by
    intro g
    induction g using Nat.strongRecOn with
    | _ g ih =>
      have all' : ∀ d D, (M.before g).data d = some D → Decls.data d = some D := fun d D h => all d D (before_data h).2
      have facts := facts_of_accepted (hM.before g) all'
      have hN : Core.Sound (M.before g) := by
        refine ⟨all', hM.before g, fun e E hE => ?_⟩
        obtain ⟨he, hE⟩ := before_data hE
        rw [M.before_before (Nat.le_of_lt he)]
        exact fun j h => sound (facts_of_accepted (hM.before _) fun d D h => all d D (before_data h).2) h
      refine ⟨facts, wide, fun d D hD safe n ps hps list => safe_data hN wide (fun e E hE j h => ?_) n d D hD safe ps hps list, fun d D hD c C hC P hP s hg => ?_⟩
      · obtain ⟨he, hE⟩ := before_data hE
        rw [M.before_before (Nat.le_of_lt he)] at h
        exact fitting (ih E.group he) h
      · obtain ⟨_, _, l, _, ctors⟩ := (hM.before g) d D hD
        exact ctor_real (facts d D hD) hC (ctors C (List.mem_of_getElem? hC)).2 hP hg
  -- Each type is in some group, and the module up to that group is ready.
  have facts := facts_of_accepted hM all
  have inside {d : Nat} {D : Data} (hD : M.data d = some D) : (M.before (D.group + 1)).data d = some D := by simp [Module.before, hD]
  exact ⟨facts, wide, fun d D hD => (groups _).safe d D (inside hD), fun d D hD => (groups _).ctor d D (inside hD)⟩

omit [Decls] in
/-- **Accepted programs never misuse a value**, with typed equality too. A program never uses a value against its type, and never reads anything
erased. -/
theorem never_wrong {M : Module} (hM : Accepted M) {t A : Term} {ε : Mode} {U : Uses} (h : Ok M (.term .runtime [] t A ε U)) (n : Nat) : t.run n ≠ .wrong := by
  let _ : Decls := ⟨M.data⟩
  have ready := ready_of_accepted hM (fun _ _ h => h) hM.wide
  let s := start (n + 1)
  have env : Env s [] var [] U := fun i hi => absurd (scoped_of_ok h i (Nat.zero_le i)) hi
  obtain ⟨P, hP⟩ := typed ready.facts h (.nil var)
  exact works ready h rfl s (start_good _) var [] (.nil _) env P hP s (le_refl s) [] [] (start_fine _) (accepts_nil s _) n (Nat.lt_succ_self n)

end Typekernel.Core.Live
