import Typekernel.Wide

/-!
# Parts run out

A value of a data type is built by finitely many constructors. So a function that calls itself only on parts of its argument always ends
(`parts_end`). The proof follows how the value was built, first for the types that were explained before.
-/

namespace Typekernel

set_option linter.unusedSectionVars false

variable [Decls]

open Term

theorem HoldsData.join {A B : Term} (h : HoldsData A) (j : Join B A) : HoldsData B := by
  cases h with
  | data j' hp => exact .data (j.trans j') hp
  | nullable j' h => exact .nullable (j.trans j') h

theorem HoldsData.not_plain {A : Term} (h : HoldsData A) (plain : Interp.Plain A) : False := by
  cases h with
  | data j _ => exact plain.2.1 _ _ j
  | nullable j _ => exact plain.1 _ _ j

theorem ends_join {a b : Term} (h : Acc FieldOf a) (j : Join a b) : Acc FieldOf b :=
  .intro b fun _ hy => h.inv (hy.join (.refl _) j.symm)

theorem Join.arg_inv {π ρ : Count} {a b as bs : Term} : Join (arg π a as) (arg ρ b bs) → π = ρ ∧ Join a b ∧ Join as bs := by
  rintro ⟨x, h1, h2⟩
  obtain ⟨_, _, rfl, ha, has⟩ := Steps.node_inv rfl h1
  obtain ⟨_, _, e, hb, hbs⟩ := Steps.node_inv rfl h2
  cases e
  exact ⟨rfl, ⟨_, ha, hb⟩, ⟨_, has, hbs⟩⟩

theorem Join.done_arg {π : Count} {a as : Term} : ¬ Join done (arg π a as) := by
  rintro ⟨x, h1, h2⟩
  cases h1.atom_inv
  obtain ⟨_, _, e, _, _⟩ := Steps.node_inv rfl h2
  cases e

theorem append_join {ps : Term} (hp : IsArgs ps) : ∀ {qs fs gs : Term}, IsArgs qs → ps.argCount = qs.argCount → Join (append ps fs) (append qs gs) →
    Join ps qs ∧ Join fs gs := by
  induction hp with
  | done =>
    intro qs fs gs hq count j
    cases hq with
    | done => exact ⟨.refl _, j⟩
    | arg => cases count
  | arg _ ih =>
    intro qs fs gs hq count j
    cases hq with
    | done => cases count
    | arg hq =>
      obtain ⟨rfl, ja, j⟩ := j.arg_inv
      obtain ⟨h1, h2⟩ := ih hq (Nat.succ.inj count) j
      exact ⟨ja.node h1, h2⟩

theorem ctor_join {d c d' c' : Nat} {cells cells' : List Bool} {as as' : Term}
    (j : Join (app (atom (.ctor d c cells)) as) (app (atom (.ctor d' c' cells')) as')) : d = d' ∧ c = c' ∧ Join as as' := by
  obtain ⟨x, h1, h2⟩ := j
  obtain ⟨_, rfl, s1⟩ := h1.ctor_inv
  obtain ⟨_, e, s2⟩ := h2.ctor_inv
  cases e
  exact ⟨rfl, rfl, _, s1, s2⟩

/-- A literal has no fields. -/
theorem ends_lit {a : Term} {l : Lit} (h : Steps a (lit l)) : Acc FieldOf a := by
  refine .intro a fun y hy => ?_
  obtain ⟨d, D, c, C, ps, fs, A, b, _, _, _, _, j, _⟩ := hy
  obtain ⟨x, h1, h2⟩ := j
  obtain ⟨z, h3, h4⟩ := h1.meet h
  cases h4.atom_inv
  obtain ⟨_, e, _⟩ := (h2.trans h3).ctor_inv
  cases e

/-- **Taking parts of a value of a data type ends.** -/
theorem fields_end {l : Nat} {A : Term} {S : Sense} (h : At l A S) :
    match S with
    | .type P => HoldsData A → ∀ a, P a → Acc FieldOf a
    | _ => True := by
  induction h with
  | @step A A' S s _ ih =>
    cases S with
    | type => exact fun h => ih (h.join (Join.one s).symm)
    | _ => trivial
  | base | falsum | sort => exact fun h => (h.not_plain (.atom _)).elim
  | such => exact fun h => (h.not_plain (.such _ _)).elim
  | eq | part | boxOf | effect | resumption => exact fun h => (h.not_plain (.node rfl (by decide) (fun _ _ => rfl) _ _)).elim
  | function he =>
    intro h
    cases h with
    | data j _ => exact absurd j (ending_not_data he)
    | nullable j _ => exact absurd j (ending_not_nullable he)
  | nullable _ ih =>
    intro h a ha
    rcases ha with ha | ha
    · exact ends_lit ha
    · cases h with
      | data j _ => exact absurd j Join.nullable_data
      | nullable j h => exact ih (h.join j.nullable_inv) a ha
  | @data d D ps K J hD hp hn leaves closed hJ ih =>
    intro _ a ha
    have go {g : Claimed} (hw : Within K g) : match g with
        | .term A a => Covered K J (.type A) → HoldsData A → Acc FieldOf a
        | .fields T fs => Covered K J (.fields T) → ∀ T' fs' B b, Join T T' → Join fs fs' → FieldAt T' fs' B b → HoldsData B → Acc FieldOf b
        | .calls _ _ => True := by
      induction hw with
      | leaf hK ha => exact fun _ h => ih _ _ hK h _ ha
      | nil _ _ ha => exact fun _ _ => ends_lit ha
      | some hn j _ iha =>
        intro hc h
        cases h with
        | data j' _ => exact absurd (j.symm.trans j') Join.nullable_data
        | nullable j' h => exact iha (hc.of_nullable closed hn j) (h.join (j.symm.trans j').nullable_inv)
      | @data A e E ps1 c C fs a hnone j hp1 hE hC ha _ ihf =>
        intro hc _
        have count : E.ty.pis = ps1.argCount := by
          cases hc with
          | leaf hK => exact absurd hK (hnone _)
          | data hJ =>
            obtain ⟨_, d', D', qs, j', hq, hD', hn', _⟩ := closed.data hJ
            obtain ⟨rfl, jp⟩ := (j'.symm.trans j).data_inv
            rw [hE] at hD'
            cases hD'
            exact hn'.trans (jp.symm.argCount hp1 hq)
          | nullable _ j' _ => exact absurd (j'.symm.trans j) Join.nullable_data
          | function _ j' hp _ | total _ j' hp _ => obtain ⟨_, he⟩ := hp.ending; exact absurd (j'.symm.trans j) (ending_not_data he)
        refine .intro _ fun y hy => ?_
        obtain ⟨d', D', c', C', ps', fs', A', b, hD', hC', hp', hn', j', hf, hA, jb⟩ := hy
        obtain ⟨rfl, rfl, jas⟩ := ctor_join (ha.symm.trans j')
        rw [hE] at hD'
        cases hD'
        rw [hC] at hC'
        cases hC'
        obtain ⟨jp, jf⟩ := append_join hp1 hp' (count.symm.trans hn') jas
        exact ends_join (ihf (hc.of_data closed hnone j hp1 hE hC) _ _ _ _ (jp.fieldsFor hp1 hp' C) jf hf hA) jb
      | function _ j hU _ | total _ j hU _ =>
        intro _ h
        obtain ⟨_, he⟩ := hU.ending
        cases h with
        | data j' _ => exact absurd (j.symm.trans j') (ending_not_data he)
        | nullable j' _ => exact absurd (j.symm.trans j') (ending_not_nullable he)
      | callsEnd | callsPi => trivial
      | fieldsEnd =>
        intro _ T' fs' B b _ jf hf _
        cases hf <;> exact absurd jf Join.done_arg
      | fieldsCons j ha _ iha ihr =>
        intro hc T' fs' B b jT jf hf hB
        obtain ⟨cA, cU⟩ := hc.of_pi closed j
        cases hf with
        | here j' =>
          obtain ⟨_, jA, _⟩ := (j.symm.trans (jT.trans j')).pi_inv
          obtain ⟨_, ja, _⟩ := jf.arg_inv
          exact ends_join (iha cA (hB.join jA)) ja
        | later j' hf =>
          obtain ⟨_, _, jU⟩ := (j.symm.trans (jT.trans j')).pi_inv
          obtain ⟨_, ja, jr⟩ := jf.arg_inv
          exact ihr (cU _ ha) _ _ _ _ ((jU.inst _).trans (join_inst _ ja)) jr hf hB
        | laterCell j' _ => cases (j.symm.trans (jT.trans j')).bind_inv.1
      | fieldsCell j _ _ ihr =>
        intro hc T' fs' B b jT jf hf hB
        obtain ⟨_, cU⟩ := hc.of_cell closed j
        cases hf with
        | here j' | later j' _ => cases (j.symm.trans (jT.trans j')).bind_inv.1
        | laterCell j' hf =>
          obtain ⟨_, _, jU⟩ := (j.symm.trans (jT.trans j')).bind_inv
          obtain ⟨_, ja, jr⟩ := jf.arg_inv
          exact ihr (cU _) _ _ _ _ ((jU.inst _).trans (join_inst _ ja)) jr hf hB
    exact go ha (.data hJ) (.data (.refl _) hp)
  | _ => trivial

theorem parts_end {A a : Term} {P : Meaning} (hP : Means A P) (hA : HoldsData A) (ha : P a) : Acc PartOf a := by
  obtain ⟨_, hP⟩ := hP
  exact (fields_end hP hA a ha).transGen

/-- Integers that stay at 0 or above run out as well. -/
theorem ints_end (n : Int) : Acc (fun m n : Int => 0 ≤ m ∧ m < n) n := by
  have go : ∀ (k : Nat) (n : Int), n.toNat ≤ k → Acc (fun m n : Int => 0 ≤ m ∧ m < n) n := by
    intro k
    induction k with
    | zero => exact fun n h => .intro n fun m hm => by omega
    | succ k ih => exact fun n h => .intro n fun m hm => ih m (by omega)
  exact go _ n (Nat.le_refl _)

end Typekernel
