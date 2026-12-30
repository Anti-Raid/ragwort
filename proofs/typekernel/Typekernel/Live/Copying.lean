import Typekernel.Live.Running

/-!
# Running programs with typed equality: copies of structs

`table-copy` gives a struct whose mutable fields have cells of their own, with values of the same types. This is `Copying.lean` again.
-/

namespace Typekernel.Core.Live

set_option linter.unusedSectionVars false

variable [Decls]

open Term Stage
open Typekernel.Interp (IsTele)


/-- `Copied W parts parts'`: the same parts, but with other cells for the mutable ones. In the world `W`, they have the same types. -/
inductive Copied (W : World) : List Value → List Value → Prop where
  | done : Copied W [] []
  | same {x xs ys} : (∀ n, x ≠ .cell n) → Copied W xs ys → Copied W (x :: xs) (x :: ys)
  | cell {n m A xs ys} : W[n]? = some (.box A) → W[m]? = some (.box A) → Copied W xs ys → Copied W (.cell n :: xs) (.cell m :: ys)

theorem Copied.member {W : World} {xs ys : List Value} (h : Copied W xs ys) : ∀ y ∈ ys, y ∈ xs ∧ (∀ n, y ≠ .cell n) ∨
    ∃ n m A, y = .cell m ∧ .cell n ∈ xs ∧ W[n]? = some (.box A) ∧ W[m]? = some (.box A) := by
  induction h with
  | done => intro y hy; cases hy
  | same hx _ ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact .inl ⟨List.mem_cons_self .., hx⟩
    · rcases ih y hy with ⟨h, h'⟩ | ⟨n, m, A, h, h', rest⟩
      · exact .inl ⟨List.mem_cons_of_mem _ h, h'⟩
      · exact .inr ⟨n, m, A, h, List.mem_cons_of_mem _ h', rest⟩
  | cell hn hm _ ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact .inr ⟨_, _, _, rfl, List.mem_cons_self .., hn, hm⟩
    · rcases ih y hy with ⟨h, h'⟩ | ⟨n, m, A, h, h', rest⟩
      · exact .inl ⟨List.mem_cons_of_mem _ h, h'⟩
      · exact .inr ⟨n, m, A, h, List.mem_cons_of_mem _ h', rest⟩

/-- Parameters are holes, which stay. -/
theorem Copied.params {W : World} {xs : List Value} : ∀ (k : Nat) {ys : List Value}, Copied W (List.replicate k .hole ++ xs) ys →
    ∃ zs, ys = List.replicate k .hole ++ zs ∧ Copied W xs zs
  | 0, ys, h => ⟨ys, rfl, h⟩
  | k + 1, _, h => by
    rw [List.replicate_succ, List.cons_append] at h
    cases h with
    | same _ h =>
      obtain ⟨zs, rfl, copied⟩ := Copied.params k h
      exact ⟨zs, by rw [List.replicate_succ, List.cons_append], copied⟩

/-- The copy goes to new addresses, and the heap stays right. -/
theorem copy_heap {t0 : Stage} {heap0 : List Value} (hg : t0.Genuine) (h0 : t0.Fine heap0) : ∀ {parts : List Value} {t : Stage} {heap : List Value},
    (∀ n, .cell n ∈ parts → ∃ A, t0.world[n]? = some (.box A)) → t ≤ t0 → t.Fine heap →
    ∃ t', t' ≤ t ∧ t'.steps = t.steps ∧ t'.Fine (State.allocate heap (State.contents heap0 parts) (parts.map State.isCell)).2 ∧
      Copied t'.world parts (State.allocate heap (State.contents heap0 parts) (parts.map State.isCell)).1 := by
  intro parts
  induction parts with
  | nil => intro t heap _ _ hh; exact ⟨t, le_refl t, rfl, hh, .done⟩
  | cons x parts ih =>
    intro t heap known ht hh
    have later := fun n h => known n (List.mem_cons_of_mem _ h)
    cases x with
    | cell n =>
      obtain ⟨A, hA⟩ := known n (List.mem_cons_self ..)
      obtain ⟨v, hv, content⟩ := hg.read h0 hA
      have hgt := hg.mono ht
      have hle := t.grow_le (.box A)
      obtain ⟨t', hle', steps, fine, copied⟩ := ih later (le_trans hle ht) (hgt.add hh (content.mono ht))
      have same : heap0.getD n .hole = v := by simp [List.getD, hv]
      refine ⟨t', le_trans hle' hle, steps, ?_, ?_⟩
      · simpa only [State.contents, List.map_cons, State.isCell, State.allocate, same] using fine
      · simp only [State.contents, List.map_cons, State.isCell, State.allocate, same]
        exact .cell (lookup (le_trans hle' (le_trans hle ht)) hA) (lookup hle' (hgt.new hh (.box A))) copied
    | _ =>
      obtain ⟨t', hle, steps, fine, copied⟩ := ih later ht hh
      exact ⟨t', hle, steps, fine, .same (fun _ h => by cases h) copied⟩

/-- Right fields have a right copy. No type mentions a mutable field, so the types of the others stay. -/
theorem copied_fields {l : Nat} {T : Term} {S : Sense} (h : At l T S) :
    match S with
    | .fields R => ∀ (W : World) parts parts', Copied W parts parts' → ∀ fs, R fs → ∃ fs', R fs' ∧ ∀ u : Stage,
        (∀ (a : Nat) (slot : Slot), W[a]? = some slot → u.world[a]? = some slot) → R.real u fs parts → R.real u fs' parts'
    | _ => True := by
  induction h with
  | @step _ _ S _ _ ih => cases S <;> first | trivial | exact ih
  | fieldsEnd =>
    intro W parts parts' copied fs hfs
    refine ⟨fs, hfs, fun u _ hr => ?_⟩
    obtain ⟨h, rfl⟩ := hr
    cases copied
    exact ⟨h, rfl⟩
  | @fieldsPi π A T P F hA hF hT _ ihT =>
    intro W parts parts' copied fs hfs
    cases copied with
    | done => exact ⟨fs, hfs, fun u _ ⟨_, _, _, _, _, _, _, _, h, _⟩ => by cases h⟩
    | cell =>
      refine ⟨fs, hfs, fun u _ ⟨_, _, _, _, _, _, _, _, h, hv, _⟩ => ?_⟩
      cases h
      rcases hv with ⟨_, h⟩ | ⟨_, h⟩
      · cases h
      · exact absurd rfl ((Means.agrees ⟨l, hA⟩ h).not_cell _)
    | same _ copied =>
      obtain ⟨a, rest, R1, rfl, ha, hR1, hrest⟩ := hfs
      obtain ⟨rest', hrest', move⟩ := ihT a R1 ha hR1 _ _ _ copied rest hrest
      refine ⟨arg π a rest', ⟨a, rest', R1, rfl, ha, hR1, hrest'⟩, fun u known ⟨_, _, R2, _, _, e, ha2, hR2, h, hv, hmore⟩ => ?_⟩
      cases e
      cases h
      have same := (hT a R2 ha2 hR2).unique (hT a R1 ha hR1) trivial
      injection same with same
      subst same
      exact ⟨a, rest', R2, _, _, rfl, ha, hR1, rfl, hv, move u known hmore⟩
  | fieldsCell _ _ _ ihT =>
    intro W parts parts' copied fs hfs
    cases copied with
    | done => exact ⟨fs, hfs, fun u _ ⟨_, _, _, _, _, _, _, _, _, h, _⟩ => by cases h⟩
    | same hx => exact ⟨fs, hfs, fun u _ ⟨_, _, _, _, _, _, _, _, _, h, _⟩ => by cases h; exact absurd rfl (hx _)⟩
    | @cell n m A _ _ hn hm copied =>
      obtain ⟨a, rest, rfl, _, hrest⟩ := hfs
      obtain ⟨rest', hrest', move⟩ := ihT hole _ _ _ copied rest hrest
      refine ⟨arg .many (address m) rest', ⟨_, rest', rfl, ⟨m, .refl _⟩, hrest'⟩, fun u known ⟨_, _, _, B, _, e, _, hw, j, h, hmore⟩ => ?_⟩
      cases e
      cases h
      cases (known n _ hn).symm.trans hw
      exact ⟨_, rest', m, A, _, rfl, .refl _, known m _ hm, j, rfl, move u known hmore⟩
  | _ => trivial

end Typekernel.Core.Live
