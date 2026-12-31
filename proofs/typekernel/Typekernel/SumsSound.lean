import Typekernel.Sums
import Typekernel.Tracked

/-!
# Equal sums are equal

`SumsAt` and `sumsEqual` are about how terms are written. With the model of the types, they say that two terms are equal.
-/

namespace Typekernel.Core

open Term

variable [Decls]

theorem sums_related {σ τ : Nat → Term} {A a b : Term} (at_ : SumsAt A a b) (h : ∀ m n, Counts (a.subst τ) m → Counts (b.subst τ) n → m = n) (ha : Related σ τ a a A) (hb : Related τ τ b b A) :
    Related σ τ a b A := by
  obtain ⟨t, rfl, ht⟩ : ∃ t, A = base t ∧ t ≠ .any := by
    rcases at_ with rfl | ⟨rfl, _⟩
    · exact ⟨_, rfl, by decide⟩
    · exact ⟨_, rfl, by decide⟩
  obtain ⟨P, h1, h2, h3⟩ := ha
  obtain ⟨Q, h4, _, h6⟩ := hb
  obtain ⟨l, hl, s1, s2⟩ := (baseRel_iff ht).mp ((base_inv (b := t) h1).mp h3)
  obtain ⟨r, hr, s3, _⟩ := (baseRel_iff ht).mp ((base_inv (b := t) h4).mp h6)
  cases same_literal at_ h rfl hl hr s2 s3
  exact ⟨P, h1, h2, (base_inv (b := t) h1).mpr ((baseRel_iff ht).mpr ⟨l, hl, s1, s3⟩)⟩

/-! ## The test `(= a b)` -/

omit [Decls] in
theorem sameInt_steps {a b : Term} {m n : Int} (ha : Steps a (lit (.int m))) (hb : Steps b (lit (.int n))) : Steps (sameInt a b) (lit (.bool (decide (m = n)))) :=
  (Steps.node (.refl _) (.node ha (.node hb (.refl _)))).trans (.one (.arith rfl))

theorem sameInt_related {σ τ : Nat → Term} {a b : Term} (ha : Related σ τ a a (base .int)) (hb : Related σ τ b b (base .int)) :
    Related σ τ (sameInt a b) (sameInt a b) (base .bool) := by
  obtain ⟨P, h1, _, h3⟩ := ha
  obtain ⟨Q, h4, _, h6⟩ := hb
  obtain ⟨m, s1, s2⟩ := int_steps ((base_inv (b := .int) h1).mp h3)
  obtain ⟨n, s3, s4⟩ := int_steps ((base_inv (b := .int) h4).mp h6)
  exact ⟨_, Means.base .bool, Means.base .bool, flat_iff.mpr ⟨_, rfl, sameInt_steps s1 s3, sameInt_steps s2 s4⟩⟩

theorem Related.int {σ τ : Nat → Term} {a : Term} (h : Related σ τ a a (base .int)) : ∃ n, Steps (a.subst σ) (lit (.int n)) := by
  obtain ⟨P, h1, _, h3⟩ := h
  obtain ⟨n, s, _⟩ := int_steps ((base_inv (b := .int) h1).mp h3)
  exact ⟨n, s⟩

theorem equal_of_test {a b : Term} (h : baseRel .bool (sameInt a b) yes) (ha : ∃ n, Steps a (lit (.int n))) (hb : ∃ n, Steps b (lit (.int n))) : baseRel .int a b := by
  obtain ⟨m, sa⟩ := ha
  obtain ⟨n, sb⟩ := hb
  obtain ⟨c, h1, h2⟩ := (test_join (c := true) h).meet (sameInt_steps sa sb)
  cases h1.atom_inv
  have same := h2.atom_inv
  simp only [Atom.lit.injEq, Term.atom.injEq, Lit.bool.injEq] at same
  cases of_decide_eq_true same.symm
  exact ⟨_, rfl, sa, sb⟩

theorem test_of_equal {a b : Term} (h : baseRel .int a b) : baseRel .bool (sameInt a b) yes := by
  obtain ⟨n, sa, sb⟩ := int_steps h
  have s := sameInt_steps sa sb
  rw [decide_eq_true rfl] at s
  exact ⟨_, rfl, s, .refl _⟩

/-! ## Sums in the comparison -/

omit [Decls] in
theorem sumOf_value (deep : Bool) {row : NumRow} (hrow : row = .fixed ∨ row = .exact) (n : Nat) : ∀ {Γ : Ctx} {τ : Nat → Term} {t : Term} {k : Int}, Fills Γ τ →
    Counts (t.subst τ) k → (sumOf deep row n Γ t).value (partValue τ) = k := by
  have part {τ : Nat → Term} (t : Term) {k : Int} (h : Counts (t.subst τ) k) : (Poly.part t).value (partValue τ) = k := by rw [value_part]; exact partValue_eq h
  induction n with
  | zero => exact fun _ h => part _ h
  | succ n ih =>
    intro Γ τ t k f h
    have h := h.join (((eval_equal deep n Γ t).trans (bare_equal _)).join f)
    unfold sumOf
    generalize bare (eval deep n Γ t) = u at h
    split
    · rename_i l
      split
      · rename_i m hm
        obtain ⟨l', hl', s⟩ := h
        cases s.atom_inv
        rw [hm] at hl'
        cases hl'
        simp [Poly.value, valueOf]
      · exact part _ h
    · rename_i op row' a b
      dsimp only
      split
      · subst_vars
        obtain ⟨l, hl, s⟩ := h
        obtain ⟨x, y, sx, sy, value⟩ := arith_steps s rfl
        obtain ⟨p, q, hp, hq, h⟩ := eval_int hrow value hl
        exact value_combine _ (ih (t := a) f ⟨x, hp, sx⟩) (ih (t := b) f ⟨y, hq, sy⟩) (partValue_eq ⟨l, hl, s⟩) h
      · exact part _ h
    · exact part _ h

theorem equal_values {Γ : Ctx} {t u : Term} {b : Base} (hb : b = .int ∨ b = .bigInt) (h : EqualIn Γ t u (base b)) {σ τ : Nat → Term} (f : Suits Γ σ τ) :
    partValue τ t = partValue τ u := by
  obtain ⟨P, h1, _, h3⟩ := h τ τ f.right
  have ne : b ≠ .any := by rcases hb with rfl | rfl <;> decide
  obtain ⟨l, hl, s1, s2⟩ := (baseRel_iff ne).mp ((base_inv (b := b) h1).mp h3)
  obtain ⟨k, hk⟩ : ∃ k, l.int? = some k := by rcases hb with rfl | rfl <;> cases l <;> first | cases hl; done | exact ⟨_, rfl⟩
  rw [partValue_eq ⟨l, hk, s1⟩, partValue_eq ⟨l, hk, s2⟩]

/-- **If `sameSum` finds two sums the same, they have the same value.** -/
theorem sameSum_counts {same : Term → Term → Bool} {row : NumRow} (hrow : row = .fixed ∨ row = .exact) {n : Nat} {Γ : Ctx} {a b : Term} {σ τ : Nat → Term} (f : Suits Γ σ τ)
    (hs : ∀ t u, (∃ p ∈ (sumOf false row n Γ a).parts ++ (sumOf false row n Γ b).parts, t ∈ p.2) → (∃ p ∈ (sumOf false row n Γ a).parts ++ (sumOf false row n Γ b).parts, u ∈ p.2) →
      same t u = true → partValue τ t = partValue τ u)
    (h : sameSum same row n Γ a b = true) (x y : Int) (ha : Counts (a.subst τ) x) (hb : Counts (b.subst τ) y) : x = y := by
  have zero {deep : Bool} (h : ((sumOf deep row n Γ a).minus (sumOf deep row n Γ b)).value (partValue τ) = 0) : x = y := by
    rw [value_minus, sumOf_value deep hrow n f.fits.fills' ha, sumOf_value deep hrow n f.fits.fills' hb] at h
    omega
  simp only [sameSum, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨⟨_, hc⟩, h⟩
  · exact zero (isZero_value _ h)
  · refine zero (deep := false) ?_
    rw [Poly.value, hc, ← valueOf_merged]
    have back {t : Term} (h : t ∈ (merged ((sumOf false row n Γ a).minus (sumOf false row n Γ b)).parts).flatMap (·.2)) :
        ∃ p ∈ (sumOf false row n Γ a).parts ++ (sumOf false row n Γ b).parts, t ∈ p.2 := by
      obtain ⟨⟨c, m⟩, hp, ht⟩ := List.mem_flatMap.mp h
      obtain ⟨d, hp⟩ := merged_mem hp
      rcases List.mem_append.mp hp with hp | hp
      · exact ⟨_, List.mem_append.mpr (.inl hp), ht⟩
      · obtain ⟨q, hq, e⟩ := List.mem_map.mp hp
        cases e
        exact ⟨q, List.mem_append.mpr (.inr hq), ht⟩
    rw [cancelsBy_value _ (fun t ht u hu => hs t u (back ht) (back hu)) h]; rfl

theorem sums_equal {Γ : Ctx} {A a b : Term} (at_ : SumsAt A a b) (h : ∀ σ τ, Suits Γ σ τ → ∀ m n, Counts (a.subst τ) m → Counts (b.subst τ) n → m = n)
    (ha : EqualIn Γ a a A) (hb : EqualIn Γ b b A) : EqualIn Γ a b A :=
  fun σ τ f => sums_related at_ (h σ τ f) (ha σ τ f) (hb τ τ f.right)

end Typekernel.Core
