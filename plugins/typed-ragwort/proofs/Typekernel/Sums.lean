import Typekernel.Terms

/-!
# Sums and products

Two terms made with `+`, `-` and `*` are equal if they are the same after everything is multiplied out, in any order: `(+ 1 n)` is `(+ n 1)`, and `(* m (+ n 1))` is
`(+ (* m n) m)`. The kernel writes both as a number plus products with factors, such as `2·m·n + m + 1`, and compares those. The parts of a product are terms
that are no sum or product themselves, such as a variable or a call.

`sumsEqual` is the rule, and compares the parts as they are written. The comparison (`sameSum` in `Compare.lean`) finds more: it evaluates each part first, and compares
those that are left like any two terms.

Multiplying out can make a term much larger, so there is a limit (`mostParts`). A product above it is a part of its own.
-/

namespace Typekernel

open Term

/-- The test `(= a b)` for two `Int`s -/
abbrev Term.sameInt (a b : Term) : Term := app (prim (.arith .equal .fixed)) (arg .many a (arg .many b done))

/-- `const + factor · product + ...` -/
structure Poly where
  const : Int
  parts : List (Int × List Term)

def Poly.add (l r : Poly) : Poly := ⟨l.const + r.const, l.parts ++ r.parts⟩
def Poly.scale (c : Int) (l : Poly) : Poly := ⟨c * l.const, l.parts.map fun p => (c * p.1, p.2)⟩
def Poly.part (t : Term) : Poly := ⟨0, [(1, [t])]⟩
def Poly.minus (l r : Poly) : Poly := l.add (r.scale (-1))

/-- Whether this says more than `t` itself. If not, comparing the parts would be the same question again. -/
def Poly.isMore (l : Poly) (t : Term) : Bool := match l.parts with
  | [(1, [u])] => decide (l.const ≠ 0) || decide (u ≠ t)
  | _ => true

/-- Adds `c` times the product `t`. The order of the factors does not matter. -/
def addPart (c : Int) (t : List Term) : List (Int × List Term) → List (Int × List Term)
  | [] => [(c, t)]
  | (d, u) :: rest => if u.isPerm t then (d + c, u) :: rest else (d, u) :: addPart c t rest

/-- Each product once, without those that cancel -/
def merged (parts : List (Int × List Term)) : List (Int × List Term) := (parts.foldr (fun p rest => addPart p.1 p.2 rest) []).filter fun p => decide (p.1 ≠ 0)

/-- `c · t` times each part -/
def timesPart (c : Int) (t : List Term) (parts : List (Int × List Term)) : List (Int × List Term) := parts.map fun p => (c * p.1, t ++ p.2)

/-- Multiplies out. -/
def Poly.times (l r : Poly) : Poly :=
  ⟨l.const * r.const, merged (timesPart l.const [] r.parts ++ timesPart r.const [] l.parts ++ l.parts.flatMap fun p => timesPart p.1 p.2 r.parts)⟩

/-- How many products one multiplication may make -/
def mostParts : Nat := 100

/-- The result of an operation. `whole` is the term. -/
def Poly.combine (op : NumOp) (l r : Poly) (whole : Term) : Poly :=
  match op with
  | .add => l.add r
  | .sub => l.minus r
  | .mul => if (l.parts.length + 1) * (r.parts.length + 1) ≤ mostParts then l.times r else .part whole
  | _ => .part whole

/-- A term of the type `Int` or `BigInt`, multiplied out -/
def poly : Term → Poly
  | .atom (.lit l) =>
    match l.int? with
    | some k => ⟨k, []⟩
    | none => .part (.atom (.lit l))
  | .node (.app .total) (.atom (.prim (.arith op row))) (.node (.arg .many) a (.node (.arg .many) b (.atom .done))) =>
    let whole := app (prim (.arith op row)) (arg .many a (arg .many b done))
    if row = .fixed ∨ row = .exact then (poly a).combine op (poly b) whole else .part whole
  | t => .part t

def Poly.isZero (l : Poly) : Bool := decide (l.const = 0) && (merged l.parts).isEmpty

def sumsEqual (a b : Term) : Bool := ((poly a).minus (poly b)).isZero

/-! ### Parts that are written differently -/

/-- For each term one that is equal to it, and the same one for equal terms. `same` can be slow, so it is asked at most once for two terms. -/
def represent (same : Term → Term → Bool) : List Term → List Term → List (Term × Term)
  | [], _ => []
  | t :: rest, known =>
    match known.find? fun u => same u t with
    | some u => (t, u) :: represent same rest known
    | none => (t, t) :: represent same rest (known ++ [t])

def replaced (names : List (Term × Term)) (t : Term) : Term := ((names.find? fun p => decide (p.1 = t)).map (·.2)).getD t

/-- Each term once -/
def distinct : List Term → List Term
  | [] => []
  | t :: rest => if t ∈ distinct rest then distinct rest else t :: distinct rest

/-- Whether the parts add up to nothing, if `same` says which terms are equal. -/
def cancelsBy (same : Term → Term → Bool) (parts : List (Int × List Term)) : Bool :=
  let names := represent same (distinct (parts.flatMap (·.2))) []
  (merged (parts.map fun p => (p.1, p.2.map (replaced names)))).isEmpty

/-! ## The value of a sum -/

def product (v : Term → Int) : List Term → Int
  | [] => 1
  | t :: rest => v t * product v rest

def valueOf (v : Term → Int) : List (Int × List Term) → Int
  | [] => 0
  | (c, t) :: rest => c * product v t + valueOf v rest

def Poly.value (v : Term → Int) (l : Poly) : Int := l.const + valueOf v l.parts

section
variable (v : Term → Int)

theorem product_append (l r : List Term) : product v (l ++ r) = product v l * product v r := by
  induction l with
  | nil => simp [product]
  | cons t l ih => simp only [List.cons_append, product, ih, Int.mul_assoc]

theorem product_perm {l r : List Term} (h : l.Perm r) : product v l = product v r := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [product, ih]
  | swap => simp only [product, Int.mul_left_comm]
  | trans _ _ h1 h2 => exact h1.trans h2

theorem valueOf_append (l r : List (Int × List Term)) : valueOf v (l ++ r) = valueOf v l + valueOf v r := by
  induction l with
  | nil => simp [valueOf]
  | cons p l ih => simp only [List.cons_append, valueOf, ih]; omega

theorem valueOf_scale (c : Int) (l : List (Int × List Term)) : valueOf v (l.map fun p => (c * p.1, p.2)) = c * valueOf v l := by
  induction l with
  | nil => simp [valueOf]
  | cons p l ih => simp only [List.map_cons, valueOf, ih, Int.mul_add, Int.mul_assoc]

theorem value_add (l r : Poly) : (l.add r).value v = l.value v + r.value v := by
  simp only [Poly.value, Poly.add, valueOf_append]; omega

theorem value_scale (c : Int) (l : Poly) : (l.scale c).value v = c * l.value v := by
  simp only [Poly.value, Poly.scale, valueOf_scale, Int.mul_add]

theorem value_part (t : Term) : (Poly.part t).value v = v t := by simp [Poly.value, Poly.part, valueOf, product]

theorem value_minus (l r : Poly) : (l.minus r).value v = l.value v - r.value v := by
  simp only [Poly.minus, value_add, value_scale]; omega

theorem valueOf_addPart (c : Int) (t : List Term) (l : List (Int × List Term)) : valueOf v (addPart c t l) = c * product v t + valueOf v l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨d, u⟩ := p
    by_cases h : u.isPerm t = true
    · simp only [addPart, h, ite_true, valueOf, Int.add_mul, product_perm v (List.isPerm_iff.mp h)]; omega
    · rw [addPart, ite_eq_right_of_eq_false _ _ (by simpa using h), valueOf, valueOf, ih]; omega

theorem valueOf_nonzero (l : List (Int × List Term)) : valueOf v (l.filter fun p => decide (p.1 ≠ 0)) = valueOf v l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨c, t⟩ := p
    by_cases h : c = 0
    · subst h; rw [List.filter_cons_of_neg (by simp), ih, valueOf, Int.zero_mul, Int.zero_add]
    · rw [List.filter_cons_of_pos (by simp [h]), valueOf, valueOf, ih]

theorem valueOf_merged (l : List (Int × List Term)) : valueOf v (merged l) = valueOf v l := by
  rw [merged, valueOf_nonzero]
  induction l with
  | nil => rfl
  | cons p l ih => rw [List.foldr_cons, valueOf_addPart, ih]; rfl

theorem addPart_mem {c d : Int} {t u : List Term} {l : List (Int × List Term)} (h : (d, u) ∈ addPart c t l) : u = t ∨ ∃ e, (e, u) ∈ l := by
  induction l with
  | nil => simp only [addPart, List.mem_singleton, Prod.mk.injEq] at h; exact .inl h.2
  | cons p l ih =>
    obtain ⟨e, w⟩ := p
    simp only [addPart] at h
    split at h
    · rcases List.mem_cons.mp h with h | h
      · cases h; exact .inr ⟨e, .head _⟩
      · exact .inr ⟨d, .tail _ h⟩
    · rcases List.mem_cons.mp h with h | h
      · cases h; exact .inr ⟨_, .head _⟩
      · exact (ih h).imp id fun ⟨e, h⟩ => ⟨e, .tail _ h⟩

theorem merged_mem {c : Int} {t : List Term} {l : List (Int × List Term)} (h : (c, t) ∈ merged l) : ∃ d, (d, t) ∈ l := by
  replace h := (List.mem_filter.mp h).1
  induction l generalizing c with
  | nil => cases h
  | cons p l ih =>
    rcases addPart_mem h with rfl | ⟨d, h⟩
    · exact ⟨p.1, .head _⟩
    · exact (ih h).imp fun _ h => .tail _ h

theorem valueOf_timesPart (c : Int) (t : List Term) (l : List (Int × List Term)) : valueOf v (timesPart c t l) = c * product v t * valueOf v l := by
  induction l with
  | nil => simp [timesPart, valueOf]
  | cons p l ih =>
    have ih : valueOf v (l.map fun p => (c * p.1, t ++ p.2)) = _ := ih
    simp only [timesPart, List.map_cons, valueOf, ih, product_append, Int.mul_add]
    congr 1
    simp only [Int.mul_assoc, Int.mul_left_comm]

/-- **Multiplying out keeps the value.** -/
theorem value_times (l r : Poly) : (l.times r).value v = l.value v * r.value v := by
  have pairs (parts : List (Int × List Term)) : valueOf v (parts.flatMap fun p => timesPart p.1 p.2 r.parts) = valueOf v parts * valueOf v r.parts := by
    induction parts with
    | nil => simp [valueOf]
    | cons p parts ih => rw [List.flatMap_cons, valueOf_append, ih, valueOf_timesPart, valueOf, Int.add_mul]
  simp only [Poly.value, Poly.times, valueOf_merged, valueOf_append, valueOf_timesPart, pairs, product, Int.mul_one, Int.add_mul, Int.mul_add,
    Int.mul_comm r.const (valueOf v l.parts)]
  omega

/-- The operations on sums do what the operations on numbers do. -/
theorem value_combine {op : NumOp} {l r : Poly} {whole : Term} {m n k : Int} (hl : l.value v = m) (hr : r.value v = n) (hw : v whole = k)
    (h : (op = .add → k = m + n) ∧ (op = .sub → k = m - n) ∧ (op = .mul → k = m * n)) : (l.combine op r whole).value v = k := by
  unfold Poly.combine
  split
  · rw [value_add, hl, hr, h.1 rfl]
  · rw [value_minus, hl, hr, h.2.1 rfl]
  · split
    · rw [value_times, hl, hr, h.2.2 rfl]
    · rw [value_part, hw]
  · rw [value_part, hw]

theorem isZero_value {l : Poly} (h : l.isZero = true) : l.value v = 0 := by
  simp only [Poly.isZero, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [Poly.value, h.1, ← valueOf_merged, List.isEmpty_iff.mp h.2]; rfl

theorem sumsEqual_value {a b : Term} (h : sumsEqual a b = true) : (poly a).value v = (poly b).value v := by
  have := isZero_value v h
  rw [value_minus] at this
  omega

theorem distinct_mem {t : Term} {l : List Term} (h : t ∈ distinct l) : t ∈ l := by
  induction l with
  | nil => cases h
  | cons u l ih =>
    simp only [distinct] at h
    split at h
    · exact .tail _ (ih h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact .head _
      · exact .tail _ (ih h)

theorem represent_value (same : Term → Term → Bool) (ts : List Term) : ∀ known : List Term, (∀ u ∈ known ++ ts, ∀ t ∈ known ++ ts, same u t = true → v u = v t) →
    ∀ p ∈ represent same ts known, v p.1 = v p.2 := by
  induction ts with
  | nil => intro _ _ p hp; cases hp
  | cons t ts ih =>
    intro known h p hp
    simp only [represent] at hp
    split at hp
    · rename_i u hu
      rcases List.mem_cons.mp hp with rfl | hp
      · exact (h u (List.mem_append.mpr (.inl (List.mem_of_find?_eq_some hu))) t (by simp) (List.find?_some (p := fun u => same u t) hu)).symm
      · have more {u : Term} (hu : u ∈ known ++ ts) : u ∈ known ++ t :: ts := (List.mem_append.mp hu).elim (fun h => List.mem_append.mpr (.inl h)) fun h => List.mem_append.mpr (.inr (.tail _ h))
        exact ih known (fun u hu t ht => h u (more hu) t (more ht)) p hp
    · rcases List.mem_cons.mp hp with rfl | hp
      · rfl
      · exact ih (known ++ [t]) (fun u hu t ht => h u (by simpa using hu) t (by simpa using ht)) p hp

theorem replaced_value {names : List (Term × Term)} (h : ∀ p ∈ names, v p.1 = v p.2) (t : Term) : v (replaced names t) = v t := by
  unfold replaced
  cases e : names.find? fun p => decide (p.1 = t) with
  | none => rfl
  | some p =>
    have := h p (List.mem_of_find?_eq_some e)
    rw [of_decide_eq_true (List.find?_some (p := fun p : Term × Term => decide (p.1 = t)) e)] at this
    exact this.symm

theorem cancelsBy_value {same : Term → Term → Bool} {l : List (Int × List Term)}
    (hs : ∀ u ∈ l.flatMap (·.2), ∀ t ∈ l.flatMap (·.2), same u t = true → v u = v t) (h : cancelsBy same l = true) : valueOf v l = 0 := by
  let names := represent same (distinct (l.flatMap (·.2))) []
  have keeps := replaced_value v (represent_value v same (distinct (l.flatMap (·.2))) [] fun u hu t ht => hs u (distinct_mem (by simpa using hu)) t (distinct_mem (by simpa using ht)))
  have one (ts : List Term) : product v (ts.map (replaced names)) = product v ts := by
    induction ts with
    | nil => rfl
    | cons t ts ih => rw [List.map_cons, product, product, ih, keeps]
  have all (l : List (Int × List Term)) : valueOf v (l.map fun p => (p.1, p.2.map (replaced names))) = valueOf v l := by
    induction l with
    | nil => rfl
    | cons p l ih => rw [List.map_cons, valueOf, valueOf, ih, one]
  rw [← all, ← valueOf_merged, List.isEmpty_iff.mp h]; rfl
end

/-! ## Evaluation gives that value -/

/-- `t` evaluates to the integer `k`. -/
def Counts (t : Term) (k : Int) : Prop := ∃ l : Lit, l.int? = some k ∧ Steps t (lit l)

theorem Counts.join {t t' : Term} {k : Int} (h : Counts t k) (j : Join t t') : Counts t' k := by
  obtain ⟨l, hl, s⟩ := h
  obtain ⟨c, h1, h2⟩ := j
  obtain ⟨d, h3, h4⟩ := s.meet h1
  cases h3.atom_inv
  exact ⟨l, hl, h2.trans h4⟩

theorem Counts.unique {t : Term} {k k' : Int} (h : Counts t k) (h' : Counts t k') : k = k' := by
  obtain ⟨l, hl, s⟩ := h
  obtain ⟨l', hl', s'⟩ := h'
  obtain ⟨c, h1, h2⟩ := s.meet s'
  cases h1.atom_inv
  cases h2.atom_inv
  exact Option.some.inj (hl.symm.trans hl')

/-- A call of an operation on numbers ends only if its arguments do. -/
theorem arith_steps {op : NumOp} {row : NumRow} {t : Term} {l : Lit} (h : Steps t (lit l)) : ∀ {a b : Term},
    t = app (prim (.arith op row)) (arg .many a (arg .many b done)) → ∃ x y, Steps a (lit x) ∧ Steps b (lit y) ∧ op.eval row x y = some l := by
  generalize e : lit l = r at h
  induction h with
  | refl => intro a b h; rw [h] at e; cases e
  | head p s ih =>
    intro a b h
    subst h
    cases p with
    | node hf hargs =>
      obtain ⟨_, _, rfl, h1, h2⟩ := Par.node_inv rfl hargs
      obtain ⟨_, _, rfl, h3, h4⟩ := Par.node_inv rfl h2
      cases hf; cases h4
      obtain ⟨x, y, s1, s2, value⟩ := ih e rfl
      exact ⟨x, y, .head h1 s1, .head h3 s2, value⟩
    | arith value =>
      subst e
      cases s.atom_inv
      exact ⟨_, _, .refl _, .refl _, value⟩

open Classical in
/-- What the parts evaluate to -/
noncomputable def partValue (τ : Nat → Term) (t : Term) : Int := if h : ∃ k, Counts (t.subst τ) k then h.choose else 0

theorem partValue_eq {τ : Nat → Term} {t : Term} {k : Int} (h : Counts (t.subst τ) k) : partValue τ t = k := by
  have ex : ∃ k, Counts (t.subst τ) k := ⟨k, h⟩
  simp only [partValue, ex, dite_true]
  exact ex.choose_spec.unique h

/-- The value of an operation on integers -/
theorem eval_int {op : NumOp} {row : NumRow} {x y l : Lit} {k : Int} (hrow : row = .fixed ∨ row = .exact) (h : op.eval row x y = some l) (hl : l.int? = some k) :
    ∃ m n, x.int? = some m ∧ y.int? = some n ∧ (op = .add → k = m + n) ∧ (op = .sub → k = m - n) ∧ (op = .mul → k = m * n) := by
  have whole (n : Int) : (Lit.integer n).int? = some n := by unfold Lit.integer; split <;> rfl
  rcases hrow with rfl | rfl
  · unfold NumOp.eval at h
    split at h <;> simp only [reduceCtorEq] at * <;> try contradiction
    refine ⟨_, _, rfl, rfl, ?_, ?_, ?_⟩ <;> rintro rfl <;> (cases h; cases hl; rfl)
  · simp only [NumOp.eval, Option.bind_eq_some_iff] at h
    obtain ⟨m, hm, n, hn, h⟩ := h
    refine ⟨m, n, hm, hn, ?_, ?_, ?_⟩ <;> rintro rfl <;> (cases h; rw [whole] at hl; cases hl; rfl)

/-- **A term that evaluates to an integer has the same value after it is multiplied out.** -/
theorem poly_value (τ : Nat → Term) (t : Term) : ∀ {k : Int}, Counts (t.subst τ) k → (poly t).value (partValue τ) = k := by
  have part (t : Term) {k : Int} (h : Counts (t.subst τ) k) : (Poly.part t).value (partValue τ) = k := by rw [value_part]; exact partValue_eq h
  fun_induction poly t with
  | case1 l k hl =>
    rintro k' ⟨l', hl', s⟩
    cases s.atom_inv
    rw [hl] at hl'
    cases hl'
    simp [Poly.value, valueOf]
  | case3 op row a b whole hrow iha ihb =>
    rintro k ⟨l, hl, s⟩
    obtain ⟨x, y, sx, sy, value⟩ := arith_steps s rfl
    obtain ⟨m, n, hm, hn, h⟩ := eval_int hrow value hl
    exact value_combine _ (iha ⟨x, hm, sx⟩) (ihb ⟨y, hn, sy⟩) (partValue_eq ⟨l, hl, s⟩) h
  | _ => exact fun h => part _ h

/-- Whether the result for `BigInt`s is always in its simplest form: an `Int` if it fits. -/
def simplest : Term → Bool
  | .atom (.lit l) => match l.int? with
    | some k => decide (l = .integer k)
    | none => false
  | .node (.app .total) (.atom (.prim (.arith op .exact))) (.node (.arg .many) _ (.node (.arg .many) _ (.atom .done))) => (op matches .add | .sub | .mul)
  | _ => false

theorem simplest_lit {τ : Nat → Term} {t : Term} (h : simplest t = true) {l : Lit} {k : Int} (s : Steps (t.subst τ) (lit l)) (hl : l.int? = some k) :
    l = .integer k := by
  unfold simplest at h
  split at h
  · split at h
    · rename_i hk
      cases s.atom_inv
      rw [hk] at hl
      cases hl
      exact of_decide_eq_true h
    · cases h
  · rename_i op a b
    obtain ⟨x, y, _, _, value⟩ := arith_steps s rfl
    simp only [NumOp.eval, Option.bind_eq_some_iff] at value
    obtain ⟨m, _, n, _, value⟩ := value
    have whole (n : Int) : (Lit.integer n).int? = some n := by unfold Lit.integer; split <;> rfl
    cases op <;> first | (simp at h; done) | (cases value; rw [whole] at hl; cases hl; rfl)
  · cases h

/-- When equal sums are equal at the type `A`. A `BigInt` that fits is stored as an `Int`, and only the operations for `BigInt` always do that. -/
def SumsAt (A a b : Term) : Prop := A = base .int ∨ A = base .bigInt ∧ simplest a = true ∧ simplest b = true

theorem sumsEqual_counts {τ : Nat → Term} {a b : Term} (h : sumsEqual a b = true) (m n : Int) (ha : Counts (a.subst τ) m) (hb : Counts (b.subst τ) n) : m = n := by
  rw [← poly_value τ a ha, ← poly_value τ b hb]
  exact sumsEqual_value _ h

/-- **Terms with the same value give the same literal**, if both have a result. -/
theorem same_literal {τ : Nat → Term} {A a b : Term} (at_ : SumsAt A a b) (h : ∀ m n, Counts (a.subst τ) m → Counts (b.subst τ) n → m = n) {t : Base} (hA : A = base t) {l r : Lit}
    (hl : t.holds l = true) (hr : t.holds r = true) (sl : Steps (a.subst τ) (lit l)) (sr : Steps (b.subst τ) (lit r)) : l = r := by
  subst hA
  have whole {x : Lit} (hx : t.holds x = true) : ∃ k, x.int? = some k := by
    rcases at_ with e | ⟨e, _⟩ <;> cases e <;> cases x <;> first | cases hx; done | exact ⟨_, rfl⟩
  obtain ⟨m, hm⟩ := whole hl
  obtain ⟨n, hn⟩ := whole hr
  have same : m = n := h m n ⟨l, hm, sl⟩ ⟨r, hn, sr⟩
  subst same
  rcases at_ with e | ⟨_, ha, hb⟩
  · cases e
    cases l <;> cases hl
    cases r <;> cases hr
    cases hm; cases hn; rfl
  · rw [simplest_lit ha sl hm, simplest_lit hb sr hn]

end Typekernel
