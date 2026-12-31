import Typekernel.Syntax

/-!
# Arithmetic

One table says which numbers an operation takes and gives (`NumRow.base`, `NumOp.gives`), and one function computes its result (`NumOp.eval`), for types
and for programs. So a signature is not trusted: `eval_gives` proves that each result has the type that the table says.

`Int` has two kinds of `+`, `-` and `*`. In the row `fixed`, the result is an `Int`, and the machine raises an error if it does not fit. In the row
`exact`, the result is a `BigInt` and there is no error. The elaborator picks the row by the type that is expected.
-/

namespace Typekernel

/-- The integers that the runtime stores without a big number: 63 bits. -/
def fitsInt (n : Int) : Bool := -(2 ^ 62) ≤ n && n < 2 ^ 62

namespace Lit

/-- An integer of any size, stored as an `Int` if it fits. -/
def integer (n : Int) : Lit := if fitsInt n then .int n else .big n

/-- Whether the runtime can store the literal. -/
def small : Lit → Bool
  | .int n => fitsInt n
  | _ => true

def int? : Lit → Option Int
  | .int n | .big n => some n
  | _ => Option.none

def num? : Lit → Option Num
  | .int n | .big n => some (.real (.exact n))
  | .ratio q => some (.real (.exact q))
  | .exactComplex re im => some (.exact re im)
  | .float x => some (.real (.float x))
  | .complex re im => some (.complex (re.elim (.exact 0) .float) (.float im))
  | _ => Option.none

/-- A number in its simplest form. -/
def ofNum : Num → Lit
  | .real (.exact q) => if q.den = 1 then integer q.num else .ratio q
  | .real (.float x) => .float x
  | .complex (.exact re) (.exact im) => .exactComplex re im
  | .complex (.exact re) (.float im) => .complex (if re = 0 then Option.none else some (Real.nearest re)) im
  | .complex (.float re) im => .complex (some re) im.toFloat

end Lit

def NumRow.base : NumRow → Base
  | .fixed => .int
  | .exact => .bigInt
  | .float => .float
  | .number => .number

namespace NumOp

/-- The type of the result. The quotient of two integers can be a ratio. -/
def gives : NumOp → NumRow → Base
  | .less, _ | .equal, _ => .bool
  | .div, .float => .float
  | .div, _ => .number
  | _, row => row.base

/-- Whether there is always a result, apart from the size of an `Int`. A division by an exact zero has none, and complex numbers have no order. -/
def total : NumOp → NumRow → Bool
  | .div, .float => true
  | .div, _ => false
  | .less, .number => false
  | _, _ => true

def onInts : NumOp → Int → Int → (Int → Lit) → Option Lit
  | .add, m, n, make => some (make (m + n))
  | .sub, m, n, make => some (make (m - n))
  | .mul, m, n, make => some (make (m * n))
  | .div, m, n, _ => if n = 0 then none else some (.ofNum (.real (.exact (m / n : Rat))))
  | .less, m, n, _ => some (.bool (decide (m < n)))
  | .equal, m, n, _ => some (.bool (decide (m = n)))

def onFloats : NumOp → Float → Float → Lit
  | .add, x, y => .float (x + y)
  | .sub, x, y => .float (x - y)
  | .mul, x, y => .float (x * y)
  | .div, x, y => .float (x / y)
  | .less, x, y => .bool (decide (x < y))
  | .equal, x, y => .bool (x == y)

def onNums : NumOp → Num → Num → Option Lit
  | .add, x, y => some (.ofNum (x.add y))
  | .sub, x, y => some (.ofNum (x.sub y))
  | .mul, x, y => some (.ofNum (x.mul y))
  | .div, x, y => (x.div y).map .ofNum
  | .less, x, y => (x.less y).map .bool
  | .equal, x, y => some (.bool (x.equal y))

/-- The result for two literals, or nothing if there is none. -/
def eval (op : NumOp) : NumRow → Lit → Lit → Option Lit
  | .fixed, .int m, .int n => op.onInts m n .int
  | .fixed, _, _ => none
  | .exact, x, y => x.int?.bind fun m => y.int?.bind fun n => op.onInts m n .integer
  | .float, .float x, .float y => some (op.onFloats x y)
  | .float, _, _ => none
  | .number, x, y => x.num?.bind fun x => y.num?.bind fun y => op.onNums x y

end NumOp

/-! ## The table is right -/

theorem Lit.integer_bigInt (n : Int) : Base.bigInt.holds (.integer n) = true := by unfold Lit.integer; split <;> rfl
theorem Lit.integer_number (n : Int) : Base.number.holds (.integer n) = true := by unfold Lit.integer; split <;> rfl
theorem Lit.ofNum_number (x : Num) : Base.number.holds (.ofNum x) = true := by
  unfold Lit.ofNum
  split
  · split
    · exact integer_number _
    · rfl
  all_goals rfl

/-- What the runtime makes for an integer of any size always has a place. -/
theorem Lit.integer_small (n : Int) : (Lit.integer n).small = true := by
  unfold Lit.integer
  split
  · assumption
  · rfl

namespace NumOp

/-- **Each result has the type that the table says.** -/
theorem eval_gives {op : NumOp} {row : NumRow} {x y r : Lit} (h : op.eval row x y = some r) : (op.gives row).holds r = true := by
  cases row with
  | fixed =>
    unfold eval at h
    split at h <;> simp only [reduceCtorEq] at * <;> try contradiction
    cases op <;> simp only [onInts, Option.some.injEq] at h
    case div => split at h <;> cases h; exact Lit.ofNum_number _
    all_goals subst h; rfl
  | exact =>
    simp only [eval, Option.bind_eq_some_iff] at h
    obtain ⟨m, _, n, _, h⟩ := h
    cases op <;> simp only [onInts, Option.some.injEq] at h
    case div => split at h <;> cases h; exact Lit.ofNum_number _
    case less | equal => subst h; rfl
    all_goals subst h; exact Lit.integer_bigInt _
  | float =>
    unfold eval at h
    split at h <;> simp only [reduceCtorEq] at * <;> try contradiction
    cases h
    cases op <;> rfl
  | number =>
    simp only [eval, Option.bind_eq_some_iff] at h
    obtain ⟨m, _, n, _, h⟩ := h
    cases op <;> simp only [onNums, Option.some.injEq, Option.map_eq_some_iff] at h
    case div => obtain ⟨_, _, rfl⟩ := h; exact Lit.ofNum_number _
    case less => obtain ⟨_, _, rfl⟩ := h; rfl
    case equal => subst h; rfl
    all_goals subst h; exact Lit.ofNum_number _

/-- An operation that the table calls total has a result for all numbers of its row. -/
theorem eval_total {op : NumOp} {row : NumRow} (total : op.total row = true) {x y : Lit} (hx : row.base.holds x = true) (hy : row.base.holds y = true) :
    ∃ r, op.eval row x y = some r := by
  cases row <;> cases op <;> first | cases total; done | skip
  all_goals cases x <;> first | cases hx; done | skip
  all_goals cases y <;> first | cases hy; done | exact ⟨_, rfl⟩

/-- **`+`, `-` and `*` on `BigInt` never overflow.** -/
theorem exact_small {op : NumOp} {x y r : Lit} (h : op.eval .exact x y = some r) : r.small = true := by
  simp only [eval, Option.bind_eq_some_iff] at h
  obtain ⟨m, _, n, _, h⟩ := h
  have number (x : Num) : (Lit.ofNum x).small = true := by
    unfold Lit.ofNum
    split
    · split
      · exact Lit.integer_small _
      · rfl
    all_goals rfl
  cases op <;> simp only [onInts, Option.some.injEq] at h
  case div => split at h <;> cases h; exact number _
  case less | equal => subst h; rfl
  all_goals subst h; exact Lit.integer_small _

/-! ## The row does not change the result

So the elaborator can pick the row by the types, and typed code computes the same numbers as untyped code. Only the error for a large `Int` differs. -/

theorem ofNum_int (n : Int) : Lit.ofNum (.real (.exact (n : Rat))) = .integer n := by simp [Lit.ofNum]

theorem number_exact (op : NumOp) {x y : Lit} (hx : Base.bigInt.holds x = true) (hy : Base.bigInt.holds y = true) :
    op.eval .number x y = op.eval .exact x y := by
  have main (m n : Int) : op.onNums (.real (.exact m)) (.real (.exact n)) = op.onInts m n .integer := by
    cases op with
    | add => simp only [onNums, onInts, Num.add, Real.add, ← ofNum_int, Rat.intCast_add]
    | sub => simp only [onNums, onInts, Num.sub, Real.sub, ← ofNum_int, Rat.intCast_sub]
    | mul => simp only [onNums, onInts, Num.mul, Real.mul, ← ofNum_int, Rat.intCast_mul]
    | div =>
      simp only [onNums, onInts, Num.div, Num.isZero, Real.isZero]
      by_cases h : n = 0
      · simp [h]
      · have h' : (n : Rat) ≠ 0 := fun e => h (Rat.intCast_inj.mp e)
        simp only [h, h', decide_false, Bool.false_eq_true, ite_false, Option.map_some, Real.div]
    | less => simp only [onNums, onInts, Num.less, Real.less, Option.map_some, Rat.intCast_lt_intCast]
    | equal => simp [onNums, onInts, Num.equal, Num.parts, Real.equal, Rat.intCast_inj]
  cases x <;> first | cases hx; done | skip
  all_goals cases y <;> first | cases hy; done | exact main _ _

theorem number_float (op : NumOp) (x y : Float) : op.eval .number (.float x) (.float y) = op.eval .float (.float x) (.float y) := by
  cases op with
  | equal =>
    show some (Lit.bool ((x == y) && decide ((0 : Rat) = 0))) = some (.bool (x == y))
    simp
  | _ => rfl

/-- The operation on `Int` gives the same as the one on `BigInt`, or the machine raises an error. -/
theorem fixed_exact (op : NumOp) (m n : Int) {r : Lit} (h : op.eval .fixed (.int m) (.int n) = some r) (small : r.small = true) :
    op.eval .exact (.int m) (.int n) = some r := by
  cases op <;> simp only [eval, onInts, Option.some.injEq] at h <;> try subst h
  case add | sub | mul => simp only [Lit.small] at small; simp [eval, Lit.int?, onInts, Lit.integer, small]
  all_goals first | exact h | rfl

end NumOp

end Typekernel
