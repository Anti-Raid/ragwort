/-!
# Numbers

The numbers of ragwort: integers of any size, ratios, floats and complex numbers. Exact numbers are Lean's rational numbers. Floats are Lean's model of
IEEE 754 numbers with 64 bits, which has only one NaN. The definitions follow `runtime/common/num` step by step, since the order of operations changes
how a float is rounded. An exact zero stays exact in `*` and `/`, and other operations with a float and an exact number give a float.
-/

namespace Typekernel

inductive NumOp where
  | add | sub | mul | div | less | equal
  deriving DecidableEq, Repr

/-! ## Real numbers -/

inductive Real where
  | exact (q : Rat)
  | float (x : Float)

namespace Real

/-- An integer as an unrounded float. -/
def whole (n : Int) : Float.Model.UnpackedFloat :=
  if h : 0 < n.natAbs then .finite (if n < 0 then .negative else .positive) n.natAbs 0 h else .zero .positive

/-- The float that is nearest to an exact number. The quotient is rounded once. -/
def nearest (q : Rat) : Float := .ofModel (.pack (.div .binary64 (whole q.num) (whole q.den)))

/-- The exact value of a float, if it is finite. -/
def value (x : Float) : Option Rat :=
  match x.toModel.unpack with
  | .zero _ => some 0
  | .finite sign mantissa exponent _ =>
    let size : Rat := mantissa * (2 : Rat) ^ exponent
    some (if sign matches .positive then size else -size)
  | _ => none

/-- Whether the exact number `q` is less than `x`. -/
def below (q : Rat) (x : Float) : Bool :=
  match value x with
  | some r => decide (q < r)
  | none => decide (x > 0)

/-- Whether `x` is less than the exact number `q`. -/
def above (q : Rat) (x : Float) : Bool :=
  match value x with
  | some r => decide (r < q)
  | none => decide (x < 0)

def toFloat : Real → Float
  | exact q => nearest q
  | float x => x

def isZero : Real → Bool
  | exact q => decide (q = 0)
  | float _ => false

def add : Real → Real → Real
  | exact a, exact b => exact (a + b)
  | x, y => float (x.toFloat + y.toFloat)

def sub : Real → Real → Real
  | exact a, exact b => exact (a - b)
  | x, y => float (x.toFloat - y.toFloat)

/-- Unlike `0 - x`, this changes the sign of a zero, too. -/
def neg : Real → Real
  | exact a => exact (-a)
  | float x => float (-x)

def mul (x y : Real) : Real :=
  match x, y with
  | exact a, exact b => exact (a * b)
  | x, y => if x.isZero || y.isZero then exact 0 else float (x.toFloat * y.toFloat)

/-- `x / y`, if `y` is no exact zero. -/
def div (x y : Real) : Real :=
  match x, y with
  | exact a, exact b => exact (a / b)
  | x, y => if x.isZero then exact 0 else float (x.toFloat / y.toFloat)

def less : Real → Real → Bool
  | exact a, exact b => decide (a < b)
  | float x, float y => decide (x < y)
  | exact a, float y => below a y
  | float x, exact b => above b x

def equal : Real → Real → Bool
  | exact a, exact b => decide (a = b)
  | float x, float y => x == y
  | exact a, float y => decide (value y = some a)
  | float x, exact b => decide (value x = some b)

end Real

/-! ## All numbers -/

/-- A real number, or a complex one. The parts of a complex number are both exact, both floats, or an exact zero and a float. -/
inductive Num where
  | real (x : Real)
  | complex (re im : Real)

namespace Num

/-- The number with these two parts, in its simplest form. -/
def rectangular (re im : Real) : Num :=
  match re, im with
  | re, .exact b =>
    if b = 0 then real re
    else
      match re with
      | .exact a => complex (.exact a) (.exact b)
      | .float x => complex (.float x) (.float (Real.nearest b))
  | re, .float y => if re.isZero then complex re (.float y) else complex (.float re.toFloat) (.float y)

def parts : Num → Real × Real
  | real x => (x, .exact 0)
  | complex re im => (re, im)

def isZero : Num → Bool
  | real x => x.isZero
  | complex _ _ => false

def isExact : Num → Bool
  | real (.exact _) | complex (.exact _) (.exact _) => true
  | _ => false

def add : Num → Num → Num
  | real a, real b => real (a.add b)
  | real a, complex re im => rectangular (a.add re) im
  | complex re im, real b => rectangular (re.add b) im
  | complex a b, complex c d => rectangular (a.add c) (b.add d)

def sub : Num → Num → Num
  | real a, real b => real (a.sub b)
  | real a, complex re im => rectangular (a.sub re) im.neg
  | complex re im, real b => rectangular (re.sub b) im
  | complex a b, complex c d => rectangular (a.sub c) (b.sub d)

def mul : Num → Num → Num
  | real a, real b => real (a.mul b)
  | real a, complex re im | complex re im, real a => rectangular (a.mul re) (a.mul im)
  | complex a b, complex c d => rectangular ((a.mul c).sub (b.mul d)) ((a.mul d).add (b.mul c))

/-- `(a + b·i) / (c + d·i)` for floats, by Smith's method. -/
def smith (a b c d : Float) : Num :=
  let result (re im : Float) := complex (.float re) (.float im)
  if d.abs ≤ c.abs then
    let ratio := d / c
    let size := c + d * ratio
    result ((a + b * ratio) / size) ((b - a * ratio) / size)
  else if c.abs ≤ d.abs then
    let ratio := c / d
    let size := c * ratio + d
    result ((a * ratio + b) / size) ((b * ratio - a) / size)
  -- One of them is NaN.
  else result (0 / 0) (0 / 0)

/-- There is no result for a division by an exact zero. -/
def div (x y : Num) : Option Num :=
  if y.isZero then none
  else some <|
    match x, y with
    | real a, real b => real (a.div b)
    | complex re im, real b => rectangular (re.div b) (im.div b)
    | x, y =>
      if x.isZero then x
      else
        let (a, b) := x.parts
        let (c, d) := y.parts
        if x.isExact && y.isExact then
          let size := (c.mul c).add (d.mul d)
          rectangular (((a.mul c).add (b.mul d)).div size) (((b.mul c).sub (a.mul d)).div size)
        else smith a.toFloat b.toFloat c.toFloat d.toFloat

/-- Only real numbers have an order. -/
def less : Num → Num → Option Bool
  | real a, real b => some (a.less b)
  | _, _ => none

def equal (x y : Num) : Bool := x.parts.1.equal y.parts.1 && x.parts.2.equal y.parts.2

/-! ## Laws of the exact numbers

Floats have none of these, see `NumberExamples`. -/

/-- An exact number with these two parts. -/
def exact (a b : Rat) : Num := rectangular (.exact a) (.exact b)

theorem exact_real (a : Rat) : exact a 0 = real (.exact a) := rfl
theorem exact_complex (a : Rat) {b : Rat} (h : b ≠ 0) : exact a b = complex (.exact a) (.exact b) := by simp [exact, rectangular, h]

theorem add_exact (a b c d : Rat) : add (exact a b) (exact c d) = exact (a + c) (b + d) := by
  by_cases hb : b = 0 <;> by_cases hd : d = 0
  · subst hb hd; simp only [exact_real, add, Real.add, Rat.add_zero]
  · subst hb; simp only [exact_real, exact_complex _ hd, add, Real.add, Rat.zero_add]; exact exact_complex _ hd
  · subst hd; simp only [exact_real, exact_complex _ hb, add, Real.add, Rat.add_zero]; exact exact_complex _ hb
  · simp only [exact_complex _ hb, exact_complex _ hd, add, Real.add]; rfl

theorem mul_exact (a b c d : Rat) : mul (exact a b) (exact c d) = exact (a * c - b * d) (a * d + b * c) := by
  by_cases hb : b = 0 <;> by_cases hd : d = 0
  · subst hb hd
    rw [show a * c - 0 * 0 = a * c by grind, show a * 0 + 0 * c = 0 by grind]
    rfl
  · subst hb
    rw [show a * c - 0 * d = a * c by grind, show a * d + 0 * c = a * d by grind]
    simp only [exact_real, exact_complex _ hd]
    rfl
  · subst hd
    rw [show a * c - b * 0 = c * a by grind, show a * 0 + b * c = c * b by grind]
    simp only [exact_real, exact_complex _ hb]
    rfl
  · simp only [exact_complex _ hb, exact_complex _ hd]; rfl

theorem add_comm (a b c d : Rat) : add (exact a b) (exact c d) = add (exact c d) (exact a b) := by
  simp only [add_exact, Rat.add_comm]

theorem add_assoc (a b c d e f : Rat) : add (add (exact a b) (exact c d)) (exact e f) = add (exact a b) (add (exact c d) (exact e f)) := by
  simp only [add_exact, Rat.add_assoc]

theorem mul_comm (a b c d : Rat) : mul (exact a b) (exact c d) = mul (exact c d) (exact a b) := by
  simp only [mul_exact]; congr 1 <;> grind

theorem mul_assoc (a b c d e f : Rat) : mul (mul (exact a b) (exact c d)) (exact e f) = mul (exact a b) (mul (exact c d) (exact e f)) := by
  simp only [mul_exact]; congr 1 <;> grind

theorem mul_add (a b c d e f : Rat) : mul (exact a b) (add (exact c d) (exact e f)) = add (mul (exact a b) (exact c d)) (mul (exact a b) (exact e f)) := by
  simp only [mul_exact, add_exact]; congr 1 <;> grind

/-- Division undoes multiplication, for real numbers. -/
theorem div_mul {a c : Rat} (h : c ≠ 0) : (div (exact a 0) (exact c 0)).map (mul · (exact c 0)) = some (exact a 0) := by
  simp only [exact_real, div, isZero, Real.isZero, h, decide_false, Bool.false_eq_true, ite_false, Option.map_some, mul, Real.div, Real.mul]
  rw [show a / c * c = a by grind]

end Num

end Typekernel
