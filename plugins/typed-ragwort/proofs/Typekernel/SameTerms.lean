import Typekernel.RelationDeclared
import Typekernel.Total

/-!
# Equality that knows types: examples

What `Equal` cannot show and `same` can: `f` is equal to `(lambda (x) (f x))`, also as a test and below a binder, and `p` is equal to
`(Vec2 (Vec2-x p) (Vec2-y p))`. Functions with different results stay different.
-/

namespace Typekernel.Core

open Term

section
variable {M : Module} {Γ : Ctx}

/-! ## Functions -/

/-- **`f` is `(lambda (x) (f x))`**, also if `f` is a variable. -/
theorem wrapped_same {f : Term} (hf : Ok M (typed Γ f intToInt)) : Ok M (.same Γ f (wrapped f) intToInt) := .sameEta intToInt_tele hf

/-- `(if f 1 2)` -/
abbrev choose (f : Term) : Term := ite f (tested intToInt f yes) (int 1) (tested intToInt f no) (int 2)

/-- An `if` cannot tell them apart. The untyped rule fails here, see `eta_differs`. -/
theorem choose_same {f : Term} (hf : Ok M (typed Γ f intToInt)) : Ok M (.same Γ (choose f) (choose (wrapped f)) (base .int)) := by
  have test : Ok M (typed (param intToInt :: Γ) (choose (var 0)) (base .int)) :=
    .iteTruthy (A := intToInt) (B := base .int) (U := Uses.none) (V := Uses.none) (W := Uses.none) intToInt_type (.var (p := .erased) (i := 0) (e := param intToInt) rfl rfl) rfl rfl
      (.lit (l := .int 1)) rfl (.lit (l := .int 2)) rfl (.runsTotal .base)
  exact .sameInside (wrapped_same hf) test

abbrev onFunctions : Term := pi .many intToInt (ret .total intToInt)

/-- `(lambda (g) (lambda (x) (g x)))` is `(lambda (g) g)`. -/
theorem below_binder : Ok M (.same Γ (lam .many intToInt (body .total (wrapped (var 0)))) (lam .many intToInt (body .total (var 0))) onFunctions) := by
  have type {Γ : Ctx} : Ok M (.tele Γ onFunctions (.type 0)) := .telePi (l := 0) intToInt_type (.teleRet (l := 0) intToInt_type)
  have g {Γ : Ctx} : Ok M (typed (param intToInt :: Γ) (var 0) intToInt) := .var (p := .erased) (i := 0) (e := param intToInt) rfl rfl
  have wrapping {Γ : Ctx} : Ok M (typed (param intToInt :: Γ) (wrapped (var 0)) intToInt) :=
    .lam intToInt_tele (.lamsLam (.lamsBody (ε := .total) (call (T := intToInt) (.var (p := .erased) (i := 1) (e := param intToInt) rfl rfl) (.next (.var (p := .erased) (i := 0) (e := param (base .int)) rfl rfl) .argsDone) .base) rfl) rfl)
  have left {Γ : Ctx} : Ok M (typed Γ (lam .many intToInt (body .total (wrapped (var 0)))) onFunctions) := .lam type (.lamsLam (.lamsBody (ε := .total) wrapping rfl) rfl)
  have right {Γ : Ctx} : Ok M (typed Γ (lam .many intToInt (body .total (var 0))) onFunctions) := .lam type (.lamsLam (.lamsBody (ε := .total) g rfl) rfl)
  -- Both calls with the new variable `g` evaluate, one to `(lambda (x) (g x))` and one to `g`.
  have one {f : Term} (hf : Ok M (typed (param intToInt :: Γ) f onFunctions)) : Ok M (typed (param intToInt :: Γ) (app f (arg .many (var 0) done)) intToInt) :=
    call hf (.next g .argsDone) intToInt_type
  have runs {Γ : Ctx} {t : Term} : Equal Γ (app (lam .many intToInt (body .total t)) (arg .many (var 0) done)) (t.inst (var 0)) := .trans .param .body
  refine .sameCalls type left right (.callsPi (.callsTotal ?_))
  exact .sameTrans (.sameRuns (one left) wrapping runs) (.sameTrans (.sameSymm (wrapped_same g)) (.sameSymm (.sameRuns (one right) g runs)))

/-- `(lambda (x) x)` and `(lambda (x) 0)` are different: a call with 1 tells them apart. -/
theorem different (hM : Accepted M) :
    ¬ Ok M (.same [] (lam .many (base .int) (body .total (var 0))) (lam .many (base .int) (body .total (int 0))) intToInt) := by
  intro h
  have use : Ok M (typed [param intToInt] (app (var 0) (arg .many (int 1) done)) (base .int)) :=
    call (T := intToInt) (.var (p := .erased) (i := 0) (e := param intToInt) rfl rfl) (.next (.lit (l := .int 1)) .argsDone) .base
  obtain ⟨l, h1, h2⟩ := same_result hM (t := .int) (by decide) (.sameInside h use)
  have run {t : Term} {n : Int} (h : t.inst (int 1) = int n) (h' : Steps (app (lam .many (base .int) (body .total t)) (arg .many (int 1) done)) (lit l)) :
      l = .int n := by
    have s : Steps (app (lam .many (base .int) (body .total t)) (arg .many (int 1) done)) (int n) :=
      h ▸ .head (.param (.refl _) (.refl _) (.refl _)) (.one (.body (.refl _)))
    obtain ⟨_, h3, h4⟩ := s.meet h'
    rw [h3.atom_inv] at h4
    cases h4.atom_inv
    rfl
  cases (run (n := 1) rfl h1).symm.trans (run (n := 0) rfl h2)
end

/-! ## Structs -/

/-- `(struct: Vec2 ([x Int] [y Int]))` -/
def Vec2 : Data where
  ty := ret .total type0
  ctors := [{ ty := pi .many (base .int) (pi .many (base .int) (ret .total (dataType 0 done))), cells := [false, false] }]

/-- `(struct: (Couple a b) ([first a] [second b]))` -/
def Couple : Data where
  ty := pi .erased type0 (pi .erased type0 (ret .total type0))
  positive := [true, true]
  ctors := [{ ty := pi .erased type0 (pi .erased type0 (pi .many (var 1) (pi .many (var 1) (ret .total (dataType 1 (ownParams 2 2)))))),
              cells := [false, false, false, false] }]

/-- `(struct: Counter ([value Int #:mutable]))` -/
def Counter : Data where
  ty := ret .total type0
  ctors := [{ ty := pi .many (base .int) (ret .prog (dataType 2 done)), cells := [true] }]

def structs : Module := { data := fun | 0 => some Vec2 | 1 => some Couple | 2 => some Counter | _ => none }

theorem structs_ok : Accepted structs := by
  have no {P : Prop} : false = true → P := fun h => by cases h
  intro d D h
  match d, h with
  | 0, h =>
    cases h
    refine ⟨by simp [Term.Closed, Vec2, Free], fun h => no h, 0, .done, fun C hC => ?_⟩
    simp only [Vec2, List.mem_cons, List.not_mem_nil, or_false] at hC
    subst hC
    exact ⟨by simp [Term.Closed, Free], .fields (.field .base (Nat.le_refl 0) (fun h => no h) (.field .base (Nat.le_refl 0) (fun h => no h) (.done rfl)))⟩
  | 1, h =>
    cases h
    refine ⟨by simp [Term.Closed, Couple, Free], fun h => no h, 0, .positive rfl (Nat.le_refl 0) (.positive rfl (Nat.le_refl 0) .done), fun C hC => ?_⟩
    simp only [Couple, List.mem_cons, List.not_mem_nil, or_false] at hC
    subst hC
    refine ⟨fun i h => by simp [Free, ownParams] at h, .positive rfl (.positive rfl (.fields (.recursive (by decide) (.var rfl)
      (.recursive (by decide) (.var rfl) (.done rfl)))))⟩
  | 2, h =>
    cases h
    refine ⟨by simp [Term.Closed, Counter, Free], fun h => no h, 0, .done, fun C hC => ?_⟩
    simp only [Counter, List.mem_cons, List.not_mem_nil, or_false] at hC
    subst hC
    exact ⟨by simp [Term.Closed, Free], .fields (.cell (T := ret .prog (dataType 2 done)) (.plain .base (Nat.le_refl 0) fun h => no h) (fun h => no h) (.done rfl))⟩

/-- `(Vec2 x y)` -/
abbrev vec2 (x y : Term) : Term := app (atom (.ctor 0 0 [false, false])) (arg .many x (arg .many y done))
abbrev Vec2Type : Term := dataType 0 done

/-- **`p` is `(Vec2 (Vec2-x p) (Vec2-y p))`.** -/
theorem vec2_same {Γ : Ctx} {p : Term} (hp : Ok structs (typed Γ p Vec2Type)) : Ok structs (.same Γ p (vec2 (field 0 p) (field 1 p)) Vec2Type) := by
  have type {Γ : Ctx} : Ok structs (typed Γ Vec2Type type0) := call (T := Vec2.ty) (.data (D := Vec2) rfl) .argsDone .sort
  have x {v : Term} (hv : Ok structs (typed Γ v Vec2Type)) : Ok structs (typed Γ (field 0 v) (base .int)) :=
    .field (D := Vec2) (r := .type 0) rfl rfl hv rfl .here (fun h => by cases h) rfl .base
  have y {v : Term} (hv : Ok structs (typed Γ v Vec2Type)) : Ok structs (typed Γ (field 1 v) (base .int)) :=
    .field (D := Vec2) (r := .type 0) rfl rfl hv rfl (.later .here) (fun h => by cases h) rfl .base
  have made : Ok structs (typed Γ (vec2 (field 0 p) (field 1 p)) Vec2Type) :=
    call (.ctor (D := Vec2) (c := 0) rfl rfl) (.next (x hp) (.next (y hp) .argsDone)) type
  exact .sameFields (D := Vec2) rfl rfl rfl hp made rfl
    (.partsField (.sameRuns (x hp) (x made) (.symm (.field rfl rfl))) (.partsField (.sameRuns (y hp) (y made) (.symm (.field rfl rfl))) .partsDone))

/-- The same for each `(Couple a b)`. -/
abbrev pair (A B x y : Term) : Term :=
  app (atom (.ctor 1 0 [false, false, false, false])) (arg .erased A (arg .erased B (arg .many x (arg .many y done))))
abbrev CoupleType (A B : Term) : Term := dataType 1 (arg .erased A (arg .erased B done))

theorem pair_same {Γ : Ctx} {A B p : Term} (hA : Ok structs (typed Γ A type0)) (hB : Ok structs (typed Γ B type0))
    (hp : Ok structs (typed Γ p (CoupleType A B))) : Ok structs (.same Γ p (pair A B (field 2 p) (field 3 p)) (CoupleType A B)) := by
  have type : Ok structs (typed Γ (CoupleType A B) type0) := call (T := Couple.ty) (.data (D := Couple) rfl) (.argsErased hA (.argsErased hB .argsDone)) .sort
  have fields : (arg .erased A (arg .erased B done)).applyType Couple.ctors[0].ty = some (pi .many A (pi .many (B.shift 1) (ret .total ((CoupleType A B).shift 2)))) := by
    have one (t a : Term) : (t.rename (· + 1)).subst (single a) = t := shift_inst t a
    simp [Couple, Term.applyType, Term.inst, Term.subst, liftSubst, single, ownParams, Term.rename, one, shift, rename_rename]
    simp only [subst_rename]
    rw [rename_eq_subst]
    rfl
  have second {v : Term} : (B.shift 1).inst (field 2 v) = B := shift_inst _ _
  have there {v a S : Term} : FieldType v 3 ((pi .many (B.shift 1) S).inst a) 3 .many B := by
    rw [show (pi .many (B.shift 1) S).inst a = pi .many B (S.subst (liftSubst (single a))) from congrArg (fun A => pi .many A _) (shift_inst B a)]
    exact .here
  have x {v : Term} (hv : Ok structs (typed Γ v (CoupleType A B))) : Ok structs (typed Γ (field 2 v) A) :=
    .field (D := Couple) rfl rfl hv fields .here (fun h => by cases h) rfl hA
  have y {v : Term} (hv : Ok structs (typed Γ v (CoupleType A B))) : Ok structs (typed Γ (field 3 v) B) :=
    .field (D := Couple) rfl rfl hv fields (.later there) (fun h => by cases h) rfl hB
  have made : Ok structs (typed Γ (pair A B (field 2 p) (field 3 p)) (CoupleType A B)) := by
    refine call (T := Couple.ctors[0].ty) (.ctor (D := Couple) (c := 0) rfl rfl) (.argsErased hA (.argsErased hB ?_)) type
    rw [show Term.inst _ B = pi .many A (pi .many (B.shift 1) (ret .total ((CoupleType A B).shift 2))) from Option.some.inj fields]
    refine .next (x hp) (.next (by show Ok structs (typed Γ (field 3 p) ((B.shift 1).inst (field 2 p))); rw [second]; exact y hp) ?_)
    have back (t a b : Term) : ((t.shift 2).subst (liftSubst (single a))).subst (single b) = t := by
      simp only [shift, subst_rename, subst_subst]; exact subst_var t
    show Ok structs (.args .erased Γ done (ret .total ((((CoupleType A B).shift 2).subst (liftSubst (single _))).subst (single _))) _ .total Uses.none)
    rw [back]
    exact .argsDone
  exact .sameFields (D := Couple) rfl rfl rfl hp made fields
    (.partsField (.sameRuns (x hp) (x made) (.symm (.field rfl rfl)))
      (.partsField (by show Ok structs (.same Γ (field 3 p) _ ((B.shift 1).inst (field 2 p))); rw [second]; exact .sameRuns (y hp) (y made) (.symm (.field rfl rfl))) .partsDone))

/-! ## Equal lists -/

/-- `(Cons f Nil)` and `(Cons (lambda (x) (f x)) Nil)` are equal, for a variable `f` too. -/
theorem cons_same {Γ : Ctx} {f : Term} (hf : Ok containers (typed Γ f intToInt)) :
    Ok containers (.same Γ (consOf intToInt f (nil intToInt)) (consOf intToInt (wrapped f) (nil intToInt)) (listOf intToInt)) := by
  have here : Ok containers (typed (param intToInt :: Γ) (consOf intToInt (var 0) (nil intToInt)) (listOf intToInt)) :=
    call (.ctor (d := 0) (c := 1) (D := BuiltinList) rfl rfl) (.argsErased intToInt_type (.next (.var (p := .erased) (i := 0) (e := param intToInt) rfl rfl)
      (.next (nil_type intToInt_type) .argsDone))) (listType intToInt_type)
  exact .sameInside (wrapped_same hf) here

end Typekernel.Core
