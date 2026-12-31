import Typekernel.Check
import Typekernel.Examples

/-!
# Containers

Lists, pairs and vectors are ordinary declarations, not part of the kernel. The flags of a declaration say what a type parameter allows:

* `covariant`: a `(List Int)` is a `(List Number)`. This is right only if nobody can write an element.
* `exact`: untyped code may use a `(Vector Any)`, but no `(Vector Int)`, since it could write a string into it.
-/

namespace Typekernel.Core

open Term

abbrev pairOf (A B : Term) : Term := dataType 1 (arg .erased A (arg .erased B done))
abbrev vectorOf (A : Term) : Term := dataType 2 (arg .erased A done)
abbrev frozenOf (A : Term) : Term := dataType 3 (arg .erased A done)
abbrev tableOf (K V : Term) : Term := dataType 4 (arg .erased K (arg .erased V done))

/-- The built-in `(List a)`. Its elements never change, so it may get wider. -/
def BuiltinList : Data := { ListData with covariant := [true] }

/-- The built-in `(Pair a b)`, which is immutable. -/
def BuiltinPair : Data where
  ty := pi .erased type0 (pi .erased type0 (ret .total type0))
  ctors := [⟨pi .erased type0 (pi .erased type0 (pi .many (var 1) (pi .many (var 1) (ret .total (pairOf (var 3) (var 2)))))),
    [false, false, false, false]⟩]
  safe := true
  positive := [true, true]
  covariant := [true, true]
  group := 1

/-- `(Vector a)`: a fixed number of elements that can be written, so one box for each. -/
def Vector : Data where
  ty := pi .erased type0 (ret .total type0)
  ctors := [⟨pi .erased type0 (pi .many (listOf (boxOf (var 0))) (ret .total (vectorOf (var 1)))), [false, false]⟩]
  safe := true
  positive := [true]
  exact := [true]
  group := 2

/-- `(FrozenVector a)`: nobody can write it, so it may get wider and untyped code may read any of them. -/
def FrozenVector : Data where
  ty := pi .erased type0 (ret .total type0)
  ctors := [⟨pi .erased type0 (pi .many (listOf (var 0)) (ret .total (frozenOf (var 1)))), [false, false]⟩]
  safe := true
  positive := [true]
  covariant := [true]
  group := 3

/-- `(Table k v)`: functions that share a box which nobody else can reach. A table can grow, and as a mutable field its list of entries could
be overwritten by untyped code. A call can only add a key and a value. So a `(Table Any Any)` may enter `Any`. -/
def Table : Data where
  ty := pi .erased type0 (pi .erased type0 (ret .total type0))
  ctors := [⟨pi .erased type0 (pi .erased type0
    (pi .many (ret .prog (listOf (pairOf (var 1) (var 0))))
      (pi .many (pi .many (var 2) (pi .many (var 2) (ret .prog (base .void))))
        (pi .many (ret .prog (base .void)) (ret .total (tableOf (var 4) (var 3))))))), [false, false, false, false, false]⟩]
  safe := true
  exact := [true, true]
  group := 4

def containers : Module :=
  { data := fun | 0 => some BuiltinList | 1 => some BuiltinPair | 2 => some Vector | 3 => some FrozenVector | 4 => some Table | _ => none }

theorem builtinList_good {M : Module} (h : M.data 0 = some BuiltinList) : BuiltinList.ty.Closed ∧
    (BuiltinList.covariant.any id = true → ∀ C ∈ BuiltinList.ctors,
      CovariantCtor (M.before 1).data [] BuiltinList.ty BuiltinList.covariant C.ty C.cells) ∧
    ∃ l, ParamsOk (M.before 0) l [] BuiltinList.positive BuiltinList.ty ∧ ∀ C ∈ BuiltinList.ctors,
      C.ty.Closed ∧ CtorOk (M.before 0) (M.group 0) 0 BuiltinList l 0 [] [] [] BuiltinList.ty BuiltinList.positive C.ty C.cells := by
  have no {P : Prop} : false = true → P := fun h => by cases h
  refine ⟨fun i h => by simp [BuiltinList, ListData, Free] at h, fun _ C hC => ?_, 0, .positive rfl (Nat.le_refl 0) .done, fun C hC => ?_⟩
  all_goals
    simp only [BuiltinList, ListData, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl
  · exact .param (.fields .done)
  · exact .param (.fields (.field (T := pi .many (listOf (var 0)) (ret .total (listOf (var 1)))) (.var rfl)
      (.field (T := ret .total (listOf (var 0))) (.data (E := BuiltinList) (by simp [Module.before, h, BuiltinList, ListData]) rfl (.wide rfl (.var rfl) .done)) .done)))
  · exact ⟨fun i h => by simp [Free] at h, .positive rfl (.fields (.done rfl))⟩
  · exact ⟨fun i h => by simp [Free] at h, .positive rfl (.fields (.recursive (by decide) (.var rfl)
      (.recursive (by decide) (.group (E := BuiltinList) (by simp [Module.group, h, BuiltinList, ListData]) (fun _ => rfl) (.nested rfl (.var rfl) (fun _ h => no h) (.done (Nat.le_refl 0))))
        (.done rfl))))⟩

theorem containers_good : Accepted containers := by
  have no {P : Prop} : false = true → P := fun h => by cases h
  intro d D h
  match d with
  | 0 =>
    cases h; exact builtinList_good rfl
  | 1 =>
    cases h
    refine ⟨fun i h => by simp [BuiltinPair, Free] at h, fun _ C hC => ?_, 0,
      .positive rfl (Nat.le_refl 0) (.positive rfl (Nat.le_refl 0) .done), fun C hC => ?_⟩
    all_goals
      simp only [BuiltinPair, List.mem_cons, List.not_mem_nil, or_false] at hC
      subst hC
    · exact .param (.param (.fields (.field (T := pi .many (var 0) (ret .total (pairOf (var 2) (var 1)))) (.var rfl)
        (.field (T := ret .total (pairOf (var 1) (var 0))) (.var rfl) .done))))
    · exact ⟨fun i h => by simp [Free] at h, .positive rfl (.positive rfl (.fields (.recursive (by decide) (.var rfl)
        (.recursive (by decide) (.var rfl) (.done rfl)))))⟩
  | 2 =>
    cases h
    refine ⟨fun i h => by simp [Vector, Free] at h, fun h => no h, 0, .positive rfl (Nat.le_refl 0) .done, fun C hC => ?_⟩
    simp only [Vector, List.mem_cons, List.not_mem_nil, or_false] at hC
    subst hC
    exact ⟨fun i h => by simp [Free] at h, .positive rfl (.fields (.recursive (by decide)
      (.data (E := BuiltinList) rfl (fun _ => rfl) (.nested rfl (.boxOf (fun _ => .known (v := base .any) rfl rfl) (.var rfl)) (fun _ h => no h)
        (.done (Nat.le_refl 0)))) (.done rfl)))⟩
  | 3 =>
    cases h
    refine ⟨fun i h => by simp [FrozenVector, Free] at h, fun _ C hC => ?_, 0, .positive rfl (Nat.le_refl 0) .done, fun C hC => ?_⟩
    all_goals
      simp only [FrozenVector, List.mem_cons, List.not_mem_nil, or_false] at hC
      subst hC
    · exact .param (.fields (.field (T := ret .total (frozenOf (var 0))) (.data (E := BuiltinList) rfl rfl (.wide rfl (.var rfl) .done)) .done))
    · exact ⟨fun i h => by simp [Free] at h, .positive rfl (.fields (.recursive (by decide)
        (.data (E := BuiltinList) rfl (fun _ => rfl) (.nested rfl (.var rfl) (fun _ h => no h) (.done (Nat.le_refl 0)))) (.done rfl)))⟩
  | 4 =>
    cases h
    refine ⟨fun i h => by simp [Table, Free] at h, fun h => no h, 0, .fixed rfl .sort (.fixed rfl .sort .done), fun C hC => ?_⟩
    simp only [Table, List.mem_cons, List.not_mem_nil, or_false] at hC
    subst hC
    refine ⟨fun i h => by simp [Free] at h, .fixed rfl (.fixed rfl (.fields ?_))⟩
    have param {Γ : Ctx} (i : Nat) (h : Γ[i]? = some (.plain .erased type0)) :
        Ok (containers.before 4) (.term .erased Γ (var i) type0 .total Uses.none) := .var (p := .erased) h rfl
    have entries {Γ : Ctx} (hk : Γ[1]? = some (.plain .erased type0)) (hv : Γ[0]? = some (.plain .erased type0)) :
        Ok (containers.before 4) (.term .erased Γ (listOf (pairOf (var 1) (var 0))) type0 .total Uses.none) :=
      .app (.data (d := 0) (D := BuiltinList) rfl) (.argsErased (.app (.data (d := 1) (D := BuiltinPair) rfl)
        (.argsErased (param 1 hk) (.argsErased (param 0 hv) .argsDone)) (.runsTotal (by types))) .argsDone) (.runsTotal (by types))
    have isAny {Γ : Ctx} {i : Nat} (h : Γ[i]? = some (.param type0 true)) : Equal Γ (var i) (base .any) := .known (v := base .any) h rfl
    refine .field (.tele (.teleRet (entries rfl rfl))) (Nat.le_refl 0) (fun _ => .safeRet (.safeData (D := BuiltinList) rfl rfl
      (.safeArgsArg (.safeData (D := BuiltinPair) rfl rfl (.safeArgsArg (.safeEqual (isAny rfl) .safeBase) (fun h => no h)
        (.safeArgsArg (.safeEqual (isAny rfl) .safeBase) (fun h => no h) .safeArgsDone))) (fun h => no h) .safeArgsDone))) ?_
    refine .field (.tele (.telePi (param 2 rfl) (.telePi (param 2 rfl) (.teleRet (l := 0) .base)))) (Nat.le_refl 0) (fun _ => ?_)
      (.field (.tele (.teleRet (l := 0) .base)) (Nat.le_refl 0) (fun _ => .safeRet .safeBase) (.done rfl))
    -- For a safe table, both parameters are `Any`, so untyped code may call this function.
    exact .safeEqual (.bind (e := .plain .many type0) rfl (isAny rfl) (.bind (e := .plain .many type0) rfl (isAny rfl) .refl))
      (.safePi (.safePi (.safeRet .safeBase)))
  | n + 5 => cases h

/-! ## What untyped code may use -/

/-- A `(Vector Any)` may enter `Any`. -/
theorem anyVector_safe {Γ : Ctx} : Ok containers (.anySafe Γ (vectorOf (base .any))) :=
  .safeData (D := Vector) rfl rfl (.safeArgsArg .safeBase (fun _ => .refl) .safeArgsDone)

/-- A `(Vector Int)` may not: untyped code would write a string into it. -/
theorem ints_refused {Γ : Ctx} : ¬ Ok containers (.anySafe Γ (vectorOf (base .int))) := by
  intro h
  obtain ⟨_, steps, form⟩ := safe_form h
  obtain ⟨_, rfl, inner⟩ := data_steps steps
  obtain ⟨_, _, rfl, hA, _⟩ := Steps.node_inv rfl inner
  rw [hA.atom_inv] at form
  cases form with
  | data hD forms =>
    cases hD
    cases forms with
    | arg _ _ isAny => cases (isAny rfl).atom_inv

/-- A `(Table Any Any)` may, and `(table? x)` gives one. -/
theorem anyTable_safe {Γ : Ctx} : Ok containers (.anySafe Γ (tableOf (base .any) (base .any))) :=
  .safeData (D := Table) rfl rfl (.safeArgsArg .safeBase (fun _ => .refl) (.safeArgsArg .safeBase (fun _ => .refl) .safeArgsDone))

/-- A `(FrozenVector Int)` may, since nobody can write it. -/
theorem frozenInts_safe {Γ : Ctx} : Ok containers (.anySafe Γ (frozenOf (base .int))) :=
  .safeData (D := FrozenVector) rfl rfl (.safeArgsArg .safeBase (fun h => by cases h) .safeArgsDone)

/-! ## Wider lists -/

theorem listType {Γ : Ctx} {A : Term} (hA : Ok containers (.term .erased Γ A type0 .total Uses.none)) :
    Ok containers (.term .erased Γ (listOf A) type0 .total Uses.none) :=
  .app (.data (M := containers) (d := 0) (D := BuiltinList) rfl) (.argsErased hA .argsDone) (.runsTotal (by types))

/-- A `(List Int)` is a `(List Number)`. -/
theorem ints_wider {Γ : Ctx} : Ok containers (.wide Γ (listOf (base .int)) (listOf (base .number))) :=
  .wideData (D := BuiltinList) rfl rfl (.wideArgsWide rfl (.wideSub (.subBase rfl)) .wideArgsDone)

/-- A vector that claims to be `covariant` is refused. As a `(Vector Number)`, a `(Vector Int)` would get floats. -/
theorem covariantVector_refused : ¬ Accepted
    { data := fun | 0 => some { BuiltinList with group := 0 } | 2 => some { Vector with covariant := [true] } | _ => none } := by
  intro h
  have made := (h 2 _ rfl).2.1 rfl _ (.head _)
  cases made with
  | param made =>
    cases made with
    | fields made =>
      generalize hX : pi .many (listOf (boxOf (var 0))) (ret .total (vectorOf (var 1))) = X at made
      generalize hc : [false] = cells at made
      cases made with
      | done => cases hX
      | cell => cases hc
      | field hA =>
        obtain ⟨_, same, _⟩ := Term.bind.inj hX
        subst same
        have free {i : Nat} (h : ∀ j, [true][j]? = some true → ¬ Free j (Term.boxOf (var i))) (hi : i = 0) : False := h 0 rfl (.inl hi.symm)
        cases hA with
        | plain h => exact h 0 rfl (.inr (.inl (.inl rfl)))
        | data _ _ hp =>
          cases hp with
          | same h => exact free h rfl
          | wide _ hb => cases hb with | plain h => exact free h rfl

/-- `(ann (list 7) (List Any))` -/
def widened : Term := up (listOf (base .any)) (consOf (base .int) (int 7) (nil (base .int)))

theorem widened_accepted : ∃ U, Ok containers (.term .runtime [] widened (listOf (base .any)) .prog U) := by
  have none := Ok.app (M := containers) (p := .runtime) (Γ := []) (B := listOf (base .int)) (.ctor (d := 0) (c := 0) (D := BuiltinList) rfl rfl)
    (.argsErased .base .argsDone) (.runsTotal (by types))
  have one := Ok.app (M := containers) (p := .runtime) (Γ := []) (B := listOf (base .int)) (.ctor (d := 0) (c := 1) (D := BuiltinList) rfl rfl)
    (.argsErased .base (.argsTotal (π := .many) (by decide) (.lit (l := .int 7)) (.argsTotal (π := .many) (by decide) none .argsDone))) (.runsTotal (by types))
  exact ⟨_, .widen one (.wideData (D := BuiltinList) rfl rfl (.wideArgsWide rfl (.wideSub (.subAny .base .safeBase)) .wideArgsDone)) (listType .base)⟩

theorem widened_never_wrong (n : Nat) : widened.run n ≠ .wrong := by
  obtain ⟨_, h⟩ := widened_accepted
  exact Live.never_wrong containers_good h n

/-! ## Tests on an `Any` -/

/-- After `(list? x)`, `x` is a `(List Any)`; after `(vector? x)`, a `(Vector Any)`. -/
theorem narrowed {d : Nat} {D : Data} {ps : Term} (hD : containers.data d = some D) (args : anyArgs D.ty D.covariant D.exact = some ps)
    (ty : ∀ Γ, Ok containers (.term .erased Γ (dataType d ps) type0 .total Uses.none)) :
    ∃ U, Ok containers (.term .runtime [⟨.erased, eq (base .bool) (app (atom (.isData d)) (arg .many (var 0) done)) yes, none, false, false⟩,
      ⟨.many, base .any, none, false, false⟩] (down (dataType d ps) (var 1) (var 0)) (dataType d ps) .prog U) := by
  let x : Entry := ⟨.many, base .any, none, false, false⟩
  let passed : Entry := ⟨.erased, eq (base .bool) (app (atom (.isData d)) (arg .many (var 0) done)) yes, none, false, false⟩
  exact ⟨_, .downData (Γ := [passed, x]) (x := var 1) (q := var 0) hD args (.var (i := 1) (e := x) rfl rfl)
    (.var (p := .erased) (i := 0) (e := passed) rfl rfl) (.runsProg (l := 0) (ty _))⟩

example : anyArgs BuiltinList.ty BuiltinList.covariant BuiltinList.exact = some (arg .erased (base .any) done) := rfl
example : anyArgs Vector.ty Vector.covariant Vector.exact = some (arg .erased (base .any) done) := rfl
example : anyArgs Table.ty Table.covariant Table.exact = some (arg .erased (base .any) (arg .erased (base .any) done)) := rfl

/-! ## A table -/

abbrev entriesOf (k v : Nat) : Term := listOf (pairOf (var k) (var v))
abbrev runPrim (p : Prim) (as : Term) : Term := node (.app .prog) (prim p) as

/-- ```text
(define: (make-table) (All (k v) (-> () (Table k v)))
  (let ([b (box '())])
    (Table (lambda () (unbox b)) (lambda (key value) (set-box! b (cons (cons key value) (unbox b)))) (lambda () (set-box! b '())))))
``` -/
def makeTable : Term :=
  lam .erased type0 (lam .erased type0 (body .prog
    (letRun .many false (boxOf (entriesOf 1 0)) (runPrim .box (arg .erased (entriesOf 1 0) (arg .many (nil (pairOf (var 1) (var 0))) done)))
      (app (atom (.ctor 4 0 [false, false, false, false, false])) (arg .erased (var 2) (arg .erased (var 1)
        (arg .many (body .prog (runPrim .unbox (arg .erased (entriesOf 2 1) (arg .many (var 0) done))))
          (arg .many (lam .many (var 2) (lam .many (var 2) (body .prog (runPrim .setBox (arg .erased (entriesOf 4 3) (arg .many (var 2)
              (arg .many (node (.app .prog) (atom (.ctor 0 1 [false, false, false])) (arg .erased (pairOf (var 4) (var 3))
                (arg .many (app (atom (.ctor 1 0 [false, false, false, false])) (arg .erased (var 4) (arg .erased (var 3)
                    (arg .many (var 1) (arg .many (var 0) done)))))
                  (arg .many (runPrim .unbox (arg .erased (entriesOf 4 3) (arg .many (var 2) done))) done)))) done)))))))
            (arg .many (body .prog (runPrim .setBox (arg .erased (entriesOf 2 1) (arg .many (var 0)
              (arg .many (nil (pairOf (var 2) (var 1))) done))))) done)))))))))

abbrev makeTableType : Term := pi .erased type0 (pi .erased type0 (ret .prog (tableOf (var 1) (var 0))))

theorem makeTable_accepted : ∃ U, Ok containers (.term .runtime [] makeTable makeTableType .total U) := by
  let type : Entry := ⟨.erased, type0, none, false, false⟩
  let shared : Entry := ⟨.many, boxOf (entriesOf 1 0), none, false, false⟩
  let key : Entry := ⟨.many, var 2, none, false, false⟩
  have param {Γ : Ctx} (i : Nat) (h : Γ[i]? = some type) : Ok containers (.term .erased Γ (var i) type0 .total Uses.none) :=
    .var (p := .erased) h rfl
  have pair {Γ : Ctx} (k v : Nat) (hk : Γ[k]? = some type) (hv : Γ[v]? = some type) :
      Ok containers (.term .erased Γ (pairOf (var k) (var v)) type0 .total Uses.none) :=
    .app (.data (d := 1) (D := BuiltinPair) rfl) (.argsErased (param k hk) (.argsErased (param v hv) .argsDone)) (.runsTotal (by types))
  have entries {Γ : Ctx} (k v : Nat) (hk : Γ[k]? = some type) (hv : Γ[v]? = some type) :
      Ok containers (.term .erased Γ (entriesOf k v) type0 .total Uses.none) := listType (pair k v hk hv)
  have void {Γ : Ctx} : Ok containers (.runs Γ (base .void) .prog) := .runsProg (l := 0) .base
  have empty {Γ : Ctx} (k v : Nat) (hk : Γ[k]? = some type) (hv : Γ[v]? = some type) :=
    Ok.app (M := containers) (p := .runtime) (Γ := Γ) (B := entriesOf k v) (.ctor (d := 0) (c := 0) (D := BuiltinList) rfl rfl)
      (.argsErased (pair k v hk hv) .argsDone) (.runsTotal (entries k v hk hv))
  have made := Ok.app (M := containers) (p := .runtime) (Γ := [type, type]) (T := Prim.ty .box) (B := boxOf (entriesOf 1 0)) (δ := .total) .prim
    (.argsErased (entries 1 0 rfl rfl) (.argsTotal (π := .many) (by decide) (empty 1 0 rfl rfl) .argsDone))
    (.runsProg (l := 0) (.boxOf (entries 1 0 rfl rfl)))
  have readAll := Ok.app (M := containers) (p := .runtime) (Γ := [shared, type, type]) (T := Prim.ty .unbox) (B := entriesOf 2 1) (δ := .total) .prim
    (.argsErased (entries 2 1 rfl rfl) (.argsTotal (π := .many) (by decide) (.var (i := 0) (e := shared) rfl rfl) .argsDone))
    (.runsProg (l := 0) (entries 2 1 rfl rfl))
  have old := Ok.app (M := containers) (p := .runtime) (Γ := [key, key, shared, type, type]) (T := Prim.ty .unbox) (B := entriesOf 4 3)
    (δ := .total) .prim (.argsErased (entries 4 3 rfl rfl) (.argsTotal (π := .many) (by decide) (.var (i := 2) (e := shared) rfl rfl) .argsDone))
    (.runsProg (l := 0) (entries 4 3 rfl rfl))
  have entry := Ok.app (M := containers) (p := .runtime) (Γ := [key, key, shared, type, type]) (B := pairOf (var 4) (var 3))
    (.ctor (d := 1) (c := 0) (D := BuiltinPair) rfl rfl) (.argsErased (param 4 rfl) (.argsErased (param 3 rfl)
      (.argsTotal (π := .many) (by decide) (.var (i := 1) (e := key) rfl rfl)
        (.argsTotal (π := .many) (by decide) (.var (i := 0) (e := key) rfl rfl) .argsDone)))) (.runsTotal (by types))
  have longer := Ok.app (M := containers) (p := .runtime) (Γ := [key, key, shared, type, type]) (B := entriesOf 4 3) (δ := .total)
    (.ctor (d := 0) (c := 1) (D := BuiltinList) rfl rfl) (.argsErased (pair 4 3 rfl rfl) (.argsTotal (π := .many) (by decide) entry
      (.argsProg (π := .many) (T := ret .total (entriesOf 4 3)) (by decide) old .argsDone))) (.runsProg (l := 0) (entries 4 3 rfl rfl))
  have insert := Ok.app (M := containers) (p := .runtime) (Γ := [key, key, shared, type, type]) (T := Prim.ty .setBox) (B := base .void)
    (δ := .total) .prim (.argsErased (entries 4 3 rfl rfl) (.argsTotal (π := .many) (by decide) (.var (i := 2) (e := shared) rfl rfl)
      (.argsProg (π := .many) (T := ret .prog (base .void)) (by decide) longer .argsDone))) void
  have clear := Ok.app (M := containers) (p := .runtime) (Γ := [shared, type, type]) (T := Prim.ty .setBox) (B := base .void) (δ := .total) .prim
    (.argsErased (entries 2 1 rfl rfl) (.argsTotal (π := .many) (by decide) (.var (i := 0) (e := shared) rfl rfl)
      (.argsTotal (π := .many) (by decide) (empty 2 1 rfl rfl) .argsDone))) void
  have readAll := Ok.lam (T := ret .prog (entriesOf 2 1)) (.teleRet (entries 2 1 rfl rfl)) (.lamsBody readAll rfl)
  have insert := Ok.lam (T := pi .many (var 2) (pi .many (var 2) (ret .prog (base .void))))
    (.telePi (param 2 rfl) (.telePi (param 2 rfl) (.teleRet (l := 0) .base))) (.lamsLam (.lamsLam (.lamsBody insert rfl) rfl) rfl)
  have clear := Ok.lam (T := ret .prog (base .void)) (.teleRet (l := 0) .base) (.lamsBody clear rfl)
  have table {Γ : Ctx} (k v : Nat) (hk : Γ[k]? = some type) (hv : Γ[v]? = some type) :
      Ok containers (.term .erased Γ (tableOf (var k) (var v)) type0 .total Uses.none) :=
    .app (.data (d := 4) (D := Table) rfl) (.argsErased (param k hk) (.argsErased (param v hv) .argsDone)) (.runsTotal (by types))
  have result := Ok.app (M := containers) (p := .runtime) (Γ := [shared, type, type]) (B := tableOf (var 2) (var 1))
    (.ctor (d := 4) (c := 0) (D := Table) rfl rfl) (.argsErased (param 2 rfl) (.argsErased (param 1 rfl)
      (.argsTotal (π := .many) (by decide) readAll (.argsTotal (π := .many) (by decide) insert (.argsTotal (π := .many) (by decide) clear .argsDone)))))
    (.runsTotal (by types))
  have all := Ok.letProg (π := .many) (l := 0) (B := tableOf (var 1) (var 0)) (by decide) (.boxOf (entries 1 0 rfl rfl)) made result rfl
    (.runsProg (l := 0) (table 1 0 rfl rfl))
  exact ⟨_, .lam (.telePi .sort (.telePi .sort (.teleRet (table 1 0 rfl rfl)))) (.lamsLam (.lamsLam (.lamsBody all rfl) rfl) rfl)⟩

/-- Adds the key 7 with the value 8, and reads the value of the first entry. -/
def useTable : Term :=
  let int := base .int
  let nothing := eq (base .bool) yes yes
  letRun .many false (tableOf int int) (node (.app .prog) makeTable (arg .erased int (arg .erased int done)))
    (letRun .many false (base .void) (node (.app .prog) (field 3 (var 0)) (arg .many (Term.lit (.int 7)) (arg .many (Term.lit (.int 8)) done)))
      (mat 1 (node (.app .prog) (field 2 (var 1)) done)
        (case (lam .erased nothing (body .prog (Term.lit (.int 0))))
          (case (lam .many (pairOf int int) (lam .many (listOf (pairOf int int)) (lam .erased nothing (body .prog (field 3 (var 2)))))) done))))

#guard useTable.shown = .value (.int 8)

end Typekernel.Core
