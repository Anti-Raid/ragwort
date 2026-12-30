import Typekernel.Declared
import Typekernel.Consistent

/-!
# Equality that knows types: types that contain themselves

A type means a relation: it says which terms are equal. For a type that contains itself, such as a list, `Within` builds that relation from
finitely many constructors. This file shows that it is symmetric and transitive, and that equal types have the same one.

`sized n a b` also says that `a` and `b` have the size `n`, which counts constructors inside of each other. So each part of a value is smaller
than the value, and equal values have parts of equal size.
-/

namespace Typekernel.Core

set_option linter.unusedSectionVars false

open Term

abbrev Rel := Term → Term → Prop

@[ext] structure Meaning where
  sized : Nat → Rel

def Meaning.rel (P : Meaning) : Rel := fun a b => ∃ n, P.sized n a b

instance : CoeFun Meaning fun _ => Rel := ⟨Meaning.rel⟩

/-- Equality with sizes: symmetric, transitive, and evaluation does not leave it. Equal terms have one size. -/
structure Graded (P : Meaning) : Prop where
  symm : ∀ {n a b}, P.sized n a b → P.sized n b a
  trans : ∀ {n m a b c}, P.sized n a b → P.sized m b c → n = m ∧ P.sized n a c
  move : ∀ {n a a' b}, P.sized n a b → Join a a' → P.sized n a' b
  /-- A literal has no parts. -/
  lit : ∀ {n a b l}, P.sized n a b → Steps a (lit l) → n = 0

section
variable {P : Meaning} (h : Graded P)
include h

theorem Graded.left {n : Nat} {a b : Term} (hab : P.sized n a b) : P.sized n a a := (h.trans hab (h.symm hab)).2
theorem Graded.right {n : Nat} {a b : Term} (hab : P.sized n a b) : P.sized n b b := h.left (h.symm hab)
theorem Graded.join {n : Nat} {a a' b b' : Term} (hab : P.sized n a b) (ja : Join a a') (jb : Join b b') : P.sized n a' b' :=
  h.symm (h.move (h.symm (h.move hab ja)) jb)
end

/-- Types whose meaning is known without the data types that are being explained. -/
abbrev Leaves := Term → Meaning → Prop

def Leaves.None (K : Leaves) (A : Term) : Prop := ∀ P, ¬ K A P

inductive Claimed where
  | term (n : Nat) (A a b : Term)
  | fields (n : Nat) (T fs gs : Term)
  /-- `k` and `k'` give the results of two total functions of the type `T` for each list of arguments. -/
  | calls (T : Term) (k k' : Term → Term)

variable [Decls]

/-- `Within K (.term n A a b)`: a finite number of steps shows that `a` and `b` are equal at `A`, with the size `n`. The parameters of a
constructor exist only in types, so they are not compared. -/
inductive Within (K : Leaves) : Claimed → Prop where
  | leaf {A P n a b} : K A P → P.sized n a b → Within K (.term n A a b)
  | nil {A B r a b} : Join A (Term.node .nullable B r) → Steps a (lit .nil) → Steps b (lit .nil) → Within K (.term 0 A a b)
  | some {A B r n a b} : Join A (Term.node .nullable B r) → Within K (.term n B a b) → Within K (.term n A a b)
  | data {A d D ps qs qs' c C n fs gs a b} : Join A (dataType d ps) → IsArgs ps → Decls.data d = some D → D.ctors[c]? = some C →
      IsArgs qs → IsArgs qs' → qs.argCount = ps.argCount → qs'.argCount = ps.argCount →
      Join a (app (atom (.ctor d c C.cells)) (append qs fs)) → Join b (app (atom (.ctor d c C.cells)) (append qs' gs)) →
      Within K (.fields n (C.fieldsFor ps) fs gs) → Within K (.term (n + 1) A a b)
  /-- Total code cannot call a program, so any two functions will do. -/
  | function {A U a b} : Join A U → FunType .prog U → IsFunction a → IsFunction b → Within K (.term 0 A a b)
  | total {A U a b} : Join A U → FunType .total U → IsFunction a → IsFunction b →
      Within K (.calls U (fun as => app a as) fun as => app b as) → Within K (.term 0 A a b)
  | callsEnd {T B r n k k'} : Join T (node (.ret .total) B r) → Within K (.term n B (k done) (k' done)) → Within K (.calls T k k')
  /-- What the function takes has to be a leaf: a type that is explained here must not stand to the left of a total arrow. -/
  | callsPi {T π A U P k k'} : Join T (Term.pi π A U) → K A P →
      (∀ a b, P a b → Within K (.calls (U.inst a) (fun as => k (arg π a as)) fun as => k' (arg π b as))) → Within K (.calls T k k')
  | fieldsEnd {T ε B r} : Join T (node (.ret ε) B r) → Within K (.fields 0 T done done)
  | fieldsCons {T π A U n m a b rest rest'} : Join T (Term.pi π A U) → Within K (.term n A a b) → Within K (.fields m (U.inst a) rest rest') →
      Within K (.fields (max n m) T (arg π a rest) (arg π b rest'))
  | fieldsCell {T A U a b m rest rest' n} : Join T (Term.bind .cell A U) → Steps a (address n) → Steps b (address n) →
      Within K (.fields m (U.inst a) rest rest') → Within K (.fields m T (arg .many a rest) (arg .many b rest'))

inductive Covering where
  | type (A A' : Term)
  | fields (T T' : Term)
  /-- What programs of the types `T` and `T'` take and return. -/
  | calls (T T' : Term)
  /-- What total functions of the types `T` and `T'` return. -/
  | total (T T' : Term)

/-- Two types are equal, and everything inside of them is a leaf or a pair of data types from `J`. -/
inductive Covered (K : Leaves) (J : Rel) : Covering → Prop where
  | leaf {A A' P} : K A P → K A' P → Covered K J (.type A A')
  | data {A A'} : J A A' → Covered K J (.type A A')
  | nullable {A A' B B' r r'} : Join A (Term.node .nullable B r) → Join A' (Term.node .nullable B' r') →
      Covered K J (.type B B') → Covered K J (.type A A')
  | function {A A' U U'} : Join A U → Join A' U' → FunType .prog U → FunType .prog U' → Covered K J (.calls U U') →
      Covered K J (.type A A')
  | callsEnd {T T' B B' r r'} : Join T (Term.node (.ret .prog) B r) → Join T' (Term.node (.ret .prog) B' r') → Covered K J (.type B B') →
      Covered K J (.calls T T')
  | callsPi {T T' π A A' U U'} : Join T (Term.pi π A U) → Join T' (Term.pi π A' U') → Covered K J (.type A A') →
      (∀ n a b, Within K (.term n A a b) ∨ Within K (.term n A' b a) → Covered K J (.calls (U.inst a) (U'.inst b))) → Covered K J (.calls T T')
  | total {A A' U U'} : Join A U → Join A' U' → FunType .total U → FunType .total U' → Covered K J (.total U U') →
      Covered K J (.type A A')
  | totalEnd {T T' B B' r r'} : Join T (Term.node (.ret .total) B r) → Join T' (Term.node (.ret .total) B' r') → Covered K J (.type B B') →
      Covered K J (.total T T')
  | totalPi {T T' π A A' U U' P} : Join T (Term.pi π A U) → Join T' (Term.pi π A' U') → K A P → K A' P →
      (∀ a b, P a b → Covered K J (.total (U.inst a) (U'.inst b))) → Covered K J (.total T T')
  | fieldsEnd {T T' ε B B' r r'} : Join T (node (.ret ε) B r) → Join T' (node (.ret ε) B' r') → Covered K J (.fields T T')
  | fieldsPi {T T' π A A' U U'} : Join T (Term.pi π A U) → Join T' (Term.pi π A' U') → Covered K J (.type A A') →
      (∀ n a b, Within K (.term n A a b) ∨ Within K (.term n A' b a) → Covered K J (.fields (U.inst a) (U'.inst b))) → Covered K J (.fields T T')
  /-- The later types do not depend on the address of a mutable field. -/
  | fieldsCell {T T' A A' U U' V V'} : Join T (Term.bind .cell A U) → Join T' (Term.bind .cell A' U') → (∀ a, Join (U.inst a) V) →
      (∀ a, Join (U'.inst a) V') → Covered K J (.type A A') → Covered K J (.fields V V') → Covered K J (.fields T T')

/-- Two types that are equal because of their form, and not as leaves. -/
inductive Structural (K : Leaves) (J : Rel) : Term → Term → Prop where
  | data {A A'} : J A A' → Structural K J A A'
  | nullable {A A' B B' r r'} : Join A (Term.node .nullable B r) → Join A' (Term.node .nullable B' r') → Covered K J (.type B B') → Structural K J A A'
  | function {A A' U U'} : Join A U → Join A' U' → FunType .prog U → FunType .prog U' → Structural K J A A'
  | total {A A' U U'} : Join A U → Join A' U' → FunType .total U → FunType .total U' → Covered K J (.total U U') → Structural K J A A'

/-- `J` relates equal data types, and for each pair everything inside is equal too. -/
structure Closed (K : Leaves) (J : Rel) : Prop where
  leaf {A B P} : K A P → Join A B → K B P
  join {A A' B B'} : J A A' → Join A B → Join A' B' → J B B'
  symm {A A'} : J A A' → J A' A
  left {A A'} : J A A' → J A A
  data {A A'} : J A A' → ∃ d D ps ps', Join A (dataType d ps) ∧ Join A' (dataType d ps') ∧ IsArgs ps ∧ IsArgs ps' ∧
    Decls.data d = some D ∧ D.ty.pis = ps.argCount ∧ D.ty.pis = ps'.argCount ∧
    ∀ (c : Nat) (C : Ctor), D.ctors[c]? = some C → Covered K J (.fields (C.fieldsFor ps) (C.fieldsFor ps'))

/-- A type can be a leaf and a data type from `J` at once. Then both have to give the same relation. -/
structure Contained (K : Leaves) (J : Rel) : Prop extends Closed K J where
  consistent {A P n a b} : K A P → Within K (.term n A a b) → P.sized n a b
  swap {A A' P n a b} : K A P → Covered K J (.type A A') → P.sized n a b → Within K (.term n A' b a)

section
variable {K K' : Leaves} {J J' : Rel}

theorem Closed.none (h : Closed K J) {A B : Term} (hA : K.None A) (j : Join A B) : K.None B := fun P hP => hA P (h.leaf hP j.symm)

/-! ### Evaluation -/

theorem Within.join (h : Closed K J) {n : Nat} {A B a b : Term} (hw : Within K (.term n A a b)) (j : Join A B) : Within K (.term n B a b) := by
  cases hw with
  | leaf hK ha => exact .leaf (h.leaf hK j) ha
  | nil j' ha hb => exact .nil (j.symm.trans j') ha hb
  | some j' ha => exact .some (j.symm.trans j') ha
  | data j' hp hD hC h1 h2 h3 h4 ha hb hf => exact .data (j.symm.trans j') hp hD hC h1 h2 h3 h4 ha hb hf
  | function j' hp ha hb => exact .function (j.symm.trans j') hp ha hb
  | total j' hp ha hb hc => exact .total (j.symm.trans j') hp ha hb hc

theorem Within.joinCalls {T U : Term} {k k' : Term → Term} (hw : Within K (.calls T k k')) (j : Join T U) : Within K (.calls U k k') := by
  cases hw with
  | callsEnd j' hB => exact .callsEnd (j.symm.trans j') hB
  | callsPi j' hK hU => exact .callsPi (j.symm.trans j') hK hU

theorem Within.joinFields {n : Nat} {T U fs gs : Term} (hw : Within K (.fields n T fs gs)) (j : Join T U) : Within K (.fields n U fs gs) := by
  cases hw with
  | fieldsEnd j' => exact .fieldsEnd (j.symm.trans j')
  | fieldsCons j' ha hr => exact .fieldsCons (j.symm.trans j') ha hr
  | fieldsCell j' ha hb hr => exact .fieldsCell (j.symm.trans j') ha hb hr

/-- Evaluation of the terms changes nothing. -/
theorem Within.value (hg : ∀ A P, K A P → Graded P) {g : Claimed} (hw : Within K g) :
    match g with
    | .term n A a b => ∀ a' b', Join a a' → Join b b' → Within K (.term n A a' b')
    | .calls T k k' => ∀ h h', (∀ as, Join (k as) (h as)) → (∀ as, Join (k' as) (h' as)) → Within K (.calls T h h')
    | .fields n T fs gs => ∀ fs' gs', IsArgs fs' → IsArgs gs' → Join fs fs' → Join gs gs' → Within K (.fields n T fs' gs') := by
  induction hw with
  | leaf h ha => exact fun a' b' j j' => .leaf h ((hg _ _ h).join ha j j')
  | nil j' ha hb => exact fun a' b' ja jb => .nil j' (ja.atom ha) (jb.atom hb)
  | some j' _ ih => exact fun a' b' ja jb => .some j' (ih a' b' ja jb)
  | data j' hp hD hC h1 h2 h3 h4 ha hb hf _ => exact fun a' b' ja jb => .data j' hp hD hC h1 h2 h3 h4 (ja.symm.trans ha) (jb.symm.trans hb) hf
  | function j' hp ha hb => exact fun a' b' ja jb => .function j' hp (ha.join ja) (hb.join jb)
  | total j' hp ha hb _ ih =>
    exact fun a' b' ja jb => .total j' hp (ha.join ja) (hb.join jb) (ih _ _ (fun _ => ja.node (.refl _)) fun _ => jb.node (.refl _))
  | callsEnd j' _ ih => exact fun h h' j1 j2 => .callsEnd j' (ih _ _ (j1 _) (j2 _))
  | callsPi j' hA _ ih => exact fun h h' j1 j2 => .callsPi j' hA fun a b hab => ih a b hab _ _ (fun _ => j1 _) fun _ => j2 _
  | fieldsEnd j =>
    intro fs' gs' i i' s s'
    cases i with
    | arg => exact absurd s Join.done_arg
    | done =>
      cases i' with
      | arg => exact absurd s' Join.done_arg
      | done => exact .fieldsEnd j
  | @fieldsCons _ _ _ U _ _ _ _ _ _ j _ _ iha ihr =>
    intro fs' gs' i i' s s'
    cases i with
    | done => exact absurd s.symm Join.done_arg
    | arg i =>
      cases i' with
      | done => exact absurd s'.symm Join.done_arg
      | arg i' =>
        obtain ⟨rfl, sa, sr⟩ := s.arg_inv
        obtain ⟨rfl, sb, sr'⟩ := s'.arg_inv
        exact .fieldsCons j (iha _ _ sa sb) ((ihr _ _ i i' sr sr').joinFields (join_inst U sa))
  | @fieldsCell _ _ U _ _ _ _ _ _ j ha hb _ ihr =>
    intro fs' gs' i i' s s'
    cases i with
    | done => exact absurd s.symm Join.done_arg
    | arg i =>
      cases i' with
      | done => exact absurd s'.symm Join.done_arg
      | arg i' =>
        obtain ⟨rfl, sa, sr⟩ := s.arg_inv
        obtain ⟨rfl, sb, sr'⟩ := s'.arg_inv
        exact .fieldsCell j (sa.atom ha) (sb.atom hb) ((ihr _ _ i i' sr sr').joinFields (join_inst U sa))

theorem Within.isArgs {g : Claimed} (hw : Within K g) :
    match g with
    | .fields _ _ fs gs => IsArgs fs ∧ IsArgs gs
    | _ => True := by
  induction hw with
  | fieldsEnd => exact ⟨.done, .done⟩
  | fieldsCons _ _ _ _ ih | fieldsCell _ _ _ _ ih => exact ⟨.arg ih.1, .arg ih.2⟩
  | _ => trivial

theorem Within.lit_size (hg : ∀ A P, K A P → Graded P) {g : Claimed} (hw : Within K g) :
    match g with
    | .term n _ a _ => ∀ l, Steps a (lit l) → n = 0
    | _ => True := by
  induction hw with
  | leaf h ha => exact fun l hl => (hg _ _ h).lit ha hl
  | nil | function | total => exact fun _ _ => rfl
  | some _ _ ih => exact ih
  | data _ _ _ _ _ _ _ _ ha =>
    intro l hl
    obtain ⟨x, h1, h2⟩ := ha
    obtain ⟨_, rfl, _⟩ := h2.ctor_inv
    obtain ⟨y, h3, h4⟩ := h1.meet hl
    obtain ⟨_, rfl, _⟩ := h3.ctor_inv
    cases h4.atom_inv
  | _ => trivial

/-! ### What a type of a known form says -/

section
variable {A A' : Term}

theorem Within.of_nullable (h : Closed K J) {n : Nat} {a b B r : Term} (hw : Within K (.term n A a b)) (hn : K.None A) (j : Join A (Term.node .nullable B r)) :
    (n = 0 ∧ Steps a (lit .nil) ∧ Steps b (lit .nil)) ∨ Within K (.term n B a b) := by
  cases hw with
  | leaf hK => exact absurd hK (hn _)
  | nil _ ha hb => exact .inl ⟨rfl, ha, hb⟩
  | some j' ha => exact .inr (ha.join h (j'.symm.trans j).nullable_inv)
  | data j' => exact absurd (j.symm.trans j') Join.nullable_data
  | function j' hp | total j' hp => obtain ⟨_, he⟩ := hp.ending; exact absurd (j'.symm.trans j) (ending_not_nullable he)

theorem Within.of_data {n d : Nat} {D : Data} {a b ps : Term} (hw : Within K (.term n A a b)) (hn : K.None A) (j : Join A (dataType d ps)) (hp : IsArgs ps)
    (hD : Decls.data d = Option.some D) : ∃ (c : Nat) (C : Ctor) (qs qs' fs gs : Term) (m : Nat), n = m + 1 ∧ D.ctors[c]? = Option.some C ∧ IsArgs qs ∧ IsArgs qs' ∧
      qs.argCount = ps.argCount ∧ qs'.argCount = ps.argCount ∧ Join a (app (atom (.ctor d c C.cells)) (append qs fs)) ∧
      Join b (app (atom (.ctor d c C.cells)) (append qs' gs)) ∧ Within K (.fields m (C.fieldsFor ps) fs gs) := by
  cases hw with
  | leaf hK => exact absurd hK (hn _)
  | nil j' | some j' => exact absurd (j'.symm.trans j) Join.nullable_data
  | function j' hp | total j' hp => obtain ⟨_, he⟩ := hp.ending; exact absurd (j'.symm.trans j) (ending_not_data he)
  | @data _ _ _ rs _ _ _ C _ _ _ _ _ j' hr hD' hC h1 h2 h3 h4 ha hb hf =>
    obtain ⟨rfl, jp⟩ := (j'.symm.trans j).data_inv
    rw [hD] at hD'
    cases hD'
    have count := jp.argCount hr hp
    exact ⟨_, _, _, _, _, _, _, rfl, hC, h1, h2, h3.trans count.symm, h4.trans count.symm, ha, hb, hf.joinFields (jp.fieldsFor hr hp C)⟩

theorem Within.of_function {n : Nat} {ε : Mode} {a b U : Term} (hw : Within K (.term n A a b)) (hn : K.None A) (j : Join A U) (hU : FunType ε U) :
    n = 0 ∧ IsFunction a ∧ IsFunction b ∧ (ε = .total → Within K (.calls U (fun as => app a as) fun as => app b as)) := by
  obtain ⟨k, he⟩ := hU.ending
  cases hw with
  | leaf hK => exact absurd hK (hn _)
  | nil j' | some j' => exact absurd (j.symm.trans j') (ending_not_nullable he)
  | data j' => exact absurd (j.symm.trans j') (ending_not_data he)
  | function j' hp ha hb => exact ⟨rfl, ha, hb, fun e => by subst e; cases hU.same (hp.join he (j.symm.trans j'))⟩
  | total j' _ ha hb hc => exact ⟨rfl, ha, hb, fun _ => hc.joinCalls (j'.symm.trans j)⟩

theorem Within.of_callsEnd (h : Closed K J) {T B r : Term} {k k' : Term → Term} (hw : Within K (.calls T k k')) (j : Join T (node (.ret .total) B r)) :
    ∃ n, Within K (.term n B (k done) (k' done)) := by
  cases hw with
  | callsEnd j' hB => exact ⟨_, hB.join h (j'.symm.trans j).ret_inv.2⟩
  | callsPi j' => exact absurd (j'.symm.trans j) Join.pi_ret

theorem Within.of_callsPi (h : Closed K J) (hu : ∀ A P P', K A P → K A P' → P = P') {π : Count} {T B U : Term} {P : Meaning} {k k' : Term → Term}
    (hw : Within K (.calls T k k')) (j : Join T (Term.pi π B U)) (hK : K B P) :
    ∀ a b, P a b → Within K (.calls (U.inst a) (fun as => k (arg π a as)) fun as => k' (arg π b as)) := by
  cases hw with
  | callsEnd j' => exact absurd (j.symm.trans j') Join.pi_ret
  | callsPi j' hK' hU =>
    obtain ⟨rfl, jA, jU⟩ := (j'.symm.trans j).pi_inv
    cases hu _ _ _ hK (h.leaf hK' jA)
    exact fun a b hab => (hU a b hab).joinCalls (jU.inst a)

theorem Within.of_end {n : Nat} {ε : Mode} {T B r fs gs : Term} (hw : Within K (.fields n T fs gs)) (j : Join T (node (.ret ε) B r)) :
    n = 0 ∧ fs = done ∧ gs = done := by
  cases hw with
  | fieldsEnd => exact ⟨rfl, rfl, rfl⟩
  | fieldsCons j' => exact absurd (j'.symm.trans j) Join.pi_ret
  | fieldsCell j' => exact absurd (j'.symm.trans j) Join.bind_ret

theorem Within.of_pi (h : Closed K J) {n : Nat} {π : Count} {T B U fs gs : Term} (hw : Within K (.fields n T fs gs)) (j : Join T (Term.pi π B U)) :
    ∃ i m a b rest rest', n = max i m ∧ fs = arg π a rest ∧ gs = arg π b rest' ∧ Within K (.term i B a b) ∧ Within K (.fields m (U.inst a) rest rest') := by
  cases hw with
  | fieldsEnd j' => exact absurd (j.symm.trans j') Join.pi_ret
  | fieldsCons j' ha hr =>
    obtain ⟨rfl, jA, jU⟩ := (j'.symm.trans j).pi_inv
    exact ⟨_, _, _, _, _, _, rfl, rfl, rfl, ha.join h jA, hr.joinFields (jU.inst _)⟩
  | fieldsCell j' => cases (j'.symm.trans j).bind_inv.1

theorem Within.of_cell {n : Nat} {T B U fs gs : Term} (hw : Within K (.fields n T fs gs)) (j : Join T (Term.bind .cell B U)) :
    ∃ a b rest rest' x, fs = arg .many a rest ∧ gs = arg .many b rest' ∧ Steps a (address x) ∧ Steps b (address x) ∧ Within K (.fields n (U.inst a) rest rest') := by
  cases hw with
  | fieldsEnd j' => exact absurd (j.symm.trans j') Join.bind_ret
  | fieldsCons j' => cases (j'.symm.trans j).bind_inv.1
  | fieldsCell j' ha hb hr => exact ⟨_, _, _, _, _, rfl, rfl, ha, hb, hr.joinFields ((j'.symm.trans j).bind_inv.2.2.inst _)⟩
end

section
variable {A A' : Term}

theorem Covered.join (h : Closed K J) {B B' : Term} (hc : Covered K J (.type A A')) (j : Join A B) (j' : Join A' B') : Covered K J (.type B B') := by
  cases hc with
  | leaf hK hK' => exact .leaf (h.leaf hK j) (h.leaf hK' j')
  | data hJ => exact .data (h.join hJ j j')
  | nullable i i' hB => exact .nullable (j.symm.trans i) (j'.symm.trans i') hB
  | function i i' hp hp' hU => exact .function (j.symm.trans i) (j'.symm.trans i') hp hp' hU
  | total i i' hp hp' hU => exact .total (j.symm.trans i) (j'.symm.trans i') hp hp' hU

theorem Covered.joinTotal {T T' U U' : Term} (hc : Covered K J (.total T T')) (j : Join T U) (j' : Join T' U') : Covered K J (.total U U') := by
  cases hc with
  | totalEnd i i' hB => exact .totalEnd (j.symm.trans i) (j'.symm.trans i') hB
  | totalPi i i' hK hK' hU => exact .totalPi (j.symm.trans i) (j'.symm.trans i') hK hK' hU

theorem Covered.joinFields {T T' U U' : Term} (hc : Covered K J (.fields T T')) (j : Join T U) (j' : Join T' U') : Covered K J (.fields U U') := by
  cases hc with
  | fieldsEnd i i' => exact .fieldsEnd (j.symm.trans i) (j'.symm.trans i')
  | fieldsPi i i' hA hU => exact .fieldsPi (j.symm.trans i) (j'.symm.trans i') hA hU
  | fieldsCell i i' hV hV' hA hc => exact .fieldsCell (j.symm.trans i) (j'.symm.trans i') hV hV' hA hc

/-! What the partner of a type of a known form is. -/

theorem Covered.leaf_or (hc : Covered K J (.type A A')) : (∃ P, K A P ∧ K A' P) ∨ Structural K J A A' := by
  cases hc with
  | leaf hK hK' => exact .inl ⟨_, hK, hK'⟩
  | data hJ => exact .inr (.data hJ)
  | nullable i i' hB => exact .inr (.nullable i i' hB)
  | function i i' hp hp' => exact .inr (.function i i' hp hp')
  | total i i' hp hp' hU => exact .inr (.total i i' hp hp' hU)

theorem Structural.of_nullable (h : Closed K J) {B r : Term} (hc : Structural K J A A') (j : Join A (Term.node .nullable B r)) :
    ∃ B' r', Join A' (Term.node .nullable B' r') ∧ Covered K J (.type B B') := by
  cases hc with
  | data hJ => obtain ⟨d, D, ps, _, i, _⟩ := h.data hJ; exact absurd (j.symm.trans i) Join.nullable_data
  | nullable i i' hB => exact ⟨_, _, i', hB.join h (i.symm.trans j).nullable_inv (.refl _)⟩
  | function i _ hp | total i _ hp => obtain ⟨_, he⟩ := hp.ending; exact absurd (i.symm.trans j) (ending_not_nullable he)

theorem Closed.fields (h : Closed K J) {ps : Term} {d : Nat} {D : Data} (hJ : J A A') (j : Join A (dataType d ps)) (hp : IsArgs ps)
    (hD : Decls.data d = some D) : D.ty.pis = ps.argCount ∧ ∃ ps', Join A' (dataType d ps') ∧ IsArgs ps' ∧
      ps'.argCount = ps.argCount ∧ ∀ (c : Nat) (C : Ctor), D.ctors[c]? = some C → Covered K J (.fields (C.fieldsFor ps) (C.fieldsFor ps')) := by
  obtain ⟨d', D', qs, qs', i, i', hq, hq', hD', count, count', fields⟩ := h.data hJ
  obtain ⟨rfl, jp⟩ := (i.symm.trans j).data_inv
  rw [hD] at hD'
  cases hD'
  have same := (jp.argCount hq hp).symm
  exact ⟨count.trans same, qs', i', hq', (count'.symm.trans count).trans same, fun c C hC => (fields c C hC).joinFields (jp.fieldsFor hq hp C) (.refl _)⟩

theorem Structural.of_data (h : Closed K J) {ps : Term} {d : Nat} {D : Data} (hc : Structural K J A A')
    (j : Join A (dataType d ps)) (hp : IsArgs ps) (hD : Decls.data d = some D) : ∃ ps', Join A' (dataType d ps') ∧ IsArgs ps' ∧
      ps'.argCount = ps.argCount ∧ ∀ (c : Nat) (C : Ctor), D.ctors[c]? = some C → Covered K J (.fields (C.fieldsFor ps) (C.fieldsFor ps')) := by
  cases hc with
  | data hJ => exact (h.fields hJ j hp hD).2
  | nullable i => exact absurd (i.symm.trans j) Join.nullable_data
  | function i _ hp | total i _ hp => obtain ⟨_, he⟩ := hp.ending; exact absurd (i.symm.trans j) (ending_not_data he)

theorem Structural.of_function (h : Closed K J) {ε : Mode} {U : Term} (hc : Structural K J A A') (j : Join A U) (hU : FunType ε U) :
    ∃ U', Join A' U' ∧ FunType ε U' ∧ (ε = .total → Covered K J (.total U U')) := by
  obtain ⟨n, he⟩ := hU.ending
  cases hc with
  | data hJ => obtain ⟨d, D, ps, _, i, _⟩ := h.data hJ; exact absurd (j.symm.trans i) (ending_not_data he)
  | nullable i => exact absurd (j.symm.trans i) (ending_not_nullable he)
  | function i i' hp hp' =>
    cases hU.same (hp.join he (j.symm.trans i))
    exact ⟨_, i', hp', fun e => by cases e⟩
  | total i i' hp hp' hc =>
    cases hU.same (hp.join he (j.symm.trans i))
    exact ⟨_, i', hp', fun _ => hc.joinTotal (i.symm.trans j) (.refl _)⟩

theorem Covered.structural (hc : Covered K J (.type A A')) (hn : K.None A) : Structural K J A A' :=
  hc.leaf_or.resolve_left fun ⟨_, hK, _⟩ => hn _ hK

theorem Covered.of_totalEnd (h : Closed K J) {T T' B r : Term} (hc : Covered K J (.total T T')) (j : Join T (node (.ret .total) B r)) :
    ∃ B' r', Join T' (node (.ret .total) B' r') ∧ Covered K J (.type B B') := by
  cases hc with
  | totalEnd i i' hB => exact ⟨_, _, i', hB.join h (i.symm.trans j).ret_inv.2 (.refl _)⟩
  | totalPi i => exact absurd (i.symm.trans j) Join.pi_ret

theorem Covered.of_totalPi (h : Closed K J) {π : Count} {T T' B U : Term} (hc : Covered K J (.total T T')) (j : Join T (Term.pi π B U)) :
    ∃ P B' U', K B P ∧ K B' P ∧ Join T' (Term.pi π B' U') ∧ ∀ a b, P a b → Covered K J (.total (U.inst a) (U'.inst b)) := by
  cases hc with
  | totalEnd i => exact absurd (j.symm.trans i) Join.pi_ret
  | totalPi i i' hK hK' hU =>
    obtain ⟨rfl, jA, jU⟩ := (i.symm.trans j).pi_inv
    exact ⟨_, _, _, h.leaf hK jA, hK', i', fun a b hab => (hU a b hab).joinTotal (jU.inst a) (.refl _)⟩

theorem Covered.of_end {ε : Mode} {T T' B r : Term} (hc : Covered K J (.fields T T')) (j : Join T (node (.ret ε) B r)) : ∃ B' r', Join T' (node (.ret ε) B' r') := by
  cases hc with
  | fieldsEnd i i' => cases (i.symm.trans j).ret_inv.1; exact ⟨_, _, i'⟩
  | fieldsPi i => exact absurd (i.symm.trans j) Join.pi_ret
  | fieldsCell i => exact absurd (i.symm.trans j) Join.bind_ret

theorem Covered.of_pi (h : Closed K J) {π : Count} {T T' B U : Term} (hc : Covered K J (.fields T T')) (j : Join T (Term.pi π B U)) :
    ∃ B' U', Join T' (Term.pi π B' U') ∧ Covered K J (.type B B') ∧ ∀ n a b, Within K (.term n B a b) ∨ Within K (.term n B' b a) → Covered K J (.fields (U.inst a) (U'.inst b)) := by
  cases hc with
  | fieldsEnd i => exact absurd (j.symm.trans i) Join.pi_ret
  | fieldsPi i i' hA hU =>
    obtain ⟨rfl, jA, jU⟩ := (i.symm.trans j).pi_inv
    exact ⟨_, _, i', hA.join h jA (.refl _), fun n a b hab => (hU n a b (hab.imp (·.join h jA.symm) id)).joinFields (jU.inst a) (.refl _)⟩
  | fieldsCell i => cases (i.symm.trans j).bind_inv.1

theorem Covered.of_cell (h : Closed K J) {T T' B U : Term} (hc : Covered K J (.fields T T')) (j : Join T (Term.bind .cell B U)) :
    ∃ B' U', Join T' (Term.bind .cell B' U') ∧ Covered K J (.type B B') ∧ ∀ a b, Covered K J (.fields (U.inst a) (U'.inst b)) := by
  cases hc with
  | fieldsEnd i => exact absurd (j.symm.trans i) Join.bind_ret
  | fieldsPi i => cases (i.symm.trans j).bind_inv.1
  | fieldsCell i i' hV hV' hA hc =>
    obtain ⟨_, jA, jU⟩ := (i.symm.trans j).bind_inv
    exact ⟨_, _, i', hA.join h jA (.refl _), fun a b => hc.joinFields ((hV a).symm.trans (jU.inst a)) (hV' b).symm⟩
end

/-! ### Equality within a type is an equality -/

theorem Leaves.known (K : Leaves) (A : Term) : (∃ P, K A P) ∨ K.None A := by
  by_cases h : ∃ P, K A P
  · exact .inl h
  · exact .inr fun P hP => h ⟨P, hP⟩

section
variable (h : Contained K J) (hu : ∀ A P P', K A P → K A P' → P = P') (hg : ∀ A P, K A P → Graded P)
include h hu hg

/-- Equal types have the same equal terms, in both orders. -/
theorem Within.swap {g : Claimed} (hw : Within K g) :
    match g with
    | .term n A a b => ∀ A', Covered K J (.type A A') → Within K (.term n A' b a)
    | .fields n T fs gs => ∀ T', Covered K J (.fields T T') → Within K (.fields n T' gs fs)
    | .calls T k k' => ∀ T', Covered K J (.total T T') → Within K (.calls T' k' k) := by
  have known {n : Nat} {A A' a b : Term} (hw : Within K (.term n A a b)) (hc : Covered K J (.type A A'))
      (go : K.None A → Within K (.term n A' b a)) : Within K (.term n A' b a) :=
    (K.known A).elim (fun ⟨_, hP⟩ => h.swap hP hc (h.consistent hP hw)) go
  have c := h.toClosed
  induction hw with
  | leaf hK ha => exact fun A' hc => h.swap hK hc ha
  | nil j ha hb =>
    exact fun A' hc => known (.nil j ha hb) hc fun hn => by obtain ⟨_, _, j', _⟩ := (hc.structural hn).of_nullable c j; exact .nil j' hb ha
  | some j hw ih =>
    exact fun A' hc => known (.some j hw) hc fun hn => by obtain ⟨_, _, j', hB⟩ := (hc.structural hn).of_nullable c j; exact .some j' (ih _ hB)
  | data j hp hD hC h1 h2 h3 h4 ha hb hf ih =>
    refine fun A' hc => known (.data j hp hD hC h1 h2 h3 h4 ha hb hf) hc fun hn => ?_
    obtain ⟨ps', j', hp', count, fields⟩ := (hc.structural hn).of_data c j hp hD
    exact .data j' hp' hD hC h2 h1 (h4.trans count.symm) (h3.trans count.symm) hb ha (ih _ (fields _ _ hC))
  | function j hp ha hb =>
    exact fun A' hc => known (.function j hp ha hb) hc fun hn => by obtain ⟨_, j', hp', _⟩ := (hc.structural hn).of_function c j hp; exact .function j' hp' hb ha
  | total j hp ha hb hf ih =>
    exact fun A' hc => known (.total j hp ha hb hf) hc fun hn => by
      obtain ⟨_, j', hp', hU⟩ := (hc.structural hn).of_function c j hp; exact .total j' hp' hb ha (ih _ (hU rfl))
  | callsEnd j _ ih => intro T' hc; obtain ⟨_, _, j', hB⟩ := hc.of_totalEnd c j; exact .callsEnd j' (ih _ hB)
  | callsPi j hK _ ih =>
    intro T' hc
    obtain ⟨P, _, _, hP, hP', j', hU⟩ := hc.of_totalPi c j
    cases hu _ _ _ hK hP
    refine .callsPi j' hP' fun a b ⟨n, hab⟩ => ?_
    have hba := (hg _ _ hK).symm hab
    exact ih b a ⟨n, hba⟩ _ (hU b a ⟨n, hba⟩)
  | fieldsEnd j => intro T' hc; obtain ⟨_, _, j'⟩ := hc.of_end j; exact .fieldsEnd j'
  | fieldsCons j ha _ iha ihr =>
    intro T' hc
    obtain ⟨_, _, j', hA, hU⟩ := hc.of_pi c j
    exact .fieldsCons j' (iha _ hA) (ihr _ (hU _ _ _ (.inl ha)))
  | fieldsCell j ha hb _ ihr =>
    intro T' hc
    obtain ⟨_, _, j', _, hU⟩ := hc.of_cell c j
    exact .fieldsCell j' hb ha (ihr _ (hU _ _))

theorem Within.trans {g : Claimed} (hw : Within K g) :
    match g with
    | .term n A a b => Covered K J (.type A A) → ∀ m c, Within K (.term m A b c) → n = m ∧ Within K (.term n A a c)
    | .fields n T fs gs => Covered K J (.fields T T) → ∀ m hs, Within K (.fields m T gs hs) → n = m ∧ Within K (.fields n T fs hs)
    | .calls T k k' => Covered K J (.total T T) → ∀ k'', Within K (.calls T k' k'') → Within K (.calls T k k'') := by
  have known {n m : Nat} {A a b x : Term} (hw : Within K (.term n A a b)) (hw' : Within K (.term m A b x))
      (go : K.None A → n = m ∧ Within K (.term n A a x)) : n = m ∧ Within K (.term n A a x) :=
    (K.known A).elim (fun ⟨_, hP⟩ => by obtain ⟨e, hac⟩ := (hg _ _ hP).trans (h.consistent hP hw) (h.consistent hP hw'); exact ⟨e, .leaf hP hac⟩) go
  have c0 := h.toClosed
  induction hw with
  | leaf hK ha =>
    intro _ m c hw
    obtain ⟨e, hac⟩ := (hg _ _ hK).trans ha (h.consistent hK hw)
    exact ⟨e, .leaf hK hac⟩
  | @nil A B r a b j ha hb =>
    refine fun hc m c hw => known (.nil j ha hb) hw fun hn => ?_
    rcases hw.of_nullable c0 hn j with ⟨rfl, _, hc'⟩ | hw
    · exact ⟨rfl, .nil j ha hc'⟩
    · have e := hw.lit_size hg _ hb
      subst e
      exact ⟨rfl, .some j (hw.value hg _ _ ⟨_, hb, ha⟩ (.refl _))⟩
  | @some A B r n a b j ha ih =>
    refine fun hc m c hw => known (.some j ha) hw fun hn => ?_
    obtain ⟨_, _, i, hB⟩ := (hc.structural hn).of_nullable c0 j
    have hB := hB.join c0 (.refl _) (i.symm.trans j).nullable_inv
    rcases hw.of_nullable c0 hn j with ⟨rfl, hb, hc'⟩ | hw
    · have e := (ha.swap h hu hg _ hB).lit_size hg _ hb
      subst e
      exact ⟨rfl, .some j (ha.value hg _ _ (.refl _) ⟨_, hb, hc'⟩)⟩
    · obtain ⟨e, hac⟩ := ih hB m c hw
      exact ⟨e, .some j hac⟩
  | @data A d D ps qs qs' c C n fs gs a b j hp hD hC h1 h2 h3 h4 ha hb hf ih =>
    refine fun hc m x hw => known (.data j hp hD hC h1 h2 h3 h4 ha hb hf) hw fun hn => ?_
    obtain ⟨c', C', rs, rs', fs', hs, m', rfl, hC', h1', h2', h3', h4', hb', hx, hf'⟩ := hw.of_data hn j hp hD
    -- The middle term is one constructor, however it is written.
    obtain ⟨_, e, args⟩ := ctor_join (hb.symm.trans hb')
    subst e
    rw [hC] at hC'
    cases hC'
    have args := (append_join h2 h1' (h4.trans h3'.symm) args).2
    obtain ⟨ps', i, hp', _, fields⟩ := (hc.structural hn).of_data c0 j hp hD
    have hc := (fields _ _ hC).joinFields (.refl _) ((i.symm.trans j).data_inv.2.fieldsFor hp' hp C)
    have hf' := hf'.value hg _ _ hf.isArgs.2 hf'.isArgs.2 args.symm (.refl _)
    obtain ⟨rfl, hf⟩ := ih hc _ _ hf'
    exact ⟨rfl, .data j hp hD hC h1 h2' h3 h4' ha hx hf⟩
  | @function A U a b j hp ha hb =>
    refine fun hc m c hw => known (.function j hp ha hb) hw fun hn => ?_
    obtain ⟨rfl, _, hc', _⟩ := hw.of_function hn j hp
    exact ⟨rfl, .function j hp ha hc'⟩
  | @total A U a b j hp ha hb hf ih =>
    refine fun hc m c hw => known (.total j hp ha hb hf) hw fun hn => ?_
    obtain ⟨rfl, _, hc', hf'⟩ := hw.of_function hn j hp
    obtain ⟨_, i, _, hU⟩ := (hc.structural hn).of_function c0 j hp
    exact ⟨rfl, .total j hp ha hc' (ih ((hU rfl).joinTotal (.refl _) (i.symm.trans j)) _ (hf' rfl))⟩
  | callsEnd j _ ih =>
    intro hc k'' hw
    obtain ⟨_, _, i, hB⟩ := hc.of_totalEnd c0 j
    obtain ⟨m, hw⟩ := hw.of_callsEnd c0 j
    exact .callsEnd j (ih (hB.join c0 (.refl _) (i.symm.trans j).ret_inv.2) m _ hw).2
  | @callsPi T π A U P k k' j hK hU ih =>
    intro hc k'' hw
    obtain ⟨Q, _, U', hQ, _, i, cU⟩ := hc.of_totalPi c0 j
    cases hu _ _ _ hK hQ
    have jU := (i.symm.trans j).pi_inv.2.2
    have good := hg _ _ hK
    refine .callsPi j hK fun a b ⟨n, hab⟩ => ?_
    have hbb := good.right hab
    have hba := good.symm hab
    -- The second function is seen at the type for `b`, which is the type for `a`.
    have second := hw.of_callsPi c0 hu j hK b b ⟨n, hbb⟩
    have second := second.swap h hu hg _ ((cU b a ⟨n, hba⟩).joinTotal (.refl _) (jU.inst a))
    have self := (cU a a ⟨n, good.left hab⟩).joinTotal (.refl _) (jU.inst a)
    exact ih a b ⟨n, hab⟩ self _ (second.swap h hu hg _ self)
  | fieldsEnd j => intro _ m hs hw; obtain ⟨rfl, _, rfl⟩ := hw.of_end j; exact ⟨rfl, .fieldsEnd j⟩
  | @fieldsCons T π A U n m a b rest rest' j ha hr iha ihr =>
    intro hc m' hs hw
    obtain ⟨i', k', b', c, r1, r2, rfl, e, rfl, hbc, hr'⟩ := hw.of_pi c0 j
    cases e
    obtain ⟨_, U', i, hA, cU⟩ := hc.of_pi c0 j
    obtain ⟨_, jA, jU⟩ := (i.symm.trans j).pi_inv
    have hA := hA.join c0 (.refl _) jA
    obtain ⟨rfl, hac⟩ := iha hA _ _ hbc
    have hba := ha.swap h hu hg _ hA
    have haa := (iha hA _ _ hba).2
    have self := (cU _ _ _ (.inl haa)).joinFields (.refl _) (jU.inst a)
    have second := (hr'.swap h hu hg _ ((cU _ _ _ (.inl hba)).joinFields (.refl _) (jU.inst a))).swap h hu hg _ self
    obtain ⟨rfl, hr⟩ := ihr self _ _ second
    exact ⟨rfl, .fieldsCons j hac hr⟩
  | @fieldsCell T A U a b m rest rest' n j ha hb _ ihr =>
    intro hc m' hs hw
    obtain ⟨b', c, r1, r2, x, e, rfl, hb', hc', hr'⟩ := hw.of_cell j
    cases e
    obtain ⟨_, U', i, _, cU⟩ := hc.of_cell c0 j
    have jU := (i.symm.trans j).bind_inv.2.2
    obtain ⟨y, s, s'⟩ := hb.meet hb'
    rw [s.atom_inv] at s'
    cases s'.atom_inv
    have self := (cU a a).joinFields (.refl _) (jU.inst a)
    have second := (hr'.swap h hu hg _ ((cU b a).joinFields (.refl _) (jU.inst a))).swap h hu hg _ self
    obtain ⟨rfl, hr⟩ := ihr self _ _ second
    exact ⟨rfl, .fieldsCell j ha hc' hr⟩
end

/-- What is equal at a type for some leaves is equal at it for others, if both agree about the types that are a leaf for one of them. -/
theorem Within.transfer (h : Contained K J) (h' : Contained K' J') (same : ∀ A P P', K A P → K' A P' → P = P')
    (to : ∀ A P A', K A P → Covered K' J' (.type A A') → ∀ n a b, P.sized n a b → Within K' (.term n A a b))
    (of : ∀ A P A', K' A P → Covered K J (.type A A') → ∀ n a b, Within K (.term n A a b) → P.sized n a b) {g : Claimed} (hw : Within K g) :
    match g with
    | .term n A a b => ∀ A1 A2, Covered K J (.type A A1) → Covered K' J' (.type A A2) → Within K' (.term n A a b)
    | .fields n T fs gs => ∀ T1 T2, Covered K J (.fields T T1) → Covered K' J' (.fields T T2) → Within K' (.fields n T fs gs)
    | .calls T k k' => ∀ T1 T2, Covered K J (.total T T1) → Covered K' J' (.total T T2) → Within K' (.calls T k k') := by
  -- A leaf on one of the two sides is easy.
  have known {n : Nat} {A a b A1 A2 : Term} (hw : Within K (.term n A a b)) (hc : Covered K J (.type A A1)) (hc' : Covered K' J' (.type A A2))
      (go : K.None A → K'.None A → Within K' (.term n A a b)) : Within K' (.term n A a b) :=
    (K'.known A).elim (fun ⟨_, hP⟩ => .leaf hP (of _ _ _ hP hc _ _ _ hw)) fun hn' =>
      (K.known A).elim (fun ⟨_, hP⟩ => to _ _ _ hP hc' _ _ _ (h.consistent hP hw)) fun hn => go hn hn'
  have c := h.toClosed
  have c' := h'.toClosed
  induction hw with
  | leaf hK ha => exact fun _ _ _ hc => to _ _ _ hK hc _ _ _ ha
  | nil j ha hb => exact fun _ _ hc hc' => known (.nil j ha hb) hc hc' fun _ _ => .nil j ha hb
  | some j ha ih =>
    refine fun _ _ hc hc' => known (.some j ha) hc hc' fun hn hn' => ?_
    obtain ⟨_, _, _, hB⟩ := (hc.structural hn).of_nullable c j
    obtain ⟨_, _, _, hB'⟩ := (hc'.structural hn').of_nullable c' j
    exact .some j (ih _ _ hB hB')
  | data j hp hD hC h1 h2 h3 h4 ha hb hf ih =>
    refine fun _ _ hc hc' => known (.data j hp hD hC h1 h2 h3 h4 ha hb hf) hc hc' fun hn hn' => ?_
    obtain ⟨_, _, _, _, hF⟩ := (hc.structural hn).of_data c j hp hD
    obtain ⟨_, _, _, _, hF'⟩ := (hc'.structural hn').of_data c' j hp hD
    exact .data j hp hD hC h1 h2 h3 h4 ha hb (ih _ _ (hF _ _ hC) (hF' _ _ hC))
  | function j hp ha hb => exact fun _ _ hc hc' => known (.function j hp ha hb) hc hc' fun _ _ => .function j hp ha hb
  | total j hp ha hb hf ih =>
    refine fun _ _ hc hc' => known (.total j hp ha hb hf) hc hc' fun hn hn' => ?_
    obtain ⟨_, _, _, hU⟩ := (hc.structural hn).of_function c j hp
    obtain ⟨_, _, _, hU'⟩ := (hc'.structural hn').of_function c' j hp
    exact .total j hp ha hb (ih _ _ (hU rfl) (hU' rfl))
  | callsEnd j _ ih =>
    intro _ _ hc hc'
    obtain ⟨_, _, _, hB⟩ := hc.of_totalEnd c j
    obtain ⟨_, _, _, hB'⟩ := hc'.of_totalEnd c' j
    exact .callsEnd j (ih _ _ hB hB')
  | callsPi j hK _ ih =>
    intro _ _ hc hc'
    obtain ⟨Q, _, _, hQ, _, _, hU⟩ := hc.of_totalPi c j
    obtain ⟨Q', _, _, hQ', _, _, hU'⟩ := hc'.of_totalPi c' j
    cases same _ _ _ hK hQ'
    cases same _ _ _ hQ hQ'
    exact .callsPi j hQ' fun a b hab => ih a b hab _ _ (hU a b hab) (hU' a b hab)
  | fieldsEnd j => exact fun _ _ _ _ => .fieldsEnd j
  | fieldsCons j ha _ iha ihr =>
    intro _ _ hc hc'
    obtain ⟨_, _, _, hA, hU⟩ := hc.of_pi c j
    obtain ⟨_, _, _, hA', hU'⟩ := hc'.of_pi c' j
    have ha' := iha _ _ hA hA'
    exact .fieldsCons j ha' (ihr _ _ (hU _ _ _ (.inl ha)) (hU' _ _ _ (.inl ha')))
  | fieldsCell j ha hb _ ih =>
    intro _ _ hc hc'
    obtain ⟨_, _, _, _, hU⟩ := hc.of_cell c j
    obtain ⟨_, _, _, _, hU'⟩ := hc'.of_cell c' j
    exact .fieldsCell j ha hb (ih _ _ (hU _ hole) (hU' _ hole))
end

end Typekernel.Core
