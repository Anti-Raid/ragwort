import Typekernel.Rules

/-!
# Evaluation of types

`Equal` allows steps in both directions, which says little by itself. This file replaces it with evaluation in one direction, and shows
that the order of evaluation does not matter: two results of one term can always be evaluated to a common one (`Par.diamond`).

So equal terms have a common result, and types of different form are never equal.
-/

namespace Typekernel

open Term

namespace Term

/-! ## Substitution and lists of arguments -/

theorem rename_eq_subst (t : Term) : ∀ ξ : Nat → Nat, t.rename ξ = t.subst (fun i => var (ξ i)) := by
  induction t with
  | var | atom => intros; rfl
  | node g a b iha ihb => intro ξ; simp [rename, subst, iha, ihb]
  | bind g a b iha ihb =>
    intro ξ
    have h : (fun i => var (liftName ξ i)) = liftSubst (fun i => var (ξ i)) := by funext i; cases i <;> rfl
    simp [rename, subst, iha, ihb, h]

theorem liftSubst_rename (ξ : Nat → Nat) : liftSubst (fun i => var (ξ i)) = fun i => var (liftName ξ i) := by
  funext i; cases i <;> rfl

theorem IsArgs.subst {as : Term} (h : IsArgs as) (σ : Nat → Term) : IsArgs (as.subst σ) := by
  induction h with
  | done => exact .done
  | arg _ ih => exact .arg ih

theorem dropArgs_subst {as : Term} (h : IsArgs as) (σ : Nat → Term) : ∀ n, (as.dropArgs n).subst σ = (as.subst σ).dropArgs n := by
  induction h with
  | done => intro n; cases n <;> rfl
  | arg _ ih =>
    intro n
    cases n with
    | zero => rfl
    | succ n => exact ih n

theorem IsArgs.drop {as : Term} (h : IsArgs as) : ∀ n, IsArgs (as.dropArgs n) := by
  induction h with
  | done => intro n; cases n <;> exact .done
  | arg h ih =>
    intro n
    cases n with
    | zero => exact .arg h
    | succ n => exact ih n

theorem takeArgs_subst {as : Term} (h : IsArgs as) (σ : Nat → Term) : ∀ n, (as.takeArgs n).subst σ = (as.subst σ).takeArgs n := by
  induction h with
  | done => intro n; cases n <;> rfl
  | arg _ ih =>
    intro n
    cases n with
    | zero => rfl
    | succ n => simp only [takeArgs, Term.subst, ih n]

theorem snoc_subst {as : Term} (h : IsArgs as) (π : Count) (a : Term) (σ : Nat → Term) :
    (snoc π a as).subst σ = snoc π (a.subst σ) (as.subst σ) := by
  induction h with
  | done => rfl
  | arg _ ih => simp only [snoc, Term.subst, ih]

theorem nthArg_subst (σ : Nat → Term) {a : Term} : ∀ {i : Nat} {as : Term}, as.nthArg i = some a → (as.subst σ).nthArg i = some (a.subst σ) := by
  intro i
  induction i with
  | zero =>
    intro as h
    match as, h with
    | node (.arg _) _ _, h => cases h; rfl
  | succ i ih =>
    intro as h
    match as, h with
    | node (.arg _) _ _, h => exact ih h

theorem nthCase_subst (σ : Nat → Term) {a : Term} : ∀ {i : Nat} {as : Term}, as.nthCase i = some a → (as.subst σ).nthCase i = some (a.subst σ) := by
  intro i
  induction i with
  | zero =>
    intro as h
    match as, h with
    | node .case _ _, h => cases h; rfl
  | succ i ih =>
    intro as h
    match as, h with
    | node .case _ _, h => exact ih h

end Term

/-! ## Evaluation -/

/-- `Par a b`: some of the steps that `a` allows, taken at the same time, give `b`. Taking none is allowed. -/
inductive Par : Term → Term → Prop where
  | var (i) : Par (var i) (var i)
  | atom (a) : Par (atom a) (atom a)
  | node {g a a' b b'} : Par a a' → Par b b' → Par (node g a b) (node g a' b')
  | bind {g a a' b b'} : Par a a' → Par b b' → Par (.bind g a b) (.bind g a' b')
  | param {π A t t' a a' as as'} : Par t t' → Par a a' → Par as as' →
      Par (app (lam π A t) (arg π a as)) (app (t'.inst a') as')
  | body {t t'} : Par t t' → Par (app (Term.body .total t) done) t'
  | fix {n F F' as as'} : IsArgs as → Par F F' → Par as as' →
      Par (app (Term.fix n F) as) (app F' (snoc .many (Term.again n F') as'))
  | again {n F F' as as'} : IsArgs as → Par F F' → Par as as' → Par (app (Term.again n F) as) (app (Term.fix n F') (as'.takeArgs n))
  | letIn {π A t t' u u'} : Par t t' → Par u u' → Par (Term.letIn π A t u) (u'.inst t')
  | iteTrue {v s P t t' Q u} : v.shape = some s → s.truthy = true → Par t t' →
      Par (ite v P t Q u) (t'.inst (Term.proof (Term.atom .refl)))
  | iteFalse {v s P t Q u u'} : v.shape = some s → s.truthy = false → Par u u' →
      Par (ite v P t Q u) (u'.inst (Term.proof (Term.atom .refl)))
  | add (m n : Int) : Par (app (prim .add) (arg .many (lit (.int m)) (arg .many (lit (.int n)) done))) (lit (.int (m + n)))
  | less (m n : Int) :
      Par (app (prim .less) (arg .many (lit (.int m)) (arg .many (lit (.int n)) done))) (lit (.bool (decide (m < n))))
  | same (kind m n : Nat) :
      Par (app (prim (.same kind)) (arg .many (lit (.other kind m)) (arg .many (lit (.other kind n)) done))) (lit (.bool (decide (m = n))))
  | sameBox {A : Term} (m n : Nat) :
      Par (app (prim .sameBox) (arg .erased A (arg .many (address m) (arg .many (address n) done)))) (lit (.bool (decide (m = n))))
  | stringLength (t : String) : Par (app (prim .stringLength) (arg .many (lit (.string t)) done)) (lit (.int t.length))
  | test {f v s b} : v.shape = some s → s.test f = some b → Par (app (prim f) (arg .many v done)) (lit (.bool b))
  | typedTest {f A v s b} : v.shape = some s → s.typedTest f = some b →
      Par (app (prim f) (arg .erased A (arg .many v done))) (lit (.bool b))
  | isData {d v s} : v.shape = some s → Par (app (Term.atom (.isData d)) (arg .many v done)) (lit (.bool (s.isData d)))
  | caseOf {n d c cells as as' arms arm arm'} : IsArgs as → arms.nthCase c = some arm → Par arm arm' → Par as as' →
      Par (mat n (app (Term.atom (.ctor d c cells)) as) arms)
        (app arm' (snoc .erased (Term.proof (Term.atom .refl)) (as'.dropArgs n)))
  | field {i d c cells as a a'} : as.nthArg i = some a → cells[i]? = some false → Par a a' →
      Par (Term.field i (app (Term.atom (.ctor d c cells)) as)) a'
  | up {B t t'} : Par t t' → Par (Term.up B t) t'
  | the {B t t'} : Par t t' → Par (Term.the B t) t'
  | down {B x x' q} : Par x x' → Par (Term.down B x q) x'
  | proof {q q' r r'} : Par (Term.node .proof q r) (Term.node .proof q' r')

namespace Par

theorem refl (t : Term) : Par t t := by
  induction t with
  | var i => exact .var i
  | atom a => exact .atom a
  | node _ _ _ iha ihb => exact .node iha ihb
  | bind _ _ _ iha ihb => exact .bind iha ihb

theorem shape_subst {v : Term} {s : Shape} (h : v.shape = some s) (σ : Nat → Term) : (v.subst σ).shape = some s := by
  unfold Term.shape at h
  split at h <;> first | (cases h; rfl) | cases h

/-- A value stays a value, of the same shape. -/
theorem shape {v v' : Term} {s : Shape} (h : v.shape = some s) (step : Par v v') : v'.shape = some s := by
  unfold Term.shape at h
  split at h <;>
    first
    | (cases h; cases step; rfl)
    | (cases h; cases step with | node hf _ => cases hf; rfl)
    | cases h

theorem isArgs {as as' : Term} (h : IsArgs as) : Par as as' → IsArgs as' := by
  induction h generalizing as' with
  | done => intro step; cases step; exact .done
  | arg _ ih => intro step; cases step with | node _ rest => exact .arg (ih rest)

/-- Substitution keeps evaluation, for any relation `S` between substitutions that goes below binders. -/
theorem subst_of {S : (Nat → Term) → (Nat → Term) → Prop} (lift : ∀ {σ τ}, S σ τ → S (liftSubst σ) (liftSubst τ))
    (single : ∀ {σ τ}, S σ τ → ∀ i, Par (σ i) (τ i)) {t t' : Term} (h : Par t t') :
    ∀ {σ τ}, S σ τ → Par (t.subst σ) (t'.subst τ) := by
  induction h with
  | var i => intro σ τ s; exact single s i
  | atom a => intros; exact .atom a
  | node _ _ iha ihb => intro σ τ s; exact .node (iha s) (ihb s)
  | bind _ _ iha ihb => intro σ τ s; exact .bind (iha s) (ihb (lift s))
  | param _ _ _ iht iha ihs => intro σ τ s; simp only [Term.subst, inst_subst]; exact .param (iht (lift s)) (iha s) (ihs s)
  | body _ ih => intro σ τ s; exact .body (ih s)
  | fix args _ step ihf ihas =>
    intro σ τ s
    simp only [Term.subst, snoc_subst (isArgs args step)]
    exact .fix (args.subst _) (ihf s) (ihas s)
  | again args _ step ihf ihas =>
    intro σ τ s
    simp only [Term.subst, takeArgs_subst (isArgs args step)]
    exact .again (args.subst _) (ihf s) (ihas s)
  | letIn _ _ iht ihu => intro σ τ s; simp only [Term.subst, inst_subst]; exact .letIn (iht s) (ihu (lift s))
  | iteTrue h h' _ ih => intro σ τ s; simp only [Term.subst, inst_subst]; exact .iteTrue (shape_subst h _) h' (ih (lift s))
  | iteFalse h h' _ ih => intro σ τ s; simp only [Term.subst, inst_subst]; exact .iteFalse (shape_subst h _) h' (ih (lift s))
  | add m n => intros; exact .add m n
  | less m n => intros; exact .less m n
  | same kind m n => intros; exact .same kind m n
  | sameBox m n => intros; exact .sameBox m n
  | stringLength t => intros; exact .stringLength t
  | test h h' => intros; exact .test (shape_subst h _) h'
  | typedTest h h' => intros; exact .typedTest (shape_subst h _) h'
  | isData h => intros; exact .isData (shape_subst h _)
  | caseOf args case _ step iharm ihas =>
    intro σ τ s
    simp only [Term.subst, snoc_subst ((isArgs args step).drop _), dropArgs_subst (isArgs args step)]
    exact .caseOf (args.subst _) (nthCase_subst _ case) (iharm s) (ihas s)
  | field arg cell _ ih => intro σ τ s; exact .field (nthArg_subst _ arg) cell (ih s)
  | up _ ih => intro σ τ s; exact .up (ih s)
  | the _ ih => intro σ τ s; exact .the (ih s)
  | down _ ih => intro σ τ s; exact .down (ih s)
  | proof => intros; exact .proof

theorem rename {t t' : Term} (h : Par t t') (ξ : Nat → Nat) : Par (t.rename ξ) (t'.rename ξ) := by
  rw [rename_eq_subst, rename_eq_subst]
  refine subst_of (S := fun σ τ => σ = τ ∧ ∃ ξ : Nat → Nat, σ = fun i => Term.var (ξ i)) ?_ ?_ h ⟨rfl, ξ, rfl⟩
  · rintro σ τ ⟨rfl, ξ, rfl⟩
    exact ⟨rfl, liftName ξ, liftSubst_rename ξ⟩
  · rintro σ τ ⟨rfl, ξ, rfl⟩ i
    exact .var _

theorem subst {t t' : Term} (h : Par t t') {σ τ : Nat → Term} (s : ∀ i, Par (σ i) (τ i)) : Par (t.subst σ) (t'.subst τ) := by
  refine subst_of (S := fun σ τ => ∀ i, Par (σ i) (τ i)) ?_ (fun s => s) h s
  intro σ τ s i
  cases i with
  | zero => exact .var 0
  | succ i => exact (s i).rename _

theorem inst {t t' a a' : Term} (ht : Par t t') (ha : Par a a') : Par (t.inst a) (t'.inst a') := by
  refine ht.subst fun i => ?_
  cases i with
  | zero => exact ha
  | succ i => exact .var i

/-! ### What a step can do to each form -/

/-- The forms that never take a step themselves, only in their parts. -/
def Fixed : Tag → Bool
  | .app _ | .letIn _ _ | .ite | .mat _ | .field _ | .up | .the | .down | .proof => false
  | _ => true

theorem node_inv {g : Tag} {a b c : Term} (hg : Fixed g = true) (h : Par (Term.node g a b) c) :
    ∃ a' b', c = Term.node g a' b' ∧ Par a a' ∧ Par b b' := by
  cases h with
  | node ha hb => exact ⟨_, _, rfl, ha, hb⟩
  | _ => simp [Fixed] at hg

theorem bind_inv {g : Binder} {a b c : Term} (h : Par (Term.bind g a b) c) :
    ∃ a' b', c = Term.bind g a' b' ∧ Par a a' ∧ Par b b' := by
  cases h with
  | bind ha hb => exact ⟨_, _, rfl, ha, hb⟩

theorem ctor_inv {d c : Nat} {cells : List Bool} {as t : Term} (h : Par (app (Term.atom (.ctor d c cells)) as) t) :
    ∃ as', t = app (Term.atom (.ctor d c cells)) as' ∧ Par as as' := by
  cases h with
  | node hf has => cases hf; exact ⟨_, rfl, has⟩

theorem nthArg {a : Term} : ∀ {i : Nat} {as as' : Term}, as.nthArg i = some a → Par as as' →
    ∃ a', as'.nthArg i = some a' ∧ Par a a' := by
  intro i
  induction i with
  | zero =>
    intro as as' h step
    match as, h with
    | Term.node (.arg _) _ _, h =>
      cases h
      obtain ⟨a', b', rfl, ha, _⟩ := node_inv rfl step
      exact ⟨a', rfl, ha⟩
  | succ i ih =>
    intro as as' h step
    match as, h with
    | Term.node (.arg _) _ _, h =>
      obtain ⟨a', b', rfl, _, hb⟩ := node_inv rfl step
      exact ih h hb

theorem nthCase {a : Term} : ∀ {i : Nat} {as as' : Term}, as.nthCase i = some a → Par as as' →
    ∃ a', as'.nthCase i = some a' ∧ Par a a' := by
  intro i
  induction i with
  | zero =>
    intro as as' h step
    match as, h with
    | Term.node .case _ _, h =>
      cases h
      obtain ⟨a', b', rfl, ha, _⟩ := node_inv rfl step
      exact ⟨a', rfl, ha⟩
  | succ i ih =>
    intro as as' h step
    match as, h with
    | Term.node .case _ _, h =>
      obtain ⟨a', b', rfl, _, hb⟩ := node_inv rfl step
      exact ih h hb

theorem dropArgs {as as' : Term} (h : IsArgs as) : ∀ (n : Nat), Par as as' → Par (as.dropArgs n) (as'.dropArgs n) := by
  induction h generalizing as' with
  | done => intro n step; cases step; exact refl _
  | arg _ ih =>
    intro n step
    obtain ⟨_, _, rfl, ha, hb⟩ := node_inv rfl step
    cases n with
    | zero => exact .node ha hb
    | succ n => exact ih n hb

theorem takeArgs {as as' : Term} (h : IsArgs as) : ∀ (n : Nat), Par as as' → Par (as.takeArgs n) (as'.takeArgs n) := by
  induction h generalizing as' with
  | done => intro n step; cases step; exact refl _
  | arg _ ih =>
    intro n step
    obtain ⟨_, _, rfl, ha, hb⟩ := node_inv rfl step
    cases n with
    | zero => exact refl _
    | succ n => exact .node ha (ih n hb)

theorem snoc {as as' a a' : Term} {π : Count} (h : IsArgs as) (ha : Par a a') : Par as as' → Par (Term.snoc π a as) (Term.snoc π a' as') := by
  induction h generalizing as' with
  | done => intro step; cases step; exact .node ha (refl _)
  | arg _ ih =>
    intro step
    obtain ⟨_, _, rfl, hb, hrest⟩ := node_inv rfl step
    exact .node hb (ih hrest)

/-! ### The order of steps does not matter -/

/-- Two results of `a` always have a common result. -/
def Meets (a : Term) : Prop := ∀ b c, Par a b → Par a c → ∃ d, Par b d ∧ Par c d

theorem Meets.parts {g : Tag} {a b : Term} (hg : Fixed g = true) (h : Meets (Term.node g a b)) : Meets a ∧ Meets b := by
  constructor
  · intro x y hx hy
    obtain ⟨d, h1, h2⟩ := h _ _ (.node hx (refl b)) (.node hy (refl b))
    obtain ⟨_, _, rfl, h1, _⟩ := node_inv hg h1
    obtain ⟨_, _, h, h2, _⟩ := node_inv hg h2
    cases h
    exact ⟨_, h1, h2⟩
  · intro x y hx hy
    obtain ⟨d, h1, h2⟩ := h _ _ (.node (refl a) hx) (.node (refl a) hy)
    obtain ⟨_, _, rfl, _, h1⟩ := node_inv hg h1
    obtain ⟨_, _, h, _, h2⟩ := node_inv hg h2
    cases h
    exact ⟨_, h1, h2⟩

theorem Meets.scope {g : Binder} {a b : Term} (h : Meets (Term.bind g a b)) : Meets b := by
  intro x y hx hy
  obtain ⟨d, h1, h2⟩ := h _ _ (.bind (refl a) hx) (.bind (refl a) hy)
  obtain ⟨_, _, rfl, _, h1⟩ := bind_inv h1
  obtain ⟨_, _, h, _, h2⟩ := bind_inv h2
  cases h
  exact ⟨_, h1, h2⟩

theorem Meets.fields {d c : Nat} {cells : List Bool} {as : Term} (h : Meets (app (Term.atom (.ctor d c cells)) as)) : Meets as := by
  intro x y hx hy
  obtain ⟨d, h1, h2⟩ := h _ _ (.node (refl _) hx) (.node (refl _) hy)
  obtain ⟨_, rfl, h3⟩ := ctor_inv h1
  obtain ⟨_, h, h4⟩ := ctor_inv h2
  cases h
  exact ⟨_, h3, h4⟩

theorem Meets.case {a : Term} : ∀ {i : Nat} {as : Term}, as.nthCase i = some a → Meets as → Meets a := by
  intro i
  induction i with
  | zero =>
    intro as h m
    match as, h with
    | Term.node .case _ _, h => cases h; exact (m.parts rfl).1
  | succ i ih =>
    intro as h m
    match as, h with
    | Term.node .case _ _, h => exact ih h (m.parts rfl).2

theorem Meets.arg {a : Term} : ∀ {i : Nat} {as : Term}, as.nthArg i = some a → Meets as → Meets a := by
  intro i
  induction i with
  | zero =>
    intro as h m
    match as, h with
    | Term.node (.arg _) _ _, h => cases h; exact (m.parts rfl).1
  | succ i ih =>
    intro as h m
    match as, h with
    | Term.node (.arg _) _ _, h => exact ih h (m.parts rfl).2

/-! Each of the next facts is about a term that can take a step at its top. Whatever a step did to it, there are results of its parts from
which the step at the top can still be finished. -/

theorem param_inv {π : Count} {A t a as y : Term} (h : Par (app (lam π A t) (arg π a as)) y) :
    ∃ t' a' as', Par t t' ∧ Par a a' ∧ Par as as' ∧
      ∀ {t3 a3 as3}, Par t' t3 → Par a' a3 → Par as' as3 → Par y (app (t3.inst a3) as3) := by
  cases h with
  | node hf hargs =>
    obtain ⟨_, t', rfl, _, ht⟩ := bind_inv hf
    obtain ⟨a', as', rfl, ha, has⟩ := node_inv rfl hargs
    exact ⟨t', a', as', ht, ha, has, .param⟩
  | param ht ha has => exact ⟨_, _, _, ht, ha, has, fun h1 h2 h3 => .node (h1.inst h2) h3⟩

theorem body_inv {t y : Term} (h : Par (app (Term.body .total t) done) y) : ∃ t', Par t t' ∧ ∀ {t3}, Par t' t3 → Par y t3 := by
  cases h with
  | node hf hargs =>
    obtain ⟨t', _, rfl, ht, hd⟩ := node_inv rfl hf
    cases hd; cases hargs
    exact ⟨t', ht, .body⟩
  | body ht => exact ⟨_, ht, fun h => h⟩

theorem fix_inv {n : Nat} {F as y : Term} (args : IsArgs as) (h : Par (app (Term.fix n F) as) y) :
    ∃ F' as', Par F F' ∧ Par as as' ∧ ∀ {F3 as3}, Par F' F3 → Par as' as3 → Par y (app F3 (Term.snoc .many (Term.again n F3) as3)) := by
  cases h with
  | node hf has =>
    obtain ⟨F', _, rfl, hF, hd⟩ := node_inv rfl hf
    cases hd
    exact ⟨F', _, hF, has, .fix (isArgs args has)⟩
  | fix _ hF has => exact ⟨_, _, hF, has, fun h1 h2 => .node h1 (snoc (isArgs args has) (.node h1 (refl _)) h2)⟩

theorem again_inv {n : Nat} {F as y : Term} (args : IsArgs as) (h : Par (app (Term.again n F) as) y) :
    ∃ F' as', Par F F' ∧ Par as as' ∧ ∀ {F3 as3}, Par F' F3 → Par as' as3 → Par y (app (Term.fix n F3) (as3.takeArgs n)) := by
  cases h with
  | node hf has =>
    obtain ⟨F', _, rfl, hF, hd⟩ := node_inv rfl hf
    cases hd
    exact ⟨F', _, hF, has, .again (isArgs args has)⟩
  | again _ hF has => exact ⟨_, _, hF, has, fun h1 h2 => .node (.node h1 (refl _)) (takeArgs (isArgs args has) n h2)⟩

theorem letIn_inv {π : Count} {A t u y : Term} (h : Par (Term.letIn π A t u) y) :
    ∃ t' u', Par t t' ∧ Par u u' ∧ ∀ {t3 u3}, Par t' t3 → Par u' u3 → Par y (u3.inst t3) := by
  cases h with
  | node ht hb =>
    obtain ⟨_, u', rfl, _, hu⟩ := bind_inv hb
    exact ⟨_, u', ht, hu, .letIn⟩
  | letIn ht hu => exact ⟨_, _, ht, hu, fun h1 h2 => h2.inst h1⟩

theorem iteTrue_inv {v P t Q u y : Term} {s : Shape} (h1 : v.shape = some s) (h2 : s.truthy = true) (h : Par (ite v P t Q u) y) :
    ∃ t', Par t t' ∧ ∀ {t3}, Par t' t3 → Par y (t3.inst (Term.proof (Term.atom .refl))) := by
  cases h with
  | node hb hs =>
    obtain ⟨_, _, rfl, ht, hu⟩ := node_inv rfl hs
    obtain ⟨_, t', rfl, _, ht⟩ := bind_inv ht
    obtain ⟨_, u', rfl, _, hu⟩ := bind_inv hu
    exact ⟨t', ht, .iteTrue (shape h1 hb) h2⟩
  | iteTrue h3 h4 ht => exact ⟨_, ht, fun h => h.inst (refl _)⟩
  | iteFalse h3 h4 hu => rw [h1] at h3; cases h3; rw [h2] at h4; cases h4

theorem iteFalse_inv {v P t Q u y : Term} {s : Shape} (h1 : v.shape = some s) (h2 : s.truthy = false) (h : Par (ite v P t Q u) y) :
    ∃ u', Par u u' ∧ ∀ {u3}, Par u' u3 → Par y (u3.inst (Term.proof (Term.atom .refl))) := by
  cases h with
  | node hb hs =>
    obtain ⟨_, _, rfl, ht, hu⟩ := node_inv rfl hs
    obtain ⟨_, t', rfl, _, ht⟩ := bind_inv ht
    obtain ⟨_, u', rfl, _, hu⟩ := bind_inv hu
    exact ⟨u', hu, .iteFalse (shape h1 hb) h2⟩
  | iteTrue h3 h4 ht => rw [h1] at h3; cases h3; rw [h2] at h4; cases h4
  | iteFalse h3 h4 hu => exact ⟨_, hu, fun h => h.inst (refl _)⟩

theorem add_inv {m n : Int} {y : Term} (h : Par (app (prim .add) (arg .many (lit (.int m)) (arg .many (lit (.int n)) done))) y) :
    Par y (lit (.int (m + n))) := by
  cases h with
  | node hf hargs =>
    obtain ⟨_, _, rfl, h1, h2⟩ := node_inv rfl hargs
    obtain ⟨_, _, rfl, h2, h3⟩ := node_inv rfl h2
    cases hf; cases h1; cases h2; cases h3
    exact .add m n
  | add => exact refl _

theorem less_inv {m n : Int} {y : Term} (h : Par (app (prim .less) (arg .many (lit (.int m)) (arg .many (lit (.int n)) done))) y) :
    Par y (lit (.bool (decide (m < n)))) := by
  cases h with
  | node hf hargs =>
    obtain ⟨_, _, rfl, h1, h2⟩ := node_inv rfl hargs
    obtain ⟨_, _, rfl, h2, h3⟩ := node_inv rfl h2
    cases hf; cases h1; cases h2; cases h3
    exact .less m n
  | less => exact refl _

theorem same_inv {kind m n : Nat} {y : Term}
    (h : Par (app (prim (.same kind)) (arg .many (lit (.other kind m)) (arg .many (lit (.other kind n)) done))) y) :
    Par y (lit (.bool (decide (m = n)))) := by
  cases h with
  | node hf hargs =>
    obtain ⟨_, _, rfl, h1, h2⟩ := node_inv rfl hargs
    obtain ⟨_, _, rfl, h2, h3⟩ := node_inv rfl h2
    cases hf; cases h1; cases h2; cases h3
    exact .same kind m n
  | same => exact refl _

theorem sameBox_inv {A : Term} {m n : Nat} {y : Term}
    (h : Par (app (prim .sameBox) (arg .erased A (arg .many (address m) (arg .many (address n) done)))) y) :
    Par y (lit (.bool (decide (m = n)))) := by
  cases h with
  | node hf hargs =>
    obtain ⟨_, _, rfl, _, h1⟩ := node_inv rfl hargs
    obtain ⟨_, _, rfl, h2, h3⟩ := node_inv rfl h1
    obtain ⟨_, _, rfl, h4, h5⟩ := node_inv rfl h3
    cases hf; cases h2; cases h4; cases h5
    exact .sameBox m n
  | sameBox => exact refl _

theorem stringLength_inv {t : String} {y : Term} (h : Par (app (prim .stringLength) (arg .many (lit (.string t)) done)) y) :
    Par y (lit (.int t.length)) := by
  cases h with
  | node hf hargs =>
    obtain ⟨_, _, rfl, h1, h2⟩ := node_inv rfl hargs
    cases hf; cases h1; cases h2
    exact .stringLength t
  | stringLength => exact refl _
  | test _ h => cases h

theorem test_inv {f : Prim} {v y : Term} {s : Shape} {b : Bool} (h1 : v.shape = some s) (h2 : s.test f = some b)
    (h : Par (app (prim f) (arg .many v done)) y) : Par y (lit (.bool b)) := by
  cases h with
  | node hf hargs =>
    obtain ⟨_, _, rfl, h3, h4⟩ := node_inv rfl hargs
    cases hf; cases h4
    exact .test (shape h1 h3) h2
  | stringLength => cases h2
  | test h3 h4 => rw [h1] at h3; cases h3; rw [h2] at h4; cases h4; exact refl _

theorem typedTest_inv {f : Prim} {A v y : Term} {s : Shape} {b : Bool} (h1 : v.shape = some s) (h2 : s.typedTest f = some b)
    (h : Par (app (prim f) (arg .erased A (arg .many v done))) y) : Par y (lit (.bool b)) := by
  cases h with
  | node hf hargs =>
    obtain ⟨_, _, rfl, _, h3⟩ := node_inv rfl hargs
    obtain ⟨_, _, rfl, h5, h4⟩ := node_inv rfl h3
    cases hf; cases h4
    exact .typedTest (shape h1 h5) h2
  | typedTest h3 h4 => rw [h1] at h3; cases h3; rw [h2] at h4; cases h4; exact refl _

theorem isData_inv {d : Nat} {v y : Term} {s : Shape} (h1 : v.shape = some s)
    (h : Par (app (Term.atom (.isData d)) (arg .many v done)) y) : Par y (lit (.bool (s.isData d))) := by
  cases h with
  | node hf hargs =>
    obtain ⟨_, _, rfl, h3, h4⟩ := node_inv rfl hargs
    cases hf; cases h4
    exact .isData (shape h1 h3)
  | isData h3 => rw [h1] at h3; cases h3; exact refl _

theorem case_inv {n d c : Nat} {cells : List Bool} {as arms arm y : Term} (args : IsArgs as) (case : arms.nthCase c = some arm)
    (h : Par (mat n (app (Term.atom (.ctor d c cells)) as) arms) y) :
    ∃ arm' as', Par arm arm' ∧ Par as as' ∧ ∀ {arm3 as3}, Par arm' arm3 → Par as' as3 →
      Par y (app arm3 (Term.snoc .erased (Term.proof (Term.atom .refl)) (as3.dropArgs n))) := by
  cases h with
  | node hv harms =>
    obtain ⟨as', rfl, has⟩ := ctor_inv hv
    obtain ⟨arm', case', harm⟩ := nthCase case harms
    exact ⟨arm', as', harm, has, .caseOf (isArgs args has) case'⟩
  | caseOf _ case' harm has =>
    rw [case] at case'
    cases case'
    exact ⟨_, _, harm, has, fun h1 h2 => .node h1 (snoc ((isArgs args has).drop n) (refl _) (dropArgs (isArgs args has) n h2))⟩

theorem field_inv {i d c : Nat} {cells : List Bool} {as a y : Term} (arg : as.nthArg i = some a) (cell : cells[i]? = some false)
    (h : Par (Term.field i (app (Term.atom (.ctor d c cells)) as)) y) : ∃ a', Par a a' ∧ ∀ {a3}, Par a' a3 → Par y a3 := by
  cases h with
  | node hv hd =>
    obtain ⟨as', rfl, has⟩ := ctor_inv hv
    obtain ⟨a', arg', ha⟩ := nthArg arg has
    cases hd
    exact ⟨a', ha, .field arg' cell⟩
  | field arg' _ ha =>
    rw [arg] at arg'
    cases arg'
    exact ⟨_, ha, fun h => h⟩

theorem up_inv {B t y : Term} (h : Par (Term.up B t) y) : ∃ t', Par t t' ∧ ∀ {t3}, Par t' t3 → Par y t3 := by
  cases h with
  | node _ ht => exact ⟨_, ht, .up⟩
  | up ht => exact ⟨_, ht, fun h => h⟩

theorem the_inv {B t y : Term} (h : Par (Term.the B t) y) : ∃ t', Par t t' ∧ ∀ {t3}, Par t' t3 → Par y t3 := by
  cases h with
  | node _ ht => exact ⟨_, ht, .the⟩
  | the ht => exact ⟨_, ht, fun h => h⟩

theorem down_inv {B x q y : Term} (h : Par (Term.down B x q) y) : ∃ x', Par x x' ∧ ∀ {x3}, Par x' x3 → Par y x3 := by
  cases h with
  | node _ he =>
    obtain ⟨x', _, rfl, hx, _⟩ := node_inv rfl he
    exact ⟨x', hx, .down⟩
  | down hx => exact ⟨_, hx, fun h => h⟩

/-- **The order of evaluation does not matter.** -/
theorem diamond (a : Term) : Meets a := by
  induction a with
  | var i => intro b c hb hc; cases hb; cases hc; exact ⟨_, .var i, .var i⟩
  | atom a => intro b c hb hc; cases hb; cases hc; exact ⟨_, .atom a, .atom a⟩
  | bind g a b iha ihb =>
    intro x y hx hy
    obtain ⟨a1, b1, rfl, ha1, hb1⟩ := bind_inv hx
    obtain ⟨a2, b2, rfl, ha2, hb2⟩ := bind_inv hy
    obtain ⟨a3, h1, h2⟩ := iha _ _ ha1 ha2
    obtain ⟨b3, h3, h4⟩ := ihb _ _ hb1 hb2
    exact ⟨_, .bind h1 h3, .bind h2 h4⟩
  | node g a b iha ihb =>
    -- If `b` or `c` comes from a step at the top, both can still finish that step.
    have top : ∀ x y, Par (Term.node g a b) x → Par (Term.node g a b) y →
        (∃ d, Par x d ∧ Par y d) ∨ ∃ a' b', x = Term.node g a' b' ∧ Par a a' ∧ Par b b' := by
      intro x y hx hy
      cases hx with
      | node ha hb => exact .inr ⟨_, _, rfl, ha, hb⟩
      | param ht ha has =>
        left
        obtain ⟨t2, a2, as2, ht2, ha2, has2, finish⟩ := param_inv hy
        obtain ⟨t3, h1, h2⟩ := iha.scope _ _ ht ht2
        obtain ⟨a3, h3, h4⟩ := (ihb.parts rfl).1 _ _ ha ha2
        obtain ⟨as3, h5, h6⟩ := (ihb.parts rfl).2 _ _ has has2
        exact ⟨_, .node (h1.inst h3) h5, finish h2 h4 h6⟩
      | body ht =>
        left
        obtain ⟨t2, ht2, finish⟩ := body_inv hy
        obtain ⟨t3, h1, h2⟩ := (iha.parts rfl).1 _ _ ht ht2
        exact ⟨_, h1, finish h2⟩
      | fix args hF has =>
        left
        obtain ⟨F2, as2, hF2, has2, finish⟩ := fix_inv args hy
        obtain ⟨F3, h1, h2⟩ := (iha.parts rfl).1 _ _ hF hF2
        obtain ⟨as3, h3, h4⟩ := ihb _ _ has has2
        exact ⟨_, .node h1 (snoc (isArgs args has) (.node h1 (refl _)) h3), finish h2 h4⟩
      | again args hF has =>
        left
        obtain ⟨F2, as2, hF2, has2, finish⟩ := again_inv args hy
        obtain ⟨F3, h1, h2⟩ := (iha.parts rfl).1 _ _ hF hF2
        obtain ⟨as3, h3, h4⟩ := ihb _ _ has has2
        exact ⟨_, .node (.node h1 (refl _)) (takeArgs (isArgs args has) _ h3), finish h2 h4⟩
      | letIn ht hu =>
        left
        obtain ⟨t2, u2, ht2, hu2, finish⟩ := letIn_inv hy
        obtain ⟨t3, h1, h2⟩ := iha _ _ ht ht2
        obtain ⟨u3, h3, h4⟩ := ihb.scope _ _ hu hu2
        exact ⟨_, h3.inst h1, finish h2 h4⟩
      | iteTrue h h' ht =>
        left
        obtain ⟨t2, ht2, finish⟩ := iteTrue_inv h h' hy
        obtain ⟨t3, h1, h2⟩ := (ihb.parts rfl).1.scope _ _ ht ht2
        exact ⟨_, h1.inst (refl _), finish h2⟩
      | iteFalse h h' hu =>
        left
        obtain ⟨u2, hu2, finish⟩ := iteFalse_inv h h' hy
        obtain ⟨u3, h1, h2⟩ := (ihb.parts rfl).2.scope _ _ hu hu2
        exact ⟨_, h1.inst (refl _), finish h2⟩
      | add => exact .inl ⟨_, refl _, add_inv hy⟩
      | less => exact .inl ⟨_, refl _, less_inv hy⟩
      | same => exact .inl ⟨_, refl _, same_inv hy⟩
      | sameBox => exact .inl ⟨_, refl _, sameBox_inv hy⟩
      | stringLength => exact .inl ⟨_, refl _, stringLength_inv hy⟩
      | test h h' => exact .inl ⟨_, refl _, test_inv h h' hy⟩
      | typedTest h h' => exact .inl ⟨_, refl _, typedTest_inv h h' hy⟩
      | isData h => exact .inl ⟨_, refl _, isData_inv h hy⟩
      | caseOf args case harm has =>
        left
        obtain ⟨arm2, as2, harm2, has2, finish⟩ := case_inv args case hy
        obtain ⟨arm3, h1, h2⟩ := ihb.case case _ _ harm harm2
        obtain ⟨as3, h3, h4⟩ := iha.fields _ _ has has2
        exact ⟨_, .node h1 (snoc ((isArgs args has).drop _) (refl _) (dropArgs (isArgs args has) _ h3)), finish h2 h4⟩
      | field arg cell ha =>
        left
        obtain ⟨a2, ha2, finish⟩ := field_inv arg cell hy
        obtain ⟨a3, h1, h2⟩ := iha.fields.arg arg _ _ ha ha2
        exact ⟨_, h1, finish h2⟩
      | up ht =>
        left
        obtain ⟨t2, ht2, finish⟩ := up_inv hy
        obtain ⟨t3, h1, h2⟩ := ihb _ _ ht ht2
        exact ⟨_, h1, finish h2⟩
      | the ht =>
        left
        obtain ⟨t2, ht2, finish⟩ := the_inv hy
        obtain ⟨t3, h1, h2⟩ := ihb _ _ ht ht2
        exact ⟨_, h1, finish h2⟩
      | down hx =>
        left
        obtain ⟨x2, hx2, finish⟩ := down_inv hy
        obtain ⟨x3, h1, h2⟩ := (ihb.parts rfl).1 _ _ hx hx2
        exact ⟨_, h1, finish h2⟩
      | proof =>
        left
        cases hy with
        | node => exact ⟨_, .proof (q' := done) (r' := done), .proof⟩
        | proof => exact ⟨_, .proof (q' := done) (r' := done), .proof⟩
    intro x y hx hy
    rcases top x y hx hy with h | ⟨a1, b1, rfl, ha1, hb1⟩
    · exact h
    rcases top y _ hy hx with ⟨d, h1, h2⟩ | ⟨a2, b2, rfl, ha2, hb2⟩
    · exact ⟨d, h2, h1⟩
    obtain ⟨a3, h1, h2⟩ := iha _ _ ha1 ha2
    obtain ⟨b3, h3, h4⟩ := ihb _ _ hb1 hb2
    exact ⟨_, .node h1 h3, .node h2 h4⟩

end Par

/-- Any number of steps. -/
inductive Steps : Term → Term → Prop where
  | refl (a) : Steps a a
  | head {a b c} : Par a b → Steps b c → Steps a c

/-- The terms have a common result. -/
def Join (a b : Term) : Prop := ∃ c, Steps a c ∧ Steps b c

namespace Steps

theorem one {a b : Term} (h : Par a b) : Steps a b := .head h (.refl b)

theorem trans {a b c : Term} (h : Steps a b) (h' : Steps b c) : Steps a c := by
  induction h with
  | refl => exact h'
  | head step _ ih => exact .head step (ih h')

theorem node {g : Tag} {a a' b b' : Term} (ha : Steps a a') (hb : Steps b b') : Steps (Term.node g a b) (Term.node g a' b') := by
  induction ha with
  | refl a =>
    induction hb with
    | refl => exact .refl _
    | head step _ ih => exact .head (.node (.refl a) step) ih
  | head step _ ih => exact .head (.node step (.refl _)) ih

theorem bind {g : Binder} {a a' b b' : Term} (ha : Steps a a') (hb : Steps b b') : Steps (Term.bind g a b) (Term.bind g a' b') := by
  induction ha with
  | refl a =>
    induction hb with
    | refl => exact .refl _
    | head step _ ih => exact .head (.bind (.refl a) step) ih
  | head step _ ih => exact .head (.bind step (.refl _)) ih

theorem rename {a b : Term} (h : Steps a b) (ξ : Nat → Nat) : Steps (a.rename ξ) (b.rename ξ) := by
  induction h with
  | refl => exact .refl _
  | head step _ ih => exact .head (step.rename ξ) ih

theorem strip {a b c : Term} (h : Par a b) (hs : Steps a c) : ∃ d, Steps b d ∧ Par c d := by
  induction hs generalizing b with
  | refl => exact ⟨b, .refl b, h⟩
  | head step _ ih =>
    obtain ⟨d, h1, h2⟩ := Par.diamond _ _ _ h step
    obtain ⟨e, h3, h4⟩ := ih h2
    exact ⟨e, .head h1 h3, h4⟩

theorem meet {a b c : Term} (hb : Steps a b) (hc : Steps a c) : Join b c := by
  induction hb generalizing c with
  | refl => exact ⟨c, hc, .refl c⟩
  | head step _ ih =>
    obtain ⟨d, h1, h2⟩ := strip step hc
    obtain ⟨e, h3, h4⟩ := ih h1
    exact ⟨e, h3, .head h2 h4⟩

theorem atom_inv {a : Atom} {t : Term} (h : Steps (Term.atom a) t) : t = Term.atom a := by
  generalize ha : Term.atom a = s at h
  induction h with
  | refl => rfl
  | head step _ ih => subst ha; cases step; exact ih rfl

theorem node_inv {g : Tag} {a b t : Term} (hg : Par.Fixed g = true) (h : Steps (Term.node g a b) t) :
    ∃ a' b', t = Term.node g a' b' ∧ Steps a a' ∧ Steps b b' := by
  generalize hs : Term.node g a b = s at h
  induction h generalizing a b with
  | refl => exact ⟨a, b, hs.symm, .refl a, .refl b⟩
  | head step _ ih =>
    subst hs
    obtain ⟨a1, b1, rfl, ha, hb⟩ := Par.node_inv hg step
    obtain ⟨a2, b2, rfl, ha', hb'⟩ := ih rfl
    exact ⟨a2, b2, rfl, .head ha ha', .head hb hb'⟩

theorem bind_inv {g : Binder} {a b t : Term} (h : Steps (Term.bind g a b) t) :
    ∃ a' b', t = Term.bind g a' b' ∧ Steps a a' ∧ Steps b b' := by
  generalize hs : Term.bind g a b = s at h
  induction h generalizing a b with
  | refl => exact ⟨a, b, hs.symm, .refl a, .refl b⟩
  | head step _ ih =>
    subst hs
    obtain ⟨a1, b1, rfl, ha, hb⟩ := Par.bind_inv step
    obtain ⟨a2, b2, rfl, ha', hb'⟩ := ih rfl
    exact ⟨a2, b2, rfl, .head ha ha', .head hb hb'⟩

end Steps

namespace Join

theorem refl (a : Term) : Join a a := ⟨a, .refl a, .refl a⟩
theorem symm {a b : Term} : Join a b → Join b a := fun ⟨c, h1, h2⟩ => ⟨c, h2, h1⟩
theorem one {a b : Term} (h : Par a b) : Join a b := ⟨b, .one h, .refl b⟩

theorem trans {a b c : Term} : Join a b → Join b c → Join a c := by
  rintro ⟨x, h1, h2⟩ ⟨y, h3, h4⟩
  obtain ⟨z, h5, h6⟩ := h2.meet h3
  exact ⟨z, h1.trans h5, h4.trans h6⟩

theorem node {g : Tag} {a a' b b' : Term} : Join a a' → Join b b' → Join (Term.node g a b) (Term.node g a' b') :=
  fun ⟨_, h1, h2⟩ ⟨_, h3, h4⟩ => ⟨_, h1.node h3, h2.node h4⟩

theorem bind {g : Binder} {a a' b b' : Term} : Join a a' → Join b b' → Join (Term.bind g a b) (Term.bind g a' b') :=
  fun ⟨_, h1, h2⟩ ⟨_, h3, h4⟩ => ⟨_, h1.bind h3, h2.bind h4⟩

theorem rename {a b : Term} (ξ : Nat → Nat) : Join a b → Join (a.rename ξ) (b.rename ξ) :=
  fun ⟨_, h1, h2⟩ => ⟨_, h1.rename ξ, h2.rename ξ⟩

end Join

/-! ## Equal terms have a common result -/

/-- `σ` replaces each variable whose value is known with that value, up to evaluation. -/
def Fills (Γ : Ctx) (σ : Nat → Term) : Prop :=
  ∀ i (e : Entry) v, Γ[i]? = some e → e.val = some v → Join (σ i) ((v.shift (i + 1)).subst σ)

theorem shift_succ_subst (v : Term) (i : Nat) (σ τ : Nat → Term) (h : ∀ j, τ (j + 1) = (σ j).rename (· + 1)) :
    (v.shift (i + 1 + 1)).subst τ = ((v.shift (i + 1)).subst σ).rename (· + 1) := by
  simp only [shift, subst_rename, rename_subst]
  congr
  funext j
  exact h (j + (i + 1))

theorem Fills.lift {Γ : Ctx} {σ : Nat → Term} {e : Entry} (h : Fills Γ σ) (he : e.val = none) : Fills (e :: Γ) (liftSubst σ) := by
  intro i e' v hi hv
  cases i with
  | zero => cases hi; rw [he] at hv; cases hv
  | succ i =>
    rw [shift_succ_subst v i σ (liftSubst σ) (fun _ => rfl)]
    exact (h i e' v hi hv).rename _

/-- Replaces all known values of a context. -/
def fill : Ctx → Nat → Term
  | [], i => var i
  | e :: Γ, 0 =>
    match e.val with
    | some v => (v.subst (fill Γ)).shift 1
    | none => var 0
  | _ :: Γ, i + 1 => (fill Γ i).shift 1

theorem fills_fill (Γ : Ctx) : Fills Γ (fill Γ) := by
  induction Γ with
  | nil => intro i e v hi; cases hi
  | cons e Γ ih =>
    intro i e' v hi hv
    cases i with
    | zero =>
      cases hi
      have : (v.shift (0 + 1)).subst (fill (e :: Γ)) = fill (e :: Γ) 0 := by
        simp only [fill, hv, shift, subst_rename, rename_subst]
      rw [this]
      exact .refl _
    | succ i =>
      rw [shift_succ_subst v i (fill Γ) (fill (e :: Γ)) (fun _ => rfl)]
      exact (ih i e' v hi hv).rename _

variable {M : Module}

/-- **Equal terms can be evaluated to a common result**, after known values are filled in. -/
theorem Equal.join {Γ : Ctx} {a b : Term} (h : Equal Γ a b) :
    ∀ {σ}, Fills Γ σ → Join (a.subst σ) (b.subst σ) := by
  have step : ∀ {a b : Term} {σ : Nat → Term}, Par a b → Join (a.subst σ) (b.subst σ) :=
    fun h => .one (h.subst fun _ => .refl _)
  induction h with
  | refl => intros; exact .refl _
  | symm _ ih => intro σ f; exact (ih f).symm
  | trans _ _ ih1 ih2 => intro σ f; exact (ih1 f).trans (ih2 f)
  | node _ _ iha ihb => intro σ f; exact .node (iha f) (ihb f)
  | bind he _ _ iha ihb => intro σ f; exact .bind (iha f) (ihb (f.lift he))
  | known hi hv => intro σ f; exact f _ _ _ hi hv
  | param => intros; exact step (.param (.refl _) (.refl _) (.refl _))
  | body => intros; exact step (.body (.refl _))
  | letIn => intros; exact step (.letIn (.refl _) (.refl _))
  | iteTrue h h' => intros; exact step (.iteTrue h h' (.refl _))
  | iteFalse h h' => intros; exact step (.iteFalse h h' (.refl _))
  | prim h =>
    intros
    cases h with
    | add => exact step (.add _ _)
    | less => exact step (.less _ _)
    | same => exact step (.same _ _ _)
    | sameBox => exact step (.sameBox _ _)
    | stringLength => exact step (.stringLength _)
    | test h h' => exact step (.test h h')
    | typedTest h h' => exact step (.typedTest h h')
  | isData h => intros; exact step (.isData h)
  | fix args => intros; exact step (.fix args (.refl _) (.refl _))
  | again args => intros; exact step (.again args (.refl _) (.refl _))
  | caseOf args case => intros; exact step (.caseOf args case (.refl _) (.refl _))
  | field arg cell => intros; exact step (.field arg cell (.refl _))
  | up => intros; exact step (.up (.refl _))
  | the => intros; exact step (.the (.refl _))
  | down => intros; exact step (.down (.refl _))
  | proof => intros; exact step .proof

/-! ## Types of different form are different -/

/-- A type cannot be its own type. -/
theorem sort_inj {Γ : Ctx} {s s' : Level} (h : Equal Γ (sort s) (sort s')) : s = s' := by
  obtain ⟨c, h1, h2⟩ := h.join (fills_fill Γ)
  have := h1.atom_inv.symm.trans h2.atom_inv
  simpa using this

/-- For example, `Int` and `String` are different. -/
theorem base_inj {Γ : Ctx} {b b' : Base} (h : Equal Γ (base b) (base b')) : b = b' := by
  obtain ⟨c, h1, h2⟩ := h.join (fills_fill Γ)
  have := h1.atom_inv.symm.trans h2.atom_inv
  simpa using this

theorem base_not_function {Γ : Ctx} {b : Base} {π : Count} {A T : Term} :
    ¬ Equal Γ (base b) (pi π A T) := by
  intro h
  obtain ⟨c, h1, h2⟩ := h.join (fills_fill Γ)
  obtain ⟨_, _, rfl, _, _⟩ := h2.bind_inv
  cases h1.atom_inv

theorem base_not_result {Γ : Ctx} {b : Base} {ε : Mode} {B : Term} : ¬ Equal Γ (base b) (ret ε B) := by
  intro h
  obtain ⟨c, h1, h2⟩ := h.join (fills_fill Γ)
  obtain ⟨_, _, rfl, _, _⟩ := Steps.node_inv rfl h2
  cases h1.atom_inv

theorem function_not_result {Γ : Ctx} {π : Count} {ε : Mode} {A T B : Term} :
    ¬ Equal Γ (pi π A T) (ret ε B) := by
  intro h
  obtain ⟨c, h1, h2⟩ := h.join (fills_fill Γ)
  obtain ⟨_, _, rfl, _, _⟩ := h1.bind_inv
  obtain ⟨_, _, h, _, _⟩ := Steps.node_inv rfl h2
  cases h

/-- Equal function types have the same count, and their parameters and results have common results. -/
theorem pi_inj {Γ : Ctx} {π π' : Count} {A A' T T' : Term} (h : Equal Γ (pi π A T) (pi π' A' T')) :
    π = π' ∧ Join (A.subst (fill Γ)) (A'.subst (fill Γ)) ∧ Join (T.subst (liftSubst (fill Γ))) (T'.subst (liftSubst (fill Γ))) := by
  obtain ⟨c, h1, h2⟩ := h.join (fills_fill Γ)
  obtain ⟨_, _, rfl, hA, hT⟩ := h1.bind_inv
  obtain ⟨_, _, h, hA', hT'⟩ := h2.bind_inv
  cases h
  exact ⟨rfl, ⟨_, hA, hA'⟩, ⟨_, hT, hT'⟩⟩

theorem ret_inj {Γ : Ctx} {ε ε' : Mode} {B B' : Term} (h : Equal Γ (ret ε B) (ret ε' B')) :
    ε = ε' ∧ Join (B.subst (fill Γ)) (B'.subst (fill Γ)) := by
  obtain ⟨c, h1, h2⟩ := h.join (fills_fill Γ)
  obtain ⟨_, _, rfl, hB, _⟩ := Steps.node_inv rfl h1
  obtain ⟨_, _, h, hB', _⟩ := Steps.node_inv rfl h2
  cases h
  exact ⟨rfl, ⟨_, hB, hB'⟩⟩

end Typekernel
