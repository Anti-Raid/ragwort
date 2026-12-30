import Typekernel.Counts
import Typekernel.Live.Declared

/-!
# Definitions

A module is a list of definitions around a main program. Its meaning is a chain of `let`s, so a definition can mention only what comes
before it. If it could also mention itself, `(define: p False p)` would prove `False`.

Functions that call each other are declared first and get their values by assignments. Total code cannot read such a variable.

A definition is a variable here. The kernel gives it a name instead. The declaration of a data type cannot mention definitions, so names
of types have to be unfolded in it first.
-/

namespace Typekernel.Core

open Term

inductive Item where
  /-- `(define: x A t)` with a total value, which types know. Functions belong here, also those whose calls are programs. -/
  | known (A t : Term)
  /-- A name for a type, a type function or a theorem. It does not exist at run time. -/
  | erased (A t : Term)
  /-- `(define: x A t)` where `t` is a program. Later types know only `A`. With the type `Void`, it is an expression at the top level. -/
  | run (A t : Term)
  /-- A variable that gets its value later, or more than once. -/
  | declare (A : Term)

def Item.entry : Item → Entry
  | known A t => ⟨.many, A, some t, false, false⟩
  | erased A t => ⟨.erased, A, some t, false, false⟩
  | run A _ => ⟨.many, A, none, false, false⟩
  | declare A => ⟨.many, A, none, true, false⟩

/-- The definition as a `let` around the rest of the module. -/
def Item.around : Item → Term → Term
  | known A t, rest => letIn .many A t rest
  | erased A t, rest => letIn .erased A t rest
  | run A t, rest => letRun .many false A t rest
  | declare A, rest => Term.declare A rest

/-- A module as one program. -/
def program : List Item → Term → Term
  | [], main => main
  | item :: items, main => item.around (program items main)

/-- What runs does not use erased definitions. -/
def Runnable (Γ : Ctx) (U : Uses) : Prop := ∀ i (e : Entry), Γ[i]? = some e → e.count = .erased → U i = .erased

section
variable (M : Module)

/-- `ItemOk M Γ item U`: the definition is right after the definitions `Γ`, and uses `U` of them at run time. -/
inductive ItemOk (Γ : Ctx) : Item → Uses → Prop where
  | known {A t l U} : Ok M (.term .erased Γ A (sort (.type l)) .total Uses.none) → Ok M (.term .runtime Γ t A .total U) → ItemOk Γ (.known A t) U
  | erased {A t s} : Ok M (.term .erased Γ A (sort s) .total Uses.none) → Ok M (.term .erased Γ t A .total Uses.none) →
      ItemOk Γ (.erased A t) Uses.none
  | run {A t l U} : Ok M (.term .erased Γ A (sort (.type l)) .total Uses.none) → Ok M (.term .runtime Γ t A .prog U) → ItemOk Γ (.run A t) U
  | declare {A l} : Ok M (.term .erased Γ A (sort (.type l)) .total Uses.none) → ItemOk Γ (.declare A) Uses.none

/-- `ItemsOk M Γ items Δ`: each definition is checked once, after the earlier ones. `Δ` has all definitions. -/
inductive ItemsOk : Ctx → List Item → Ctx → Prop where
  | nil {Γ} : ItemsOk Γ [] Γ
  | cons {Γ Δ item items U} : ItemOk M Γ item U → Runnable Γ U → ItemsOk (item.entry :: Γ) items Δ → ItemsOk Γ (item :: items) Δ

end

variable {M : Module}

theorem Runnable.outside {Γ : Ctx} {e : Entry} {U : Uses} (h : Runnable (e :: Γ) U) : Runnable Γ U.outside := fun i e' hi => h (i + 1) e' hi

theorem Runnable.after {Γ : Ctx} {U V : Uses} {π : Count} (hU : Runnable Γ U) (hV : Runnable Γ V) : Runnable Γ ((U.times π).plus V) :=
  fun i e hi he => Count.plus_erased.mpr ⟨Count.times_erased.mpr (.inr (hU i e hi he)), hV i e hi he⟩

/-- A module whose definitions are right is one right program. -/
theorem ItemsOk.program {Γ Δ : Ctx} {items : List Item} (h : ItemsOk M Γ items Δ) {main : Term} {b : Base} {ε : Mode} {U : Uses}
    (hm : Ok M (.term .runtime Δ main (base b) ε U)) (hU : Runnable Δ U) :
    ∃ δ V, Ok M (.term .runtime Γ (program items main) (base b) δ V) ∧ Runnable Γ V := by
  induction h with
  | nil => exact ⟨_, _, hm, hU⟩
  | @cons Γ _ item _ W hi hW _ ih =>
    obtain ⟨δ, V, h, hV⟩ := ih hm hU
    have all (π : Count) : Count.many.allows π = true := by cases π <;> rfl
    cases hi with
    | known hA ht => exact ⟨_, _, .letTotal (π := .many) (B := base b) (by decide) hA ht h (all _), hW.after hV.outside⟩
    | erased hA ht => exact ⟨_, _, .letErased (B := base b) hA ht h (hV 0 _ rfl rfl), hV.outside⟩
    | run hA ht => exact ⟨_, _, .letProg (π := .many) (B := base b) (by decide) hA ht h (all _) (.runsProg (l := 0) .base), hW.after hV.outside⟩
    | declare hA => exact ⟨_, _, .declare (B := base b) hA h (.runsProg (l := 0) .base), hV.outside⟩

/-- **S1 and S3 for modules.** A module whose definitions and main program are accepted never uses a value against its type, and never
reads anything erased. -/
theorem never_wrong_module (hM : Accepted M) {items : List Item} {Δ : Ctx} (h : ItemsOk M [] items Δ) {main : Term} {b : Base} {ε : Mode}
    {U : Uses} (hm : Ok M (.term .runtime Δ main (base b) ε U)) (hU : Runnable Δ U) (n : Nat) :
    (program items main).run n ≠ .wrong := by
  obtain ⟨_, _, h, _⟩ := h.program hm hU
  exact Live.never_wrong hM h n

/-- **S2 for modules.** The definitions of an accepted module do not help to prove `False`. This is about modules in which no definition
has to run first: after `(define: x Never (raise 1))` there is a proof, but nothing after that definition ever runs. -/
theorem no_proof_of_false_module (hM : Accepted M) {items : List Item} {Δ : Ctx} (h : ItemsOk M [] items Δ)
    (total : ∀ A t, .run A t ∉ items) (t : Term) (U : Uses) : ¬ Ok M (.term .erased Δ t (atom .false) .total U) := by
  let _ : Decls := ⟨M.data⟩
  have facts : Facts M := facts_of_accepted hM fun _ _ h => h
  have values {Γ Δ : Ctx} {items : List Item} (h : ItemsOk M Γ items Δ) (total : ∀ A t, .run A t ∉ items) {σ : Nat → Term} (f : Live.Fits Γ σ) :
      ∃ τ, Live.Fits Δ τ := by
    induction h generalizing σ with
    | nil => exact ⟨σ, f⟩
    | cons hi _ _ ih =>
      have ih {τ : Nat → Term} := ih (σ := τ) fun A t h => total A t (.tail _ h)
      cases hi with
      | known hA ht | erased hA ht =>
        obtain ⟨P, hP⟩ := Live.typed facts ht f
        exact ih (f.cons hP (Live.same_sort facts hA f) (fun _ => Live.member facts ht f hP) (fun _ h => by cases h; exact .refl _) rfl)
      | run => exact absurd (.head _) (total _ _)
      | declare hA =>
        have same := Live.same_sort facts hA f
        obtain ⟨P, hP⟩ := same.shown
        exact ih (f.cons (a := hole) hP same (fun h => by cases h) (fun _ h => by cases h) rfl)
  intro proof
  obtain ⟨σ, f⟩ := values h total (.nil var)
  exact Live.no_absurd facts proof f

/-- No definition proves `False`, whatever it mentions, itself included. -/
theorem no_circular_proof (hM : Accepted M) {t : Term} {items : List Item} {Δ : Ctx} : ¬ ItemsOk M [] (.erased (atom .false) t :: items) Δ := by
  intro h
  cases h with
  | cons hi => cases hi with | erased _ ht => exact no_proof_of_false hM ht

end Typekernel.Core
