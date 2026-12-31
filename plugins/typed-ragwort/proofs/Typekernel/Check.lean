import Typekernel.TypedEquality

/-!
# Checking simple terms

`types` tries the rules for types, and for the total terms that occur in them. The example programs use it where a rule only asks whether something
is a type.
-/

namespace Typekernel.Core

open Term

section
variable {M : Module} {Γ : Ctx}

theorem var_checked {i : Nat} {e : Entry} {T : Term} (h : Γ[i]? = some e) (hl : e.late = false) (hT : e.ty.shift (i + 1) = T) :
    Ok M (.term .erased Γ (var i) T .total Uses.none) := hT ▸ Ok.var (p := .erased) h hl

theorem lit_checked {l : Lit} {T : Term} (hT : l.ty = T) : Ok M (.term .erased Γ (lit l) T .total Uses.none) := hT ▸ .lit

theorem ctor_checked {d c : Nat} {D : Data} {C : Ctor} {cells : List Bool} {T : Term} (hD : M.data d = some D) (hC : D.ctors[c]? = some C)
    (hcells : C.cells = cells) (hT : C.ty = T) : Ok M (.term .erased Γ (atom (.ctor d c cells)) T .total Uses.none) := hT ▸ hcells ▸ Ok.ctor hD hC

theorem field_checked {v ps T A : Term} {d i : Nat} {π : Count} {s : Level} {D : Data} {C : Ctor}
    (hv : Ok M (.term .erased Γ v (dataType d ps) .total Uses.none)) (hD : M.data d = some D) (hC : D.ctors = [C]) (hT : ps.applyType C.ty = some T)
    (hA : FieldType v ps.argCount T i π A) (hcells : C.cells[i]? = some false) (sort : Ok M (.term .erased Γ A (sort s) .total Uses.none)) :
    Ok M (.term .erased Γ (field i v) A .total Uses.none) := .field hD hC hv hT hA (fun _ => rfl) hcells sort

theorem lams_checked {ε : Mode} {t B : Term} (h : Ok M (.term .erased Γ t B .total Uses.none)) :
    Ok M (.lams .erased Γ (body ε t) (ret ε B) Uses.none) := .lamsBody h (by cases ε <;> rfl)

theorem lamsLam_checked {π : Count} {A t T : Term} (h : Ok M (.lams .erased (⟨π, A, none, false, false⟩ :: Γ) t T Uses.none)) :
    Ok M (.lams .erased Γ (lam π A t) (pi π A T) Uses.none) := .lamsLam h (by cases π <;> rfl)

theorem ite_checked {b t u B : Term} {s : Level} (hb : Ok M (.term .erased Γ b (base .bool) .total Uses.none))
    (ht : Ok M (.term .erased (⟨.erased, eq (base .bool) b yes, none, false, false⟩ :: Γ) t (B.shift 1) .total Uses.none))
    (hu : Ok M (.term .erased (⟨.erased, eq (base .bool) b no, none, false, false⟩ :: Γ) u (B.shift 1) .total Uses.none))
    (hB : Ok M (.term .erased Γ B (sort s) .total Uses.none)) :
    Ok M (.term .erased Γ (ite b (eq (base .bool) b yes) t (eq (base .bool) b no) u) B .total Uses.none) :=
  .iteTotal (U := Uses.none) (V := Uses.none) (W := Uses.none) hb rfl rfl ht rfl hu rfl (.runsTotal hB)

theorem app_checked {f as T B : Term} {s : Level} (hf : Ok M (.term .erased Γ f T .total Uses.none)) (has : Ok M (.args .erased Γ as T B .total Uses.none))
    (hB : Ok M (.term .erased Γ B (sort s) .total Uses.none)) : Ok M (.term .erased Γ (app f as) B .total Uses.none) := .app hf has (.runsTotal hB)

theorem arg_checked {π : Count} {a as A T B : Term} (hπ : π ≠ .erased) (ha : Ok M (.term .erased Γ a A .total Uses.none))
    (has : Ok M (.args .erased Γ as (T.inst a) B .total Uses.none)) : Ok M (.args .erased Γ (arg π a as) (pi π A T) B .total Uses.none) := by
  have := Ok.argsTotal hπ ha has
  rwa [show (Uses.none.times π).plus Uses.none = Uses.none from funext fun _ => by cases π <;> rfl] at this
end

syntax "types" : tactic

macro_rules
  | `(tactic| types) => `(tactic| focus first
    | assumption
    | exact Ok.base
    | exact Ok.falsum
    | exact Ok.sort
    | exact lit_checked rfl
    | exact var_checked rfl rfl rfl
    | exact Ok.prim
    | exact Ok.data rfl
    | exact ctor_checked rfl rfl rfl rfl
    | exact Ok.isData rfl
    | exact Ok.argsDone
    | exact Ok.argsProof
    | (apply Ok.runsTotal (s := .type 0); types; done)
    | (apply Ok.runsTotal; types; done)
    | (apply Ok.runsProg (l := 0); types; done)
    | (apply Ok.runsProg; types; done)
    | (apply Ok.boxOf; types; done)
    | (apply Ok.nullable; types; done)
    | (apply Ok.such; types; types; done)
    | (apply Ok.effect; types; types; done)
    | (apply Ok.resumption; types; types; done)
    | (apply Ok.eqType; types; types; types; done)
    | (apply Ok.partType; types; types; types; types; done)
    | (apply Ok.teleRet; types; done)
    | (apply Ok.teleRetProof; types; done)
    | (apply Ok.teleAll; types; done)
    | (apply Ok.telePi (l := 0) (s := .type 0); types; types; done)
    | (apply Ok.telePi; types; types; done)
    | (apply Ok.telePiProof; types; types; done)
    | (apply lams_checked; types; done)
    | (apply lamsLam_checked; types; done)
    | (apply Ok.lam; types; types; done)
    | (apply Ok.tele; types; done)
    | (apply Ok.argsErased; types; types; done)
    | (apply arg_checked (by decide); types; types; done)
    | (apply app_checked; types; types; types; done)
    | (apply field_checked; types; rfl; rfl; rfl; (repeat first | exact .here | apply Typekernel.FieldType.later); rfl; types; done)
    | (apply ite_checked; types; types; types; types; done)
    | (apply Ok.the; types; types; done)
    | (apply Ok.up; types; types; types; done)
    | exact Ok.subSuch
    | fail "not a type that these rules can check")

end Typekernel.Core
