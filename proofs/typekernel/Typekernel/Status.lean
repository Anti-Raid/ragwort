import Lean
import Typekernel.Attacks
import Typekernel.Declared
import Typekernel.Examples
import Typekernel.Safety

/-!
# What is proven

The build fails here if a theorem of the first list loses its proof, or if one of the second list gets one and is not moved.
-/

open Lean Elab Command

namespace Typekernel

def proven : List Name :=
  [``Par.diamond, ``Equal.join, ``sort_inj, ``base_inj, ``base_not_function, ``base_not_result, ``function_not_result, ``pi_inj,
   ``ret_inj, ``total_not_safe, ``no_type_in_type, ``sound, ``facts_of_good, ``no_proof_of_false, ``works, ``never_wrong,
   ``Term.subst_subst, ``Term.inst_subst, ``counted_of_ok, ``unused_of_ok, ``no_overuse, ``no_missing_argument, ``no_total_read,
   ``no_total_perform, ``no_type_at_run_time, ``no_address, ``no_negative_field, ``no_missing_case, ``no_total_match,
   ``inc_accepted, ``incText_never_wrong, ``countdown_never_wrong, ``assignX_never_wrong, ``sameBoxFn_accepted, ``twoBoxes_never_wrong,
   ``shapes_good, ``area_accepted, ``area_never_wrong, ``areaAny_never_wrong, ``firstOfPair_never_wrong, ``forest_good,
   ``lengthOf3_never_wrong, ``firstChild_never_wrong, ``screen_good, ``clickWidget_never_wrong,
   ``clickButton_never_wrong, ``clickAgain_never_wrong, ``ownParent_never_wrong, ``writeFrozen_never_wrong, ``resuming_never_wrong, ``leaving_never_wrong, ``twice_never_wrong,
   ``unhandled_never_wrong, ``bothWays_never_wrong, ``function_not_resumption, ``never_wrong_module, ``no_proof_of_false_module, ``no_circular_proof,
   ``parity_never_wrong, ``counting_ok, ``selfProof_refused, ``bad_refused, ``pred_not_positive, ``hidden_refused,
   ``open_refused, ``menu_good, ``firstOfFolder_never_wrong, ``followed_never_wrong, ``group_refused, ``chain_refused, ``no_unknown_type,
   ``embed_ok, ``embed_avoids, ``untyped_never_wrong, ``coroutine_never_wrong, ``exports_never_wrong, ``leak_refused, ``parameter_not_safe]

/-- Promises without a proof. Nothing may rely on them. -/
def missing : List Name := []

def usesSorry (name : Name) : CommandElabM Bool := return (← collectAxioms name).contains ``sorryAx

run_cmd
  for name in proven do
    if ← usesSorry name then throwError "{name} has lost its proof"
  for name in missing do
    unless ← usesSorry name do throwError "{name} is proven now: move it to `proven`"
  logInfo m!"proven: {proven}\nnot proven: {missing}"

end Typekernel
