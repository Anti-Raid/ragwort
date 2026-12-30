import Lean
import Typekernel.Answers
import Typekernel.Attacks
import Typekernel.Cleanup
import Typekernel.Containers
import Typekernel.Conversions
import Typekernel.Declared
import Typekernel.Examples
import Typekernel.Functions
import Typekernel.Limits
import Typekernel.Safety
import Typekernel.Total
import Typekernel.Variants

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
   ``embed_ok, ``embed_avoids, ``untyped_never_wrong, ``coroutine_never_wrong, ``exports_never_wrong, ``leak_refused, ``parameter_not_safe,
   ``containers_good, ``anyVector_safe, ``anyTable_safe, ``makeTable_accepted, ``ints_refused, ``frozenInts_safe, ``ints_wider, ``covariantVector_refused, ``widened_never_wrong, ``narrowed,
   ``false_of_no_yes, ``squareType_safe, ``no_empty_square, ``sideOf_never_wrong, ``blue_ok, ``green_refused,
   ``functions_good, ``callsAddTo_never_wrong, ``anyClauses_safe, ``typedClause_refused, ``callsFirstOf_never_wrong, ``sumOfResults_never_wrong,
   ``copyTable_real, ``withAfter_accepted,
   ``parts_end, ``ints_end, ``fix_member, ``fix_real, ``listLength_accepted, ``lengthOf_never_wrong, ``sumTo_accepted, ``no_part_of_itself,
   ``closed_ends, ``closed_data_ends, ``loop_accepted, ``loop_circle, ``eta_differs, ``rebuilt_accepted, ``pairToList_accepted,
   ``identity_each_level, ``call_each_mode, ``asked_never_wrong]

/-- Promises without a proof. Nothing may rely on them. -/
def missing : List Name := []

def usesSorry (name : Name) : CommandElabM Bool := return (← collectAxioms name).contains ``sorryAx

/-- Adds all constants that `name` relies on to `seen`. `collectAxioms` starts from nothing for each theorem, which takes long for this many. -/
partial def reach (env : Environment) (name : Name) (seen : NameSet) : NameSet :=
  if seen.contains name then
    seen
  else
    let seen := seen.insert name
    match env.find? name with
    | none => seen
    | some info =>
      let used := info.type.getUsedConstants ++ ((info.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
      let made := match info with
        | .inductInfo type => type.ctors
        | _ => []
      (used.toList ++ made).foldl (fun seen next => reach env next seen) seen

/-- Whether one of the theorems relies on a missing proof. -/
def anyUsesSorry (names : List Name) : CommandElabM Bool := do
  let env ← getEnv
  return (names.foldl (fun seen name => reach env name seen) {}).contains ``sorryAx

run_cmd
  if ← anyUsesSorry proven then
    for name in proven do
      if ← usesSorry name then throwError "{name} has lost its proof"
    throwError "a proof is missing"
  for name in missing do
    unless ← usesSorry name do throwError "{name} is proven now: move it to `proven`"
  logInfo m!"proven: {proven}\nnot proven: {missing}"

end Typekernel
