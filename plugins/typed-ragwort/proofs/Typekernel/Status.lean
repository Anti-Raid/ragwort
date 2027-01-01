import Lean
import Typekernel.Answers
import Typekernel.Attacks
import Typekernel.CheckedConstructors
import Typekernel.Cleanup
import Typekernel.CompareExamples
import Typekernel.Containers
import Typekernel.Conversions
import Typekernel.Terms
import Typekernel.Machine
import Typekernel.Examples
import Typekernel.Functions
import Typekernel.LeaveOut
import Typekernel.Limits
import Typekernel.LocalState
import Typekernel.NumberExamples
import Typekernel.Live.Declared
import Typekernel.Safety
import Typekernel.SameTerms
import Typekernel.SizedLists
import Typekernel.Append
import Typekernel.Script
import Typekernel.TypesSame
import Typekernel.Total
import Typekernel.Variants

/-!
# What is proven

The build fails here if a theorem of the first list loses its proof, or if one of the second list gets one and is not moved.
-/

open Lean Elab Command

namespace Typekernel

def proven : List Name :=
  [``Par.diamond, ``Equal.join, ``sort_inj, ``base_inj, ``base_not_function, ``base_not_result, ``function_not_result, ``pi_inj, ``ret_inj,
   ``Core.total_not_safe, ``Core.no_type_in_type, ``Term.subst_subst,
   ``Term.inst_subst, ``Core.counted_of_ok, ``Core.unused_of_ok, ``Core.no_overuse, ``Core.no_missing_argument, ``Core.no_total_read,
   ``Core.no_total_perform, ``Core.no_type_at_run_time, ``Core.no_address, ``Core.no_negative_field, ``Core.no_missing_case, ``Core.no_total_match,
   ``Core.inc_accepted, ``Core.incText_never_wrong, ``Core.countdown_never_wrong, ``Core.assignX_never_wrong, ``Core.sameBoxFn_accepted,
   ``Core.twoBoxes_never_wrong, ``Core.shapes_good, ``Core.area_accepted, ``Core.area_never_wrong, ``Core.areaAny_never_wrong,
   ``Core.firstOfPair_never_wrong, ``Core.forest_good, ``Core.lengthOf3_never_wrong, ``Core.firstChild_never_wrong, ``Core.screen_good,
   ``Core.clickWidget_never_wrong, ``Core.clickButton_never_wrong, ``Core.clickAgain_never_wrong, ``Core.ownParent_never_wrong,
   ``Core.writeFrozen_never_wrong, ``Core.resuming_never_wrong, ``Core.leaving_never_wrong, ``Core.twice_never_wrong, ``Core.unhandled_never_wrong,
   ``Core.bothWays_never_wrong, ``Core.function_not_resumption, ``Core.never_wrong_module, ``Core.no_proof_of_false_module, ``Core.no_circular_proof,
   ``Core.parity_never_wrong, ``Core.counting_ok, ``Core.selfProof_refused, ``Core.bad_refused, ``Core.pred_not_positive, ``Core.hidden_refused,
   ``Core.open_refused, ``Core.menu_good, ``Core.firstOfFolder_never_wrong, ``Core.followed_never_wrong, ``Core.group_refused, ``Core.chain_refused,
   ``Core.no_unknown_type, ``Core.embed_ok, ``Core.embed_avoids, ``Core.untyped_never_wrong, ``Core.coroutine_never_wrong,
   ``Core.exports_never_wrong, ``Core.leak_refused, ``Core.parameter_not_safe, ``Core.containers_good, ``Core.anyVector_safe, ``Core.anyTable_safe,
   ``Core.makeTable_accepted, ``Core.ints_refused, ``Core.frozenInts_safe, ``Core.ints_wider, ``Core.covariantVector_refused,
   ``Core.widened_never_wrong, ``Core.narrowed, ``Core.false_of_no_yes, ``Core.squareType_safe, ``Core.no_empty_square, ``Core.sideOf_never_wrong,
   ``Core.blue_ok, ``Core.green_refused, ``Core.functions_good, ``Core.callsAddTo_never_wrong, ``Core.anyClauses_safe, ``Core.typedClause_refused,
   ``Core.callsFirstOf_never_wrong, ``Core.sumOfResults_never_wrong, ``Core.withAfter_accepted, ``Core.fix_member, ``Core.listLength_accepted, ``Core.lengthOf_never_wrong, ``Core.sumTo_accepted, ``Core.closed_ends,
   ``Core.closed_data_ends, ``Core.loop_accepted, ``Core.loop_circle, ``Core.eta_differs, ``Core.rebuilt_accepted, ``Core.pairToList_accepted,
   ``Core.identity_each_level, ``Core.call_each_mode, ``Core.asked_never_wrong, ``Core.sound, ``Core.no_proof_of_false, ``Core.same_result,
   ``Core.wrapped_same, ``Core.choose_same, ``Core.below_binder, ``Core.different, ``Core.structs_ok, ``Core.vec2_same, ``Core.pair_same,
   ``Core.facts_of_accepted, ``Core.cons_same, ``Core.not_smaller, ``Core.types_same, ``Core.Live.fitting, ``Core.Live.works,
   ``Core.Live.ready_of_accepted, ``Core.Live.never_wrong, ``Core.Live.copyTable_real, ``Core.Live.fix_real,
   ``Core.quick_equal, ``Core.compare_right, ``Core.equalAt_right, ``Core.sound_tracked, ``Core.below_binder_compared, ``Core.never_mixed_up,
   ``Core.eval_tracked, ``Core.again_equal, ``Core.chosen_compared,
   ``Core.checkedConstructor_ok, ``Core.constructors_never_wrong, ``Core.shapeExports_never_wrong,
   ``Core.toTyped_ok, ``Core.toStored_ok, ``Core.handlers_never_wrong,
   ``NumOp.eval_gives, ``NumOp.eval_total, ``NumOp.exact_small, ``NumOp.number_exact, ``NumOp.number_float, ``NumOp.fixed_exact,
   ``Num.add_assoc, ``Num.mul_comm, ``Num.mul_assoc, ``Num.mul_add, ``Num.div_mul, ``Core.addBig_accepted, ``Core.zero_stays_exact,
   ``Core.LocalState.same_outcome, ``Core.LocalState.pure_accepted, ``Core.LocalState.imperative_accepted,
   ``Core.Ok.inTypes, ``Core.dependent_ok, ``Core.three_sized, ``Core.first_accepted, ``Core.first_never_wrong,
   ``poly_value, ``same_literal, ``Core.sameSum_counts, ``Core.Sized.lengths_ok, ``Core.Sized.append_accepted, ``Core.Sized.append_never_wrong,
   ``LeaveOut.same_outcome, ``LeaveOut.toRecord_out, ``LeaveOut.hidden_field_seen, ``LeaveOut.changed_field_seen,
   ``Core.Checker.infer, ``Core.Checker.check, ``Core.Script.never_wrong]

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
