import Lean
import Typekernel.Attacks
import Typekernel.Consistent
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
   ``ret_inj, ``total_not_safe, ``no_type_in_type, ``sound, ``no_proof_of_false_plain, ``works, ``never_wrong_plain,
   ``Term.subst_subst, ``Term.inst_subst, ``counted_of_ok, ``unused_of_ok, ``no_overuse, ``no_missing_argument, ``no_total_read,
   ``no_total_perform, ``no_type_at_run_time, ``no_negative_field, ``no_missing_case, ``no_total_match,
   ``inc_accepted, ``incText_never_wrong, ``shapes_good, ``area_accepted]

/-- Promises without a proof. Nothing may rely on them. -/
def missing : List Name := [``never_wrong, ``no_proof_of_false]

def usesSorry (name : Name) : CommandElabM Bool := return (← collectAxioms name).contains ``sorryAx

run_cmd
  for name in proven do
    if ← usesSorry name then throwError "{name} has lost its proof"
  for name in missing do
    unless ← usesSorry name do throwError "{name} is proven now: move it to `proven`"
  logInfo m!"proven: {proven}\nnot proven: {missing}"

end Typekernel
