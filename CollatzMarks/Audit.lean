import CollatzMarks
import Lean.Util.CollectAxioms

/-! Reproducible transitive axiom check for the public certificate. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for upstream in [`CollatzConjecture.collatz_conjecture, `Erdos1135.erdos_1135] do
    if env.contains upstream then
      throwError "The independent build unexpectedly imported {upstream}."
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  let claims := [
    ``CollatzMarks.one_cycle, ``CollatzMarks.collatz_of_descent,
    ``CollatzMarks.lift_cut, ``CollatzMarks.defect_transport,
    ``CollatzMarks.History.affine, ``CollatzMarks.history_of_affine,
    ``CollatzMarks.exists_history_iff, ``CollatzMarks.replay_iff,
    ``CollatzMarks.History.same_word_iff, ``CollatzMarks.History.same_start_iff,
    ``CollatzMarks.unique_start_residue, ``CollatzMarks.History.ordinary,
    ``CollatzMarks.History.translate, ``CollatzMarks.History.descending_progression,
    ``CollatzMarks.nine_step_descent, ``CollatzMarks.collatz_iff_remaining,
    ``CollatzMarks.copies_iff, ``CollatzMarks.forever_copies_iff_returns,
    ``CollatzMarks.replenishment, ``CollatzMarks.no_uniform_descent_window,
    ``CollatzMarks.bounded_representatives_iff, ``CollatzMarks.collatz_iff_bounded_streams,
    ``CollatzMarks.run_envelope, ``CollatzMarks.long_run_index_bound,
    ``CollatzMarks.each_doubling_prefix, ``CollatzMarks.no_doubling_stream,
    ``CollatzMarks.specimen_counts, ``CollatzMarks.specimen_history,
    ``CollatzMarks.specimen_reaches_one, ``CollatzMarks.specimen_first_hit,
    ``CollatzMarks.specimen_peak, ``CollatzMarks.specimen_multipliers,
    ``CollatzMarks.alternate_history, ``CollatzMarks.alternate_digits,
    ``CollatzMarks.History.ones_balance, ``CollatzMarks.History.ones_three_dvd,
    ``CollatzMarks.History.threes_after_cut, ``CollatzMarks.History.ones_end_five,
    ``CollatzMarks.exists_ones_to_five, ``CollatzMarks.reaches_one_or_five,
    ``CollatzMarks.collatz_iff_return_descent, ``CollatzMarks.History.return_progression,
    ``CollatzMarks.return_77, ``CollatzMarks.return_17,
    ``CollatzMarks.collatz_iff_remaining_returns, ``CollatzMarks.remaining_return_residue_count,
    ``CollatzMarks.History.two_cut_direction, ``CollatzMarks.same_run_different_charge,
    ``CollatzMarks.first_return_41,
    ``CollatzMarks.smallerReturn_of_covered, ``CollatzMarks.preimage21859_equation,
    ``CollatzMarks.preimage21859_strictMono, ``CollatzMarks.preimage21859_mod96,
    ``CollatzMarks.preimage21859_lands, ``CollatzMarks.preimage21859_first_hit,
    ``CollatzMarks.preimage21859_smallerReturn, ``CollatzMarks.counterexample_start_iff,
    ``CollatzMarks.LeastFailingReturn.avoids_certified, ``CollatzMarks.collatz_of_no_least_failing_return]
  for claim in claims do
    let dependencies ← collectAxioms claim
    for ax in dependencies do
      unless permitted.contains ax do
        throwError "{claim} depends on unexpected axiom {ax}"
    logInfo m!"{claim} | {dependencies}"
  logInfo m!"{claims.length} named declarations passed the transitive axiom check."

#check CollatzMarks.CollatzTarget
#check CollatzMarks.RemainingDescent
#check CollatzMarks.BoundedStreamsEndInTwos
#check CollatzMarks.ReturnDescent
