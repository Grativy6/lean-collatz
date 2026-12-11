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
    ``CollatzMarks.LeastFailingReturn.avoids_certified, ``CollatzMarks.collatz_of_no_least_failing_return,
    ``CollatzMarks.History.ones_parameters,
    ``CollatzMarks.History.refill_balance,
    ``CollatzMarks.History.short_refill_descends,
    ``CollatzMarks.History.short_refill_returns,
    ``CollatzMarks.LeastFailingReturn.no_smaller_return,
    ``CollatzMarks.LeastFailingReturn.refill_constraint,
    ``CollatzMarks.smallerReturn_of_three_cut,
    ``CollatzMarks.reachesOne_iterate_iff,
    ``CollatzMarks.Meet.reachesOne_iff,
    ``CollatzMarks.LeastFailingReturn.no_smaller_meeting,
    ``CollatzMarks.collatz_iff_meeting_below,
    ``CollatzMarks.ancestor_from_charge,
    ``CollatzMarks.meets_below_of_charge,
    ``CollatzMarks.bounded_ancestor_of_two_mod_three,
    ``CollatzMarks.smaller_ancestor_of_seven_threes,
    ``CollatzMarks.LeastFailingReturn.no_seven_at_or_below,
    ``CollatzMarks.LeastFailingReturn.shift_not_dvd_seven_threes,
    ``CollatzMarks.LeastFailingReturn.component_floor,
    ``CollatzMarks.LeastFailingReturn.first_cut_choices,
    ``CollatzMarks.ancestors_at_101,
    ``CollatzMarks.LeastFailingReturn.outside_101,
    ``CollatzMarks.ancestors_at_233,
    ``CollatzMarks.LeastFailingReturn.outside_233,
    ``CollatzMarks.ancestors_at_593,
    ``CollatzMarks.LeastFailingReturn.outside_593,
    ``CollatzMarks.LeastFailingReturn.ternary_candidate,
    ``CollatzMarks.LeastFailingReturn.dyadic_candidate,
    ``CollatzMarks.dyadic_period,
    ``CollatzMarks.ternary_period,
    ``CollatzMarks.unique_paired_residue,
    ``CollatzMarks.candidate_residue_counts,
    ``CollatzMarks.collatz_iff_marked_meetings,
    ``CollatzMarks.LeastFailingReturn.orbit_floor,
    ``CollatzMarks.collatz_iff_sixteenth_dip,
    ``CollatzMarks.collatz_iff_no_failing_address,
    ``CollatzMarks.boundary_7289,
    ``CollatzMarks.later_return_7289,
    ``CollatzMarks.no_one_block_ancestor_7289,
    ``CollatzMarks.rising_five_at_89,
    ``CollatzMarks.rolling_next,
    ``CollatzMarks.rolling_iterate,
    ``CollatzMarks.rolling_stays_high,
    ``CollatzMarks.candidates_with_long_rises,
    ``CollatzMarks.no_uniform_candidate_dip,
    ``CollatzMarks.long_rises_with_smaller_ancestor,
    ``CollatzMarks.meets_four_mul_add_one,
    ``CollatzMarks.Visits.trans,
    ``CollatzMarks.visits_shortcut,
    ``CollatzMarks.shortcut_affine,
    ``CollatzMarks.ordinary_shortcut,
    ``CollatzMarks.ordinary_profile,
    ``CollatzMarks.meet_of_same_profile,
    ``CollatzMarks.parallel_twelve,
    ``CollatzMarks.Interval.reaches_one_of_blocks,
    ``CollatzMarks.reaches_one_through_period,
    ``CollatzMarks.LeastFailingReturn.above_checked_period,
    ``CollatzMarks.Meet.trans,
    ``CollatzMarks.Meet.symm,
    ``CollatzMarks.Route.advance_sound,
    ``CollatzMarks.Route.walk_sound,
    ``CollatzMarks.Route.Family.smaller_checkpoint,
    ``CollatzMarks.Route.Family.excludes,
    ``CollatzMarks.Route.all_families_valid,
    ``CollatzMarks.Route.least_survives,
    ``CollatzMarks.Route.collatz_iff_surviving_meetings,
    ``CollatzMarks.Route.surviving_address_count,
    ``CollatzMarks.Progression.meets_every_address,
    ``CollatzMarks.Progression.collatz_iff_one_address,
    ``CollatzMarks.Progression.prefix_in_every_component,
    ``CollatzMarks.Progression.collatz_iff_seventeen,
    ``CollatzMarks.Progression.seventeen_index_drop,
    ``CollatzMarks.Progression.convergent_in_every_address,
    ``CollatzMarks.Progression.failure_in_every_address,
    ``CollatzMarks.Progression.seventeen_after_ten,
    ``CollatzMarks.Progression.seven_step_index_iff,
    ``CollatzMarks.Progression.upward_refit_increases,
    ``CollatzMarks.Progression.long_wait_with_finish]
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
