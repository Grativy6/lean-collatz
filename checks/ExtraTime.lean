import CollatzMarks.NextCheckpoint.Decision

/-! Use ordinary clocks to test the new threshold and the original example. -/
namespace ExtraTime
open CollatzMarks CollatzMarks.FirstCheckpoint CollatzMarks.NextCheckpoint

theorem exact44 : FiveHit (origin 105952) 1 44 ∧ ¬ FiveHit (origin 105952) 1 43 := by
  refine ⟨path44 0, ?_⟩
  rw [two_times le_rfl (by decide)]
  unfold NextCheckpoint.early earlyFive last
  decide +kernel

theorem earlier_target : FiveHit (origin 289128) 0 46 ∧ ¬ FiveHit (origin 289128) 0 45 := by
  refine ⟨direct46 0, ?_⟩
  rw [two_times (by decide) (by decide)]
  unfold NextCheckpoint.early earlyFive last
  decide +kernel

theorem exact47 : FiveHit (origin 479929) 1 47 ∧ ¬ FiveHit (origin 479929) 1 46 := by
  refine ⟨path47 0, ?_⟩
  rw [two_times le_rfl (by decide)]
  unfold NextCheckpoint.early earlyFive last
  decide +kernel

theorem first_seed :
    ¬ FiveHit (lane 0) 179 47 ∧ ¬ AnyHit (lane 0) 179 45 ∧ FiveHit (lane 0) 180 1 := by
  rw [later_five (by decide) le_rfl, later_any (by decide) le_rfl,
    later_five le_rfl (by decide)]
  unfold NextCheckpoint.early earlyFive earlyAny extra last label
  decide +kernel

#print axioms exact44
#print axioms earlier_target
#print axioms exact47
#print axioms first_seed
end ExtraTime
