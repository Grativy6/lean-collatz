import ChildCensus
import CollatzMarks.Mixed.Refit

/-! Additional full-row and paired-child exclusions on the same
19-bit grid. The earlier census remains independently usable. -/
namespace QuarterCensus
open CollatzMarks CollatzMarks.Mixed CollatzMarks.Mixed.ChildData
open CollatzMarks.Quarter

set_option maxRecDepth 120000
set_option maxHeartbeats 10000000

theorem updated : Refit.tariff (Split.both 18 Split.seeds) picks=9346063 := by
  decide +kernel

theorem limit :
    IntervalMap.period 19 7=2293235712 ∧ (Refit.pool picks).card≤9346063 := by
  have priced' := ChildCensus.checked_prices
  rw [ChildCensus.trit_labels] at priced'
  have cap := Refit.bound ChildCensus.trit_labels priced'
  rw [ChildCensus.parent_rows,updated] at cap
  exact ⟨by decide,cap⟩

theorem enough : CollatzTarget ↔
    ∀ n>8957952, Refit.admitted picks n → IntervalMap.Good n :=
  Refit.enough ChildCensus.all_checks

#print axioms limit
#print axioms enough
end QuarterCensus
