import ChildParents
import ChildAssignments
import ChildExact
import ChildDirection
import CollatzMarks.Mixed.Tally
import CollatzMarks.Mixed.Observation

/-! Validate the reduction without expanding the full period of
2,293,235,712 adjacent-pair addresses. -/
namespace ChildCensus
open CollatzMarks CollatzMarks.Mixed CollatzMarks.Mixed.ChildData

theorem all_checks :
    aligned 19 7 1607 (Split.both 18 (PairArrival.rows 18)) picks=true := by
  rw [parent_rows]
  exact valid

theorem limit :
    IntervalMap.period 19 7=2293235712 ∧ (Split.cells 18 7 12 picks).card≤9347178 :=
  ⟨by decide,(Split.limit 18 checked_prices).trans total.le⟩

theorem enough : CollatzTarget ↔
    ∀ n>8957952, Split.allowed 18 7 12 picks n → IntervalMap.Good n :=
  Split.sufficient all_checks 12

set_option maxRecDepth 120000 in
set_option maxHeartbeats 10000000 in
private theorem bills : Mixed.Split.totals Mixed.Split.charge board =
    ⟨4264251,408506,410170,22⟩ := by decide +kernel

/-- Count by the actual two filters. The four fields are the cases
with both children retained, only low hit, only high hit, and
one-sided decisions with the direction reversed, respectively. -/
theorem split_count : Mixed.Split.totals (Mixed.Split.observe (PairArrival.addresses 7 12)) board =
    ⟨4264251,408506,410170,22⟩ :=
  (Mixed.Split.count_decisions priorities exact_prices).trans bills

theorem partial_hits :
    let tally := Mixed.Split.totals (Mixed.Split.observe (PairArrival.addresses 7 12)) board
    tally.lowHit+tally.highHit=818676 ∧
      2*tally.openBoth+tally.lowHit+tally.highHit=9347178 := by
  rw [split_count]
  exact ⟨rfl,rfl⟩

/-- On any row with a one-sided result, a least failure would have a
known shortcut parity at step 18, even without the particular trit label. -/
theorem forced {k : ℕ} {e : Mixed.Split.Row} (bad : IntervalMap.Minimum k)
    (mem : e∈board) (known : k%262144=e.r)
    (one : Sheet.keep e.low (k%2187)≠Sheet.keep e.high (k%2187)) :
    Mixed.Split.oddOutput 18 k=(!Mixed.Split.exception e.r) :=
  Mixed.Split.forced_observation (b:=18) bad valid mem (priorities _ mem) known one

#print axioms split_count
#print axioms partial_hits
#print axioms forced
#print axioms limit
#print axioms enough
end ChildCensus
