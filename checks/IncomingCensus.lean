import CollatzMarks.NextCheckpoint.Grid

/-! A sharper screening rectangle on the same period. The seven-trit
test has an exact interpretation above the already verified floor. -/
namespace IncomingCensus
open CollatzMarks CollatzMarks.IntervalMap CollatzMarks.AfterTurn

set_option maxRecDepth 70000
set_option maxHeartbeats 4000000

theorem counts : (kept 18).length=5075 ∧ (Incoming.keptTrits 7 12).length=1159 := by
  decide +kernel

theorem limit : period 18 7=1146617856 ∧ (Incoming.cells 18 7 12).card≤5881925 := by
  have c := Incoming.count 18 7 12
  rw [counts.1,counts.2] at c
  exact ⟨by decide,c⟩

theorem exact_reading {n : ℕ} (odd : n%2=1) (large : 4478976≤n) :
    Incoming.found 7 12 (n%2187)=true ↔ Incoming.Contact n 7 :=
  Incoming.exact_test odd large (by decide)

theorem enough : CollatzTarget ↔ ∀ n>8957952, Incoming.allowed 18 7 12 n → Good n :=
  Incoming.reduction 18 7 12

#print axioms limit
#print axioms exact_reading
#print axioms enough
end IncomingCensus
