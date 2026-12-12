import CollatzMarks.IntervalMap.Family

/-! Optional larger kernel computation. It never constructs the product grid. -/
namespace WindowCensus
open CollatzMarks CollatzMarks.IntervalMap

set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

theorem sizes : (bits 18).length=6110 ∧ (trits 7 11).length=1174 := by decide +kernel

theorem limit : period 18 7=1146617856 ∧ (residues 18 7 11).card≤7173140 := by
  have c := cap 18 7 11
  rw [sizes.1,sizes.2] at c
  exact ⟨by decide,c⟩

theorem target : CollatzTarget ↔ ∀ n>8957952, Allowed 18 7 11 n → Good n :=
  IntervalMap.remaining 18 7 11

#print axioms limit
#print axioms target
end WindowCensus
