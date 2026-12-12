import CollatzMarks.PairArrival.Grid

/-! The large counts are separate from the library import. Each
uses the kernel. The period and the claimed upper bound are explicit. -/
namespace ArrivalCensus
open CollatzMarks CollatzMarks.PairArrival

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem binary_size : (rows 18).length=4600 := by decide +kernel

theorem ternary_size : (addresses 7 12).length=1110 := by decide +kernel

theorem limit : IntervalMap.period 18 7=1146617856 ∧ (cells 18 7 12).card≤5106000 := by
  have c := PairArrival.count 18 7 12
  rw [binary_size,ternary_size] at c
  exact ⟨by decide,c⟩

theorem enough : CollatzTarget ↔
    ∀ n>8957952, allowed 18 7 12 n → IntervalMap.Good n :=
  reduction 18 7 12

#print axioms limit
#print axioms enough
end ArrivalCensus
