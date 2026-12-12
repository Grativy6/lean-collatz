import CollatzMarks.AfterTurn.Realize

/-! The two grids have the same denominator. Only the dyadic
filter has changed. The product set is never materialized. -/
namespace LaterCensus
open CollatzMarks CollatzMarks.IntervalMap CollatzMarks.AfterTurn
set_option maxRecDepth 70000
set_option maxHeartbeats 4000000

theorem sizes : (kept 18).length=5075 ∧ (trits 7 11).length=1174 := by decide +kernel

theorem limit : period 18 7=1146617856 ∧ (cells 18 7 11).card≤5958050 := by
  have c := AfterTurn.bound 18 7 11
  rw [sizes.1,sizes.2] at c
  exact ⟨by decide,c⟩

theorem enough : CollatzTarget ↔ ∀ n>8957952, allow 18 7 11 n → Good n :=
  AfterTurn.target 18 7 11

theorem passes : allow 18 7 11 address := by decide +kernel

theorem persists {z : ℕ} (pos : 0<z) (H J floor : ℕ) :
    ∃ k>floor, allow 18 7 11 (2*k) ∧ PairMap.Box (2*k) (2*k+1) 9 ∧
      Clear k H J ∧ Meet k z := by
  obtain ⟨k,big,key,join,clock,none⟩ := retained pos H J floor
  refine ⟨k,big,?_,(clock 9).mpr le_rfl,none,join⟩
  rw [←AfterTurn.periodic, key]
  exact passes

#print axioms persists
#print axioms limit
#print axioms enough
end LaterCensus
