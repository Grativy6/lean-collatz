import CollatzMarks.Shift.SecondTarget

namespace CollatzMarks.ShiftPrice
open TernaryPrice Finset

def combined (d : ℕ) := Guards.accepted 8 d ×ˢ pool

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
theorem pool_count : pool.card=2264 := by
  unfold pool kept cut mirror4 mirror6 extra
  simp only [at4,at6,at7]
  decide +kernel

theorem saved : pool.card + 66 = kept.card := by
  rw [pool_count,count_kept]

theorem combined_rate : 142951*(combined 148).card < 2^148*6561 := by
  rw [combined,card_product,Guards.large_count,pool_count]
  decide

end CollatzMarks.ShiftPrice
