import CollatzMarks.Fifth.Difference

/-! Exact lists, independent of the subsequent parent count. -/
namespace CollatzMarks.Fifth
open MovingCut Across

set_option maxRecDepth 16384 in
set_option maxHeartbeats 30000000 in
set_option Elab.async false in
theorem table5 : fresh 12 extra5 bothTree = fifthCodes := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
theorem table6 : fresh 12 extra6 Fourth.unionTree = sixthCodes := by decide +kernel

theorem new5 (q : ℕ) : extra5.read q=true ↔ FifthTest (5+12*q) := by
  simp only [extra5,Tree.both,Bool.or_eq_true,FifthTest]
  rw [sound (by decide : 3+17=20) (by decide : 0≤12),
    sound (by decide : 5+15=20) (by decide : 0≤12),
    sound (by decide : 6+14=20) (by decide : 0≤12)]
  unfold value;ring_nf

theorem new6 (q : ℕ) : extra6.read q=true ↔ SixthTest (5+12*q) := by
  simp only [extra6,Tree.both,Bool.or_eq_true,SixthTest]
  rw [sound (by decide : 5+15=20) (by decide : 0≤12),
    sound (by decide : 7+13=20) (by decide : 0≤12)]
  unfold value;ring_nf

end CollatzMarks.Fifth
