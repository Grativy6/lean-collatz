import CollatzMarks.ClockGap.Shield

/-! The cost test covers the whole selected progression in each row. -/
namespace CollatzMarks.ClockGap

set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000

theorem blocked26 : blocked 26 10 1273266385831255592193045 := by decide +kernel
theorem blocked27 : blocked 27 10 35351772185211072056708117 := by decide +kernel

end CollatzMarks.ClockGap
