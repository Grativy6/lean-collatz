import CollatzMarks.ClockGap.PriceRows

/-! Finite inverse certificates for four rise lengths. -/
namespace CollatzMarks.ClockGap

set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000

theorem five15 : fiveTest 15 7 429103322582037 := by decide +kernel
theorem five17 : fiveTest 17 7 28356380777434133 := by decide +kernel
theorem five26 : fiveTest 26 11 1273266385831255592193045 := by decide +kernel
theorem five27 : fiveTest 27 11 35351772185211072056708117 := by decide +kernel

end CollatzMarks.ClockGap
