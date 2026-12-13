import CollatzMarks.ClockGap.Shield

/-! The cost test covers the whole selected progression in each row. -/
namespace CollatzMarks.ClockGap

set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000

theorem blocked32 : blocked 32 12 908443434957546291719713639445 := by decide +kernel
theorem blocked33 : blocked 33 12 4180723877797612282492185267221 := by decide +kernel
theorem blocked34 : blocked 34 12 67843298284093448915597271813141 := by decide +kernel
theorem blocked35 : blocked 35 12 558188226635598395199835795409941 := by decide +kernel

end CollatzMarks.ClockGap
