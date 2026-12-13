import CollatzMarks.ClockGap.Shield

/-! The cost test covers the whole selected progression in each row. -/
namespace CollatzMarks.ClockGap

set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000

theorem blocked21 : blocked 21 12 46618794099914361877 := by decide +kernel
theorem blocked22 : blocked 22 12 636209236490237561877 := by decide +kernel
theorem blocked23 : blocked 23 12 5874614308111495253013 := by decide +kernel
theorem blocked24 : blocked 24 12 19401913131956996459541 := by decide +kernel
theorem blocked25 : blocked 25 12 477044928220470292565013 := by decide +kernel

end CollatzMarks.ClockGap
