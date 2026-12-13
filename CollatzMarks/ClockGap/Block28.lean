import CollatzMarks.ClockGap.Shield

/-! The cost test covers the whole selected progression in each row. -/
namespace CollatzMarks.ClockGap

set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000

theorem blocked28 : blocked 28 12 276483374128507287263300629 := by decide +kernel
theorem blocked29 : blocked 29 12 778960807101773277451308053 := by decide +kernel
theorem blocked30 : blocked 30 12 1681334947089749896905411605 := by decide +kernel
theorem blocked31 : blocked 31 12 1044977667796354034975689749 := by decide +kernel

end CollatzMarks.ClockGap
