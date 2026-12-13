import CollatzMarks.ClockGap.Shield

/-! The cost test covers the whole selected progression in each row. -/
namespace CollatzMarks.ClockGap

set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000

theorem blocked18 : blocked 18 10 267476325596711957 := by decide +kernel
theorem blocked19 : blocked 19 10 1417681540164406293 := by decide +kernel
theorem blocked20 : blocked 20 10 6171671886641548309 := by decide +kernel

end CollatzMarks.ClockGap
