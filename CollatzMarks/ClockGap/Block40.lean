import CollatzMarks.ClockGap.Shield

/-! The cost test covers the whole selected progression in each row. -/
namespace CollatzMarks.ClockGap

set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000

theorem blocked40 : blocked 40 12 3724253361560477714728533677718424597 := by decide +kernel
theorem blocked41 : blocked 41 12 61918745855392388041772962848456625173 := by decide +kernel
theorem blocked42 : blocked 42 12 1231445022598982097476641121574095211541 := by decide +kernel
theorem blocked43 : blocked 43 12 7143721574818863727672453556153691458581 := by decide +kernel

end CollatzMarks.ClockGap
