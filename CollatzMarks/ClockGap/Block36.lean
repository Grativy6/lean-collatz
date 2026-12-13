import CollatzMarks.ClockGap.Shield

/-! The cost test covers the whole selected progression in each row. -/
namespace CollatzMarks.ClockGap

set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000

theorem blocked36 : blocked 36 12 1682859623280234062731253361724437 := by decide +kernel
theorem blocked37 : blocked 37 12 38021508605584122211638308662463509 := by decide +kernel
theorem blocked38 : blocked 38 12 82151079218170220220276581458299925 := by decide +kernel
theorem blocked39 : blocked 39 12 2167720348939686026457445309693348885 := by decide +kernel

end CollatzMarks.ClockGap
