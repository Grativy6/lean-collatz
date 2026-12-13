import CollatzMarks.Mixed.Bands

namespace CollatzMarks.Mixed

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem bands_checked : checked=true := by decide +kernel

theorem sharp_band : Strict 26367 47516 32768 59049 := safe bands_checked

end CollatzMarks.Mixed
