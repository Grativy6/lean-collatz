import CollatzMarks.Mixed.Seeds

/-! Isolate the large binary filter from the check on its two children.
The rest of the census can reuse the checked equation. -/
namespace ChildCensus
open CollatzMarks CollatzMarks.Mixed.Split

set_option maxRecDepth 120000 in
set_option maxHeartbeats 10000000 in
theorem parent_rows : PairArrival.rows 18=seeds := by decide +kernel

#print axioms parent_rows
end ChildCensus
