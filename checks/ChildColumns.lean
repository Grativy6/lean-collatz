import CollatzMarks.Mixed.Columns

/-! Check the trit list once before reusing it in every price proof. -/
namespace ChildCensus
open CollatzMarks CollatzMarks.Mixed.Split

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem trit_labels : PairArrival.addresses 7 12=columns := by decide +kernel

theorem trit_count : columns.length=1110 := by decide +kernel

#print axioms trit_labels
end ChildCensus
