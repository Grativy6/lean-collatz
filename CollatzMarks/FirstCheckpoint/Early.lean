import CollatzMarks.FirstCheckpoint.Refine

/-! Computed negative controls on the two early times. Search remainders
are ordered by the low ternary digit first. -/
namespace CollatzMarks.FirstCheckpoint

set_option maxRecDepth 30000
set_option maxHeartbeats 1800000

theorem marked0 : search (marked 0 41) 0 1 0=[] := by decide +kernel
theorem marked41 : search (marked 1 37) 0 1 0=[] := by decide +kernel
theorem marked43 : search (marked 1 39) 10 1 0=[53464] := by decide +kernel

theorem plain0 : search (plain 0 44) 9 1 0=[13566] := by decide +kernel
theorem plain0_short : search (plain 0 39) 0 1 0=[] := by decide +kernel
theorem plain36 : search (plain 1 35) 0 1 0=[] := by decide +kernel
theorem plain40 : search (plain 1 39) 7 1 0=[976] := by decide +kernel
theorem plain41 : search (plain 1 40) 9 1 0=
    [13566,976,7537,14098,3163,9724,16285,5350,11911,18472] := by decide +kernel
theorem plain45 : search (plain 1 44) 9 1 0=
    [13566,13965,12358,3649,976,7537,14098,3163,9724,16285,5350,11911,18472,
      1705,11506,3622,4927,10751] := by decide +kernel

end CollatzMarks.FirstCheckpoint
