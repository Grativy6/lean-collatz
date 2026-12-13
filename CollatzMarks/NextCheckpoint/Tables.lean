import CollatzMarks.FirstCheckpoint.Boundary
import CollatzMarks.NextCheckpoint.Parents

/-! Incoming routes through 47 ordinary steps. Each test leaves every
unresolved class for the positive constructions. -/
namespace CollatzMarks.NextCheckpoint
open FirstCheckpoint

set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

theorem direct47 : search (marked 0 43) 12 1 0=[289128] := by decide +kernel

theorem through45 : search (marked 1 41) 11 1 0=
    [105952,53464,112513,171562] := by decide +kernel

theorem through46 : search (marked 1 42) 12 1 0=
    [289128,361831,105952,283099,460246,53464,230611,407758,
      112513,289660,466807,171562,348709,525856] := by decide +kernel

theorem through47 : search (marked 1 43) 12 1 0=
    [289128,387942,484750,102064,361831,243733,479929,224050,
      105952,283099,460246,53464,230611,407758,112513,289660,
      466807,171562,348709,525856,57838,296950,326434,121720,
      339538,50117] := by decide +kernel

end CollatzMarks.NextCheckpoint
