import CollatzMarks.LongReturn.Table
import Mathlib.Tactic.IntervalCases

/-! Finish a short request with one final non-unit allowed.
For a longer one the length-11 sentinel forces a restart by step ten. -/
namespace CollatzMarks.LongReturn

set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

private theorem small {m : ℕ} (pos : 0<m) (cap : m≤6) : works m=true := by
  interval_cases m <;> decide +kernel

private theorem seven : works 7=true := by decide +kernel
private theorem eight : works 8=true := by decide +kernel
private theorem nine : works 9=true := by decide +kernel

def request (n : ℕ) := if n<10 then n else 11

theorem checked {n : ℕ} (pos : 0<n) : works (request n)=true := by
  unfold request
  split
  · by_cases le : n≤6
    · exact small pos le
    interval_cases n
    · exact seven
    · exact eight
    · exact nine
  exact long_table

end CollatzMarks.LongReturn
