import CollatzMarks.FirstCheckpoint.Walk

/-! The supplied start and its affine lifts. The two reverse
searches have different admissible origins and different budgets. -/
namespace CollatzMarks.FirstCheckpoint
open Route AfterTurn

def seed : ℕ := 181159593492557671
def source (u : ℕ) := 2^111*u+seed
def sender (u : ℕ) := 2*3^69*u+116447022987612149
def state (u : ℕ) := 2*3^70*u+349341068962836448
def family (d : ℕ) : Line := ⟨2^111*3^d,seed⟩
def oddSide (d : ℕ) : Line := ⟨2^112*3^d,source (3^d)⟩

set_option maxRecDepth 20000
set_option maxHeartbeats 1200000

/-- Before step 180 there is no earlier one-step offer on any lift. -/
theorem prior (u : ℕ) : Clear (source u) 179 1 :=
  ordinary (n:=⟨2^111,seed⟩) (T:=179) (h:=0) (by decide +kernel) u

end CollatzMarks.FirstCheckpoint
