import CollatzMarks.LocalFloor.Count

/-! Exact counts at the same depth. First subtract the four full
addresses from the previous census. Then compare the residue-aware
count against that smaller baseline. -/
namespace CollatzMarks.LocalFloor

def baseline352 : ℕ :=
  111392895511726489232114962354708414542478444038268693240532908239357678483345659600039722571888032351814

def retained352 : ℕ :=
  27275255987189237475816995865092035032683234796479921550041905560964636150994587349023606708594421344066

private theorem subtract (x y : ℕ) (first : x+removed352=y)
    (second : y+SievePath.saved=SievePath.total352) : x=baseline352 := by
  have eq : baseline352+removed352+SievePath.saved=SievePath.total352 := by decide +kernel
  exact Nat.add_right_cancel (Nat.add_right_cancel ((congrArg (·+SievePath.saved) first).trans
    (second.trans eq.symm)))

theorem previous_count : size 352=baseline352 :=
  subtract _ _ at352 SievePath.strict.1

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 16384 in
theorem census : (grid 352).card=retained352 := by
  rw [←counted]
  decide +kernel

theorem proportion :
    24485*size 352 < 100000*(grid 352).card ∧
    100000*(grid 352).card < 24486*size 352 := by
  rw [previous_count,census]
  decide +kernel

end CollatzMarks.LocalFloor
