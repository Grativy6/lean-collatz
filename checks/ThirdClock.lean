import CollatzMarks.APath.Frontier

/-! All values in the small clock comparison are recomputed here. -/
namespace CollatzMarks.APath

def slowQ := 6502496553
def slowN := 69359963239
def stopQ := 703017
def stopN := 7498855

theorem pencil :
    slowN%4096=3175 ∧ stopN%4096=3175 ∧ slowN%2187=1819 ∧ stopN%2187=1819 ∧
    Exit.start slowQ=slowN ∧ Exit.start stopQ=stopN ∧
    length slowN=2 ∧ length stopN=2 ∧
    verdict slowN slowQ 2=none ∧ verdict slowN slowQ 3=some true ∧
    verdict stopN stopQ 2=some false ∧
    Receiver.read slowQ 0 2=slowN ∧ Receiver.read slowQ 0 3=54065306623 ∧
    (collatzStep^[41]) 54065306623=slowN := by
  decide +kernel

theorem stop_has_no_gain (d : ℕ) : Receiver.read stopQ 0 d=stopN := by
  have src : Origin.Source stopQ stopN 1 := (Origin.exact_source ..).mp (by decide +kernel)
  exact ends src (by decide +kernel) d

set_option maxRecDepth 8192 in
theorem loops : (collatzStep^[393]) slowN=1 ∧ (collatzStep^[279]) stopN=1 := by decide +kernel

#print axioms pencil
#print axioms stop_has_no_gain
#print axioms loops

end CollatzMarks.APath
