import CollatzMarks.Alternates.Lines

/-! An equal odd budget can leave the whole address unchanged
even when the two marked senders and ordinary clocks differ. -/
namespace CollatzMarks.Alternates.Overlap
open ClockCheck Reverse
open private billed bill doubleLine oddParent from CollatzMarks.Mirror.Witness

def start : Line := ⟨2^13*3^49,1929618704234531402400869479⟩
def point : Line := ⟨2^3*3^58,37090512651804962493609681622⟩
def sender : Bool → Line
  | false => ⟨2^80*3,3569940543800220351900329⟩
  | true => ⟨2^86*3,228476194803214102521621161⟩
def steps (slow : Bool) := if slow then 140 else 134

/-- The extra six halvings multiply the shifted signed value by
64, which is one modulo nine. -/
theorem identity (z : ℕ) :
    3*(sender true).eval z+5=64*(3*(sender false).eval z+5) := by
  simp only [Line.eval,sender]
  ring

theorem ordered (z : ℕ) :
    (sender false).eval z<(sender true).eval z ∧ (sender true).eval z<start.eval z := by
  constructor
  · exact Nat.add_lt_add_of_le_of_lt
      (Nat.mul_le_mul_right z (by decide +kernel : (sender false).a≤(sender true).a))
      (by decide +kernel : (sender false).b<(sender true).b)
  exact Nat.add_lt_add_of_le_of_lt
    (Nat.mul_le_mul_right z (by decide +kernel : (sender true).a≤start.a))
    (by decide +kernel : (sender true).b<start.b)

set_option maxRecDepth 10000

theorem tie (s : Bool) (z : ℕ) :
    (sender s).eval z%12=5 ∧ Mirror.fresh (start.eval z) ((sender s).eval z) 19 (steps s) ∧
    oddMoves ((sender s).eval z) (steps s)=57 ∧
    (collatzStep^[steps s]) ((sender s).eval z)=point.eval z := by
  have l : check false (oddParent point) point 18 19 start=true := by decide +kernel
  have r : check false (doubleLine point) point (steps s-1) (steps s) (sender s)=true :=
    by cases s <;> decide +kernel
  have h := ClockGap.certify l r (by decide +kernel) z
  have ct : oddMoves ((sender s).eval z) (steps s-1+1)=57 :=
    (billed r z).trans (by cases s <;> decide +kernel)
  have e : steps s-1+1=steps s := by cases s <;> decide
  rw [e] at h ct
  refine ⟨?_,⟨h.pointX.trans h.pointY.symm,fun a lt b le v => lt.ne ((h.unique a lt.le b le).mp v).1⟩,
    ct,h.pointY⟩
  have a : (sender s).a%12=0 := by cases s <;> decide +kernel
  have b : (sender s).b%12=5 := by cases s <;> decide +kernel
  rw [Line.eval,Nat.add_mod,Nat.mul_mod,a,zero_mul,Nat.zero_mod,zero_add,Nat.mod_mod,b]

end CollatzMarks.Alternates.Overlap
