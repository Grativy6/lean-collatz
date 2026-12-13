import CollatzMarks.Beyond.Band

/-! The extra 1 in the odd rule cancels at the upper edge
of the interval. Only the ratio 3/2 remains. -/
namespace CollatzMarks.Beyond
open Entrance Reverse Halving ExitBudget
variable {n k p x y z m b u d h a : ℕ}

theorem pullback (step : 2*z=3*k+1) (last : 3*x+1=2^(a+1)*y)
    (low : 2^h*z≤y) (high : m*(y+1)≤2^h*(m*(z+1)+u)) (limit : 2*u≤3*b) :
    2^(a+h)*k≤x ∧ m*(x+1)≤2^(a+h)*(m*(k+1)+b) := by
  have fixed : 2*(z+1)=3*(k+1) := by omega
  have one := Nat.two_pow_pos (a+h)
  constructor
  · have lo : 2^(a+h)*(3*k+1)≤3*x+1 := calc
      _ = 2^(a+1)*(2^h*z) := by rw [←step];ring
      _ ≤ _ := (Nat.mul_le_mul_left _ low).trans_eq last.symm
    rw [Nat.mul_succ,Nat.mul_left_comm (2^(a+h)) 3] at lo
    omega
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<3)
  have twice : 2≤2^(a+1) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤a+1)
  calc
    _ = m*(3*(x+1)) := by ring
    _ ≤ m*(2^(a+1)*(y+1)) := Nat.mul_le_mul_left _ (by rw [Nat.mul_succ (2^(a+1)) y,←last];omega)
    _ = 2^(a+1)*(m*(y+1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ high
    _ = 2^(a+h)*(m*(2*(z+1))+2*u) := by ring
    _ ≤ 2^(a+h)*(m*(3*(k+1))+3*b) := by
      rw [fixed]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_left limit _)
    _ = _ := by ring

theorem Band.rise (ok : Band n k d m b) (step : 2*z=3*k+1)
    (limit : 2*u≤3*b) : Band n z (d+1) m u := by
  have large : n≤z := ok.high.trans (by omega)
  refine ⟨ok.unit,large,?_⟩
  rintro h y lo hi shape ⟨p,pos,small,j,visit,bill⟩
  have tall := large.trans ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos h)).trans lo)
  obtain ⟨a,x,odd,eq,atX⟩ := last_odd tall small visit bill
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a≠0 by
    intro zero
    rw [zero,pow_zero,one_mul] at eq
    rcases shape with head|rfl <;> omega)
  obtain ⟨bottom,top⟩ := pullback step eq lo hi limit
  exact ok.block (l+h) x bottom top (.inl odd) ⟨p,pos,small,atX⟩

end CollatzMarks.Beyond
