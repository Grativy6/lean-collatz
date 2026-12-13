import CollatzMarks.First158.Lift
import CollatzMarks.First158.Power

/-! The saved suffix pays for the whole opposing path. At
allowance six only a short interval of possible mirror lengths
survives, regardless of the original index. -/
namespace CollatzMarks.First158
open ClockGap Thin
variable {a c j k e H E v x b : ℕ}

theorem ordered {i j : ℕ} (h : 2^i≤2^j) : i≤j := by
  by_contra! no
  exact h.not_gt (Nat.pow_lt_pow_right (by decide) no)

theorem short {d r : ℕ} (lo : odds b x≤b)
    (bound : b≤d) (h : 8^odds b x*4^(d-b)≤4*4^(d+r)) : odds b x≤2*(b-odds b x)+2+2*r := by
  have eq : (8:ℕ)=2^3 := by decide
  rw [eq,show (4:ℕ)=2^2 by decide,←pow_mul,←pow_mul,←pow_mul,←pow_add,
    ←pow_add] at h
  have := ordered h
  omega

theorem bill {d : ℕ} (byVisit : 2^k*price a≤4^e*price c)
    (byEnd : 8^j*price c≤4^d) :
    2^(3*(k+j))*price a ≤ 2^(2*(k+e)+2*d) := by
  calc
    _ = 2^(2*k)*8^j*(2^k*price a) := by
        rw [show (8:ℕ)=2^3 by decide,←pow_mul,←pow_add,←Nat.mul_assoc,←pow_add]
        congr 2;omega
    _ ≤ _ := Nat.mul_le_mul_left _ byVisit
    _ = (2^(2*k)*4^e)*(8^j*price c) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ byEnd
    _ = _ := by
        rw [show (4:ℕ)=2^2 by decide,←pow_mul,←pow_mul,←pow_add,←pow_add]
        congr 1;omega

set_option exponentiation.threshold 600 in
theorem size (pos : 2≤a) (limit : v+78≤H+E)
    (amount : 2^(3*H)*price a≤2^(2*v+156)) :
    H+2≤2*E ∧ (H=158 → E≤85 → 160≤v ∧ v≤165 ∧ a≤64) := by
  have lo : 2^2≤price a := (Nat.mul_le_mul pos pos).trans (at_least a)
  have under := (Nat.mul_le_mul_left (2^(3*H)) lo).trans amount
  rw [←pow_add] at under
  have := ordered under
  refine ⟨by omega,?_⟩
  rintro rfl low
  have le : v≤165 := by omega
  refine ⟨by omega,le,?_⟩
  have less := amount.trans
    (Nat.pow_le_pow_right (by decide) (show 2*v+156≤3*158+12 by omega))
  rw [pow_add 2 (3*158)] at less
  have tiny := (at_least a).trans (Nat.le_of_mul_le_mul_left less (by positivity))
  by_contra! no
  have := Nat.mul_le_mul (show 65≤a by omega) (show 65≤a by omega)
  omega

end CollatzMarks.First158
