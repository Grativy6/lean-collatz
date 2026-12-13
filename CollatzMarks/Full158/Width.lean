import CollatzMarks.Full158.Transfer

/-! Compare an arbitrary proposed allowance with the number of
extra even shortcut inputs beyond the length of the fall. -/
namespace CollatzMarks.Full158
open ClockGap
variable {h r e s : ℕ}

theorem width_bound {k d : ℕ} (le : h ≤ r+d)
    (ratio : 3*3^d ≤ 4*2^(k+1)*2^d)
    (cheap : 4*((2^h*3^r)*2^e)<3*(2^(r+s)*3^h)) : e ≤ s+k := by
  by_contra! no
  have minimum := Nat.pow_le_pow_right (by decide : 0 < 2) (show s+(k+1) ≤ e by omega)
  apply (Nat.mul_lt_mul_of_pos_right cheap (Nat.two_pow_pos d)).not_ge
  calc
    _ = 3*2^s*(3^h*2^(r+d)) := by rw [pow_add,pow_add]; ring
    _ ≤ 3*2^s*(2^h*3^(r+d)) := Nat.mul_le_mul_left _ (slope le)
    _ = (3*3^d)*(2^h*3^r*2^s) := by rw [pow_add]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ ratio
    _ = 4*((2^h*3^r)*2^(s+(k+1)))*2^d := by rw [pow_add 2 s]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left _ minimum))

theorem ten (le : h ≤ r+19)
    (cheap : 4*((2^h*3^r)*2^e)<3*(2^(r+s)*3^h)) : e ≤ s+10 :=
  width_bound le (by decide) cheap

theorem eleven (le : h ≤ r+20)
    (cheap : 4*((2^h*3^r)*2^e)<3*(2^(r+s)*3^h)) : e ≤ s+11 :=
  width_bound le (by decide) cheap

end CollatzMarks.Full158
