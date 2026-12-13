import CollatzMarks.Full158.Transfer

/-! Eleven extra odd updates permit at most ten extra even
shortcut inputs beyond the length of the fall. -/
namespace CollatzMarks.Full158
open ClockGap First158 Thin
variable {h r e s : ℕ}

theorem ten (le : h ≤ r+19)
    (cheap : 4*((2^h*3^r)*2^e)<3*(2^(r+s)*3^h)) : e ≤ s+10 := by
  have ratio := slope le
  have high : 2^(r+s)*3^h ≤ 2220*2^s*(2^h*3^r) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos 19)
    calc
      _ = 2^s*(3^h*2^(r+19)) := by rw [pow_add,pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ ratio
      _ = 2^s*(2^h*3^r)*3^19 := by rw [pow_add]; ring
      _ ≤ 2^s*(2^h*3^r)*(2220*2^19) := Nat.mul_le_mul_left _ (by decide)
      _ = _ := by ring
  by_contra! no
  have minimum := Nat.pow_le_pow_right (by decide : 0 < 2) (show s+11 ≤ e by omega)
  apply (cheap.trans_le (Nat.mul_le_mul_left 3 high)).not_ge
  calc
    _ = 6660*(2^h*3^r*2^s) := by ring
    _ ≤ 8192*(2^h*3^r*2^s) := Nat.mul_le_mul_right _ (by decide)
    _ = 4*((2^h*3^r)*2^(s+11)) := by rw [pow_add]; ring
    _ ≤ _ := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left _ minimum)

end CollatzMarks.Full158
