import CollatzMarks.Full158.Width

/-! A short visitor cannot afford the terminal power of three. -/
namespace CollatzMarks.Full158
open First158
open private factor from CollatzMarks.First158.Scales
variable {h r e : ℕ}

theorem too_short (long : 156 ≤ r) (low : h≤78)
    (cheap : 4*((2^h*3^r)*2^e)<3*(2^(r+78)*3^h)) : 2*e+6<h := by
  let u := r-h
  have diff : r=h+u := by unfold u;omega
  have ineq : 2^e*3^u<2^(u+78) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^h*3^h)
    have strict : 2^h*3^r*2^e < 2^(r+78)*3^h := by omega
    rw [diff] at strict
    calc
      _ = 2^h*3^(h+u)*2^e := by rw [pow_add];ring
      _ < _ := strict
      _ = _ := by rw [Nat.add_assoc,pow_add 2 h];ring
  have high := Nat.pow_lt_pow_left ineq (by decide : 2≠0)
  rw [mul_pow,pow_right_comm 3,←pow_mul,←pow_mul 2 (u+78)] at high
  have lt := (Nat.mul_le_mul_left (2^(e*2)) (factor (by unfold u;omega : 78≤u))).trans_lt high
  rw [show (8:ℕ)=2^3 by decide,←pow_mul,←pow_add,←pow_add] at lt
  rw [show (2:ℕ)^3=8 by decide] at lt
  have := ordered lt.le
  have ne : e*2+(8+3*u)≠(u+78)*2 := by intro same;rw [same] at lt;omega
  unfold u at *;omega

end CollatzMarks.Full158
