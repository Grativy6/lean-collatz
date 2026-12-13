import CollatzMarks.ClockGap.Size

/-! The maximum affordable number of even inputs and the minimum
forced by a nontrivial mirror cannot coincide for a long enough rise. -/
namespace CollatzMarks.ClockGap
open Thin
open private count_le from CollatzMarks.Window
variable {s h r k t p c u e : ℕ}

private theorem smaller_power {i j : ℕ} (h : 2^i<2^j) : i<j := by
  by_contra! no
  exact h.not_ge (Nat.pow_le_pow_right (by decide) no)

theorem too_low (le : h≤r)
    (cheap : 4*((2^h*3^r)*2^e)<3*(2^(r+s)*3^h)) : r+2*e<h+2*s := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
  have ineq : 2^e*3^j<2^(j+s) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^h*3^h)
    calc
      _ = (2^h*3^(h+j))*2^e := by rw [pow_add];ring
      _ < 2^(h+j+s)*3^h := by omega
      _ = _ := by rw [Nat.add_assoc,pow_add 2 h];ring
  have high := Nat.pow_lt_pow_left ineq (by decide : 2≠0)
  rw [mul_pow,pow_right_comm 3,←pow_mul,←pow_mul 2 (j+s)] at high
  have lower := Nat.pow_le_pow_left (by decide : 2^3≤3^2) j
  have result := (Nat.mul_le_mul_left (2^(e*2)) lower).trans_lt high
  rw [←pow_mul,←pow_add] at result
  have := smaller_power result
  omega

theorem forced (unit : p%3≠0) (cost : odds t p+e=h)
    (live : 2≤c) (low : c<2^u) (small : e+u=s)
    (div : 3^(r-e+1)∣(shortcut^[t]) p+c)
    (short : s<h) (long : s<r) :
    min h r+7 ≤ 2*(t-odds t p+u)+s := by
  have bound : 2≤u := by
    by_contra! no;interval_cases u <;> norm_num at low <;> omega
  let m := min h r-e
  have pos : 0<m := by unfold m;omega
  have le : m≤odds t p := by unfold m;omega
  have dv := (pow_dvd_pow 3 (show m+1≤r-e+1 by unfold m;omega)).trans div
  have dem := (reverse_budget unit live dv pos le).trans
    (Nat.mul_le_mul_left _ (upper_price low))
  have strict : 2^(m+4)<2^(2*(t-odds t p))*2^(2*u) := by
    rw [pow_add 2 m,Nat.mul_comm]
    exact (Nat.mul_lt_mul_of_pos_right (by decide) (Nat.two_pow_pos _)).trans_le dem
  rw [←pow_add] at strict
  have := smaller_power strict
  unfold m at *
  omega

theorem conflict (cap : h≤r+14+k) (long : 3*s+2*k+8≤r)
    (cheap : 4*((2^h*3^r)*2^e)<3*(2^(r+s)*3^h)) :
    s<h ∧ 2*e+s<min h r+7 := by
  have cost := few_even cap cheap
  rcases le_total h r with le|high
  · have := too_low le cheap;omega
  omega

end CollatzMarks.ClockGap
