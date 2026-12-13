import CollatzMarks.FiveExit.Windows

/-! The short cases have an earlier odd predecessor. Compare
its height to the original n before spending any extra price. -/
namespace CollatzMarks.FiveExit
open Beyond Entrance Reverse
variable {n k x b : ℕ}

private theorem height (chain : Chain n (pairs k) x) (high : 3≤k)
    (tag : x%1024=453)
    (rate : b*9*243^k*2050≤3*1024*2^(7*k)*2048) : b*last x<3*n := by
  have src := scale chain
  have div := chain_div chain
  have pos : 2048<n := by
    have lower := Nat.le_of_dvd (by unfold code;omega : 0<code n) div
    have bound := Nat.pow_le_pow_right (by decide : 0<2) (show 20≤7*k+1 by omega)
    unfold code at lower;omega
  have lift : 71*2^(7*k+1)<3*(9*243^k) := by
    clear * - high
    induction k,high using Nat.le_induction with
    | base => decide
    | succ i _ ih =>
      rw [show 7*(i+1)+1=7*i+1+7 by omega,pow_add 2,pow_succ 243,←Nat.mul_assoc,
        ←Nat.mul_assoc 9,←Nat.mul_assoc 3]
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ih (by decide : 0<2^7))
        (Nat.mul_le_mul_left _ (by decide))
  have physical : 2^(7*k)*1024*(115*last x)=9*243^k*code n+71*2^(7*k+1) := by
    have eq : 1024*last x=9*x+19 := by unfold last;omega
    calc
      _ = 2^(7*k)*(115*(1024*last x)) := by ring
      _ = 9*(2^(7*k)*code x)+71*2^(7*k+1) := by rw [eq,code,pow_succ];ring
      _ = _ := by rw [src];ring
  have top : 2^(7*k)*1024*last x<9*243^k*(n+2) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=115)
    rw [Nat.mul_assoc _ (last x),Nat.mul_comm (last x),physical,
      Nat.mul_assoc _ (n+2),Nat.mul_comm _ 115,Nat.mul_add 115 n,code,
      Nat.mul_add (9*_) (115*n),Nat.mul_add (9*_) (115*n)]
    omega
  have positive : 0<b ∨ b=0 := by omega
  rcases positive with posB|rfl
  · apply Nat.lt_of_mul_lt_mul_right (a:=2^(7*k)*1024*2048)
    calc
      _ = (2^(7*k)*1024*last x)*(b*2048) := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right top (by positivity : 0<b*2048)
      _ = b*9*243^k*(2048*(n+2)) := by ring
      _ ≤ b*9*243^k*(2050*n) := Nat.mul_le_mul_left _ (by omega)
      _ = b*9*243^k*2050*n := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ rate
      _ = _ := by ring
  omega

theorem below_four (chain : Chain n (pairs k) x) (high : 3≤k)
    (tag : x%1024=453) (small : k≤4) : 16*last x<3*n := by
  exact height chain high tag (by clear * - high small;interval_cases k <;> decide +kernel)

theorem below_eight (chain : Chain n (pairs k) x) (high : 3≤k)
    (tag : x%1024=453) (small : k≤8) : 2*last x<3*n := by
  exact height chain high tag (by clear * - high small;interval_cases k <;> decide +kernel)

theorem at_nine (chain : Chain n (pairs 9) x)
    (tag : x%1024=453) : last x<3*n := by
  simpa only [one_mul] using height (b:=1) chain (by decide) tag (by decide +kernel)

end CollatzMarks.FiveExit
