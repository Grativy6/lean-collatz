import CollatzMarks.Side.Modulus

/-! Count odd inputs on a prefix using a price on an opposing
offset. A value of seven is the only correction to the square.
Five and seven must pay exactly for their successive odd moves. -/
namespace CollatzMarks.ClockGap
variable {a b p k t : ℕ}

def price (a : ℕ) := if a=7 then 50 else a*a

theorem at_least (a : ℕ) : a*a≤price a := by
  unfold price;split
  · next h => subst a;decide
  exact le_rfl

theorem halve (a : ℕ) : price (2*a)≤4*price a := by
  rw [price,if_neg (by omega),show 2*a*(2*a)=4*(a*a) by ring]
  exact Nat.mul_le_mul_left 4 (at_least _)

theorem double_price (live : 2≤a) (unit : b%3≠0) (move : 3*b=2*a+1) :
    5≤b ∧ 2*price b ≤ price a := by
  have low : 5≤b := by omega
  refine ⟨low,?_⟩
  by_cases small : b<9
  · have pair : (a=7 ∧ b=5) ∨ (a=10 ∧ b=7) := by omega
    rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  rw [price,if_neg (by omega)]
  apply le_trans _ (at_least _)
  have eq : 9*(b*b)=4*(a*a)+4*a+1 := by
    rw [show 9*(b*b)=(3*b)*(3*b) by ring,move];ring
  have := Nat.mul_le_mul_right b (show 9≤b by omega)
  omega

theorem upper_price (lt : a<2^k) : price a ≤ 2^(2*k) := by
  have h : price a≤(a+1)*(a+1) := by
    unfold price;split
    · next eq => subst a;decide
    exact Nat.mul_le_mul (by omega) (by omega)
  rw [Nat.two_mul,pow_add]
  exact h.trans (Nat.mul_le_mul lt lt)

end CollatzMarks.ClockGap
