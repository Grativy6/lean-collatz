import CollatzMarks.Mirror.Price

/-! Read the bound without an orbit search. All comparisons are
between integers, including the optional logarithmic allowance. -/
namespace CollatzMarks.Mirror

/-- Once (w+1)/n is at least 32/5 the comparison no longer
needs either of the two large integers. -/
theorem normalized {n w r k : ℕ} (pos : 0<n) (high : 32*n≤5*(w+1))
    (h : fits n w r k) : fits 5 31 r k := by
  refine ⟨h.1,?_⟩
  let A := 2^(k-r)*3^r
  let B := 3^(k-r)*2^r
  change (A*32)^6 ≤ (2*r+1)*(B*5)^6
  apply Nat.le_of_mul_le_mul_right _ (show 0<n^6 by positivity)
  calc
    _ = (A*(32*n))^6 := by ring
    _ ≤ (A*(5*(w+1)))^6 := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ high) _
    _ = (A*(w+1))^6*5^6 := by ring
    _ ≤ (2*r+1)*(B*n)^6*5^6 := Nat.mul_le_mul_right _ h.2
    _ = _ := by ring

private theorem ratio {i j : ℕ} (le : i≤j) : 3^i*2^j≤2^i*3^j := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [pow_add,pow_add 3,Nat.mul_left_comm (2^i),←Nat.mul_assoc,←Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) d)

/-- Integer comparison with a desired excess d and allowance m. -/
theorem charge {r k d m : ℕ} (h : fits 5 31 r k)
    (strict : (2*r+1)*(5*3^d*2^m)^6 < (32*2^d*3^m)^6) :
    2*r+d < k+m := by
  by_contra! bad
  let A := 2^(k-r)*3^r
  let B := 3^(k-r)*2^r
  have cross : B*(2^d*3^m)≤A*(3^d*2^m) := by
    have le : k-r+m≤r+d := by have := h.1;omega
    have t := ratio le
    rw [pow_add,pow_add,pow_add,pow_add] at t
    unfold A B
    convert t using 1 <;> ring
  have pos : 0<B^6 := by unfold B;positivity
  have bound : (A*32)^6≤(2*r+1)*(B*5)^6 := h.2
  have absurd : (B*(32*2^d*3^m))^6 < (B*(32*2^d*3^m))^6 := by
    calc
      _ = (32*(B*(2^d*3^m)))^6 := by ring
      _ ≤ (32*(A*(3^d*2^m)))^6 := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ cross) _
      _ = (A*32)^6*(3^d*2^m)^6 := by ring
      _ ≤ (2*r+1)*(B*5)^6*(3^d*2^m)^6 := Nat.mul_le_mul_right _ bound
      _ = B^6*((2*r+1)*(5*3^d*2^m)^6) := by ring
      _ < B^6*(32*2^d*3^m)^6 := Nat.mul_lt_mul_of_pos_left strict pos
      _ = _ := by ring
  exact lt_irrefl _ absurd

theorem log_allowance {r k m : ℕ} (h : fits 5 31 r k) (cap : 2*r+1≤11^m) :
    2*r+5≤k+m := by
  apply Nat.succ_le_of_lt
  apply charge (d:=4) h
  have cover : (2*r+1)*(2^m)^6 ≤ (3^m)^6 := by
    rw [←pow_mul,Nat.mul_comm m,pow_mul,←pow_mul 3,Nat.mul_comm m,pow_mul]
    apply (Nat.mul_le_mul_right _ cap).trans
    rw [←mul_pow]
    exact Nat.pow_le_pow_left (by decide) m
  calc
    _ = (5*3^4)^6*((2*r+1)*(2^m)^6) := by ring
    _ ≤ (5*3^4)^6*(3^m)^6 := Nat.mul_le_mul_left _ cover
    _ < (32*2^4)^6*(3^m)^6 := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
    _ = _ := by ring

theorem seventeen {k : ℕ} (h : fits 5 31 17 k) : 38≤k := by
  have := charge (d:=3) (m:=0) h (by decide +kernel)
  omega

end CollatzMarks.Mirror
