import CollatzMarks.ClockGap.Summary

/-! A whole subtree fits under a single price. The bound accounts
for every remaining choice of odd and even shortcut inputs. -/
namespace CollatzMarks.First158
open ClockGap Thin
open private count_le from CollatzMarks.Window
variable {p d j c z b : ℕ}

private theorem squares (x y : ℕ) :
    8*(x+y)^2 ≤ 9*x^2+72*y^2 := by
  have h : 16*x*y≤x^2+64*y^2 := by
    rcases le_total x (8*y) with le|le
    · obtain ⟨t,eq⟩ := Nat.exists_eq_add_of_le le
      have h1 := congrArg (fun u => u*u) eq
      have h2 := congrArg (fun u => x*u) eq
      ring_nf at *
      omega
    obtain ⟨t,eq⟩ := Nat.exists_eq_add_of_le le
    rw [eq];ring_nf;omega
  ring_nf at *
  omega

theorem paid_bound (pos : 0<j) (gap : 3^j*z≤c+3^j*b) :
    8^j*z^2 ≤ c^2+9*8^j*b^2 := by
  have save : 8^j*9 ≤ 9^j*8 := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    rw [pow_succ,pow_succ,Nat.mul_assoc,Nat.mul_assoc (9^_),Nat.mul_comm 9 8]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) m)
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<8*9^j)
  calc
    _ = 8^j*(8*(3^j*z)^2) := by rw [mul_pow,pow_right_comm];ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left gap 2))
    _ ≤ _ := Nat.mul_le_mul_left _ (squares c (3^j*b))
    _ = (8^j*9)*c^2+8^j*72*9^j*b^2 := by rw [mul_pow (3^j),pow_right_comm 3];ring
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_right (c^2) save) _
    _ = _ := by ring

theorem branch_bound (line : 3^odds d p*(p+z) = 2^d*((shortcut^[d]) p)+c) :
    8^odds d p*price z ≤ c*c+10*8^d := by
  let j := odds d p
  have le : j≤d := count_le d p
  have upper := (Side.scaled (Nat.add_sub_of_le le : odds d p+(d-j)=d)).2
  change 2^d*((shortcut^[d]) p+1)≤3^j*(p+2^(d-j)) at upper
  change 3^j*(p+z)=_ at line
  rw [Nat.mul_add] at line
  rw [Nat.mul_add (3^j),Nat.mul_succ (2^d)] at upper
  have price_cap : price z≤z^2+1 := by
    unfold price;split
    · next eq => subst z;decide
    rw [pow_two];omega
  have quota : 8^j*z^2≤c^2+9*8^d := by
    by_cases zero : j=0
    · rw [zero,pow_zero,one_mul]
      rw [zero,pow_zero,Nat.sub_zero] at upper
      rw [zero,pow_zero] at line
      have h : z≤c := by omega
      exact (Nat.pow_le_pow_left h 2).trans (by omega)
    have gap : 3^j*z≤c+3^j*2^(d-j) := by
      apply Nat.le_of_add_le_add_left (a:=3^j*p)
      rw [line,←Nat.add_assoc,Nat.add_right_comm]
      exact Nat.add_le_add_right ((Nat.le_add_right ..).trans upper) _
    have bound := paid_bound (by omega : 0<j) gap
    apply bound.trans
    rw [pow_right_comm 2,Nat.mul_assoc 9]
    apply Nat.add_le_add_left
    apply Nat.mul_le_mul_left
    have ok := Nat.pow_le_pow_left (by decide : 2^2≤8) (d-j)
    exact (Nat.mul_le_mul_left _ ok).trans_eq (by rw [←pow_add,Nat.add_sub_of_le le])
  apply (Nat.mul_le_mul_left _ price_cap).trans
  change 8^j*(z^2+1)≤_
  have := Nat.pow_le_pow_right (by decide : 0<8) le
  rw [Nat.mul_succ,←pow_two]
  omega

end CollatzMarks.First158
