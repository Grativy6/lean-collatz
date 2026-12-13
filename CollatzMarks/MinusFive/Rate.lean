import CollatzMarks.MinusFive.Energy

/-! The quadratic estimate compares the candidate's height with
the original address. There is no bound on its number of halvings. -/
namespace CollatzMarks.MinusFive
open Mirror
variable {k j r a w b : ℕ}

def Scale (k r b : ℕ) :=
  8^(2*k)*4^r*energy b b ≤ 100*factor b^r

theorem cycleRate (k : ℕ) : Scale k (2*k) 10 := by
  change 8^(2*k)*4^(2*k)*100 ≤ 100*32^(2*k)
  rw [←mul_pow,Nat.mul_comm _ 100]
  exact le_rfl

theorem sideRate (k : ℕ) : Scale k (2*k+1) 26 := by
  change 8^(2*k)*4^(2*k+1)*676 ≤ 100*32^(2*k+1)
  rw [pow_succ 4,pow_succ 32,←Nat.mul_assoc,←mul_pow, Nat.mul_assoc, Nat.mul_left_comm 100]
  exact Nat.mul_le_mul_left _ (by decide)

theorem otherRate (hi : 10≤k) (eq : r+1=2*k) : Scale k r 4 := by
  have bound (s : ℕ) (large : 19≤s) : 8^(s+1)*4^s*19≤100*33^s := by
    induction s,large using Nat.le_induction with
    | base => decide +kernel
    | succ s le ih =>
      calc
        _ = 8^(s+1)*4^s*19*32 := by rw [pow_succ 8 (s+1),pow_succ 4];ring
        _ ≤ 100*33^s*33 := Nat.mul_le_mul ih (by decide)
        _ = _ := by rw [pow_succ];ring
  change 8^(2*k)*4^r*19≤100*33^r
  rw [←eq]
  exact bound _ (by omega)

def mult (r j a : ℕ) := 2^(j-a+1)*3^(r-a)

theorem estimate (dest : allowed b b) (hit : (minusStep^[j]) w=b)
    (bill : count w j=a) (cap : a≤r) (rate : Scale k r b) :
    2^(3*k)*w≤5*mult r j a := by
  have cost := (power dest hit).2
  have len : a≤j := bill ▸ count_le w j
  rw [bill] at cost
  have grow : factor b≤4*9 := by unfold factor;split <;> decide
  have pos : 0<factor b := by unfold factor;split <;> decide
  have unsquare (x y : ℕ) (h : x^2≤y^2) : x≤y :=
    le_of_not_gt fun lt => h.not_gt (Nat.pow_lt_pow_left lt (by decide))
  apply unsquare
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<factor b^r)
  have left : (2^(3*k))^2=8^(2*k) := by
    rw [←pow_mul,show (8:ℕ)=2^3 by decide,←pow_mul];ring_nf
  rw [mul_pow,left]
  calc
    _ = 8^(2*k)*(factor b^a*w^2)*factor b^(r-a) := by
      conv_lhs => rw [←Nat.add_sub_of_le cap, pow_add (factor b)]
      ring
    _ ≤ 8^(2*k)*(4^j*energy b b)*(4*9)^(r-a) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _
        ((Nat.mul_le_mul_left _ (square b w)).trans cost)) (Nat.pow_le_pow_left grow _)
    _ = 8^(2*k)*4^r*energy b b*(4^(j-a)*9^(r-a)) := by
      have eq : 4^j*4^(r-a)=4^r*4^(j-a) := by rw [←pow_add,←pow_add];congr 1;omega
      rw [mul_pow]
      calc
        _ = (4^j*4^(r-a))*(8^(2*k)*energy b b*9^(r-a)) := by ring
        _ = _ := by rw [eq];ring
    _ ≤ 100*factor b^r*(4^(j-a)*9^(r-a)) := Nat.mul_le_mul_right _ rate
    _ = _ := by
      rw [mult,pow_succ 2,mul_pow,mul_pow,mul_pow,←pow_mul,←pow_mul,
        show 4=2^2 by decide,show 9=3^2 by decide,←pow_mul,←pow_mul]
      ring

end CollatzMarks.MinusFive
