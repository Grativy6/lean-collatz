import CollatzMarks.FiveExit.Buffer

/-! A negative path ends at 10 before the last halving,
at 4 before the new odd predecessor, or at a later address.
Outside the basin of 4 the
quadratic weight is exact around the whole negative-five cycle.
In the 4 case that cycle cannot intervene. -/
namespace CollatzMarks.MinusFive
open Mirror Reverse

def allowed (b w : ℕ) :=
  if b≠4 then 5≤w ∧ w≠8
  else 3≤w ∧ w≠5 ∧ w≠7 ∧ w≠10 ∧ w≠14 ∧ w≠20

def energy (b w : ℕ) :=
  if b≠4 then
    if w=7 then 50 else if w=14 then 200 else w^2
  else
    if w=4 then 19 else if w=8 then 75 else w^2

def factor (b : ℕ) := if b≠4 then 32 else 33

variable {w b j : ℕ}

theorem square (b w : ℕ) : w^2≤energy b w := by
  unfold energy
  split_ifs <;> first | rfl | subst w;decide

theorem back (ok : allowed b (minusStep w)) : allowed b w := by
  unfold allowed minusStep at *
  split_ifs at * <;> omega

theorem even (ok : allowed b (minusStep w)) (par : w%2=0) :
    energy b w≤4*energy b (minusStep w) := by
  have eq : w=2*minusStep w := by rw [minusStep,if_pos par];omega
  by_cases extra : energy b w=w^2
  · rw [extra]
    have := square b (minusStep w)
    rw [show w^2=4*minusStep w^2 from calc
      _ = (2*minusStep w)^2 := congrArg (·^2) eq
      _ = _ := by ring]
    exact Nat.mul_le_mul_left _ this
  clear eq
  by_cases ten : b≠4
  · have h : w=14 := by unfold energy at extra;split_ifs at extra <;> first | contradiction | omega
    subst w;norm_num [energy,minusStep,ten]
  have h : w=4 ∨ w=8 := by unfold energy at extra;split_ifs at extra <;> first | contradiction | omega
  rcases h with rfl|rfl
  · simp [allowed,minusStep,ten] at ok
  norm_num [energy,minusStep,ten]

theorem odd (ok : allowed b (minusStep w)) (par : w%2≠0) :
    factor b*energy b w≤4*energy b (minusStep w) := by
  have valid := back ok
  by_cases big : 9≤w
  · have eq : energy b w=w^2 := by
      unfold energy;split_ifs <;> first | rfl | omega
    have st : minusStep w+1=3*w := by rw [minusStep,if_neg par];omega
    have bound : factor b≤33 := by unfold factor;split <;> decide
    rw [eq]
    apply le_trans (Nat.mul_le_mul_right _ bound)
    apply le_trans _ (Nat.mul_le_mul_left 4 (square b _))
    have sq : minusStep w^2+2*minusStep w+1=9*w^2 := by
      rw [show minusStep w^2+2*minusStep w+1=(minusStep w+1)^2 by ring,st]
      ring
    have large : 9*w≤w^2 := by rw [pow_two];exact Nat.mul_le_mul_right _ big
    omega
  have low : 3≤w := by unfold allowed at valid;split at valid <;> omega
  unfold allowed at valid
  by_cases e : b≠4
  · rw [if_pos e] at valid
    have dis : w=5 ∨ w=7 := by omega
    rcases dis with rfl|rfl <;> norm_num [energy,minusStep,factor,e]
  rw [if_neg e] at valid
  have eq : w=3 := by omega
  subst w
  simp [energy,minusStep,factor,e]

theorem power (dest : allowed b b) (hit : (minusStep^[j]) w=b) :
    allowed b w ∧ factor b^count w j * energy b w ≤ 4^j * energy b b := by
  induction j generalizing w with
  | zero =>
    rw [Function.iterate_zero_apply] at hit
    subst w
    exact ⟨dest,by simp [count]⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply] at hit
    obtain ⟨ok,bound⟩ := ih hit
    refine ⟨back ok,?_⟩
    have step : factor b^oddUpdate w*energy b w≤4*energy b (minusStep w) := by
      rw [oddUpdate];split
      · rw [pow_zero,one_mul];exact even ok (by assumption)
      rw [pow_one];exact odd ok (by assumption)
    rw [count,pow_add,pow_succ' 4,Nat.mul_comm (factor b^oddUpdate w),Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ step).trans (by rw [Nat.mul_left_comm,Nat.mul_assoc 4 (4^j)];exact Nat.mul_le_mul_left 4 bound)

end CollatzMarks.MinusFive
