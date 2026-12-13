import CollatzMarks.Halving.Stage

/-! The state after the halving, its odd predecessor when
available, and the beginning of the parallel climb are three
distinct candidates. Compare each with the original n. -/
namespace CollatzMarks.Halving
open Entrance IntervalMap PairArrival Second ExitBudget Reverse
variable {n r s k M : ℕ}

private theorem power {d : ℕ} (first : M*2^d≤3^d) (le : d≤k) :
    M*2^k≤3^k := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [pow_add,pow_add 3,←Nat.mul_assoc]
  exact Nat.mul_le_mul first (Nat.pow_le_pow_left (by decide) e)

theorem Stage.pos (h : Stage n r s) : 7≤n := by
  have side := phase h.turn h.long
  by_contra! low
  have small : n=3 := by omega
  obtain ⟨u,eq,odd,last⟩ := h.turn
  have le : 2^r≤4 := by
    have := Nat.le_mul_of_pos_right (2^r) (by omega : 0<u)
    omega
  have high := h.long
  have upper : r≤2 := le_of_not_gt fun gt =>
    (Nat.pow_lt_pow_right (by decide : 1<2) gt).not_ge le
  rw [small,show r=2 by omega] at last
  exact (by decide : endValue 3 2%4≠2) last

theorem Stage.base_eq (h : Stage n r s) (eq : n+1=2^r*k) :
    4*(base n r+1)=3^r*k+1 := by
  have top := end_eq eq
  obtain ⟨_,odd,left,_⟩ := sizes h.turn h.long
  unfold base;omega

theorem Stage.three (h : Stage n r s) : 3∣base n r := by
  obtain ⟨u,eq,_,_⟩ := h.turn
  have val := h.base_eq eq
  have long := h.long
  have := dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega : r≠0)) u
  omega

theorem Stage.base_lt (h : Stage n r s) : base n r<n ↔ r≤3 := by
  obtain ⟨u,eq,odd,_⟩ := h.turn
  have val := h.base_eq eq
  have long := h.long
  constructor
  · intro low
    by_contra! large
    have b := Nat.mul_le_mul_right u (power (M:=4) (d:=4) (by decide) large)
    rw [Nat.mul_assoc,←eq] at b
    omega
  intro short
  interval_cases r <;> norm_num at eq val <;> omega

theorem Stage.tall (h : Stage n r s) (price : 2*M*2^(r+s)≤3^(r+s)) :
    M*(n+1)≤peak n r s+1 := by
  obtain ⟨u,v,start,_,next,_,_,_,endpt,_⟩ := h.param
  have step : 2^(r+s+1)*(peak n r s+1)=
      3^(r+s)*(n+1)+2^r*3^s := by
    rw [endpt,start,show r+s+1=r+(s+1) by omega,pow_add 2 r]
    calc
      _ = 2^r*3^s*(2^(s+1)*v) := by ring
      _ = _ := by rw [next,pow_add];ring
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (r+s+1))
  rw [step]
  exact le_trans (le_of_eq (by rw [pow_succ'];ring :
    2^(r+s+1)*(M*(n+1))=2*M*2^(r+s)*(n+1)))
    (Nat.le_add_right_of_le (Nat.mul_le_mul_right _ price))

theorem Stage.drop (h : Stage n r s) : peak n r s/2<n ↔ r+s=3 := by
  have a := h.long
  have b := h.live
  constructor
  · intro low
    by_contra! no
    have := h.tall (M:=2) (power (d:=4) (by decide) (by omega))
    omega
  intro sum
  have large := h.pos
  obtain ⟨u,v,start,_,next,_,_,_,endpt,_⟩ := h.param
  obtain rfl : r=2 := by omega
  obtain rfl : s=1 := by omega
  norm_num at start next endpt
  omega

theorem Stage.odd_parent (h : Stage n r s) (both : Double n r s) :
    goal n r s%2=1 ∧ peak n r s/2=3*goal n r s+1 ∧ branch n r s=2*goal n r s := by
  obtain ⟨a,_,b⟩ := h.pair
  unfold Double at both
  unfold goal
  omega

theorem Stage.goal_lt (h : Stage n r s) (both : Double n r s) :
    goal n r s<n ↔ r+s≤6 := by
  obtain ⟨_,eq,_⟩ := h.odd_parent both
  constructor
  · intro low
    by_contra! high
    have := h.tall (M:=6) (power (d:=7) (by decide) high)
    omega
  intro low
  have a := h.long
  have b := h.live
  have c : r≤5 := by omega
  have d : s≤4 := by omega
  have big := h.pos
  obtain ⟨u,v,start,odd,next,_,_,_,endpt,_⟩ := h.param
  interval_cases r <;> interval_cases s <;> norm_num at start next endpt low <;> omega

end CollatzMarks.Halving
