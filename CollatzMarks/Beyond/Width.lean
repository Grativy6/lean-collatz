import CollatzMarks.Beyond.Rise

/-! Express each scaled width with integer numerators. The
formula for an entire climb incurs no rounding per rung. -/
namespace CollatzMarks.Beyond
open Entrance Reverse Halving ExitBudget
variable {n k m b q u r d : ℕ}

theorem Band.ratio (ok : Band n k d m b) (unit : 0<q)
    (le : m*u≤q*b) : Band n k d q u := by
  refine ⟨unit,ok.high,?_⟩
  intro h y lo hi shape
  apply ok.block h y lo _ shape
  apply Nat.le_of_mul_le_mul_left _ unit
  calc
    _ = m*(q*(y+1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hi
    _ = 2^h*(q*(m*(k+1))+m*u) := by ring
    _ ≤ 2^h*(q*(m*(k+1))+q*b) := Nat.mul_le_mul_left _ (Nat.add_le_add_left le _)
    _ = _ := by ring

theorem Band.rungs (ok : Band n k d m b) (run : 2^r∣k+1) :
    Band n (endValue k r) (d+r) (2^r*m) (3^r*b) := by
  induction r with
  | zero => simpa [endValue] using ok
  | succ r ih =>
    have prev := ih ((pow_dvd_pow 2 (Nat.le_succ _)).trans run)
    have larger : Band n (endValue k r) (d+r) (2^(r+1)*m) (2*(3^r*b)) :=
      prev.ratio (Nat.mul_pos (Nat.two_pow_pos _) ok.unit) (le_of_eq (by ring))
    obtain ⟨_,step,_,_⟩ := Mirror.branch run
    rw [←Nat.add_assoc]
    exact larger.rise step.symm (le_of_eq (by ring))

theorem Band.climb (ok : Band n k d m b) (run : 2^r∣k+1)
    (limit : 2^r*u≤3^r*b) : Band n (endValue k r) (d+r) m u := by
  apply (ok.rungs run).ratio ok.unit
  rw [Nat.mul_comm (2^r),Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ limit

theorem grown (start : 2^r*q≤3^r*b) {s : ℕ} (le : r≤s) : 2^s*q≤3^s*b := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [pow_add,pow_add 3,Nat.mul_right_comm,Nat.mul_right_comm (3^r)]
  exact Nat.mul_le_mul start (Nat.pow_le_pow_left (by decide) j)

end CollatzMarks.Beyond
