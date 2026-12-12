import CollatzMarks.Mirror.Bridge

/-! Cost of joining a run from the even side, measured in odd
updates of the companion. Its halving budget is unrestricted. -/
namespace CollatzMarks.Mirror
open Reverse
open private weight_le budget_growth from CollatzMarks.MovingWindow

/-- The start w of the rise gives y + 1 after r odd steps, each
followed by one halving. A new companion must pass through 4y. -/
def fits (n w r k : ℕ) :=
  r<k ∧ (2^(k-r)*3^r*(w+1))^6 ≤ (2*r+1)*(3^(k-r)*2^r*n)^6

instance (n w r k : ℕ) : Decidable (fits n w r k) := by unfold fits;infer_instance

theorem cost {w n r y p j : ℕ} (large : n≤w) (small : p<n)
    (rise : 2^r*(y+1)=3^r*(w+1)) (hit : (collatzStep^[j]) p=4*y) :
    fits n w r (oddMoves p j) := by
  have cheap : weight p≤n := (weight_le p).trans (by omega)
  have enough : r<oddMoves p j := by
    by_contra! low
    have h := budget_growth low
    rw [hit] at h
    have cmp : y+1≤weight (4*y) := by unfold weight;split <;> omega
    have no : 3^r*(w+1)≤3^r*n :=
      rise.symm.le.trans ((Nat.mul_le_mul_left _ cmp).trans (h.trans (Nat.mul_le_mul_left _ cheap)))
    exact (not_lt_of_ge no) (Nat.mul_lt_mul_of_pos_left (by omega) (by positivity))
  refine ⟨enough,?_⟩
  have div : 3^r∣y+1 := by
    apply (((by decide : Nat.Coprime 3 2).pow_left r).pow_right r).dvd_of_dvd_mul_left
    rw [rise];exact dvd_mul_right _ _
  obtain ⟨u,eq⟩ := div
  obtain ⟨l,t,splitTime,cnt⟩ := split enough.le
  let x := (collatzStep^[l]) p
  let s := oddMoves p l
  have given : (collatzStep^[t]) x=4*y := by
    rw [splitTime,Nat.add_comm,Function.iterate_add_apply] at hit
    exact hit
  have bound := suffix_bound eq given cnt
  have growth : 2^s*weight x≤3^s*n :=
    (budget_growth (show oddMoves p l≤s from le_rfl)).trans (Nat.mul_le_mul_left _ cheap)
  rw [splitTime,oddMoves_add,cnt,Nat.add_sub_cancel,Nat.mul_assoc _ (3^r),←rise]
  calc
    _ = (2^r)^6*(2^s)^6*(y+1)^6 := by unfold s;ring
    _ ≤ (2^r)^6*(2^s)^6*((2*r+1)*(weight x)^6) := Nat.mul_le_mul_left _ bound
    _ = (2*r+1)*(2^r)^6*(2^s*weight x)^6 := by ring
    _ ≤ (2*r+1)*(2^r)^6*(3^s*n)^6 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left growth _)
    _ = _ := by unfold s;ring

/-- At the branch 2y, either the companion had already visited
the preceding odd state or it takes the costly even route. -/
theorem alternative {w n r y p j z : ℕ} (large : n≤w) (small : p<n)
    (rise : 2^r*(y+1)=3^r*(w+1)) (prev : 3*z+1=2*y)
    (hit : (collatzStep^[j]) p=2*y) :
    (∃ i, j=i+1 ∧ (collatzStep^[i]) p=z) ∨ fits n w r (oddMoves p j) := by
  cases j with
  | zero =>
    have h := Nat.mul_le_mul_right (w+1) (Nat.pow_le_pow_left (by decide : 2≤3) r)
    rw [←rise] at h
    have := Nat.le_of_mul_le_mul_left h (Nat.two_pow_pos r)
    rw [Function.iterate_zero_apply] at hit;omega
  | succ j =>
    rw [Function.iterate_succ_apply',collatzStep] at hit
    split at hit
    · rename_i even
      rw [Nat.even_iff] at even
      right
      rw [oddMoves,oddUpdate,if_pos even,add_zero]
      exact cost large small rise (by omega)
    · left;exact ⟨j,rfl,by omega⟩

end CollatzMarks.Mirror
