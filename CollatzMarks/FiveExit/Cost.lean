import CollatzMarks.FiveExit.Under

/-! The reference u and the scaled point 115p can be
shifted together. Only their signed difference matters. -/
namespace CollatzMarks.FiveExit
variable {p q u v : ℕ}

def charge (u v : ℕ) := if u≤v then lowerCost (v-u) else weight (u-v)
def cost (u p : ℕ) := charge u (115*p)

theorem charge_shift (u v t : ℕ) : charge (u+t) (v+t)=charge u v := by
  simp [charge,Nat.add_sub_add_right]

theorem bounds (ok : cost u p ≠ 0) : 226≤cost u p ∧ u≤115*p+cost u p := by
  unfold cost charge at *
  split at ok <;> rename_i h
  · rw [if_pos h]
    have := (lowerRule (115*p-u)).1
    omega
  rw [if_neg h]
  obtain ⟨lo,diff,_⟩ := rule _ ok
  omega

theorem twice (ok : cost u p ≠ 0) :
    cost (2*u) (2*p) ≠ 0 ∧ cost (2*u) (2*p)≤2*cost u p := by
  unfold cost charge at *
  by_cases le : u≤115*p
  · rw [if_pos le,if_pos (by omega : 2*u≤115*(2*p)),
      show 115*(2*p)-2*u=2*(115*p-u) by omega]
    exact ⟨by have := (lowerRule (2*(115*p-u))).1;omega,(lowerRule _).2.1⟩
  rw [if_neg le] at ok
  rw [if_neg le,if_neg (by omega : ¬2*u≤115*(2*p)),show 2*u-115*(2*p)=2*(u-115*p) by omega]
  exact (rule _ ok).2.2.1

theorem backward (ok : cost u p ≠ 0) (scale : 3*v=2*u) (step : 3*q+1=2*p) :
    cost v q ≠ 0 ∧ 72*cost v q≤49*cost u p := by
  unfold cost charge at *
  by_cases neg : u≤115*p
  · rw [if_pos neg]
    have h := (lowerRule (115*p-u)).2.2 (by omega)
    split at h
    · rw [if_pos (by omega : v≤115*q),show 115*q-v=(2*(115*p-u)-115)/3 by omega]
      exact ⟨by have := (lowerRule ((2*(115*p-u)-115)/3)).1;omega,h⟩
    rw [if_neg (by omega : ¬v≤115*q),show v-115*q=(115-2*(115*p-u))/3 by omega]
    exact h
  rw [if_neg neg] at ok
  rw [if_neg neg,if_neg (by omega : ¬v≤115*q)]
  have eq : 2*(u-115*p)+115=3*(v-115*q) := by omega
  have h := (rule _ ok).2.2.2 (by rw [eq];omega)
  rwa [eq,Nat.mul_div_cancel_left _ (by decide : 0<3)] at h

end CollatzMarks.FiveExit
