import CollatzMarks.FiveExit.Rule

/-! The two arguments are the reference coordinate and the
actual integer. The sign of their difference matters. -/
namespace CollatzMarks.FiveExit
variable {p q u v : ℕ}

def cost (u p : ℕ) :=
  if u≤115*p then max 1600 (48*(115*p-u)) else weight (u-115*p)

theorem bounds (ok : cost u p ≠ 0) : 226≤cost u p ∧ u≤115*p+cost u p := by
  unfold cost at *
  split at ok <;> rename_i h
  · rw [if_pos h];omega
  rw [if_neg h]
  have := rule _ ok
  obtain ⟨lo,diff,_⟩ := this
  omega

theorem twice (ok : cost u p ≠ 0) :
    cost (2*u) (2*p) ≠ 0 ∧ cost (2*u) (2*p)≤2*cost u p := by
  unfold cost at *
  by_cases le : u≤115*p
  · rw [if_pos le] at ok
    rw [if_pos le,if_pos (by omega : 2*u≤115*(2*p))]
    omega
  rw [if_neg le] at ok
  rw [if_neg le,if_neg (by omega : ¬2*u≤115*(2*p)),show 2*u-115*(2*p)=2*(u-115*p) by omega]
  exact (rule _ ok).2.2.1

theorem backward (ok : cost u p ≠ 0) (scale : 3*v=2*u) (step : 3*q+1=2*p) :
    cost v q ≠ 0 ∧ 72*cost v q≤49*cost u p := by
  unfold cost at *
  by_cases neg : u≤115*p
  · rw [if_pos neg] at ok
    rw [if_pos neg]
    by_cases still : v≤115*q
    · rw [if_pos still];omega
    rw [if_neg still]
    have h := tiny (v-115*q) (List.mem_range.mpr (by omega)) (by omega)
    omega
  rw [if_neg neg] at ok
  rw [if_neg neg,if_neg (by omega : ¬v≤115*q)]
  have eq : 2*(u-115*p)+115=3*(v-115*q) := by omega
  have h := (rule _ ok).2.2.2 (by rw [eq];omega)
  rwa [eq,Nat.mul_div_cancel_left _ (by decide : 0<3)] at h

end CollatzMarks.FiveExit
