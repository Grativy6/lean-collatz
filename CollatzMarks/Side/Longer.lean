import CollatzMarks.Side.LowCost

/-! Bound the length of an arrival at the alternate entrance. -/
namespace CollatzMarks.Side
open Thin
open private profile_end from CollatzMarks.Window
variable {p x y r b : ℕ}

private theorem short_cost (scale : 3*(2^r*(y+1))=3^r*(x+1))
    (gap : 8*p+64≤5*x) (hit : (shortcut^[b]) p=y)
    (near : b≤r+6) : b≤odds b p+2 := by
  by_contra! need
  have est := slack p b (h:=3) (by omega)
  rw [hit] at est
  have low : 3^r*2^b*(9*(x+1))≤3^b*2^r*(p+8) := by
    calc
      _ = 9*2^b*(3^r*(x+1)) := by ring
      _ = 3^3*2^r*(2^b*(y+1)) := by rw [←scale];ring
      _ ≤ _ := Nat.mul_le_mul_left _ est
      _ = _ := by
        rw [Nat.mul_assoc (3^3),Nat.mul_left_comm (2^r),←Nat.mul_assoc,
          ←pow_add,Nat.add_sub_of_le (by omega : 3≤b)]
        ring
  have bal : 3^b*2^(r+6)≤3^(r+6)*2^b := by
    obtain ⟨u,h⟩ := Nat.exists_eq_add_of_le near
    rw [h,pow_add,pow_add,Nat.mul_comm (2^b),Nat.mul_assoc (3^b) (3^u)]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2≤3) u))
  have done : 3^r*2^b*(64*(9*(x+1)))≤3^r*2^b*(729*(p+8)) := by
    calc
      _ = 64*(3^r*2^b*(9*(x+1))) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ low
      _ = 3^b*2^(r+6)*(p+8) := by rw [pow_add];ring
      _ ≤ _ := Nat.mul_le_mul_right _ bal
      _ = _ := by rw [pow_add];ring
  have := Nat.le_of_mul_le_mul_left done (by positivity)
  omega

theorem longer (long : 3≤r) (scale : 3*(2^r*(y+1))=3^r*(x+1)) (tag : x%9=2)
    (gap : 8*p+64≤5*x) (mark : p%12=5) (hit : (shortcut^[b]) p=y) : r+7≤b := by
  by_contra! near
  have cost := short_cost scale gap hit (by omega)
  have large : 24*(y+1)≥27*(x+1) := by
    obtain ⟨v,h⟩ := Nat.exists_eq_add_of_le long
    rw [h,pow_add,pow_add] at scale
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos v)
    calc
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2≤3) v)
      _ = 3^3*3^v*(x+1) := by ring
      _ = _ := by rw [←scale];ring
  have lo : 2≤b := by
    by_contra! no;interval_cases b
    · rw [Function.iterate_zero_apply] at hit;omega
    rw [Function.iterate_one,shortcut] at hit
    split at hit <;> omega
  let w := (3*p+1)/4
  have line : shortcutProfile 2 p=(1,w) := by
    simp only [shortcutProfile,shortcut,oddUpdate,if_neg (show p%2≠0 by omega),
      if_pos (show (3*p+1)/2%2=0 by omega)]
    exact Prod.ext (by simp) (by unfold w;dsimp;omega)
  have path : (shortcut^[2]) p=w := by rw [←profile_end,line]
  have count : odds 2 p=1 := by unfold odds;rw [line]
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le lo
  rw [LocalFloor.score_add,path,count] at cost
  rw [Nat.add_comm,Function.iterate_add_apply,path] at hit
  obtain ⟨d,z,eq,kind⟩ := lone (by omega : t≤odds t w+1)
  rw [hit] at eq
  have := last_rise scale tag z eq
  unfold w at kind
  omega

end CollatzMarks.Side
