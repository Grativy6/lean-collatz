import CollatzMarks.FiveExit.Scene

/-! Below the chosen cut, the last trits directly
bound the growth of any incoming word. -/
namespace CollatzMarks.FiveExit
open Beyond Thin
open private profile_shift profile_end from CollatzMarks.Window
variable {l n p h k x z a u : ℕ}

private def check (l h r : ℕ) :=
  let (a,y) := shortcutProfile h r
  decide (115*2^l*y ≡ 71 [MOD 3^a] → 2*3^a≤margin l*2^h)

set_option maxRecDepth 5000 in
private theorem small : ∀ l∈[4,6,9,8,10], ∀ b∈List.range l, ∀ r∈List.range (2^b), check l b r=true :=
  by decide +kernel

theorem short_rate (ok : Allowed l) (low : h<l) (hit : (shortcut^[h]) p=z)
    (tag : 115*2^l*z=3^(odds h p)*u+71) :
    2*3^(odds h p)≤margin l*2^h := by
  obtain ⟨a,y,prof⟩ : ∃ a y, shortcutProfile h (p%2^h)=(a,y) := ⟨_,_,rfl⟩
  have desc : shortcutProfile h p=(a,3^a*(p/2^h)+y) := by
    conv_lhs => rw [←Nat.div_add_mod p (2^h)]
    rw [profile_shift,prof]
  have ok := small l (by simpa [Allowed] using ok) _ (List.mem_range.mpr low) _ (List.mem_range.mpr (Nat.mod_lt p (Nat.two_pow_pos h)))
  unfold check at ok
  rw [prof] at ok
  rw [odds,desc,←hit,←profile_end,desc] at tag
  rw [odds,desc]
  apply decide_eq_true_eq.mp ok
  have lhs : z ≡ y [MOD 3^a] := by
    rw [←hit,←profile_end,desc]
    exact Nat.add_modEq_right_iff.mpr (dvd_mul_right ..)
  have rel : 115*2^l*z ≡ 71 [MOD 3^a] := by
    rw [←hit,←profile_end,desc,tag]
    exact Nat.add_modEq_right_iff.mpr (dvd_mul_right ..)
  exact (lhs.symm.mul_left _).trans rel

theorem Scene.early (g : Scene n k x z l) (low : h<l)
    (reach : (shortcut^[h]) p=z) (cap : odds h p≤A k) : n<p := by
  have tag : 115*2^l*z=3^(odds h p)*(3^(A k-odds h p)*unit n k)+71 := by
    rw [←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le cap,g.origin]
  have step := Entrance.rearrange h p
  rw [reach] at step
  have rate := short_rate g.high.allowed low reach tag
  have above : 2*(2^h*(z+1))≤margin l*2^h*(p+2^(h-odds h p)) := (Nat.mul_le_mul_left 2 step).trans (by
    rw [←Nat.mul_assoc];exact Nat.mul_le_mul_right _ rate)
  rw [Nat.mul_left_comm,Nat.mul_comm (margin l),Nat.mul_assoc (2^h)] at above
  have le := Nat.le_of_mul_le_mul_left above (Nat.two_pow_pos _)
  have lv := g.high.allowed
  have lim := Nat.pow_le_pow_right (by decide : 0<2)
    (by unfold Allowed at lv;omega : h-odds h p≤9)
  obtain ⟨big,bound⟩ := g.big
  rcases lv with rfl|rfl|rfl|rfl|rfl <;> norm_num [margin] at le bound <;> omega

end CollatzMarks.FiveExit
