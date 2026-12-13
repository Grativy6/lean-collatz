import CollatzMarks.FiveExit.Scene

/-! Below the chosen cut, the last trits directly
bound the growth of any incoming word. -/
namespace CollatzMarks.FiveExit
open Beyond Thin
variable {t : Cut} {n p h k x z : ℕ}

theorem Scene.early (g : Scene n k x z t) (low : h<t.width)
    (reach : (shortcut^[h]) p=z) (cap : odds h p≤t.bill k) : n<p := by
  have tag : 115*2^t.width*z=3^(odds h p)*(3^(t.bill k-odds h p)*unit n k)+t.offset := by
    rw [←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le cap,g.origin]
  have step := Entrance.rearrange h p
  rw [reach] at step
  rw [←reach] at tag
  have rate := short_rate g.cert.1 low tag
  have above : 2*(2^h*(z+1))≤t.margin*2^h*(p+2^(h-odds h p)) := (Nat.mul_le_mul_left 2 step).trans (by
    rw [←Nat.mul_assoc];exact Nat.mul_le_mul_right _ rate)
  rw [Nat.mul_left_comm,Nat.mul_comm (t.margin),Nat.mul_assoc (2^h)] at above
  have le := Nat.le_of_mul_le_mul_left above (Nat.two_pow_pos _)
  obtain ⟨big,bound⟩ := g.big
  by_contra! lt
  have lim := Nat.pow_le_pow_right (by decide : 0<2) (by omega : h-odds h p≤t.width)
  have m := Nat.mul_le_mul_left t.margin (Nat.add_le_add lt lim)
  rw [Nat.mul_add t.margin n] at m
  rw [Nat.mul_assoc] at big
  rw [Nat.add_mul,Nat.mul_assoc] at bound
  omega

end CollatzMarks.FiveExit
