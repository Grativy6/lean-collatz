import CollatzMarks.ClockGap.Pull

/-! Compare two scales at a prospective meeting. Eliminate the
unknown terminal height before counting the visitor's even moves.
All constants here are integers. -/
namespace CollatzMarks.ClockGap
variable {h e r k p x y s a b : ℕ}

theorem slope (le : h≤r) : 3^h*2^r ≤ 2^h*3^r := by
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [pow_add,pow_add,←Nat.mul_assoc,←Nat.mul_assoc,Nat.mul_comm (3^h)]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) w)

theorem ceiling (le : h≤r+14+k) :
    2^(r+s)*3^h ≤ 292*2^(s+k)*(2^h*3^r) := by
  have ratio := slope le
  have high : 3^(14+k)≤292*2^k*2^(14+k) := by
    rw [pow_add,pow_add]
    calc
      _ ≤ 3^14*4^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
      _ = 3^14*(2^k*2^k) := by rw [←pow_add,←Nat.two_mul,pow_mul];rfl
      _ ≤ 292*2^14*(2^k*2^k) := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (14+k))
  calc
    _ = 2^s*(3^h*2^(r+14+k)) := by rw [pow_add,pow_add 2 (r+14),pow_add];ring
    _ ≤ _ := Nat.mul_le_mul_left _ ratio
    _ = (2^s*2^h*3^r)*3^(14+k) := by rw [Nat.add_assoc r,pow_add 3 r];ring
    _ ≤ _ := Nat.mul_le_mul_left _ high
    _ = _ := by rw [pow_add 2 s];ring

private theorem eliminate (pos : 0<b) (large : 6*b≤a*(x+1))
    (small : 8*p<5*(x+1)) (pay : a*y*(x+1)≤b*(p+y)) :
    4*(a*y)<3*b := by
  have left := Nat.mul_le_mul_right y large
  rw [Nat.mul_assoc a,Nat.mul_comm (x+1),←Nat.mul_assoc a,Nat.mul_assoc 6] at left
  have right := Nat.mul_lt_mul_of_pos_left small pos
  rw [Nat.mul_left_comm b 8,Nat.mul_left_comm b 5] at right
  rw [Nat.mul_add b] at pay
  apply Nat.lt_of_mul_lt_mul_right (a:=x+1)
  rw [Nat.mul_assoc 4,Nat.mul_assoc 3]
  omega

theorem expensive (cap : h≤r+14+k) (length : s+k+11≤r)
    (rise : 2^r≤x+1) (gap : 8*p<5*(x+1))
    (start : 3^r*(x+1)≤2^(r+s)*(y+1))
    (bound : 2^(h+e)*(y+1)≤3^h*(p+2^e)) :
    4*((2^h*3^r)*2^e)<3*(2^(r+s)*3^h) := by
  have high : 6*(2^(r+s)*3^h)≤(2^h*3^r)*(x+1) := by
    calc
      _ ≤ _ := Nat.mul_le_mul_left 6 (ceiling cap)
      _ = (2^h*3^r)*(1752*2^(s+k)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by
        apply le_trans _ ((Nat.pow_le_pow_right (by decide : 0<2) length).trans rise)
        rw [pow_add 2 (s+k),Nat.mul_comm]
        exact Nat.mul_le_mul_left _ (by decide))
  apply eliminate (by positivity) high gap
  calc
    _ = 2^(h+e)*(3^r*(x+1)) := by rw [pow_add];ring
    _ ≤ _ := Nat.mul_le_mul_left _ start
    _ = 2^(r+s)*(2^(h+e)*(y+1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ bound
    _ = _ := by ring

theorem few_even (cap : h≤r+14+k)
    (cheap : 4*((2^h*3^r)*2^e)<3*(2^(r+s)*3^h)) : e≤s+k+7 := by
  have enough := cheap.trans_le (Nat.mul_le_mul_left 3 (ceiling cap))
  by_contra! no
  have lower := Nat.pow_le_pow_right (by decide : 0<2) (show s+k+8≤e by omega)
  apply enough.not_ge
  calc
    _ = 876*((2^h*3^r)*2^(s+k)) := by ring
    _ ≤ 1024*((2^h*3^r)*2^(s+k)) := Nat.mul_le_mul_right _ (by decide)
    _ = 4*((2^h*3^r)*2^(s+k+8)) := by rw [pow_add 2 (s+k)];ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ lower)

end CollatzMarks.ClockGap
