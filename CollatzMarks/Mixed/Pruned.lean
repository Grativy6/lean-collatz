import CollatzMarks.Mixed.Clipped

/-! The optional TurnLens reader's two early exits also reduce
kernel work in larger ternary examples. -/
namespace CollatzMarks.Entrance.Pruned
open IntervalMap

/-- An extra doubling cannot escape a multiple of three, and d
remaining odd moves can improve the cost ratio by at most (3/2)^d. -/
def search (z d cost gain : Nat) : Nat → Bool
  | 0 => decide (cost < gain)
  | h+1 => decide (cost < gain) ||
    (z%3 != 0 && cost*2^d < gain*3^d && d != 0 &&
      ((z%3 == 2 && search ((2*z-1)/3) (d-1) (2*cost) (3*gain) h) ||
      search (2*z) d (2*cost) gain h))

private theorem blocked (z d cost gain h : ℕ) (high : gain*3^d ≤ cost*2^d) :
    smaller z d cost gain h=false := by
  have le : gain≤cost := Nat.le_of_mul_le_mul_right
    ((Nat.mul_le_mul_left gain (Nat.pow_le_pow_left (by decide : 2≤3) d)).trans high)
    (Nat.two_pow_pos _)
  induction h generalizing z d cost gain with
  | zero => simp [smaller,le.not_gt]
  | succ h ih =>
    cases d with
    | zero => simp [smaller,le.not_gt]
    | succ m =>
      have back : 3*gain*3^m ≤ 2*cost*2^m := by
        rw [pow_succ,pow_succ 2] at high
        simpa only [mul_comm,mul_left_comm,mul_assoc] using high
      have slope : 3*gain ≤ 2*cost := Nat.le_of_mul_le_mul_right
        ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 2≤3) m)).trans back)
        (Nat.two_pow_pos _)
      have more : gain*3^(m+1) ≤ 2*cost*2^(m+1) := high.trans (Nat.mul_le_mul_right _ (by omega))
      rw [smaller,Nat.add_sub_cancel,ih _ _ _ _ back slope,ih _ _ _ _ more (by omega)]
      simp [le.not_gt]

private theorem trapped (z d cost gain h : ℕ) (bad : z%3=0) (le : gain≤cost) :
    smaller z d cost gain h=false := by
  induction h generalizing z cost with
  | zero => simp [smaller,le.not_gt]
  | succ h ih =>
    have no := ih (2*z) (2*cost) (by omega) (by omega)
    simp [smaller,le.not_gt,bad,no]

theorem agree (z d cost gain h : ℕ) :
    search z d cost gain h=smaller z d cost gain h := by
  induction h generalizing z d cost gain with
  | zero => rfl
  | succ h ih =>
    by_cases win : cost<gain
    · simp [search,smaller,win]
    by_cases stop : z%3=0
    · rw [trapped _ _ _ _ _ stop (le_of_not_gt win)]
      simp [search,win,stop]
    by_cases late : cost*2^d < gain*3^d
    · simp [search,smaller,ih,late,show (z%3 != 0)=true by simpa using stop]
    rw [blocked _ _ _ _ _ (le_of_not_gt late)]
    simp [search,win,late]


def check (m d c k : ℕ) :=
  search (column m d c k) (m+d) (3^m*c) (2^m) (2*(m+d))

theorem check_eq (m d c k : ℕ) : check m d c k=test m d c k := agree ..

end CollatzMarks.Entrance.Pruned
