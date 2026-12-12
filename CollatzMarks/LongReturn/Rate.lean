import CollatzMarks.LongReturn.Cover

/-! The uniform halving inequality lets us avoid separate cases for
large numbers of blocks. The margin at r=3 uses 80(w+1) < 513n. -/
namespace CollatzMarks.LongReturn

def halves (r : ℕ) := (5*r+83)/2
def prefixLen (r : ℕ) := 13*r/5+37
def bills (r : ℕ) :=
  513*2^(halves r+prefixLen r) < 5*3^(17+prefixLen r)*2^r

private theorem step (r : ℕ) (good : bills r) : bills (r+10) := by
  have t : halves (r+10)=halves r+25 := by unfold halves;omega
  have h : prefixLen (r+10)=prefixLen r+26 := by unfold prefixLen;omega
  unfold bills at *
  rw [t,h,show halves r+25+(prefixLen r+26)=halves r+prefixLen r+51 by omega,
      show 17+(prefixLen r+26)=17+prefixLen r+26 by omega,
      pow_add 2 (halves r+prefixLen r),pow_add 3 (17+prefixLen r),pow_add 2 r]
  calc
    _ = (513*2^(halves r+prefixLen r))*2^51 := by ring
    _ < (5*3^(17+prefixLen r)*2^r)*(3^26*2^10) :=
      Nat.mul_lt_mul_of_lt_of_le good (by decide) (by decide)
    _ = _ := by ring

theorem pays (r : ℕ) (pos : 0<r) : bills r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases base : r≤10
    · interval_cases r <;> unfold bills <;> decide +kernel
    have h := step (r-10) (ih _ (by omega) (by omega))
    rwa [Nat.sub_add_cancel (by omega : 10≤r)] at h

theorem budgets {r a : ℕ} (pos : 0<r) (paid : 2*a≤5*(r+16)+3) :
    513*2^(a+prefixLen r) < 5*3^(17+prefixLen r)*2^r ∧
    (r+16)+prefixLen r+1 = 18*r/5+54 ∧
    (r+16)+a+2*prefixLen r+4 ≤ 10*r+133 := by
  refine ⟨lt_of_le_of_lt (Nat.mul_le_mul_left 513
    (Nat.pow_le_pow_right (by decide : 0<2) (Nat.add_le_add_right
      (by unfold halves;omega : a≤halves r) _))) (pays r pos),?_,?_⟩
  · unfold prefixLen;omega
  by_cases few : r≤5
  · interval_cases r <;> norm_num [prefixLen] <;> omega
  unfold prefixLen;omega

end CollatzMarks.LongReturn
