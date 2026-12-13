import CollatzMarks.Halving.Components

/-! The negative orbit can have repeats before it reaches the
second cut. Every odd update which stays above two still grows
by a factor of at least 8/3. -/
namespace CollatzMarks.Spare
open Mirror Reverse
open private small from CollatzMarks.Mirror.Product
open private crude from CollatzMarks.Mirror.Required
variable {a t r i b c w W : ℕ}

theorem uphill (large : 3≤(minusStep^[t]) a) :
    8^(count a t)*a ≤ 3^(count a t)*2^(t-count a t)*(minusStep^[t]) a := by
  induction t generalizing a with
  | zero => simp [count]
  | succ j ih =>
    have low : 3≤a := by
      by_contra! lt
      have := small a (by omega) (j+1)
      omega
    rw [Function.iterate_succ_apply] at large
    have next := ih large
    have cap := count_le (minusStep a) j
    rw [count,Function.iterate_succ_apply]
    by_cases even : a%2=0
    · rw [oddUpdate,if_pos even,zero_add,show j+1-count (minusStep a) j=
        j-count (minusStep a) j+1 by omega,pow_succ]
      have half : a=2*minusStep a := by rw [minusStep,if_pos even];omega
      calc
        _ = 2*(8^(count (minusStep a) j)*minusStep a) := by rw [Nat.mul_left_comm 2,←half]
        _ ≤ _ := Nat.mul_le_mul_left 2 next
        _ = _ := by ring
    rw [oddUpdate,if_neg even,pow_add,pow_add 3,Nat.add_comm 1,Nat.add_sub_add_right]
    have step : 8*a≤3*minusStep a := by rw [minusStep,if_neg even];omega
    calc
      _ = 8^(count (minusStep a) j)*(8*a) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ step
      _ = 3*(8^(count (minusStep a) j)*minusStep a) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 3 next
      _ = _ := by ring

theorem seed_bound (seed : Seed i (i+b) a) : a≤4*2^b := by
  obtain ⟨_,_,hit,ct⟩ := seed
  have bound := crude a (i+(i+b))
  rw [ct,hit,Nat.add_sub_cancel_left,pow_add,mul_assoc,Nat.mul_comm (2^b)] at bound
  exact Nat.le_of_mul_le_mul_left bound (Nat.two_pow_pos _)

theorem fourths (high : 4≤r) : 3*3^r<4^r := by
  induction r,high using Nat.le_induction with
  | base => decide
  | succ r _ ih => rw [pow_succ,pow_succ];omega

theorem thirds (high : 4≤r) : 3*2^r<3^r := by
  induction r,high using Nat.le_induction with
  | base => decide
  | succ r _ ih => rw [pow_succ,pow_succ];omega

def Shadow (r c w W : ℕ) :=
  (minusStep^[2*r+c-1]) w=2*W ∧ count w (2*r+c-1)=r

theorem Shadow.limit (hit : Shadow r c w W) (high : 4≤r) (good : 2≤W) :
    4^r*w≤3^r*2^c*W := by
  have le := uphill (show 3≤(minusStep^[2*r+c-1]) w by rw [hit.1];omega)
  rw [hit.2,hit.1] at le
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos r)
  calc
    _ = 8^r*w := by rw [←mul_assoc,←mul_pow];norm_num
    _ ≤ _ := le
    _ = _ := by
      rw [show 3^r*2^(2*r+c-1-r)*(2*W)=3^r*(2^(2*r+c-1-r)*2)*W by ring,
        ←pow_succ,show 2*r+c-1-r+1=r+c by omega,pow_add];ring

theorem Shadow.small (hit : Shadow r c w W) (high : 4≤r)
    (good : 2≤W) (cap : W≤3*2^b) : w<2^(b+c) := by
  apply Nat.lt_of_mul_lt_mul_left (a:=4^r)
  calc
    _ ≤ _ := hit.limit high good
    _ ≤ _ := Nat.mul_le_mul_left _ cap
    _ = 3*3^r*2^(b+c) := by rw [pow_add];ring
    _ < _ := Nat.mul_lt_mul_of_pos_right (fourths high) (Nat.two_pow_pos _)

theorem short_seed (seed : Seed i (i+b) a) (low : 2^b≤a) : i≤4 := by
  obtain ⟨_,_,hit,ct⟩ := seed
  have big : 3≤(minusStep^[i+(i+b)]) a := by rw [hit];decide
  have rate := uphill big
  rw [hit,ct,Nat.add_sub_cancel_left,pow_add 2 i] at rate
  have cmp : 4^i≤3^i*4 := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (i+b))
    calc
      _ = 8^i*2^b := by rw [pow_add,←Nat.mul_assoc,←mul_pow];norm_num
      _ ≤ _ := Nat.mul_le_mul_left _ low
      _ ≤ _ := rate
      _ = _ := by rw [pow_add 2 i];ring
  by_contra! bad
  have strict {j : ℕ} (hi : 5≤j) : 3^j*4<4^j := by
    induction j,hi using Nat.le_induction with
    | base => decide
    | succ k _ ih => rw [pow_succ,pow_succ];omega
  exact (strict bad).not_ge cmp

end CollatzMarks.Spare
