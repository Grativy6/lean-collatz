import CollatzMarks.Allowance.Low
import CollatzMarks.First158.Scales

/-! A long mirror does not need a bigger search table. Its
intercept grows at least as fast as the error bound. -/
namespace CollatzMarks.Allowance
open Thin ClockGap First158
open private count_le from CollatzMarks.Window
variable {t p v i a q d j c x y s : ℕ}

set_option exponentiation.threshold 600 in
theorem radius (large : 163 ≤ v)
    (amount : 2^(3*158)*price a ≤ 2^(2*v+162)) :
    a ≤ 128*2^(v-163) := by
  have sq : 2^(3*158)*(a*a) ≤ 2^(3*158)*((128*2^(v-163))*(128*2^(v-163))) := by
    refine (Nat.mul_le_mul_left _ (at_least a)).trans (amount.trans_eq ?_)
    rw [show (128:ℕ) = 2^7 by decide, ←pow_add, ←pow_add, ←pow_add]
    exact congrArg (fun n : ℕ => 2^n) (show 2*v+162 = 3*158 + (7+(v-163)+(7+(v-163))) by omega)
  by_contra! bad
  exact (Nat.mul_lt_mul_of_lt_of_lt bad bad).not_ge
    (Nat.le_of_mul_le_mul_left sq (by positivity))

theorem high (cheap : p < 13181+128*q) (mark : p%12 = 5) (div : 3^(d+1) ∣ q)
    (many : 15 ≤ odds i p) (cap : odds i p ≤ 8+d)
    (pos : 5 ≤ a) (small : a ≤ 128*2^(v-163))
    (eq : (shortcut^[i]) p+a = 2^(v-163)*(675807+6561*q)) : False := by
  let g := 2^(v-163)
  have ge : 1 ≤ g := Nat.two_pow_pos _
  change a ≤ 128*g at small
  have bound : 675679 ≤ g*675807-a := by omega
  have upper : 6561*(g*675807-a+1) ≤ (g*6561)*675807 := by omega
  have hit : (shortcut^[i]) p = g*6561*q+(g*675807-a) := by
    change (shortcut^[i]) p+a = g*(_+_) at eq
    rw [Nat.mul_add,←Nat.mul_assoc] at eq
    omega
  have paid : 3^(odds i p+1) ∣ g*6561*q := by
    rw [Nat.mul_assoc]
    exact dvd_mul_of_dvd_right (pay (h:=8) div cap) g
  exact bound.not_gt (project cheap mark ((by decide : 2 ≤ 15).trans
    (many.trans (count_le ..))) hit paid upper).1

theorem scale (key : 3^(158-j)*(p+a) = 2^v*(x+c))
    (h : 3^j*(x+c)=2^s*y+1)
    (bal : 2^158*(2^s*y+1)=3^158*(t+1)) (hi : 158 ≤ v) (cap : j ≤ 158) :
    p+a=2^(v-158)*(t+1) := by
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3^158)
  calc
    _ = 3^j*(3^(158-j)*(p+a)) := by rw [←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le cap]
    _ = 2^v*(2^s*y+1) := by rw [key,Nat.mul_left_comm,h]
    _ = 2^(v-158)*(2^158*(2^s*y+1)) := by
      rw [←Nat.mul_assoc,←pow_add,Nat.sub_add_cancel hi]
    _ = _ := by rw [bal,Nat.mul_left_comm]

theorem short (cheap : p < 13181+128*q) (mark : p%12 = 5) (div : 3^(d+1) ∣ q)
    (param : 32*(t+1)=675807+6561*q) (many : 15 ≤ odds i p) (cap : odds i p ≤ 8+d)
    (pos : 5 ≤ a) (amount : 2^(3*158)*price a ≤ 2^(2*v+162))
    (eq : (shortcut^[i]) p+a = 2^(v-158)*(t+1)) : v ≤ 162 := by
  by_contra! large
  apply high cheap mark div many cap pos (radius large amount)
  rw [eq,←param,←Nat.mul_assoc,show (32:ℕ)=2^5 by decide,←pow_add,
      show v-163+5=v-158 by omega]

end CollatzMarks.Allowance
