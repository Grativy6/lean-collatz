import CollatzMarks.Allowance.Trace
import CollatzMarks.Side.Projection

/-! Subtract the variable part of an entrance, keeping the
remaining path and its exact odd count. The final factor of three
makes the projected start a checkpoint again. -/
namespace CollatzMarks.Allowance
open Thin
open private profile_end profile_shift envelope from CollatzMarks.Window
variable {a b L i w p q : ℕ}

theorem small (bill : 3^odds i a*w = L*q)
    (cheap : 2^i*w+a < 13181+128*q) (rem : a%12 = 5)
    (upper : 6561*((shortcut^[i]) a+1) ≤ L*675807) : a ≤ 13181 := by
  by_contra! large
  have gap : 2^i*w < 128*q := by omega
  have h := Nat.mul_lt_mul_of_pos_left gap (by positivity : 0 < 3^odds i a)
  rw [Nat.mul_left_comm _ (2^i), bill, ←Nat.mul_assoc _ _ q, ←Nat.mul_assoc _ 128 q] at h
  have strict := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_mul_lt_mul_right h) (by decide : 0 < 675807)
  have low : 3^odds i a*(a+1) ≤ 2^i*((shortcut^[i]) a+1) := (envelope _ _).1
  have weak : 3^odds i a*(6561*(a+1)) < 3^odds i a*(128*675807) := calc
    _ = 6561*(3^odds i a*(a+1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ low
    _ = 2^i*(6561*((shortcut^[i]) a+1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ upper
    _ = 2^i*L*675807 := by ring
    _ < _ := strict
    _ = _ := by ring
  have := Nat.lt_of_mul_lt_mul_left weak
  omega

theorem project (cheap : p < 13181+128*q) (mark : p%12 = 5) (long : 2 ≤ i)
    (hit : (shortcut^[i]) p = L*q+b)
    (div : 3^(odds i p+1) ∣ L*q) (upper : 6561*(b+1) ≤ L*675807) :
    b < 675679 ∧ b ≠ 225259 ∧ b ≠ 225260 ∧ (b = 75086 → odds i p = 12) := by
  have eq : 3^0*(L*q+b) = (shortcutProfile i p).2 := by rw [profile_end,pow_zero,one_mul,hit]
  have dv : 3^(shortcutProfile i p).1 ∣ 3^0*L*q := by
    rw [pow_zero,one_mul]
    exact (pow_dvd_pow 3 (Nat.le_succ _)).trans div
  obtain ⟨a,w,path,bill,h1,h2⟩ := AfterTurn.reduce dv eq.le
    (show (shortcutProfile i p).2+1 ≤ 3^0*(L*q+b+1) by rw [←eq,pow_zero,one_mul,one_mul])
  rw [pow_zero,one_mul] at bill h1 h2
  rw [profile_end] at h1 h2
  have clock : odds i p = odds i a := by rw [path,odds,profile_shift]; rfl
  have split : (shortcut^[i]) a = b := by omega
  change 3^odds i a*w = L*q at bill
  rw [clock, ←bill, pow_succ] at div
  have tri := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 3^odds i a) div
  have dv12 : 12 ∣ 2^i*w := Nat.mul_dvd_mul (pow_dvd_pow 2 long) tri
  rw [path] at cheap mark
  have rem : a%12 = 5 := by omega
  rw [←split] at upper
  have answer := trace (small bill cheap rem upper) rem i
  rw [split] at answer
  refine ⟨answer.1,answer.2.1,answer.2.2.1,?_⟩
  intro same
  obtain ⟨ha,hi⟩ := answer.2.2.2 same
  rw [clock,ha,hi]
  decide +kernel

end CollatzMarks.Allowance
