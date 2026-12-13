import CollatzMarks.First158.Balance
import CollatzMarks.First158.Limit

/-! The block of eighty inputs is allowed four times the squared
price of a trivial contribution. Use the strict cost of a final
odd inverse to recover the missing factor on long prefixes. -/
namespace CollatzMarks.First158
open Thin ClockGap
variable {h e v a t x j k : ℕ}

theorem cost80 (unit : x%3≠0) (le : t≤80)
    (dv : 3^(odds t x+1)∣2^80*((shortcut^[t]) x)+1) :
    Covers x t 80 1 (4^81) :=
  guard (d:=80) (c:=1) (b:=4^81) (t:=t) (x:=x) limit unit le dv

private theorem factor {b : ℕ} (big : 78≤b) : 2^8*8^b≤9^b := by
  induction b,big using Nat.le_induction with
  | base => decide +kernel
  | succ i _ prev =>
    rw [pow_succ 8 i,pow_succ 9 i,←Nat.mul_assoc]
    exact Nat.mul_le_mul prev (by decide)

theorem too_few (low : h≤80)
    (cheap : 4*((2^h*3^158)*2^e)<3*(2^(158+80)*3^h)) : 2*e+6<h := by
  let u := 158-h
  have diff : 158=h+u := by unfold u;omega
  have ineq : 2^e*3^u<2^(u+80) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^h*3^h)
    have strict : 2^h*3^158*2^e < 2^(158+80)*3^h := by omega
    rw [diff] at strict
    calc
      _ = 2^h*3^(h+u)*2^e := by rw [pow_add];ring
      _ < _ := strict
      _ = _ := by rw [Nat.add_assoc,pow_add 2 h];ring
  have high := Nat.pow_lt_pow_left ineq (by decide : 2≠0)
  rw [mul_pow,pow_right_comm 3,←pow_mul,←pow_mul 2 (u+80)] at high
  have lt := (Nat.mul_le_mul_left (2^(e*2)) (factor (by unfold u;omega : 78≤u))).trans_lt high
  rw [show (8:ℕ)=2^3 by decide,←pow_mul,←pow_add,←pow_add] at lt
  rw [show (2:ℕ)^3=8 by decide] at lt
  have := ordered lt.le
  have ne : e*2+(8+3*u)≠(u+80)*2 := by intro same;rw [same] at lt;omega
  unfold u at *;omega

set_option exponentiation.threshold 600 in
theorem range80 (pos : 5≤a) (dur : v+80≤h+e)
    (amount : 2^(3*h)*price a≤2^(2*v+162)) :
    h+2≤2*e ∧ (h=158 → e≤87 → 157≤v ∧ v≤165 ∧ a≤512) := by
  have lo : 2^4≤price a := (Nat.mul_le_mul (by omega : 4≤a) (by omega : 4≤a)).trans (at_least a)
  have under := (Nat.mul_le_mul_left (2^(3*h)) lo).trans amount
  rw [←pow_add] at under
  have := ordered under
  refine ⟨by omega,?_⟩
  rintro rfl low
  have le : v≤165 := by omega
  refine ⟨by omega,le,?_⟩
  have less := amount.trans
    (Nat.pow_le_pow_right (by decide) (show 2*v+162≤3*158+18 by omega))
  rw [pow_add 2 (3*158)] at less
  have tiny := (at_least a).trans (Nat.le_of_mul_le_mul_left less (by positivity))
  by_contra! no
  have := Nat.mul_le_mul (show 513≤a by omega) (show 513≤a by omega)
  omega

end CollatzMarks.First158
