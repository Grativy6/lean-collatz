import CollatzMarks.ClockGap.Reverse

/-! Read a halving block of the original path backwards on the
visitor's shortcut clock. This produces a positive offset c at
the start of the visitor's suffix. Offset one gets its own case. -/
namespace CollatzMarks.ClockGap
open Thin
variable {x s t u v c r : ℕ}

theorem below (s x : ℕ) :
    3^odds s x*(x+1)≤2^s*(shortcut^[s]) x+2^odds s x := by
  induction s generalizing x with
  | zero => simp [odds,shortcutProfile]
  | succ s ih =>
    have h := Nat.mul_le_mul_left 2 (ih (shortcut x))
    let a := odds s (shortcut x)
    rw [Nat.mul_add 2 (2^s*_),←Nat.mul_assoc 2 (2^s),←pow_succ',Nat.mul_left_comm 2 (3^_)] at h
    rw [Function.iterate_succ_apply,show odds (s+1) x=a+oddUpdate x by rfl]
    by_cases even : x%2=0
    · have e : 2*(shortcut x+1)=x+2 := by simp [shortcut,even];omega
      rw [e,Nat.mul_add (3^_)] at h
      rw [oddUpdate,if_pos even,Nat.add_zero,Nat.mul_succ]
      have le := Nat.pow_le_pow_left (by decide : 2≤3) a
      unfold a at *;omega
    have e : 2*(shortcut x+1)=3*(x+1) := by simp [shortcut,even];omega
    rw [e,←Nat.mul_assoc (3^_)] at h
    rw [oddUpdate,if_neg even,pow_succ,pow_succ' 2 a]
    exact h

theorem offset (pos : 0<s) (hit : (shortcut^[s]) x=v)
    (split : odds s x+u=s) (dv : 3^odds s x∣2^s*v+1) :
    ∃ c, 0<c ∧ c<2^u ∧ 3^odds s x*(x+c)=2^s*v+1 := by
  have lo := below s x
  have hi := (Side.scaled split).2
  rw [hit,Nat.mul_succ] at lo
  rw [hit,Nat.mul_succ] at hi
  obtain ⟨w,wit⟩ := dv
  have le := Nat.pow_le_pow_left (by decide : 2≤3) (odds s x)
  have one := Nat.pow_lt_pow_right (by decide : 1<2) pos
  rw [pow_zero] at one
  have low : x<w := Nat.lt_of_mul_lt_mul_left (by omega : 3^odds s x*x < 3^odds s x*w)
  have high : w<x+2^u :=
    Nat.lt_of_mul_lt_mul_left (by omega : 3^odds s x*w<3^odds s x*(x+2^u))
  exact ⟨w-x,by omega,by omega,by rw [Nat.add_sub_of_le low.le,wit]⟩

theorem only_one (pos : 0<s) (hit : (shortcut^[s]) x=v)
    (eq : 3^odds s x*(x+1)=2^s*v+1) : odds s x≤1 := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  simp only [Nat.succ_eq_add_one] at eq hit ⊢
  have even : x%2=0 := by
    have dvd : 2∣2^(l+1)*v := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
    by_contra no
    have a : 2∣3^odds (l+1) x*(x+1) := dvd_mul_of_dvd_right (by omega : 2∣x+1) _
    omega
  have fee : odds (l+1) x=odds l (shortcut x) := by
    change odds l (shortcut x)+oddUpdate x=_
    rw [oddUpdate,if_pos even,Nat.add_zero]
  rw [fee] at eq ⊢
  rw [Function.iterate_succ_apply] at hit
  have b := Nat.mul_le_mul_left 2 (below l (shortcut x))
  have step : 2*(shortcut x+1)=x+2 := by simp [shortcut,even];omega
  rw [hit,Nat.mul_left_comm,step,Nat.mul_add 2 (2^l*v),←Nat.mul_assoc,
      ←pow_succ' 2 l,show x+2=x+1+1 by omega,Nat.mul_succ] at b
  by_contra! above
  have strict (j : ℕ) (large : 2≤j) : 2*2^j<3^j := by
    induction j,large using Nat.le_induction with
    | base => decide
    | succ j _ ih => rw [pow_succ,pow_succ];omega
  have := strict _ above
  omega

end CollatzMarks.ClockGap
