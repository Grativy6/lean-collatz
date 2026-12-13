import CollatzMarks.ClockGap.Square

/-! Suppose the shifted endpoint contains one more factor of three
than the requested odd count. Walk backwards until that many odd
inputs have been read. Every intermediate positive offset remains
a unit, including the last one. The visitor retains its own clock. -/
namespace CollatzMarks.ClockGap
open Thin
open private count_le from CollatzMarks.Window
open private odds_next from CollatzMarks.Thin
variable {p c k t : ℕ}

theorem reverse_budget (unit : p%3≠0) (live : 2≤c)
    (div : 3^(k+1)∣(shortcut^[t]) p+c) (pos : 0<k) (le : k≤odds t p) :
    25*2^k ≤ 2^(2*(t-odds t p))*price c := by
  induction t generalizing c k with
  | zero => change k≤0 at le;omega
  | succ t ih =>
    let x := (shortcut^[t]) p
    have ok : x%3≠0 := SievePath.prime unit t
    rw [Function.iterate_succ_apply'] at div
    change 3^(k+1)∣shortcut x+c at div
    rw [odds_next] at le ⊢
    by_cases even : x%2=0
    · have twice : 2*shortcut x=x := by unfold shortcut;rw [if_pos even];omega
      have lower : 3^(k+1)∣x+2*c := by rw [←twice,←Nat.mul_add];exact dvd_mul_of_dvd_right div _
      have e : oddUpdate x=0 := by rw [oddUpdate,if_pos even]
      change k≤odds t p+oddUpdate x at le
      rw [e,Nat.add_zero] at le
      have prev := ih (by omega : 2≤2*c) lower pos le
      change 25*2^k≤2^(2*(t+1-(odds t p+oddUpdate x)))*price c
      rw [e,Nat.add_zero (odds t p)]
      have high : odds t p≤t := count_le ..
      rw [show 2*(t+1-odds t p)=2*(t-odds t p)+2 by omega,pow_add,Nat.mul_assoc]
      exact prev.trans (Nat.mul_le_mul_left _ (halve c))
    obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    have e : oddUpdate x=1 := by rw [oddUpdate,if_neg even]
    have step : 2*shortcut x=3*x+1 := by rw [shortcut,if_neg even];omega
    let b := (2*c+1)/3
    have tri : 3∣shortcut x+c := (pow_dvd_pow 3 (show 1≤v+1+1 by omega)).trans div
    have hb : 3*b=2*c+1 := by unfold b;omega
    have lower : 3^(v+1)∣x+b := by
      have r : 3^(v+1+1)∣2*(shortcut x+c) := dvd_mul_of_dvd_right div _
      rw [Nat.mul_add,step,show 3*x+1+2*c=3*(x+b) by omega,pow_succ'] at r
      exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3) r
    have tri' : 3∣x+b := (pow_dvd_pow 3 (show 1≤v+1 by omega)).trans lower
    obtain ⟨size,pay⟩ := double_price live (by omega : b%3≠0) hb
    change v+1≤odds t p+oddUpdate x at le
    change 25*2^(v+1)≤2^(2*(t+1-(odds t p+oddUpdate x)))*price c
    rw [e,Nat.add_sub_add_right,pow_succ' 2 v,Nat.mul_left_comm 25]
    have prior : 25*2^v≤2^(2*(t-odds t p))*price b := by
      by_cases pv : 0<v
      · rw [e] at le;exact ih (by omega) lower pv (by omega)
      rw [show v=0 by omega,pow_zero,Nat.mul_one]
      have high : 25≤b*b := Nat.mul_le_mul size size
      exact (high.trans (at_least _)).trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
    apply (Nat.mul_le_mul_left 2 prior).trans
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ pay

end CollatzMarks.ClockGap
