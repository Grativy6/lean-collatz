import CollatzMarks.Second.Slack

/-! When the odd count fixes all but one shortcut, the position
of that halving determines the affine correction term. -/
namespace CollatzMarks.Second
open Thin
open private count_le from CollatzMarks.Window
variable {p t e : ℕ}

theorem all_odd (fee : odds e p=e) :
    2^e*((shortcut^[e]) p+1)=3^e*(p+1) := by
  induction e generalizing p with
  | zero => simp
  | succ e ih =>
    change odds e (shortcut p)+oddUpdate p=e+1 at fee
    have room : odds e (shortcut p)≤e := count_le ..
    have odd : p%2≠0 := by unfold oddUpdate at fee;split at fee <;> omega
    rw [oddUpdate,if_neg odd] at fee
    have first : 2*(shortcut p+1)=3*(p+1) := by rw [shortcut,if_neg odd];omega
    rw [Function.iterate_succ_apply,pow_succ',Nat.mul_assoc,ih (Nat.add_right_cancel fee),
      Nat.mul_left_comm,first,←Nat.mul_assoc,pow_succ 3]

theorem one_even (fee : odds (e+1) p=e) :
    ∃ i ≤ e, 2^(e+1)*((shortcut^[e+1]) p+1)=3^e*(p+1)+2^i*3^(e-i) := by
  induction e generalizing p with
  | zero =>
    change 0+oddUpdate p=0 at fee
    have even : p%2=0 := by unfold oddUpdate at fee;split at fee <;> omega
    exact ⟨0,le_rfl,by simp [shortcut,even];omega⟩
  | succ e ih =>
    change odds (e+1) (shortcut p)+oddUpdate p=e+1 at fee
    by_cases even : p%2=0
    · rw [oddUpdate,if_pos even,Nat.add_zero] at fee
      refine ⟨0,by omega,?_⟩
      have first : 2*(shortcut p+1)=p+2 := by rw [shortcut,if_pos even];omega
      rw [Function.iterate_succ_apply,pow_succ' 2 (e+1),Nat.mul_assoc,all_odd fee,
        Nat.mul_left_comm,first,Nat.sub_zero,pow_zero]
      ring
    rw [oddUpdate,if_neg even] at fee
    obtain ⟨i,le,h⟩ := ih (Nat.add_right_cancel fee)
    refine ⟨i+1,by omega,?_⟩
    have first : 2*(shortcut p+1)=3*(p+1) := by rw [shortcut,if_neg even];omega
    rw [Function.iterate_succ_apply,pow_succ' 2 (e+1),Nat.mul_assoc,h,Nat.mul_add,
      Nat.mul_left_comm 2 (3^e),first,Nat.add_sub_add_right]
    ring

def offset (e t i : ℕ) := if t=e then 0 else 2^i*3^(e-i)

theorem address (fee : odds t p=e) (length : t=e ∨ t=e+1) :
    ∃ i ≤ e, 2^t*((shortcut^[t]) p+1)=3^e*(p+1)+offset e t i := by
  rcases length with h|h
  · subst t;exact ⟨0,by omega,by rw [all_odd fee];simp [offset]⟩
  subst t
  obtain ⟨i,le,eq⟩ := one_even fee
  exact ⟨i,le,by simpa [offset] using eq⟩

end CollatzMarks.Second
