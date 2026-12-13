import CollatzMarks.LocalFloor.Blocks

/-! Keep the cost of the even shortcut inputs in the offset.
With h odd and e even inputs, scaling the final value plus one
back by 2^(h+e)/3^h leaves a number between p+1 and p+2^e. -/
namespace CollatzMarks.Side
open Thin
open private count_le envelope growth short_meeting from CollatzMarks.Window
open private odds_next from CollatzMarks.Thin
variable {n t r h e j p x : ℕ}

theorem scaled (split : odds t n+e=t) :
    3^odds t n*(n+1) ≤ 2^t*((shortcut^[t]) n+1) ∧
    2^t*((shortcut^[t]) n+1) ≤ 3^odds t n*(n+2^e) := by
  refine ⟨(envelope t n).1,?_⟩
  induction t generalizing e with
  | zero => simp [odds,shortcutProfile];exact Nat.two_pow_pos _
  | succ t ih =>
    rw [odds_next,oddUpdate] at split
    rw [odds_next,oddUpdate,pow_succ 2 t,Function.iterate_succ_apply']
    by_cases even : (shortcut^[t]) n%2=0
    · rw [if_pos even,Nat.add_zero] at split ⊢
      have cap : odds t n≤t := count_le _ _
      obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e≠0)
      have sum : odds t n+v=t := by omega
      have a := ih sum
      have le : 2^t ≤ 3^odds t n*2^v := by
        conv_lhs => rw [←sum,pow_add]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
      rw [Nat.mul_assoc,show 2*(shortcut ((shortcut^[t]) n)+1)=(shortcut^[t]) n+1+1 by
        rw [shortcut,if_pos even];omega,pow_succ]
      rw [Nat.mul_add (2^t),Nat.mul_one]
      exact (Nat.add_le_add a le).trans_eq (by ring)
    rw [if_neg even] at split ⊢
    have a := Nat.mul_le_mul_left 3 (ih (by omega : odds t n+e=t))
    rw [Nat.mul_assoc,show 2*(shortcut ((shortcut^[t]) n)+1)=3*((shortcut^[t]) n+1) by
      rw [shortcut,if_neg even];omega,pow_succ']
    rw [Nat.mul_left_comm (2^t),←Nat.mul_assoc 3 (3^_)] at *
    exact a

theorem slack (n t : ℕ) (cost : odds t n+h≤t) :
    2^t*((shortcut^[t]) n+1) ≤ 3^(t-h)*(n+2^h) := by
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le cost
  have s : odds t n+(h+u)=t := by omega
  have mul : n+2^(h+u)≤3^u*(n+2^h) := by
    rw [Nat.add_comm h,pow_add,Nat.mul_add]
    exact Nat.add_le_add (Nat.le_mul_of_pos_left _ (by positivity))
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _))
  apply (scaled s).2.trans
  rw [show t-h=odds t n+u by omega,pow_add 3,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ mul

theorem straight (full : odds t n=t) :
    2^t*((shortcut^[t]) n+1)=3^t*(n+1) := by
  have h := scaled (e:=0) (n:=n) (t:=t) (by omega)
  rw [full,pow_zero] at h
  exact h.2.antisymm h.1

end CollatzMarks.Side
