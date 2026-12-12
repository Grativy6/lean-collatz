import CollatzMarks.ReverseTwins
import Mathlib.Tactic.IntervalCases

/-! An endpoint very close to minus one in base three needs more than the
usual height estimate. Every shorter route has to pay five extra halvings. -/

namespace CollatzMarks.Reverse

private theorem starts_with_extra {x y : ℕ} {w : List ℕ}
    (h : History 3 x w y) (hf : x%12=5) (pos : w≠[]) : w.length+1 ≤ w.sum := by
  cases h with
  | nil => contradiction
  | @cons a m b k u ho hk cut tail =>
    have h2 := leading_two (History.cons ho hk cut tail) hf
    have le := List.length_le_sum_of_one_le _ tail.cuts_positive
    rw [List.sum_cons,List.length_cons]
    omega

private theorem end_unit {x y : ℕ} {w : List ℕ}
    (h : History 3 x w y) (hf : x%12=5) : ¬3 ∣ y := by
  intro hy
  induction w using List.reverseRecOn generalizing y with
  | nil => cases h; omega
  | append_singleton u k _ =>
    obtain ⟨z,_,last⟩ := history_append_iff.mp h
    have hcut : 3*z+1=2^k*y := by cases last with | cons _ _ e t => cases t; exact e
    have : 3 ∣ 3*z+1 := by
      rw [hcut]
      exact hy.trans (dvd_mul_left _ _)
    omega

/-- A shorter path to a highly divisible shifted endpoint loses at least
five extra halvings over the baseline of one per odd update. -/
theorem five_extra {p y : ℕ} {w : List ℕ}
    (h : History 3 p w y) (hf : p%12=5) (pos : w ≠ [])
    (charge : 3^(w.length+1) ∣ y+1) : w.length+5 ≤ w.sum := by
  induction w using List.reverseRecOn generalizing y with
  | nil => contradiction
  | append_singleton u k ih =>
    obtain ⟨x,prev,last⟩ := history_append_iff.mp h
    have cut : 3*x+1=2^k*y := by cases last with | cons _ _ e t => cases t; exact e
    have hk := last.cuts_positive k (by simp)
    have unit := end_unit prev hf
    have le := List.length_le_sum_of_one_le _ prev.cuts_positive
    simp only [List.sum_append,List.length_append,List.length_cons,List.length_nil,
      List.sum_cons,List.sum_nil,Nat.add_zero] at charge ⊢
    have mod9 : 9 ∣ y+1 := (pow_dvd_pow 3 (show 2 ≤ u.length+1+1 by omega)).trans charge
    by_cases hk6 : 6 ≤ k
    · omega
    have possibilities : k=1 ∨ k=5 := by
      interval_cases k <;> norm_num at cut ⊢ <;> omega
    have un : u ≠ [] := by
      intro ez
      subst u
      cases prev
      have hyo := h.end_odd
      rcases possibilities with rfl | rfl <;> norm_num at cut <;> omega
    rcases possibilities with h1|h5
    · rw [h1,pow_one] at cut
      have ch : 3^(u.length+1) ∣ x+1 := by
        obtain ⟨v,hv⟩ := charge
        refine ⟨2*v,?_⟩
        rw [pow_succ 3 (u.length+1), Nat.mul_right_comm] at hv
        rw [Nat.mul_left_comm]
        omega
      have := ih prev un ch
      omega
    · have := starts_with_extra prev hf un
      omega

/-- Growth with the constant terms kept. -/
private theorem extra_height {p y : ℕ} {w : List ℕ} (h : History 3 p w y) :
    2^w.length*(2^w.sum*(y+1)) ≤ 3^w.length*(2^w.length*p+2^w.sum) := by
  induction h with
  | nil => simp
  | @cons x m z k w _ hk cut tail ih =>
    have hle := List.length_le_sum_of_one_le _ tail.cuts_positive
    have hpow : 2 * 2^w.length ≤ 2^k*2^w.sum := by
      rw [← pow_add,← pow_succ']
      exact Nat.pow_le_pow_right (by decide) (by omega)
    rw [List.sum_cons,List.length_cons,pow_add,pow_succ,pow_succ]
    calc
      _ = (2*2^k)*(2^w.length*(2^w.sum*(z+1))) := by ring
      _ ≤ (2*2^k)*(3^w.length*(2^w.length*m+2^w.sum)) := Nat.mul_le_mul_left _ ih
      _ = 3^w.length*(2*2^w.length*(2^k*m)+2*(2^k*2^w.sum)) := by ring
      _ = 3^w.length*(2*2^w.length*(3*x+1)+2*(2^k*2^w.sum)) := by rw [cut]
      _ ≤ 3^w.length*(3*(2^w.length*2*x+2^k*2^w.sum)) :=
        Nat.mul_le_mul_left _ (by
          rw [show 2*2^w.length*(3*x+1)+2*(2^k*2^w.sum) =
            3*(2^w.length*2*x)+2*(2^k*2^w.sum)+2*2^w.length by ring,
            Nat.mul_add 3]
          omega)
      _ = _ := by ring

theorem height_with_five {p y : ℕ} {w : List ℕ} (h : History 3 p w y)
    (ex : w.length+5 ≤ w.sum) :
    2^w.length*(32*(y+1)) ≤ 3^w.length*(p+32) := by
  have hpow : 32*2^w.length ≤ 2^w.sum := by
    rw [mul_comm]
    simpa only [pow_add, Nat.reducePow] using
      (Nat.pow_le_pow_right (by decide : 0<2) ex)
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos w.sum)
  calc
    _ = 32*(2^w.length*(2^w.sum*(y+1))) := by ring
    _ ≤ 32*(3^w.length*(2^w.length*p+2^w.sum)) := Nat.mul_le_mul_left _ (extra_height h)
    _ = 3^w.length*(32*2^w.length*p+2^w.sum*32) := by ring
    _ ≤ 3^w.length*(2^w.sum*p+2^w.sum*32) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right p hpow) _)
    _ = _ := by ring

/-- A large shifted endpoint rules out every cheaper arrival by a smaller
checkpoint, no matter how many even updates the companion uses. -/
theorem charged_lower {n p y L j : ℕ} (hn : 125 ≤ n) (hp : p<n) (hf : p%12=5)
    (hy : y%2=1) (big : n<y) (visit : (collatzStep^[j]) p=y)
    (charge : 3^(L+10) ∣ y+1) (high : 3^(L+1)*(n+1) < 2^(L+1)*(y+1)) :
    L+10 ≤ oddMoves p j := by
  obtain ⟨w,h,len,_⟩ := history_of_visit (by omega) hy visit
  by_contra! bad
  have few : w.length ≤ L+9 := by omega
  have pos : w≠[] := by intro e; subst w; cases h; omega
  have ex := five_extra h hf pos
    ((pow_dvd_pow 3 (show w.length+1≤L+10 by omega)).trans charge)
  have bound := height_with_five h ex
  have atMax : 2^(L+9)*(32*(y+1)) ≤ 3^(L+9)*(p+32) := by
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le few
    rw [hd, pow_add, pow_add, Nat.mul_right_comm, Nat.mul_right_comm (3^w.length)]
    exact Nat.mul_le_mul bound (Nat.pow_le_pow_left (by decide) d)
  have too : 3^(L+1)*(8192*(n+1)) < 3^(L+1)*(6561*(p+32)) := calc
    _ = 8192*(3^(L+1)*(n+1)) := by ring
    _ < 8192*(2^(L+1)*(y+1)) := Nat.mul_lt_mul_of_pos_left high (by decide)
    _ = 2^(L+9)*(32*(y+1)) := by rw [show L+9=L+1+8 by omega,pow_add 2 (L+1)]; ring
    _ ≤ 3^(L+9)*(p+32) := atMax
    _ = _ := by rw [show L+9=L+1+8 by omega,pow_add 3 (L+1)]; ring
  have := Nat.lt_of_mul_lt_mul_left too
  omega

end CollatzMarks.Reverse
