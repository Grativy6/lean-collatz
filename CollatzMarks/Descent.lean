import CollatzMarks.Words

/-! Return from an odd-to-odd history to the ordinary Collatz map. A descending word
at one start certifies descent throughout an explicit infinite arithmetic progression. -/

namespace CollatzMarks

/-- The first `k` ordinary steps peel off a known factor of `2^k`. -/
theorem halve_pow (k m : ℕ) : (collatzStep^[k]) (2 ^ k * m) = m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, pow_succ', Nat.mul_assoc]
    simpa [collatzStep, Nat.even_iff, Nat.mul_div_cancel_left] using ih

private theorem odd_then_halve {n k m : ℕ} (hn : n % 2 = 1) (hcut : 3 * n + 1 = 2 ^ k * m) :
    (collatzStep^[k + 1]) n = m := by
  have he : ¬Even n := by rw [Nat.even_iff, hn]; decide
  rw [Function.iterate_succ_apply, show collatzStep n = 3 * n + 1 by simp [collatzStep, he],
    hcut, halve_pow]

/-- Every mark counts divisions; each mark also accounts for one ordinary odd update. -/
theorem History.ordinary {n z : ℕ} {w : List ℕ} (h : History 3 n w z) :
    (collatzStep^[w.length + w.sum]) n = z := by
  induction h with
  | nil => rfl
  | @cons n m z k w hn _ hcut _ ih =>
    have hsteps : (k :: w).length + (k :: w).sum = (w.length + w.sum) + (k + 1) := by
      simp only [List.length_cons, List.sum_cons]; omega
    rw [hsteps, Function.iterate_add_apply, odd_then_halve hn hcut]
    exact ih

/-- The endpoint changes by exactly `2 * a ^ w.length * t` when the start changes by
`2 ^ (w.sum + 1) * t`. The complete marked history persists. -/
theorem History.translate {a n z : ℕ} {w : List ℕ} (h : History a n w z) (ha : a % 2 = 1)
    (t : ℕ) : History a (n + 2 ^ (w.sum + 1) * t) w (z + 2 * a ^ w.length * t) := by
  apply history_of_affine ha h.cuts_positive
  · have hz := h.end_odd
    rw [Nat.mul_assoc]
    omega
  · calc
      2 ^ w.sum * (z + 2 * a ^ w.length * t) =
          2 ^ w.sum * z + a ^ w.length * (2 ^ (w.sum + 1) * t) := by rw [pow_succ]; ring
      _ = numerator a n w + a ^ w.length * (2 ^ (w.sum + 1) * t) := by rw [h.affine]
      _ = _ := by unfold numerator; ring

/-- A descending history has more division than multiplication over its full word. -/
theorem History.contraction {a n z : ℕ} {w : List ℕ} (h : History a n w z) (hz : z < n) :
    a ^ w.length < 2 ^ w.sum := by
  apply Nat.lt_of_mul_lt_mul_right (a := n)
  calc a ^ w.length * n ≤ numerator a n w := Nat.le_add_right _ _
       _ = 2 ^ w.sum * z := h.affine.symm
       _ < 2 ^ w.sum * n := Nat.mul_lt_mul_of_pos_left hz (Nat.two_pow_pos _)

/-- A single descending ordinary Collatz word proves eventual descent at infinitely many
starts. Each member uses the same number of ordinary steps. -/
theorem History.descending_progression {n z : ℕ} {w : List ℕ} (h : History 3 n w z)
    (hz : z < n) (t : ℕ) :
    let start := n + 2 ^ (w.sum + 1) * t
    0 < (collatzStep^[w.length + w.sum]) start ∧ (collatzStep^[w.length + w.sum]) start < start := by
  dsimp only
  rw [(h.translate (by decide) t).ordinary]
  have hodd := h.end_odd
  have hscale : 2 * 3 ^ w.length ≤ 2 ^ (w.sum + 1) := by
    rw [pow_succ, Nat.mul_comm (2 ^ w.sum)]
    exact Nat.mul_le_mul_left 2 (h.contraction hz).le
  exact ⟨by omega, Nat.add_lt_add_of_lt_of_le hz (Nat.mul_le_mul_right t hscale)⟩

private theorem even_step (q : ℕ) : collatzStep (2 * q) = q := by
  simp [collatzStep]

private theorem odd_step (q : ℕ) : collatzStep (2 * q + 1) = 3 * (2 * q + 1) + 1 := by
  simp [collatzStep]

/-- A fixed number of ordinary steps, including the final division when the result is even. -/
theorem three_steps_four_one (q : ℕ) : (collatzStep^[3]) (4 * q + 1) = 3 * q + 1 := by
  rw [show 4 * q + 1 = 2 * (2 * q) + 1 by omega, Function.iterate_succ_apply, odd_step,
    show 3 * (2 * (2 * q) + 1) + 1 = 2 * (2 * (3 * q + 1)) by omega,
    Function.iterate_succ_apply, even_step, Function.iterate_one, even_step]

theorem six_steps_sixteen_three (q : ℕ) : (collatzStep^[6]) (16 * q + 3) = 9 * q + 2 := by
  rw [show 16 * q + 3 = 2 * (8 * q + 1) + 1 by omega, Function.iterate_succ_apply, odd_step,
    show 3 * (2 * (8 * q + 1) + 1) + 1 = 2 * (4 * (6 * q + 1) + 1) by omega,
    Function.iterate_succ_apply, even_step]
  rw [show 4 = 1 + 3 by decide, Function.iterate_add_apply, three_steps_four_one,
    Function.iterate_one, show 3 * (6 * q + 1) + 1 = 2 * (9 * q + 2) by omega, even_step]

/-- Only these three odd residue classes remain in this descent reduction. -/
def RemainingDescent : Prop :=
  ∀ n : ℕ, 1 < n → (n % 16 = 7 ∨ n % 16 = 11 ∨ n % 16 = 15) →
    ∃ k, 0 < (collatzStep^[k]) n ∧ (collatzStep^[k]) n < n

theorem descent_of_remaining (h : RemainingDescent) : DescentTarget := by
  intro n hn
  by_cases he : n % 2 = 0
  · obtain ⟨q, rfl⟩ : ∃ q, n = 2 * q := ⟨n / 2, by omega⟩
    exact ⟨1, by simpa [even_step] using (show 0 < q by omega),
      by simpa [even_step] using (show q < 2 * q by omega)⟩
  by_cases hfour : n % 4 = 1
  · obtain ⟨q, rfl⟩ : ∃ q, n = 4 * q + 1 := ⟨n / 4, by omega⟩
    refine ⟨3, ?_, ?_⟩ <;> rw [three_steps_four_one] <;> omega
  by_cases hthree : n % 16 = 3
  · obtain ⟨q, rfl⟩ : ∃ q, n = 16 * q + 3 := ⟨n / 16, by omega⟩
    refine ⟨6, ?_, ?_⟩ <;> rw [six_steps_sixteen_three] <;> omega
  exact h n hn (by omega)

/-- An equivalence with an explicit open premise. A proof for the three remaining classes
would finish the unrestricted conjecture. -/
theorem collatz_iff_remaining : CollatzTarget ↔ RemainingDescent := by
  constructor
  · intro h n hn _
    obtain ⟨k, hk⟩ := h n (by omega)
    exact ⟨k, by omega, by omega⟩
  · exact fun h ↦ collatz_of_descent (descent_of_remaining h)

end CollatzMarks
