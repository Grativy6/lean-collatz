import CollatzMarks.Descent
import CollatzMarks.Replenishment

/-! The search for a smaller ordinary iterate needs a horizon that depends on the start. -/

namespace CollatzMarks

/-- During consecutive one-cuts, even the interleaved ordinary steps stay at least
as large as the starting odd state. -/
theorem above_start_during_ones {r n z : ℕ} (h : History 3 n (List.replicate r 1) z)
    (j : ℕ) (hj : j ≤ 2 * r) : n ≤ (collatzStep^[j]) n := by
  induction r generalizing n j with
  | zero =>
    have : j = 0 := by omega
    simp [this]
  | succ r ih =>
    rw [List.replicate_succ] at h
    cases h with
    | @cons n m z k w hn hk heq tail =>
      have hfirst : collatzStep n = 3 * n + 1 := by
        have hne : ¬Even n := by rw [Nat.even_iff, hn]; decide
        simp [collatzStep, hne]
      have hblock : History 3 n [1] m := .cons hn hk heq (.nil tail.start_odd)
      have htwo : (collatzStep^[2]) n = m := hblock.ordinary
      have hle : n ≤ m := by rw [pow_one] at heq; omega
      cases j with
      | zero => exact le_rfl
      | succ j =>
        cases j with
        | zero =>
          change n ≤ collatzStep n
          rw [hfirst]
          omega
        | succ j =>
          rw [show j + 1 + 1 = j + 2 by omega, Function.iterate_add_apply, htwo]
          exact hle.trans (ih tail j (by omega))

/-- For every proposed universal step limit there is a positive starting integer above one
that stays at least as high through that many ordinary steps. This refutes a uniform limit for
first descent while leaving the possibility of descent later. -/
theorem no_uniform_descent_window (T : ℕ) :
    ∃ n : ℕ, 1 < n ∧ ∀ j ≤ T, n ≤ (collatzStep^[j]) n := by
  have h := ones_run (T + 1) 1 (by decide)
  simp only [Nat.mul_one] at h
  have h4 : 4 ≤ 2 ^ (T + 1 + 1) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ T + 1 + 1 by omega)
  exact ⟨_, by omega, fun j hj ↦ above_start_during_ones h j (by omega)⟩

end CollatzMarks
