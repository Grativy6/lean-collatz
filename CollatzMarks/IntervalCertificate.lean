import CollatzMarks.Interval
import Mathlib.Tactic.FinCases

/-! A kernel certificate for one common period of the least-checkpoint residue
tests. The bound applies to the starting integer. -/
namespace CollatzMarks

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
set_option Elab.async false in
private theorem checked_blocks (i : Fin 256) : Interval.checkBlock 17496 18 64 i.val = true := by
  fin_cases i <;> as_aux_lemma => decide +kernel

/-- Every positive starting integer through 4,478,976 reaches one under the
ordinary Collatz map. No hypothesis about other orbits is required. -/
theorem reaches_one_through_period (n : ℕ) (hn : 0 < n) (hlim : n ≤ 4478976) :
    ∃ t : ℕ, (collatzStep^[t]) n = 1 :=
  Interval.reaches_one_of_blocks (by decide) checked_blocks n hn hlim

theorem LeastFailingReturn.above_checked_period {n : ℕ} (h : LeastFailingReturn n) : 4478976 < n := by
  by_contra! hn
  have h5 := h.at_five
  obtain ⟨t, ht⟩ := reaches_one_through_period n (by omega) hn
  exact h.avoids_one t ht

end CollatzMarks
