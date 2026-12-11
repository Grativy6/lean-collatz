import CollatzMarks.Descent
import CollatzMarks.Multipliers

/-! Chris Pang's 21,859 specimen with the ordinary unshortened step. -/

namespace CollatzMarks

def specimenWord : List ℕ :=
  [1, 6, 2, 2, 2, 2, 1, 1, 2, 1, 1, 3, 1, 1, 3, 1, 2, 6, 1, 1,
   1, 1, 2, 2, 1, 2, 1, 1, 2, 1, 1, 1, 2, 3, 1, 1, 2, 1, 2, 1,
   1, 1, 1, 1, 3, 1, 1, 1, 4, 2, 2, 4, 3, 1, 1, 5, 4]

theorem specimen_counts : specimenWord.length = 57 ∧ specimenWord.sum = 105 := by decide +kernel

theorem specimen_history : History 3 21859 specimenWord 1 :=
  replay_iff.mp (by decide +kernel)

theorem specimen_reaches_one : (collatzStep^[162]) 21859 = 1 := by
  simpa only [specimen_counts.1, specimen_counts.2] using specimen_history.ordinary

/-- The disjunction scans times zero through `k - 1` in one pass. -/
def seenOneBefore : ℕ → ℕ → Bool
  | 0, _ => false
  | k + 1, n => (n == 1) || seenOneBefore k (collatzStep n)

theorem seenOneBefore_iff (k n : ℕ) :
    seenOneBefore k n = true ↔ ∃ j < k, (collatzStep^[j]) n = 1 := by
  induction k generalizing n with
  | zero => simp [seenOneBefore]
  | succ k ih =>
    simp only [seenOneBefore, Bool.or_eq_true, beq_iff_eq, ih]
    constructor
    · rintro (hn | ⟨j, hj, he⟩)
      · exact ⟨0, Nat.zero_lt_succ _, hn⟩
      · exact ⟨j + 1, by omega, by simpa only [Function.iterate_succ_apply] using he⟩
    · rintro ⟨j, hj, he⟩
      cases j with
      | zero => exact Or.inl he
      | succ j => exact Or.inr ⟨j, by omega, by simpa only [Function.iterate_succ_apply] using he⟩

theorem specimen_first_hit : ∀ j < 162, (collatzStep^[j]) 21859 ≠ 1 := by
  intro j hj he
  have h := (seenOneBefore_iff 162 21859).mpr ⟨j, hj, he⟩
  have hn : seenOneBefore 162 21859 = false := by decide +kernel
  simp [hn] at h

/-- Maximum of the first `k + 1` ordinary states, including both endpoints. -/
def peakThrough : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => max n (peakThrough k (collatzStep n))

theorem specimen_peak : peakThrough 162 21859 = 98368 := by decide +kernel

theorem specimen_multipliers {c : ℕ} (hc : c % 2 = 1) :
    (∃ z, History c 21859 specimenWord z) ↔ c ≡ 3 [MOD 2 ^ 106] := by
  simpa only [specimen_counts.2] using specimen_history.same_word_iff (by decide) (by decide) hc

/-- The adjacent multiplier in the same residue class has the same word and an endpoint
with exactly 1,792 decimal digits. -/
def alternateMultiplier : ℕ := 3 + 2 ^ 106
def alternateEnd : ℕ := numerator alternateMultiplier 21859 specimenWord / 2 ^ 105

theorem alternate_history : History alternateMultiplier 21859 specimenWord alternateEnd :=
  replay_iff.mp (by decide +kernel)

theorem alternate_digits : 10 ^ 1791 ≤ alternateEnd ∧ alternateEnd < 10 ^ 1792 := by decide +kernel

/-- The first two marks give an infinite family of descent certificates. -/
theorem two_marks_at_99 (q : ℕ) : History 3 (256 * q + 99) [1, 6] (18 * q + 7) := by
  have h : History 3 99 [1, 6] 7 := replay_iff.mp (by decide)
  have ht := h.translate (by decide) q
  change History 3 (99 + 256 * q) [1, 6] (7 + 18 * q) at ht
  simpa only [Nat.add_comm 99, Nat.add_comm 7] using ht

theorem nine_step_descent (q : ℕ) :
    (collatzStep^[9]) (256 * q + 99) = 18 * q + 7 ∧ 18 * q + 7 < 256 * q + 99 :=
  ⟨(two_marks_at_99 q).ordinary, by omega⟩

end CollatzMarks
