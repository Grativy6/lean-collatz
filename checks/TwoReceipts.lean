import CollatzMarks.Clock

/-! A pair for the CLEAN PEACHES finite reader. The observation has 24
low binary digits and 16 low ternary digits of the quotient. -/

namespace CollatzMarks.Reverse.Clock

def left := 100370811981265126
def right := 1275408155933444274406
def read (k : ℕ) := k % (2^24 * 3^16)
def oneMore (k : ℕ) := decide (2^24 ≤ k % 2^25)

theorem matched_inputs :
    read left = 706641170659558 ∧ read right = read left ∧
      oneMore left = true ∧ oneMore right = false ∧ WithinTen left ∧ ¬WithinTen right :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
   yes_slice (by decide +kernel),no_slice (by decide +kernel)⟩

theorem missing_bit (f : ℕ → Bool) :
    ¬ ((f (read left) = true ↔ WithinTen left) ∧
      (f (read right) = true ↔ WithinTen right)) := by
  obtain ⟨_,same,_,_,yes,no⟩ := matched_inputs
  rintro ⟨h₁,h₂⟩
  rw [same] at h₂
  exact no (h₂.mp (h₁.mpr yes))

theorem repaired {k : ℕ} (h : k=left ∨ k=right) :
    oneMore k=true ↔ WithinTen k := by
  obtain ⟨_,_,a,b,yes,no⟩ := matched_inputs
  rcases h with rfl | rfl
  · exact iff_of_true a yes
  · exact iff_of_false (by rw [b];decide) no

#print axioms matched_inputs
#print axioms missing_bit
#print axioms repaired

end CollatzMarks.Reverse.Clock
