import CollatzMarks

/-! Standalone reader for the finite certificate. From a built checkout:
    lake env lean checks/Certificate.lean -/

open CollatzMarks

/-- Ordinary Collatz convergence, including both endpoints of the stated range. -/
theorem checkedInterval : ∀ n : ℕ, 0 < n → n ≤ 4478976 →
    ∃ t : ℕ, (collatzStep^[t]) n = 1 :=
  reaches_one_through_period

#check checkedInterval
#print axioms checkedInterval

/-- Both premises in the displayed type matter to the certificate. -/
example : True := by
  fail_if_success have : CollatzTarget := checkedInterval
  trivial
