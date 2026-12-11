import CollatzMarks.Returns
import CollatzMarks.Specimen

/-! Positive starts with complete certificates, and the exact starting assumption for
a proof by least counterexample. -/

namespace CollatzMarks

/-- Odd predecessors of the certified specimen. Each new index adds six halvings before
the orbit reaches 21,859. -/
def preimage21859 : ℕ → ℕ
  | 0 => 466325
  | t + 1 => 64 * preimage21859 t + 21

theorem preimage21859_equation (t : ℕ) :
    3 * preimage21859 t + 1 = 2 ^ (6 * t + 6) * 21859 := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [preimage21859, show 6 * (t + 1) + 6 = (6 * t + 6) + 6 by omega, pow_add]
    calc 3 * (64 * preimage21859 t + 21) + 1 = 64 * (3 * preimage21859 t + 1) := by ring
         _ = _ := by rw [ih]; ring

theorem preimage21859_strictMono : StrictMono preimage21859 :=
  strictMono_nat_of_lt_succ fun t ↦ by rw [preimage21859]; omega

/-- These starts lie in the return class, outside the two previously covered progressions. -/
theorem preimage21859_mod96 (t : ℕ) : preimage21859 t % 96 = 53 := by
  induction t with
  | zero => decide
  | succ t ih => rw [preimage21859]; omega

/-- After one odd update, all the halvings down to the specimen are exact. -/
theorem preimage21859_lands (t : ℕ) :
    (collatzStep^[6 * t + 7]) (preimage21859 t) = 21859 := by
  have hn := preimage21859_mod96 t
  have h : History 3 (preimage21859 t) [6 * t + 6] 21859 :=
    .cons (by omega) (by omega) (preimage21859_equation t) (.nil (by decide))
  have hs : [6 * t + 6].length + [6 * t + 6].sum = 6 * t + 7 := by simp; omega
  rw [← hs]
  exact h.ordinary

private theorem halve_prefix {j k m : ℕ} (hj : j ≤ k) :
    (collatzStep^[j]) (2 ^ k * m) = 2 ^ (k - j) * m := by
  have he : 2 ^ k * m = 2 ^ j * (2 ^ (k - j) * m) := by
    rw [← Nat.mul_assoc, ← pow_add, show j + (k - j) = k by omega]
  rw [he, halve_pow]

/-- Every member of the family first hits one at the stated ordinary time. -/
theorem preimage21859_first_hit (t : ℕ) :
    (collatzStep^[6 * t + 169]) (preimage21859 t) = 1 ∧
      ∀ j < 6 * t + 169, (collatzStep^[j]) (preimage21859 t) ≠ 1 := by
  constructor
  · rw [show 6 * t + 169 = 162 + (6 * t + 7) by omega, Function.iterate_add_apply,
      preimage21859_lands, specimen_reaches_one]
  · intro j hj
    by_cases hlate : 6 * t + 7 ≤ j
    · obtain ⟨d, hd⟩ : ∃ d, j = d + (6 * t + 7) := ⟨j - (6 * t + 7), by omega⟩
      rw [hd, Function.iterate_add_apply, preimage21859_lands]
      exact specimen_first_hit d (by omega)
    · have hn := preimage21859_mod96 t
      cases j with
      | zero => change preimage21859 t ≠ 1; omega
      | succ j =>
        have he : ¬Even (preimage21859 t) := by rw [Nat.even_iff]; omega
        have hs : collatzStep (preimage21859 t) = 2 ^ (6 * t + 6) * 21859 := by
          simpa [collatzStep, he] using preimage21859_equation t
        rw [Function.iterate_succ_apply, hs, halve_prefix (by omega : j ≤ 6 * t + 6)]
        have := Nat.two_pow_pos (6 * t + 6 - j)
        omega

theorem preimage21859_smallerReturn (t : ℕ) : SmallerReturn (preimage21859 t) :=
  ⟨6 * t + 169, by omega, Or.inl (preimage21859_first_hit t).1⟩

/-- Starting data for a proof by least counterexample among the return-class starts.
The forward orbit avoids one, and every one of its returns is at least the chosen start. -/
structure LeastFailingReturn (n : ℕ) : Prop where
  at_five : n % 12 = 5
  outside_77 : n % 96 ≠ 77
  outside_17 : n % 384 ≠ 17
  smaller_finish : ∀ m < n, m % 12 = 5 → ∃ t, (collatzStep^[t]) m = 1
  avoids_one : ∀ j, (collatzStep^[j]) n ≠ 1
  returns_above : ∀ j, (collatzStep^[j] n) % 12 = 5 → n ≤ (collatzStep^[j]) n

/-- The failure of the unrestricted target supplies this starting point unconditionally.
Its existence remains open. -/
theorem counterexample_start_iff : ¬CollatzTarget ↔ ∃ n, LeastFailingReturn n := by
  classical
  constructor
  · intro hfalse
    let fails (n : ℕ) := n % 12 = 5 ∧ ∀ t, (collatzStep^[t]) n ≠ 1
    have hex : ∃ n, fails n := by
      by_contra hnone
      apply hfalse
      intro n hn
      obtain ⟨t, ht | hr⟩ := reaches_one_or_five n hn
      · exact ⟨t, ht⟩
      · have he : ∃ k, (collatzStep^[k]) ((collatzStep^[t]) n) = 1 := by
          by_contra h
          exact hnone ⟨_, hr, fun j hj ↦ h ⟨j, hj⟩⟩
        obtain ⟨k, hk⟩ := he
        exact ⟨k + t, by rw [Function.iterate_add_apply, hk]⟩
    let n := Nat.find hex
    have hf : fails n := Nat.find_spec hex
    have hleast (m : ℕ) (hm : m < n) (h5 : m % 12 = 5) : ∃ t, (collatzStep^[t]) m = 1 := by
      by_contra h
      exact Nat.find_min hex hm ⟨h5, fun j hj ↦ h ⟨j, hj⟩⟩
    have habove (j : ℕ) (h5 : (collatzStep^[j] n) % 12 = 5) : n ≤ (collatzStep^[j]) n := by
      by_contra! hsmall
      obtain ⟨k, hk⟩ := hleast _ hsmall h5
      exact hf.2 (k + j) (by rw [Function.iterate_add_apply, hk])
    have hnocover : ¬(n % 96 = 77 ∨ n % 384 = 17) := by
      intro h
      obtain ⟨j, _, hhit | ⟨h5, hsmall⟩⟩ := smallerReturn_of_covered h
      · exact hf.2 j hhit
      · exact hsmall.not_ge (habove j h5)
    exact ⟨n, ⟨hf.1, fun h ↦ hnocover (.inl h), fun h ↦ hnocover (.inr h),
      hleast, hf.2, habove⟩⟩
  · rintro ⟨n, hf⟩ hall
    have h5 := hf.at_five
    obtain ⟨t, ht⟩ := hall n (by omega)
    exact hf.avoids_one t ht

/-- A putative counterexample can never visit a start with a complete forward certificate. -/
theorem LeastFailingReturn.avoids_certified {n m : ℕ} (h : LeastFailingReturn n)
    (hm : ∃ k, (collatzStep^[k]) m = 1) (j : ℕ) : (collatzStep^[j]) n ≠ m := by
  intro he
  obtain ⟨k, hk⟩ := hm
  exact h.avoids_one (k + j) (by rw [Function.iterate_add_apply, he, hk])

/-- Proving impossibility from the displayed starting data would close ordinary Collatz. -/
theorem collatz_of_no_least_failing_return (h : ∀ n, ¬LeastFailingReturn n) : CollatzTarget := by
  by_contra hf
  obtain ⟨n, hn⟩ := counterexample_start_iff.mp hf
  exact h n hn

end CollatzMarks
