import CollatzMarks.Ancestry

/-! Explicit residue conditions for the putative least failing checkpoint.
Their sufficiency for convergence is the remaining question. -/

namespace CollatzMarks

/-- The possible dyadic residues of a least failure, after its exact initial
mark and the forward refill test. The exclusion at seventeen comes from the
earlier, seven-step smaller-return family. -/
def DyadicCandidate (n : ℕ) : Prop :=
  n % 128 ≠ 17 ∧
    (n % 8 = 1 ∨ n % 128 = 125 ∨ n % 2048 = 2037)

/-- The return condition at three, together with the three inverse ancestry exclusions. -/
def TernaryCandidate (n : ℕ) : Prop :=
  n % 3 = 2 ∧ n % 27 ≠ 20 ∧ n % 81 ≠ 71 ∧ n % 243 ≠ 107 ∧ n % 2187 ≠ 2186

theorem LeastFailingReturn.ternary_candidate {n : ℕ} (h : LeastFailingReturn n) : TernaryCandidate n := by
  have h5 := h.at_five
  have h101 := h.outside_101
  have h233 := h.outside_233
  have h593 := h.outside_593
  have h7 := h.shift_not_dvd_seven_threes
  rw [Nat.dvd_iff_mod_eq_zero] at h7
  change (n + 1) % 2187 ≠ 0 at h7
  unfold TernaryCandidate
  omega

theorem LeastFailingReturn.dyadic_candidate {n : ℕ} (h : LeastFailingReturn n) : DyadicCandidate n := by
  have h5 := h.at_five
  have h17 := h.outside_17
  obtain ⟨k, m, hm, he⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : 3*n+1 ≠ 0)
  have ho := Nat.odd_iff.mp hm
  have hpos : 0 < k := by
    by_contra! hzero
    have : k = 0 := by omega
    rw [this, pow_zero, one_mul] at he
    omega
  have hs : History 3 n [k] m := .cons (by omega) hpos he (.nil ho)
  have hb (h3 : 3 ≤ k) := h.refill_constraint hs h3
  unfold DyadicCandidate
  refine ⟨by omega, ?_⟩
  rcases h.first_cut_choices hs with h2 | h3 | h5'
  · subst k; left; change 3*n+1 = 4*m at he; omega
  · subst k
    right; left
    have H := hb (by decide)
    norm_num [Nat.even_iff, Nat.dvd_iff_mod_eq_zero] at H he
    omega
  · subst k
    right; right
    have H := hb (by decide)
    norm_num [Nat.even_iff, Nat.dvd_iff_mod_eq_zero] at H he
    omega

instance (n : ℕ) : Decidable (DyadicCandidate n) := by unfold DyadicCandidate; infer_instance
instance (n : ℕ) : Decidable (TernaryCandidate n) := by unfold TernaryCandidate; infer_instance

theorem dyadic_period (n : ℕ) : DyadicCandidate (n % 2048) ↔ DyadicCandidate n := by
  simp only [DyadicCandidate, Nat.mod_mod,
    Nat.mod_mod_of_dvd n (by decide : 8 ∣ 2048), Nat.mod_mod_of_dvd n (by decide : 128 ∣ 2048)]

theorem ternary_period (n : ℕ) : TernaryCandidate (n % 2187) ↔ TernaryCandidate n := by
  simp only [TernaryCandidate, Nat.mod_mod, Nat.mod_mod_of_dvd n (by decide : 3 ∣ 2187),
    Nat.mod_mod_of_dvd n (by decide : 27 ∣ 2187), Nat.mod_mod_of_dvd n (by decide : 81 ∣ 2187),
    Nat.mod_mod_of_dvd n (by decide : 243 ∣ 2187)]

/-- The two residue tests have short separate periods. The Chinese remainder theorem
pairs one binary label with one ternary label without enumerating their product. -/
theorem unique_paired_residue {d t : ℕ} (hd : d < 2048) (ht : t < 2187) :
    ∃! n : ℕ, n < 4478976 ∧ n % 2048 = d ∧ n % 2187 = t := by
  have co : Nat.Coprime 2048 2187 := by decide
  let x := Nat.chineseRemainder co d t
  have hx : x.val < 2048 * 2187 := Nat.chineseRemainder_lt_mul co _ _ (by decide) (by decide)
  have h1 : x.val % 2048 = d := (show _ = d % 2048 from x.property.1).trans (Nat.mod_eq_of_lt hd)
  have h2 : x.val % 2187 = t := (show _ = t % 2187 from x.property.2).trans (Nat.mod_eq_of_lt ht)
  refine ⟨x.val, ⟨hx, h1, h2⟩, ?_⟩
  rintro n ⟨hlt, hn, hm⟩
  have he : n ≡ x.val [MOD 2048 * 2187] := (Nat.modEq_and_modEq_iff_modEq_mul co).mp
    ⟨(show n % 2048 = x.val % 2048 from hn.trans h1.symm),
     (show n % 2187 = x.val % 2187 from hm.trans h2.symm)⟩
  exact he.eq_of_lt_of_lt hlt hx

set_option maxRecDepth 8192 in
/-- Counts of allowed residues in the two full periods. These count admissible labels only. -/
theorem candidate_residue_counts :
    (List.range 2048).countP (fun n ↦ decide (DyadicCandidate n)) = 257 ∧
    (List.range 2187).countP (fun n ↦ decide (TernaryCandidate n)) = 611 := by decide +kernel

/-- It is enough to handle these residual starts by hitting one or by meeting
the orbit of a smaller checkpoint. Both conditions on residues are necessary
conditions on an actual minimum, not an assertion that it exists. -/
theorem collatz_iff_marked_meetings : CollatzTarget ↔
    ∀ n : ℕ, DyadicCandidate n → TernaryCandidate n →
      ReachesOne n ∨ ∃ p < n, p % 12 = 5 ∧ Meet n p := by
  constructor
  · intro hc n hd ht
    have hmod := ht.1
    exact Or.inl (hc n (by omega))
  · intro hc
    apply collatz_of_no_least_failing_return
    intro n h
    obtain ⟨j, hj⟩ | ⟨p, hp, hfive, he⟩ := hc n h.dyadic_candidate h.ternary_candidate
    · exact h.avoids_one j hj
    · exact h.no_smaller_meeting hp hfive he

private theorem iterate_positive {n : ℕ} (hn : 0 < n) (j : ℕ) : 0 < (collatzStep^[j]) n := by
  induction j with
  | zero => exact hn
  | succ j ih =>
    rw [Function.iterate_succ_apply', collatzStep]
    split
    · have he := Nat.even_iff.mp ‹Even _›
      omega
    · omega

theorem LeastFailingReturn.orbit_floor {n : ℕ} (h : LeastFailingReturn n) (j : ℕ) :
    n + 1 ≤ 16 * ((collatzStep^[j]) n + 1) :=
  h.component_floor (iterate_positive (by have := h.at_five; omega) j) ⟨j, 0, rfl⟩

/-- One sufficiently deep dip at any ordinary state of each candidate would suffice.
Both sides of this equivalence remain open. -/
theorem collatz_iff_sixteenth_dip : CollatzTarget ↔
    ∀ n : ℕ, DyadicCandidate n → TernaryCandidate n →
      ∃ j, 16 * ((collatzStep^[j]) n + 1) ≤ n := by
  constructor
  · intro h n hd ht
    have h3 := ht.1
    obtain ⟨h17, h2 | h3' | h5⟩ := hd
    all_goals
      have hn : 41 ≤ n := by omega
      obtain ⟨j, hj⟩ := h n (by omega)
      exact ⟨j, by rw [hj]; omega⟩
  · intro h
    apply collatz_of_no_least_failing_return
    intro n hf
    obtain ⟨j, hj⟩ := h n hf.dyadic_candidate hf.ternary_candidate
    have := hf.orbit_floor j
    omega

/-- A complete elimination can be supplied one residue at a time. Each
discharge covers every quotient in its arithmetic progression. -/
theorem collatz_iff_no_failing_address : CollatzTarget ↔
    ∀ a < 4478976, DyadicCandidate a → TernaryCandidate a →
      ∀ q : ℕ, ¬LeastFailingReturn (a + 4478976 * q) := by
  constructor
  · intro hc a _ _ _ q hf
    have h5 := hf.at_five
    obtain ⟨j, hj⟩ := hc (a + 4478976 * q) (by omega)
    exact hf.avoids_one j hj
  · intro h
    apply collatz_of_no_least_failing_return
    intro n hf
    have hd : DyadicCandidate (n % 4478976) := by
      apply (dyadic_period _).mp
      rw [Nat.mod_mod_of_dvd n (by decide : 2048 ∣ 4478976)]
      exact (dyadic_period n).mpr hf.dyadic_candidate
    have ht : TernaryCandidate (n % 4478976) := by
      apply (ternary_period _).mp
      rw [Nat.mod_mod_of_dvd n (by decide : 2187 ∣ 4478976)]
      exact (ternary_period n).mpr hf.ternary_candidate
    have nope := h _ (Nat.mod_lt n (by decide)) hd ht (n / 4478976)
    rw [Nat.mod_add_div] at nope
    exact nope hf

end CollatzMarks
