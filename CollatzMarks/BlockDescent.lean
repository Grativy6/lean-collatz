import CollatzMarks.StartingPoints

/-! Exact accounting for a multi-cut followed by one-cuts. Keeping the shifted
odd state gives a forward descent test with an explicit integer margin. -/

namespace CollatzMarks

/-- The endpoints of a one-cut run have a common positive factor after their
known powers of two and three are removed. -/
theorem History.ones_parameters {m z r : ℕ} (h : History 3 m (List.replicate r 1) z) :
    ∃ u : ℕ, 0 < u ∧ m + 1 = 2 ^ (r + 1) * u ∧ z + 1 = 2 * 3 ^ r * u := by
  have he : 2 ∣ z + 1 := by
    rw [Nat.dvd_iff_mod_eq_zero]
    have := h.end_odd
    omega
  have hthree : 3 ^ r ∣ z + 1 := by simpa using (h.ones_three_dvd 0).mpr (by simp)
  have hc : Nat.Coprime 2 (3 ^ r) := (by decide : Nat.Coprime 2 3).pow_right _
  obtain ⟨u, hu⟩ := hc.mul_dvd_of_dvd_of_dvd he hthree
  refine ⟨u, ?_, ?_, hu⟩
  · by_contra! hzero
    have : u = 0 := by omega
    simp [this] at hu
  · apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 3))
    calc 3^r * (m+1) = 2^r * (z+1) := h.ones_balance.symm
         _ = _ := by rw [hu, pow_succ]; ring

/-- Exact balance for one mark followed by `r` one-cuts. -/
theorem History.refill_balance {n k r z : ℕ} (h : History 3 n (k :: List.replicate r 1) z) :
    2^(k+r) * (z+1) = 3^r * (3*n+1+2^k) := by
  cases h with
  | @cons n m z k w _ _ hcut tail =>
    calc 2^(k+r) * (z+1) = 2^k * (2^r * (z+1)) := by rw [pow_add]; ring
         _ = _ := by rw [tail.ones_balance, hcut]; ring

private theorem short_run_margin {k r : ℕ} (hk : 3 ≤ k) (hr : r < k) :
    2 * 3^(r+1) + 2^k ≤ 2^(k+r+1) := by
  induction r generalizing k with
  | zero =>
    have h8 : 2^3 ≤ 2^k := Nat.pow_le_pow_right (by decide) hk
    change 6 + 2 ^ k ≤ 2 ^ (k + 1)
    rw [pow_succ 2 k]
    omega
  | succ r ih =>
    by_cases he : k = 3
    · subst k
      obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
      all_goals decide
    · obtain ⟨j, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
      have old := ih (k := j) (by omega) (by omega)
      calc 2 * 3^(r+1+1) + 2^(j+1) ≤ 4 * (2 * 3^(r+1) + 2^j) := by
             rw [pow_succ 3 (r+1), pow_succ 2 j]; omega
           _ ≤ 4 * 2^(j+r+1) := Nat.mul_le_mul_left _ old
           _ = 2^((j+1)+(r+1)+1) := by
             rw [show (j+1)+(r+1)+1 = (j+r+1)+2 by omega, pow_add]; ring

/-- A mark of at least three followed by fewer one-cuts than its own size
gives strict descent at the block endpoint. -/
theorem History.short_refill_descends {n k r z : ℕ} (h : History 3 n (k :: List.replicate r 1) z)
    (hk : 3 ≤ k) (hr : r < k) : z < n := by
  cases h with
  | @cons n m z k w _ _ hcut tail =>
    obtain ⟨u, hu, hm, hz⟩ := tail.ones_parameters
    have hn : 3*n+1+2^k = 2^(k+r+1)*u := by
      calc _ = 2^k * (m+1) := by rw [hcut]; ring
           _ = _ := by rw [hm, show k+r+1 = k+(r+1) by omega, pow_add]; ring
    have hleft : 3*(z+1) = (2 * 3^(r+1))*u := by rw [hz, pow_succ]; ring
    have bound : 3*(z+1) + 2^k ≤ 2^(k+r+1)*u := calc
      _ ≤ (2*3^(r+1) + 2^k)*u := by
        rw [hleft, Nat.add_mul]
        exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hu) _
      _ ≤ _ := Nat.mul_le_mul_right _ (short_run_margin hk hr)
    omega

/-- The endpoint is a checkpoint when the one-run is spent and either the run
was nonempty or its preceding cut count was odd. -/
theorem History.short_refill_returns {n k r z : ℕ} (h : History 3 n (k :: List.replicate r 1) z)
    (hk : 3 ≤ k) (hr : r < k) (hz : z % 4 = 1) (hmark : 0 < r ∨ Odd k) : SmallerReturn n := by
  obtain ⟨hl, hmore⟩ := h.threes_after_cut
  have hd : 3 ∣ z+1 := by
    rcases hmark with hp | ho
    · exact (dvd_pow_self 3 hp.ne').trans hl
    · exact (dvd_pow_self 3 (Nat.succ_ne_zero r)).trans (hmore.mpr ho)
  obtain ⟨v, hv⟩ := hd
  refine ⟨(k :: List.replicate r 1).length + (k :: List.replicate r 1).sum, ?_, Or.inr ?_⟩
  · simp only [List.length_cons, List.sum_cons]; omega
  · rw [h.ordinary]
    exact ⟨by omega, h.short_refill_descends hk hr⟩

theorem LeastFailingReturn.no_smaller_return {n : ℕ} (h : LeastFailingReturn n) :
    ¬SmallerReturn n := by
  rintro ⟨j, _, h1 | ⟨h5, hsmall⟩⟩
  · exact h.avoids_one j h1
  · exact hsmall.not_ge (h.returns_above j h5)

/-- Every odd state has a finite, possibly empty run of one-cuts ending at
one modulo four. -/
private theorem spent_ones {m : ℕ} (ho : m % 2 = 1) :
    ∃ r z, History 3 m (List.replicate r 1) z ∧ z % 4 = 1 := by
  by_cases h : m % 4 = 1
  · exact ⟨0, m, .nil ho, h⟩
  · obtain ⟨r, z, _, hrun, h5⟩ := exists_ones_to_five (n := m) (by omega)
    exact ⟨r, z, hrun, by omega⟩

/-- A least failing start with initial mark at least three must either make
an even mark with no one-run, or have enough factors of two for a one-run of
at least the length of that initial mark. -/
theorem LeastFailingReturn.refill_constraint {n k m : ℕ} (h : LeastFailingReturn n)
    (hs : History 3 n [k] m) (hk : 3 ≤ k) :
    (Even k ∧ m % 4 = 1) ∨ 2 ^ (k + 1) ∣ m + 1 := by
  by_cases hskip : Even k ∧ m % 4 = 1
  · exact .inl hskip
  right
  obtain ⟨r, z, hrun, hz⟩ := spent_ones hs.end_odd
  have hb : History 3 n (k :: List.replicate r 1) z := hs.append hrun
  have hmark : 0 < r ∨ Odd k := by
    cases r with
    | zero =>
      cases hrun
      exact Or.inr ((Nat.even_or_odd k).resolve_left fun he ↦ hskip ⟨he, hz⟩)
    | succ r => exact Or.inl (Nat.succ_pos _)
  have hlong : k ≤ r := by
    by_contra! hr
    exact h.no_smaller_return (hb.short_refill_returns hk hr hz hmark)
  obtain ⟨u, _, he, _⟩ := hrun.ones_parameters
  exact (pow_dvd_pow 2 (by omega : k + 1 ≤ r + 1)).trans ⟨u, he⟩

/-- Of the eight possible three-cut checkpoint residues modulo 384, only
125 can fail to make this smaller return. -/
theorem smallerReturn_of_three_cut {n : ℕ} (h5 : n % 12 = 5) (h3 : n % 16 = 13)
    (h125 : n % 384 ≠ 125) : SmallerReturn n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 16*q+13 := ⟨n/16, by omega⟩
  let m := 6*q+5
  have hstep : History 3 n [3] m :=
    .cons (by omega) (by decide) (by rw [hq]; dsimp [m]; ring) (.nil (by dsimp [m]; omega))
  obtain ⟨r, z, hrun, hz⟩ := spent_ones hstep.end_odd
  have hr : r < 3 := by
    by_contra! hlong
    obtain ⟨u, _, he, _⟩ := hrun.ones_parameters
    have hd : 16 ∣ m+1 := (pow_dvd_pow 2 (show 4 ≤ r+1 by omega)).trans ⟨u, he⟩
    obtain ⟨v, hv⟩ := hd
    dsimp [m] at hv
    omega
  exact (show History 3 n (3 :: List.replicate r 1) z from hstep.append hrun).short_refill_returns
    (by decide) hr hz (.inr (by decide))

end CollatzMarks
