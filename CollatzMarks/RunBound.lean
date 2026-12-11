import CollatzMarks.Streams

/-! A long one-cut run has to fit its position in an ordinary positive history. This
excludes one explicit nonperiodic infinite stream although every finite prefix is realizable. -/

namespace CollatzMarks

/-- Each odd-to-odd transition increases `n + 1` by a factor of at most `3/2`. -/
theorem History.prefix_growth {n m : ℕ} {w : List ℕ} (h : History 3 n w m) :
    2 ^ w.length * (m + 1) ≤ 3 ^ w.length * (n + 1) := by
  induction h with
  | nil => simp
  | @cons n u m k w hn hk hcut tail ih =>
    have htwo : 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    have hnext : 2 * (u + 1) ≤ 3 * (n + 1) := by
      have hmul := Nat.mul_le_mul_right u htwo
      omega
    simp only [List.length_cons, pow_succ]
    calc _ = 2 * (2 ^ w.length * (m + 1)) := by ring
         _ ≤ 2 * (3 ^ w.length * (u + 1)) := Nat.mul_le_mul_left _ ih
         _ = 3 ^ w.length * (2 * (u + 1)) := by ring
         _ ≤ 3 ^ w.length * (3 * (n + 1)) := Nat.mul_le_mul_left _ hnext
         _ = _ := by ring

private theorem copies_one (r : ℕ) : copies [1] r = List.replicate r 1 := by
  induction r with
  | zero => rfl
  | succ r ih => simp [copies, List.replicate_succ, ih]

/-- If a prefix of length `j` is followed by `r` one-cuts, then
`2^(j+r+1) ≤ 3^j (n+1)`. All arithmetic is over the naturals. -/
theorem run_envelope {n m z r : ℕ} {w : List ℕ} (hp : History 3 n w m)
    (hr : History 3 m (List.replicate r 1) z) :
    2 ^ (w.length + (r + 1)) ≤ 3 ^ w.length * (n + 1) := by
  have hneed : 2 ^ (r + 1) ∣ m + 1 := by
    cases r with
    | zero => simpa [Nat.dvd_iff_mod_eq_zero] using (show (m + 1) % 2 = 0 by have := hp.end_odd; omega)
    | succ r =>
      have h := (copies_iff (a := 3) (w := [1]) (by decide) hp.end_odd (by simp) r).mp
        ⟨z, by simpa only [copies_one] using hr⟩
      have hd : blockDefect 3 [1] m = -((m : ℤ) + 1) := by simp [blockDefect, offset]; ring
      rw [hd, Int.natAbs_neg] at h
      change 2 ^ ((r + 1) * [1].sum + 1) ∣ m + 1 at h
      simpa using h
  rw [pow_add]
  exact (Nat.mul_le_mul_left _ (Nat.le_of_dvd (by omega) hneed)).trans hp.prefix_growth

private theorem geometric_growth (j : ℕ) : (81 + j) * 81 ^ j ≤ 81 * 128 ^ j := by
  induction j with
  | zero => decide
  | succ j ih =>
    calc (81 + (j + 1)) * 81 ^ (j + 1) = ((81 + (j + 1)) * 81) * 81 ^ j := by ring
         _ ≤ ((81 + j) * 128) * 81 ^ j := Nat.mul_le_mul_right _ (by omega)
         _ = ((81 + j) * 81 ^ j) * 128 := by ring
         _ ≤ (81 * 128 ^ j) * 128 := Nat.mul_le_mul_right _ ih
         _ = _ := by ring

/-- At a fixed start the starting positions of one-runs at least three quarters as long
as the preceding history are bounded. Raising the envelope to the fourth power compares
`128^j` with `81^j`. -/
theorem long_run_index_bound {n m z r : ℕ} {w : List ℕ} (hp : History 3 n w m)
    (hr : History 3 m (List.replicate r 1) z) (hlong : 3 * w.length ≤ 4 * r) :
    w.length ≤ 81 * (n + 1) ^ 4 := by
  let j := w.length
  have he := run_envelope hp hr
  have hpow : 128 ^ j ≤ 81 ^ j * (n + 1) ^ 4 := calc
    128 ^ j = 2 ^ (7 * j) := by rw [pow_mul]; rfl
    _ ≤ 2 ^ ((j + (r+1)) * 4) := Nat.pow_le_pow_right (by decide) (by dsimp [j]; omega)
    _ = (2 ^ (j + (r+1))) ^ 4 := pow_mul _ _ _
    _ ≤ (3 ^ j * (n+1)) ^ 4 := Nat.pow_le_pow_left he _
    _ = 81 ^ j * (n+1) ^ 4 := by rw [mul_pow, ← pow_mul, Nat.mul_comm j 4, pow_mul]; rfl
  have hle : (81+j) * 81 ^ j ≤ (81 * (n+1) ^ 4) * 81 ^ j := calc
    _ ≤ 81 * 128 ^ j := geometric_growth j
    _ ≤ 81 * (81 ^ j * (n+1) ^ 4) := Nat.mul_le_mul_left _ hpow
    _ = _ := by ring
  exact (Nat.le_add_left _ _).trans (Nat.le_of_mul_le_mul_right hle (Nat.pow_pos (by decide)))

/-- Complete blocks of one-cuts of lengths 1, 2, 4, ... separated by one two-cut. -/
def doublingPrefix : ℕ → List ℕ
  | 0 => []
  | t + 1 => (doublingPrefix t ++ List.replicate (2 ^ t) 1) ++ [2]

private theorem doubling_length (t : ℕ) : (doublingPrefix t).length + 1 = 2 ^ t + t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [doublingPrefix, List.length_append, List.length_replicate, List.length_cons,
      List.length_nil, pow_succ] at *
    omega

theorem each_doubling_prefix (t : ℕ) : ∃ n z, 0 < n ∧ History 3 n (doublingPrefix t) z := by
  have hpos (s : ℕ) : ∀ k ∈ doublingPrefix s, 0 < k := by
    induction s with
    | zero => simp [doublingPrefix]
    | succ s ih =>
      intro k hk
      simp only [doublingPrefix, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with (h | h) | rfl
      · exact ih _ h
      · obtain ⟨_, rfl⟩ := List.mem_replicate.mp h
        decide
      · decide
  obtain ⟨n, ⟨_, z, hz⟩, _⟩ := unique_start_residue (a := 3) (by decide) _ (hpos t)
  exact ⟨n, z, by have := hz.start_odd; omega, hz⟩

private theorem triple_le_two_pow (t : ℕ) : 3 * (t+4) ≤ 2 ^ (t+4) := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [show t + 1 + 4 = (t+4)+1 by omega, pow_succ]
    omega

/-- No single ordinary start realizes all these doubling prefixes. Each finite prefix
separately does occur, as `each_doubling_prefix` shows. -/
theorem no_doubling_stream (n : ℕ) : ¬ ∀ t, ∃ z, History 3 n (doublingPrefix t) z := by
  intro hall
  let B := 81 * (n + 1) ^ 4
  let s := B + 4
  obtain ⟨z, hz⟩ := hall (s+1)
  obtain ⟨u, hp, _⟩ := history_append_iff.mp hz
  obtain ⟨m, hpre, hrun⟩ := history_append_iff.mp hp
  have hj := doubling_length s
  have htr : 3*s ≤ 2^s := triple_le_two_pow B
  have hfrac : 3 * (doublingPrefix s).length ≤ 4 * 2^s := by omega
  have hbound : (doublingPrefix s).length ≤ B := long_run_index_bound hpre hrun hfrac
  have hpositive := Nat.two_pow_pos s
  have hs : B < s := by dsimp [s]; omega
  omega

end CollatzMarks
