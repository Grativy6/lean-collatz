import CollatzMarks.MarkSieve

/-! Tests of the local descent and inverse criteria. A finite forward wait
cannot settle every passing start. A smaller ancestor can sometimes settle
a family with arbitrarily many increasing checkpoint returns. -/

namespace CollatzMarks

/-- A concrete boundary case at six factors of three. The next checkpoint is
larger, then the marked seven-transition history ends at a smaller checkpoint. -/
theorem boundary_7289 :
    DyadicCandidate 7289 ∧ TernaryCandidate 7289 ∧
    3^6 ∣ 7289+1 ∧ ¬3^7 ∣ 7289+1 ∧
    (collatzStep^[5]) 7289 = 8201 ∧ 7289 < 8201 ∧ 8201 % 12 = 5 ∧
    ∀ j : Fin 4, let x := (collatzStep^[j.val+1]) 7289
      x ≠ 1 ∧ x % 12 ≠ 5 := by decide +kernel

theorem later_return_7289 (q : ℕ) :
    (collatzStep^[19]) (7289 + 49152*q) = 3893 + 26244*q ∧
    (3893 + 26244*q) % 12 = 5 ∧ 3893 + 26244*q < 7289 + 49152*q := by
  let w : List ℕ := [2, 1, 2, 1, 1, 2, 3]
  have h : History 3 7289 w 3893 := replay_iff.mp (by decide +kernel)
  have hp := h.return_progression (by decide) (by decide) q
  have hs : w.sum = 12 := by decide
  have ht : w.length = 7 := by decide
  simpa only [hs, ht, ← Nat.mul_assoc, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] using hp

/-- Solving the block balance for its starting value at this particular endpoint. -/
private def predecessor7289 (k r : ℕ) : ℕ :=
  (2^(k+r)*7290 / 3^r - (1+2^k)) / 3

/-- Six factors of three do not suffice uniformly for a smaller checkpoint
ancestor by a single refill block. Any putative block into 7289 must have
`k < 15` and `r < 7`, after which its starting value is forced. -/
theorem no_one_block_ancestor_7289 {p k r : ℕ} (hp : p < 7289) (h5 : p % 12 = 5) (hk : 2 ≤ k) :
    ¬ History 3 p (k :: List.replicate r 1) 7289 := by
  intro h
  have hr : r < 7 := by
    by_contra! hh
    exact (by decide : ¬ 3^7 ∣ 7290) ((pow_dvd_pow 3 hh).trans h.threes_after_cut.1)
  have hk' : k < 15 := by
    cases h with
    | @cons p m z k w _ _ he tail =>
      have hm := tail.start_odd
      have hle := Nat.le_mul_of_pos_right (2^k) (by omega : 0 < m)
      by_contra! hg
      have hhi : 2^15 ≤ 2^k := Nat.pow_le_pow_right (by decide) hg
      omega
  have he : 2^(k+r)*7290 = 3^r*(3*p+1+2^k) := h.refill_balance
  have hc : predecessor7289 k r = p := by
    unfold predecessor7289
    rw [he, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide : 0 < 3))]
    omega
  have checked : ∀ i : Fin 15, ∀ j : Fin 7, let a := predecessor7289 i.val j.val
      2 ≤ i.val → a < 7289 → a % 12 = 5 →
        2^(i.val+j.val)*7290 ≠ 3^j.val*(3*a+1+2^i.val) := by decide +kernel
  have hbad := checked ⟨k, hk'⟩ ⟨r, hr⟩
  dsimp only at hbad
  rw [hc] at hbad
  exact hbad hk hp h5 he

/-- A positive-time checkpoint return with no intervening hit of one or other
checkpoint and with an endpoint above the start. -/
structure RisingFive (n z : ℕ) : Prop where
  from_five : n % 12 = 5
  at_five : z % 12 = 5
  higher : n < z
  reached : (collatzStep^[5]) n = z
  intervening : ∀ j : Fin 4, let x := (collatzStep^[j.val+1]) n
    x ≠ 1 ∧ x % 12 ≠ 5 ∧ 3 * (n+1) ≤ 4 * (x+1)

/-- A `[2,1]` block in these classes is a first return after five ordinary steps. -/
theorem rising_five_at_89 (q : ℕ) : RisingFive (89+96*q) (101+108*q) := by
  have s1 : collatzStep (89+96*q) = 268+288*q := by
    rw [collatzStep, if_neg (by rw [Nat.even_iff]; omega)]; omega
  have s2 : collatzStep (268+288*q) = 134+144*q := by
    rw [collatzStep, if_pos (by rw [Nat.even_iff]; omega)]; omega
  have s3 : collatzStep (134+144*q) = 67+72*q := by
    rw [collatzStep, if_pos (by rw [Nat.even_iff]; omega)]; omega
  have s4 : collatzStep (67+72*q) = 202+216*q := by
    rw [collatzStep, if_neg (by rw [Nat.even_iff]; omega)]; omega
  refine ⟨by omega, by omega, by omega, (ancestors_at_101 q).ordinary, ?_⟩
  intro j
  have cases' : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 := by omega
  rcases cases' with e | e | e | e
  all_goals simp only [e, Function.iterate_succ_apply', Function.iterate_zero_apply, s1, s2, s3, s4]
  all_goals omega

/-- Replace one factor of eight by nine at each of the first `L` returns. -/
def rollingState (u L j : ℕ) : ℕ := 12 * u * 8^(L-j) * 9^j - 7

theorem rolling_next {u L j : ℕ} (hu : 0 < u) (hj : j < L) :
    RisingFive (rollingState u L j) (rollingState u L (j+1)) := by
  let a := u * 8^(L-(j+1)) * 9^j
  have ha : 0 < a := Nat.mul_pos (Nat.mul_pos hu (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))
  obtain ⟨q, hq⟩ : ∃ q, a = q+1 := ⟨a-1, by omega⟩
  have hs : 12 * u * 8^(L-j) * 9^j = 96*a := by
    rw [show L-j = (L-(j+1))+1 by omega, pow_succ]; dsimp [a]; ring
  have he : 12 * u * 8^(L-(j+1)) * 9^(j+1) = 108*a := by
    rw [pow_succ]; dsimp [a]; ring
  have h0 : rollingState u L j = 89+96*q := by unfold rollingState; rw [hs, hq]; omega
  have h1 : rollingState u L (j+1) = 101+108*q := by unfold rollingState; rw [he, hq]; omega
  rw [h0, h1]
  exact rising_five_at_89 q

theorem rolling_iterate {u L j : ℕ} (hu : 0 < u) (hj : j ≤ L) :
    (collatzStep^[5*j]) (rollingState u L 0) = rollingState u L j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show 5*(j+1) = 5+5*j by omega, Function.iterate_add_apply, ih (by omega)]
    exact (rolling_next hu (by omega : j < L)).reached

private theorem rolling_le {u L j : ℕ} (hu : 0 < u) (hj : j ≤ L) :
    rollingState u L 0 ≤ rollingState u L j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    exact (ih (by omega)).trans (rolling_next hu (by omega : j < L)).higher.le

/-- Even the intermediate ordinary states retain at least three quarters of
the initial shifted height throughout this run of rising returns. -/
theorem rolling_stays_high {u L : ℕ} (hu : 0 < u) {j : ℕ} (hj : j ≤ 5*L) :
    3 * (rollingState u L 0 + 1) ≤ 4 * ((collatzStep^[j]) (rollingState u L 0) + 1) := by
  let a := j/5
  let b := j%5
  have ha : a ≤ L := by dsimp [a]; omega
  have hb : b < 5 := Nat.mod_lt _ (by decide)
  have he : j = b + 5*a := by dsimp [a,b]; omega
  have hheight := rolling_le hu ha
  rw [he, Function.iterate_add_apply, rolling_iterate hu ha]
  by_cases h0 : b = 0
  · rw [h0, Function.iterate_zero_apply]; omega
  · have ha' : a < L := by omega
    obtain ⟨d, hd⟩ : ∃ d, b = d+1 := ⟨b-1, by omega⟩
    have hstep := ((rolling_next hu ha').intervening ⟨d, by omega⟩).2.2
    change 3 * (rollingState u L a + 1) ≤ 4 * ((collatzStep^[d+1]) (rollingState u L a) + 1) at hstep
    rw [hd]
    omega

/-- Both residue tests admit starts with arbitrarily many successive rising
first returns. A candidate is only a potential least counterexample. -/
theorem candidates_with_long_rises (L : ℕ) :
    let n := rollingState 3 (L+2) 0
    DyadicCandidate n ∧ TernaryCandidate n ∧
      ∀ j < L+2, RisingFive (rollingState 3 (L+2) j) (rollingState 3 (L+2) (j+1)) := by
  dsimp only
  have hx : 0 < 8^L := Nat.pow_pos (by decide)
  have he : rollingState 3 (L+2) 0 = 2304 * 8^L - 7 := by
    simp [rollingState, pow_add, Nat.mul_comm, Nat.mul_left_comm]
  have h3 : ¬3 ∣ 8^L := fun hd ↦ (by decide : 3 ≠ 1)
    (Nat.dvd_one.mp ((by decide : Nat.Coprime 3 8).pow_right L |>.dvd_of_dvd_mul_left
      (by simpa using hd : 3 ∣ 8^L * 1)))
  rw [Nat.dvd_iff_mod_eq_zero] at h3
  refine ⟨?_, ?_, fun j hj ↦ rolling_next (by decide) hj⟩
  · unfold DyadicCandidate; rw [he]; exact ⟨by omega, Or.inl (by omega)⟩
  · unfold TernaryCandidate; rw [he]; omega

/-- No uniform finite ordinary horizon forces the sixteenth dip, even on
starts passing both residue tests. -/
theorem no_uniform_candidate_dip (T : ℕ) :
    ∃ n, DyadicCandidate n ∧ TernaryCandidate n ∧
      ∀ j ≤ T, n < 16 * ((collatzStep^[j]) n + 1) := by
  obtain ⟨hd, ht, _⟩ := candidates_with_long_rises T
  refine ⟨rollingState 3 (T+2) 0, hd, ht, ?_⟩
  intro j hj
  have hh := rolling_stays_high (u := 3) (L := T+2) (by decide) (by omega : j ≤ 5*(T+2))
  omega

/-- An independent inverse route resolves a related family however many times
it first rises. For `u = 20 · 17^L`, the start is `240 · 136^L - 7`.
Its residue at three gives a smaller ancestor with the word `[2,1,1]`. -/
theorem long_rises_with_smaller_ancestor (L : ℕ) :
    let u := 20 * 17^L
    let n := rollingState u L 0
    (∃ p < n, p % 12 = 5 ∧ History 3 p [2,1,1] n) ∧
      ∀ j < L, RisingFive (rollingState u L j) (rollingState u L (j+1)) := by
  dsimp only
  have hmod : 136^L ≡ 1 [MOD 27] := by simpa only [one_pow] using (by decide : 136 ≡ 1 [MOD 27]).pow L
  change 136^L % 27 = 1 at hmod
  obtain ⟨a, ha⟩ : ∃ a, 136^L = 27*a+1 := ⟨136^L/27, by omega⟩
  have he : rollingState (20*17^L) L 0 = 233+324*(20*a) := by
    have hh : 12*(20*17^L)*8^L = 240 * 136^L := by
      rw [show 136 = 17*8 by decide, mul_pow]; ring
    simp only [rollingState, Nat.sub_zero, pow_zero, Nat.mul_one]
    rw [hh, ha]; omega
  constructor
  · rw [he]
    exact ⟨137+192*(20*a), by omega, by omega, ancestors_at_233 _⟩
  · exact fun j hj ↦ rolling_next (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) hj

end CollatzMarks
