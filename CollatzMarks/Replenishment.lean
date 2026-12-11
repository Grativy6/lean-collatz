import CollatzMarks.Repetition

/-! A single two-cut step can refill the one-cut budget by an arbitrarily large amount.
The witnesses below are positive integers in the ordinary Collatz problem. -/

namespace CollatzMarks

/-- Positive `u` gives a run of `r` exact one-cut transitions from `2^(r+1) u - 1`. -/
theorem ones_run (r u : ℕ) (hu : 0 < u) :
    History 3 (2 ^ (r + 1) * u - 1) (List.replicate r 1) (2 * 3 ^ r * u - 1) := by
  induction r generalizing u with
  | zero =>
    simp only [zero_add, pow_one, List.replicate_zero, pow_zero, Nat.mul_one]
    exact .nil (by omega)
  | succ r ih =>
    have hpos : 0 < 2 ^ (r + 1) * u := Nat.mul_pos (Nat.two_pow_pos _) hu
    have hstart : 2 ^ (r + 1 + 1) * u = 2 * (2 ^ (r + 1) * u) := by rw [pow_succ']; ring
    have hmid : 2 ^ (r + 1) * (3 * u) = 3 * (2 ^ (r + 1) * u) := by ring
    have hend : 2 * 3 ^ (r + 1) * u = 2 * 3 ^ r * (3 * u) := by rw [pow_succ]; ring
    rw [hstart, List.replicate_succ, hend]
    refine .cons (by omega) (by decide) ?_ (ih (3 * u) (by omega))
    rw [hmid, pow_one]
    omega

/-- `seed t = (2^(2t+3) - 5) / 3`, written without a division. -/
def seed : ℕ → ℕ
  | 0 => 1
  | t + 1 => 4 * seed t + 5

theorem seed_equation (t : ℕ) : 3 * seed t + 5 = 2 ^ (2 * t + 3) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [show 2 * (t + 1) + 3 = (2 * t + 3) + 2 by omega, pow_add, ← ih, seed]
    ring

private theorem seed_mod_four (t : ℕ) : seed t % 4 = 1 := by
  cases t <;> simp [seed, Nat.add_mod]

private theorem no_one_of_one_mod_four {n z : ℕ} {w : List ℕ} (hn : n % 4 = 1)
    (h : History 3 n (1 :: w) z) : False := by
  cases h with
  | cons _ _ heq tail =>
    have hm := tail.start_odd
    rw [pow_one] at heq
    omega

/-- The first cut is two, followed by `2t` one-cuts. Before that first cut and after the
displayed run, a one-cut transition is impossible. -/
theorem replenishment (t : ℕ) :
    let start := seed t
    let finish := 2 * 3 ^ (2 * t) - 1
    History 3 start (2 :: List.replicate (2 * t) 1) finish ∧
      (∀ z, ¬History 3 start [1] z) ∧ (∀ z, ¬History 3 finish [1] z) := by
  dsimp only
  have hs := seed_mod_four t
  have hseed := seed_equation t
  rw [show 2 * t + 3 = (2 * t + 1) + 2 by omega, pow_add] at hseed
  have hp := Nat.two_pow_pos (2 * t + 1)
  have hword := ones_run (2 * t) 1 (by decide)
  simp only [Nat.mul_one] at hword
  refine ⟨.cons (by omega) (by decide) ?_ hword,
    fun _ h ↦ no_one_of_one_mod_four hs h, fun _ h ↦ no_one_of_one_mod_four ?_ h⟩
  · norm_num only [Nat.reducePow] at hseed ⊢
    omega
  · have hpar : 3 ^ (2 * t) ≡ 1 [MOD 2] := by
      simpa using (show 3 ≡ 1 [MOD 2] by decide).pow (2 * t)
    change 3 ^ (2 * t) % 2 = 1 at hpar
    omega

end CollatzMarks
