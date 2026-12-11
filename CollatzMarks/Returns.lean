import CollatzMarks.Descent
import CollatzMarks.Replenishment
import Mathlib.Data.Nat.Factorization.Basic

/-! Factors of three left by a one-cut run, and returns to the class five modulo twelve. -/

namespace CollatzMarks

/-- Each one-cut transfers a factor of two out of the shifted state and a factor of
three into it. The endpoints determine the whole multiplicative change. -/
theorem History.ones_balance {n z r : ℕ} (h : History 3 n (List.replicate r 1) z) :
    2 ^ r * (z + 1) = 3 ^ r * (n + 1) := by
  induction r generalizing n with
  | zero =>
    cases h
    simp
  | succ r ih =>
    rw [List.replicate_succ] at h
    cases h with
    | @cons n m z k w _ _ hcut tail =>
      have hstep : 2 * (m + 1) = 3 * (n + 1) := by rw [pow_one] at hcut; omega
      calc
        2 ^ (r + 1) * (z + 1) = 2 * (2 ^ r * (z + 1)) := by ring
        _ = 3 ^ r * (2 * (m + 1)) := by rw [ih tail]; ring
        _ = 3 ^ (r + 1) * (n + 1) := by rw [hstep]; ring

/-- The powers of three already present before the run survive in addition to the
one factor earned at each transition. -/
theorem History.ones_three_dvd {n z r : ℕ} (h : History 3 n (List.replicate r 1) z) (s : ℕ) :
    3 ^ (r + s) ∣ z + 1 ↔ 3 ^ s ∣ n + 1 := by
  have hc : (3 ^ (r + s)).Coprime (2 ^ r) :=
    ((by decide : Nat.Coprime 3 2).pow_left _).pow_right _
  calc
    _ ↔ 3 ^ (r + s) ∣ 2 ^ r * (z + 1) :=
      ⟨fun hd ↦ hd.trans (dvd_mul_left _ _), hc.dvd_of_dvd_mul_left⟩
    _ ↔ _ := by
      rw [h.ones_balance, pow_add, mul_dvd_mul_iff_left (Nat.pow_pos (by decide : 0 < 3)).ne']

private theorem three_dvd_after_cut {n k m : ℕ} (hcut : 3 * n + 1 = 2 ^ k * m) :
    3 ∣ m + 1 ↔ Odd k := by
  have hprod : 2 ^ k * m ≡ 1 [MOD 3] := by rw [← hcut]; unfold Nat.ModEq; omega
  have heven (t : ℕ) : 2 ^ (2 * t) ≡ 1 [MOD 3] := by
    rw [pow_mul]
    simpa only [one_pow] using (show 2 ^ 2 ≡ 1 [MOD 3] by decide).pow t
  by_cases hk : k % 2 = 0
  · obtain ⟨t, rfl⟩ : ∃ t, k = 2 * t := ⟨k / 2, by omega⟩
    have hm : m ≡ 1 [MOD 3] := by simpa using ((heven t).mul_right m).symm.trans hprod
    change m % 3 = 1 at hm
    rw [Nat.dvd_iff_mod_eq_zero, Nat.odd_iff]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, k = 2 * t + 1 := ⟨k / 2, by omega⟩
    have hpow : 2 ^ (2 * t + 1) ≡ 2 [MOD 3] := by
      rw [pow_succ]
      simpa using (heven t).mul_right 2
    have hm := (hpow.mul_right m).symm.trans hprod
    change (2 * m) % 3 = 1 at hm
    rw [Nat.dvd_iff_mod_eq_zero, Nat.odd_iff]
    omega

/-- Following an even cut count, the terminal shifted state has exactly one factor of
three for each subsequent one-cut. An odd preceding count contributes at least one more. -/
theorem History.threes_after_cut {n z k r : ℕ}
    (h : History 3 n (k :: List.replicate r 1) z) :
    3 ^ r ∣ z + 1 ∧ (3 ^ (r + 1) ∣ z + 1 ↔ Odd k) := by
  cases h with
  | cons _ _ hcut tail =>
    constructor
    · simpa using (tail.ones_three_dvd 0).mpr (by simp)
    · simpa using (tail.ones_three_dvd 1).trans (by simpa using three_dvd_after_cut hcut)

/-- The end of a nonempty one-cut run lies at five modulo twelve as soon as it
is at one modulo four, where the next odd update has at least two halvings. -/
theorem History.ones_end_five {n z r : ℕ} (h : History 3 n (List.replicate r 1) z)
    (hr : 0 < r) (hz : z % 4 = 1) : z % 12 = 5 := by
  have hd : 3 ^ r ∣ z + 1 := by simpa using (h.ones_three_dvd 0).mpr (by simp)
  obtain ⟨u, hu⟩ := (dvd_pow_self 3 hr.ne').trans hd
  omega

/-- An odd integer at three modulo four starts a nonempty finite one-cut run.
Factoring its successor supplies the exact endpoint of that run. -/
theorem exists_ones_to_five {n : ℕ} (hn : n % 4 = 3) :
    ∃ r z : ℕ, 0 < r ∧ History 3 n (List.replicate r 1) z ∧ z % 12 = 5 := by
  obtain ⟨k, u, hu, he⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n + 1 ≠ 0)
  have huo := Nat.odd_iff.mp hu
  cases k with
  | zero => simp only [pow_zero, one_mul] at he; omega
  | succ k =>
    cases k with
    | zero => change n + 1 = 2 * u at he; omega
    | succ s =>
      let z := 2 * 3 ^ (s + 1) * u - 1
      have hrun : History 3 n (List.replicate (s + 1) 1) z := by
        have hs := ones_run (s + 1) u (by omega)
        have he' : 2 ^ (s + 1 + 1) * u - 1 = n := by omega
        rwa [he'] at hs
      refine ⟨s + 1, z, by omega, hrun, hrun.ones_end_five (by omega) ?_⟩
      have hpow : Odd (3 ^ (s + 1)) := (by decide : Odd (3 : ℕ)).pow
      have hpar := Nat.odd_iff.mp (hpow.mul hu)
      dsimp [z]
      rw [Nat.mul_assoc]
      omega

/-- Every positive ordinary trajectory visits one or the return class five modulo twelve.
Even starts descend, as do starts above one at one modulo four. -/
theorem reaches_one_or_five (n : ℕ) (hn : 0 < n) :
    ∃ t, (collatzStep^[t]) n = 1 ∨ (collatzStep^[t] n) % 12 = 5 := by
  revert hn
  refine Nat.strongRecOn n ?_
  intro n ih hn
  by_cases h1 : n = 1
  · exact ⟨0, Or.inl h1⟩
  by_cases he : n % 2 = 0
  · have hs : collatzStep n = n / 2 := by simp [collatzStep, Nat.even_iff.mpr he]
    obtain ⟨t, ht⟩ := ih (n / 2) (by omega) (by omega)
    exact ⟨t + 1, by rwa [Function.iterate_succ_apply, hs]⟩
  by_cases hf : n % 4 = 1
  · obtain ⟨q, hq⟩ : ∃ q, n = 4 * q + 1 := ⟨n / 4, by omega⟩
    obtain ⟨t, ht⟩ := ih (3 * q + 1) (by omega) (by omega)
    exact ⟨t + 3, by rwa [Function.iterate_add_apply, hq, three_steps_four_one]⟩
  obtain ⟨r, z, _, hrun, hz⟩ := exists_ones_to_five (n := n) (by omega)
  exact ⟨_, Or.inr (by rw [hrun.ordinary]; exact hz)⟩

/-- At a return-class start, eventual arrival at one or at a smaller member of the
same class. A single smaller intermediate state need not be a smaller return. -/
def SmallerReturn (n : ℕ) : Prop :=
  ∃ t, 0 < t ∧ ((collatzStep^[t]) n = 1 ∨
    ((collatzStep^[t] n) % 12 = 5 ∧ (collatzStep^[t]) n < n))

/-- Every start in the return class satisfies the smaller-return obligation. -/
def ReturnDescent : Prop := ∀ n : ℕ, n % 12 = 5 → SmallerReturn n

theorem collatz_iff_return_descent : CollatzTarget ↔ ReturnDescent := by
  constructor
  · intro h n hn
    obtain ⟨t, ht⟩ := h n (by omega)
    cases t with
    | zero => change n = 1 at ht; omega
    | succ t => exact ⟨t + 1, by omega, Or.inl ht⟩
  · intro h
    have finish (n : ℕ) (hn : n % 12 = 5) : ∃ k, (collatzStep^[k]) n = 1 := by
      revert hn
      refine Nat.strongRecOn n ?_
      intro n ih hn
      obtain ⟨t, _, ht | ⟨hr, hlt⟩⟩ := h n hn
      · exact ⟨t, ht⟩
      · obtain ⟨k, hk⟩ := ih _ hlt hr
        exact ⟨k + t, by rw [Function.iterate_add_apply, hk]⟩
    intro n hn
    obtain ⟨t, ht | hr⟩ := reaches_one_or_five n hn
    · exact ⟨t, ht⟩
    · obtain ⟨k, hk⟩ := finish _ hr
      exact ⟨k + t, by rw [Function.iterate_add_apply, hk]⟩

/-- A descending word ending at five modulo twelve gives a family with the same time and
a smaller endpoint in that class. Multiplying the two endpoint increments by twelve keeps
their residues fixed, so a return-class start remains in the class as well. -/
theorem History.return_progression {n z : ℕ} {w : List ℕ} (h : History 3 n w z)
    (hlt : z < n) (hz : z % 12 = 5) (q : ℕ) :
    let start := n + 12 * (2 ^ w.sum * q)
    let finish := z + 12 * (3 ^ w.length * q)
    (collatzStep^[w.length + w.sum]) start = finish ∧ finish % 12 = 5 ∧ finish < start := by
  dsimp only
  have ht := h.translate (by decide) (6 * q)
  have hs : 2 ^ (w.sum + 1) * (6 * q) = 12 * (2 ^ w.sum * q) := by rw [pow_succ]; ring
  have he : 2 * 3 ^ w.length * (6 * q) = 12 * (3 ^ w.length * q) := by ring
  rw [hs, he] at ht
  have hle := Nat.mul_le_mul_left 12 (Nat.mul_le_mul_right q (h.contraction hlt).le)
  exact ⟨ht.ordinary, by omega, Nat.add_lt_add_of_lt_of_le hlt hle⟩

theorem return_77 (q : ℕ) :
    (collatzStep^[4]) (77 + 96 * q) = 29 + 36 * q ∧
    (29 + 36 * q) % 12 = 5 ∧ 29 + 36 * q < 77 + 96 * q := by
  have h : History 3 77 [3] 29 := replay_iff.mp (by decide)
  have hp := h.return_progression (by decide) (by decide) q
  norm_num [List.sum_cons, ← Nat.mul_assoc] at hp
  exact hp

theorem return_17 (q : ℕ) :
    (collatzStep^[7]) (17 + 384 * q) = 5 + 108 * q ∧
    (5 + 108 * q) % 12 = 5 ∧ 5 + 108 * q < 17 + 384 * q := by
  have h : History 3 17 [2, 3] 5 := replay_iff.mp (by decide)
  have hp := h.return_progression (by decide) (by decide) q
  norm_num [List.sum_cons, ← Nat.mul_assoc] at hp
  exact hp

/-- The two certified subfamilies meet the smaller-return obligation at an explicit time. -/
theorem smallerReturn_of_covered {n : ℕ} (hc : n % 96 = 77 ∨ n % 384 = 17) : SmallerReturn n := by
  rcases hc with h77 | h17
  · obtain ⟨q, rfl⟩ : ∃ q, n = 77 + 96 * q := ⟨n / 96, by omega⟩
    obtain ⟨he, hm, hlt⟩ := return_77 q
    exact ⟨4, by decide, Or.inr (he ▸ And.intro hm hlt)⟩
  · obtain ⟨q, rfl⟩ : ∃ q, n = 17 + 384 * q := ⟨n / 384, by omega⟩
    obtain ⟨he, hm, hlt⟩ := return_17 q
    exact ⟨7, by decide, Or.inr (he ▸ And.intro hm hlt)⟩

/-- Checking smaller returns on the remaining starts would suffice for ordinary Collatz.
The two omitted subfamilies have the explicit uniform returns above. -/
theorem collatz_iff_remaining_returns : CollatzTarget ↔
    ∀ n : ℕ, n % 12 = 5 → n % 96 ≠ 77 → n % 384 ≠ 17 → SmallerReturn n := by
  rw [collatz_iff_return_descent]
  constructor
  · exact fun h n hn _ _ ↦ h n hn
  · intro h n hn
    by_cases hc : n % 96 = 77 ∨ n % 384 = 17
    · exact smallerReturn_of_covered hc
    · exact h n hn (fun h77 ↦ hc (Or.inl h77)) (fun h17 ↦ hc (Or.inr h17))

/-- These are the residues in a full period of the remaining-return obligation. -/
theorem remaining_return_residue_count :
    ((List.range 384).countP fun n ↦ decide
      (n % 12 = 5 ∧ n % 96 ≠ 77 ∧ n % 384 ≠ 17)) = 27 := by decide +kernel

/-- A two-cut alone takes a start above one downward. Once at least one following
one-cut has been spent, the same block always finishes above that original start. -/
theorem History.two_cut_direction {n z r : ℕ} (hn : 1 < n)
    (h : History 3 n (2 :: List.replicate r 1) z) :
    (z < n ↔ r = 0) ∧ (n < z ↔ 0 < r) := by
  cases r with
  | zero =>
    cases h with
    | cons _ _ hcut tail =>
      cases tail
      norm_num only [Nat.reducePow] at hcut
      omega
  | succ r =>
    rw [List.replicate_succ] at h
    cases h with
    | @cons n m z _ _ _ _ htwo tail =>
      cases tail with
      | @cons m u z _ _ _ _ hone run =>
        norm_num only [Nat.reducePow, pow_one] at htwo hone
        have hfirst : n < u := by omega
        have hscale : 2 ^ r ≤ 3 ^ r := Nat.pow_le_pow_left (by decide) r
        have hle : 2 ^ r * (u + 1) ≤ 2 ^ r * (z + 1) :=
          (Nat.mul_le_mul_right _ hscale).trans_eq run.ones_balance.symm
        have := Nat.le_of_mul_le_mul_left hle (Nat.two_pow_pos r)
        omega

/-- Two one-cuts give shifted endpoints 18 and 54 when the preceding cut count
is two and three respectively. -/
theorem same_run_different_charge :
    History 3 9 [2, 1, 1] 17 ∧ History 3 61 [3, 1, 1] 53 ∧
      (17 + 1 : ℕ) = 2 * 3 ^ 2 ∧ (53 + 1 : ℕ) = 2 * 3 ^ 3 :=
  ⟨replay_iff.mp (by decide), replay_iff.mp (by decide), rfl, rfl⟩

/-- The first positive-time return from 41 is 161. Neither a hit of one nor a
return-class visit occurs in the ten intervening ordinary states. -/
theorem first_return_41 :
    41 % 12 = 5 ∧ (collatzStep^[11]) 41 = 161 ∧ 161 % 12 = 5 ∧ 41 < 161 ∧
      ∀ j : Fin 10, let x := (collatzStep^[j.val + 1]) 41
        x ≠ 1 ∧ x % 12 ≠ 5 := by decide +kernel

end CollatzMarks
