import CollatzMarks.BlockDescent

/-! A least failing return-class start cannot meet the orbit of any smaller checkpoint.
The powers of two and three bound such a start in both directions. -/

namespace CollatzMarks

def ReachesOne (n : ℕ) : Prop := ∃ t, (collatzStep^[t]) n = 1

/-- The usual three-step loop makes the entire forward tail of a convergent start converge. -/
theorem reachesOne_iterate_iff (n j : ℕ) : ReachesOne ((collatzStep^[j]) n) ↔ ReachesOne n := by
  have cycle (s : ℕ) : (collatzStep^[3 * s]) 1 = 1 := by
    induction s with
    | zero => rfl
    | succ s ih =>
      rw [Nat.mul_succ, Function.iterate_add_apply, show (collatzStep^[3]) 1 = 1 by decide, ih]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t + j, by rw [Function.iterate_add_apply, ht]⟩
  · rintro ⟨t, ht⟩
    exact ⟨t + 2 * j, by
      rw [← Function.iterate_add_apply, show t + 2 * j + j = 3 * j + t by omega,
        Function.iterate_add_apply, ht, cycle]⟩

/-- Two ordinary orbits have a common state, at possibly different times. -/
def Meet (x y : ℕ) : Prop := ∃ i j : ℕ, (collatzStep^[i]) x = (collatzStep^[j]) y

theorem Meet.reachesOne_iff {x y : ℕ} (h : Meet x y) : ReachesOne x ↔ ReachesOne y := by
  obtain ⟨i, j, he⟩ := h
  rw [← reachesOne_iterate_iff x i, ← reachesOne_iterate_iff y j, he]

/-- Minimality applies to every smaller checkpoint whose orbit merges into this one,
including a smaller ancestor. -/
theorem LeastFailingReturn.no_smaller_meeting {n p : ℕ} (h : LeastFailingReturn n)
    (hp : p < n) (hfive : p % 12 = 5) : ¬Meet n p := by
  intro he
  obtain ⟨t, ht⟩ := he.reachesOne_iff.mpr (h.smaller_finish p hp hfive)
  exact h.avoids_one t ht

/-- It suffices to reach one or meet a smaller checkpoint's orbit. The smaller
checkpoint need not occur in the forward orbit of the larger start. -/
theorem collatz_iff_meeting_below : CollatzTarget ↔
    ∀ n : ℕ, n % 12 = 5 → ReachesOne n ∨ ∃ p < n, p % 12 = 5 ∧ Meet n p := by
  constructor
  · exact fun hc n h5 ↦ Or.inl (hc n (by omega))
  · intro hall
    apply collatz_of_no_least_failing_return
    intro n h
    obtain ⟨t, ht⟩ | ⟨p, hp, h5, he⟩ := hall n h.at_five
    · exact h.avoids_one t ht
    · exact h.no_smaller_meeting hp h5 he

/-- With at least six one-cuts, even five preceding halvings give an expanding
block in its leading coefficient. -/
private theorem six_ones_cost {r : ℕ} (hr : 6 ≤ r) : 32 * 2 ^ r < 3 ^ (r + 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, r = 6 + j := ⟨r - 6, by omega⟩
  calc 32 * 2 ^ (6 + j) = 2048 * 2 ^ j := by rw [pow_add]; ring
       _ < 2187 * 2 ^ j := Nat.mul_lt_mul_of_pos_right (by decide) (Nat.two_pow_pos j)
       _ ≤ 2187 * 3 ^ j := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) j)
       _ = 3 ^ (6 + j + 1) := by rw [show 6 + j + 1 = 7 + j by omega, pow_add]; rfl

/-- From `z+1 = 2 · 3^(r+1) · u` with `u` positive and prime to three, undo
`r` one-cuts. The intermediate state is two or five modulo nine. A preceding
mark of three or five, respectively, puts its predecessor at five modulo twelve. -/
theorem ancestor_from_charge {z r u : ℕ} (hu : 0 < u) (hc : ¬3 ∣ u)
    (he : z + 1 = 2 * 3 ^ (r + 1) * u) :
    ∃ p k : ℕ, p % 12 = 5 ∧ (k = 3 ∨ k = 5) ∧ History 3 p (k :: List.replicate r 1) z := by
  let b := 2 ^ (r + 1) * u
  let m := 3 * b - 1
  have hb : 0 < b := Nat.mul_pos (Nat.two_pow_pos _) hu
  have hnc : ¬3 ∣ b := by
    intro hd
    exact hc (((by decide : Nat.Coprime 3 2).pow_right (r + 1)).dvd_of_dvd_mul_left hd)
  have hrun : History 3 m (List.replicate r 1) z := by
    have h := ones_run r (3 * u) (by omega)
    have hstart : 2 ^ (r + 1) * (3 * u) - 1 = m := by dsimp [m, b]; congr 1; ring
    have hend : 2 * 3 ^ r * (3 * u) - 1 = z := by
      have he' : z + 1 = 2 * 3 ^ r * (3 * u) := by rw [he, pow_succ]; ring
      omega
    rwa [hstart, hend] at h
  rw [Nat.dvd_iff_mod_eq_zero] at hnc
  by_cases h1 : b % 3 = 1
  · obtain ⟨v, hv⟩ : ∃ v, b = 3 * v + 1 := ⟨b / 3, by omega⟩
    have hm : m = 9 * v + 2 := by dsimp [m]; omega
    exact ⟨24 * v + 5, 3, by omega, .inl rfl,
      .cons (by omega) (by decide) (by rw [hm]; ring) hrun⟩
  · obtain ⟨v, hv⟩ : ∃ v, b = 3 * v + 2 := ⟨b / 3, by omega⟩
    have hm : m = 9 * v + 5 := by dsimp [m]; omega
    exact ⟨96 * v + 53, 5, by omega, .inr rfl,
      .cons (by omega) (by decide) (by rw [hm]; ring) hrun⟩

private theorem ancestor_size {p k r z : ℕ} (h : History 3 p (k :: List.replicate r 1) z)
    (hk : k ≤ 5) : 3 ^ (r + 1) * (p + 1) ≤ 32 * 2 ^ r * (z + 1) := by
  have hkpos := h.cuts_positive k (by simp)
  have hpow : 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hkpos
  calc 3 ^ (r + 1) * (p + 1) = 3 ^ r * (3 * p + 3) := by rw [pow_succ]; ring
       _ ≤ 3 ^ r * (3 * p + 1 + 2 ^ k) := Nat.mul_le_mul_left _ (by omega)
       _ = 2 ^ (k + r) * (z + 1) := h.refill_balance.symm
       _ ≤ _ := by
         rw [pow_add]
         exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hk))

/-- A charge at any later state can rule out the original minimum even if that
state is above the start. The inequality ensures the constructed ancestor is
strictly below the original start. -/
theorem meets_below_of_charge {n j z r u : ℕ} (hvisit : (collatzStep^[j]) n = z)
    (hu : 0 < u) (hc : ¬3 ∣ u) (he : z + 1 = 2 * 3 ^ (r + 1) * u)
    (hbudget : 32 * 2 ^ r * (z + 1) ≤ 3 ^ (r + 1) * n) :
    ∃ p < n, p % 12 = 5 ∧ Meet n p := by
  obtain ⟨p, k, h5, hk, h⟩ := ancestor_from_charge hu hc he
  have hle := (ancestor_size h (by omega)).trans hbudget
  have hp := Nat.le_of_mul_le_mul_left hle (Nat.pow_pos (by decide : 0 < 3))
  exact ⟨p, by omega, h5, j, _, hvisit.trans h.ordinary.symm⟩

/-- Extract the full power of three in the successor of a positive odd
state of residue two modulo three. -/
private theorem shifted_charge {z : ℕ} (ho : z % 2 = 1) (h3 : 3 ∣ z + 1) :
    ∃ r u : ℕ, 0 < u ∧ ¬3 ∣ u ∧ z + 1 = 2 * 3 ^ (r + 1) * u := by
  let v := (z + 1) / 2
  have hv : z + 1 = 2 * v := by dsimp [v]; omega
  have hvpos : v ≠ 0 := by omega
  obtain ⟨s, u, hunit, hfactor⟩ := Nat.exists_eq_pow_mul_and_not_dvd hvpos 3 (by decide)
  have hdiv : 3 ∣ v := (by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left (hv ▸ h3)
  have hs : 0 < s := by
    by_contra! hzero
    have he : s = 0 := by omega
    simp [he] at hfactor
    exact hunit (hfactor ▸ hdiv)
  have hu : 0 < u := by
    by_contra! hzero
    have : u = 0 := by omega
    simp [this] at hfactor
    contradiction
  obtain ⟨r, hr⟩ : ∃ r, s = r + 1 := ⟨s - 1, by omega⟩
  exact ⟨r, u, hu, hunit, by rw [hv, hfactor, hr]; ring⟩

/-- Every odd state at two modulo three has a checkpoint ancestor at most
`32(z+1)/3 - 1`. This holds even before seven factors have accumulated. -/
theorem bounded_ancestor_of_two_mod_three {z : ℕ} (ho : z % 2 = 1) (ht : z % 3 = 2) :
    ∃ p t : ℕ, p % 12 = 5 ∧ (collatzStep^[t]) p = z ∧ 3 * (p + 1) ≤ 32 * (z + 1) := by
  have h3 : 3 ∣ z + 1 := by rw [Nat.dvd_iff_mod_eq_zero]; omega
  obtain ⟨r, u, hu, hc, he⟩ := shifted_charge ho h3
  obtain ⟨p, k, h5, hk, h⟩ := ancestor_from_charge hu hc he
  have hle : 3^r * (3*(p+1)) ≤ 3^r * (32*(z+1)) := calc
    _ = 3^(r+1) * (p+1) := by rw [pow_succ]; ring
    _ ≤ 32*2^r*(z+1) := ancestor_size h (by omega)
    _ ≤ 32*3^r*(z+1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) r))
    _ = _ := by ring
  exact ⟨p, _, h5, h.ordinary, Nat.le_of_mul_le_mul_left hle (Nat.pow_pos (by decide : 0 < 3))⟩

/-- Seven factors of three in any odd shifted state force a smaller actual
checkpoint ancestor. No convergence assumption is used to construct it. -/
theorem smaller_ancestor_of_seven_threes {z : ℕ} (ho : z % 2 = 1) (hd : 3 ^ 7 ∣ z + 1) :
    ∃ p < z, p % 12 = 5 ∧ ∃ k r : ℕ, (k = 3 ∨ k = 5) ∧ 6 ≤ r ∧
      History 3 p (k :: List.replicate r 1) z := by
  obtain ⟨r, u, hu, hc, he⟩ := shifted_charge ho ((dvd_pow_self 3 (by decide : 7 ≠ 0)).trans hd)
  have hdiv : 3 ^ 7 ∣ 3 ^ (r+1) * u :=
    ((by decide : Nat.Coprime 3 2).pow_left 7).dvd_of_dvd_mul_left (by rwa [he, Nat.mul_assoc] at hd)
  have hr : 6 ≤ r := by
    by_contra! hsmall
    have hbad : 3 ^ (r+1) * 3 ∣ 3 ^ (r+1) * u := by
      rw [← pow_succ]
      exact (pow_dvd_pow 3 (by omega : r+1+1 ≤ 7)).trans hdiv
    exact hc (Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by decide : 0 < 3)) hbad)
  obtain ⟨p, k, hfive, hk, h⟩ := ancestor_from_charge hu hc he
  have hs := (ancestor_size h (by omega)).trans_lt
    (Nat.mul_lt_mul_of_pos_right (six_ones_cost hr) (Nat.succ_pos z))
  have hp : p + 1 < z + 1 := Nat.lt_of_mul_lt_mul_left hs
  exact ⟨p, by omega, hfive, k, r, hk, hr, h⟩

/-- Any odd state at or below the original minimum has fewer than seven
factors of three in its successor. It need not itself be a checkpoint. -/
theorem LeastFailingReturn.no_seven_at_or_below {n j z : ℕ} (h : LeastFailingReturn n)
    (hvisit : (collatzStep^[j]) n = z) (ho : z % 2 = 1) (hle : z ≤ n) : ¬3 ^ 7 ∣ z + 1 := by
  intro hd
  obtain ⟨p, hp, h5, _, _, _, _, hh⟩ := smaller_ancestor_of_seven_threes ho hd
  exact h.no_smaller_meeting (hp.trans_le hle) h5 ⟨j, _, hvisit.trans hh.ordinary.symm⟩

theorem LeastFailingReturn.shift_not_dvd_seven_threes {n : ℕ} (h : LeastFailingReturn n) :
    ¬3 ^ 7 ∣ n + 1 :=
  h.no_seven_at_or_below (j := 0) rfl (by have := h.at_five; omega) le_rfl

/-- From every positive state, a hit of one or an odd state at two modulo
three is available before the size exceeds the stated bound at that hit. -/
private theorem finds_two_mod_three (x : ℕ) (hx : 0 < x) :
    ReachesOne x ∨ ∃ j z, (collatzStep^[j]) x = z ∧ z % 2 = 1 ∧ z % 3 = 2 ∧ 2*z ≤ 3*x+1 := by
  revert hx
  refine Nat.strongRecOn x ?_
  intro x ih hx
  by_cases h1 : x = 1
  · exact Or.inl ⟨0, h1⟩
  have transfer {u t : ℕ} (hl : u < x) (hu : 0 < u) (he : (collatzStep^[t]) x = u) :
      ReachesOne x ∨ ∃ j z, (collatzStep^[j]) x = z ∧ z % 2 = 1 ∧ z % 3 = 2 ∧ 2*z ≤ 3*x+1 := by
    obtain hc | ⟨j, z, hj, ho, ht, hb⟩ := ih u hl hu
    · exact Or.inl ((reachesOne_iterate_iff x t).mp (he ▸ hc))
    · exact Or.inr ⟨j+t, z, by rw [Function.iterate_add_apply, he, hj], ho, ht, by omega⟩
  by_cases he : x % 2 = 0
  · apply transfer (t := 1) (u := x/2) (by omega) (by omega)
    change collatzStep x = x/2
    simp [collatzStep, Nat.even_iff.mpr he]
  by_cases hfour : x % 4 = 1
  · obtain ⟨q, hq⟩ : ∃ q, x = 4*q+1 := ⟨x/4, by omega⟩
    exact transfer (by omega : 3*q+1 < x) (by omega) (by rw [hq]; exact three_steps_four_one q)
  obtain ⟨q, hq⟩ : ∃ q, x = 4*q+3 := ⟨x/4, by omega⟩
  have hw : History 3 x [1] (6*q+5) :=
    .cons (by omega) (by decide) (by rw [hq]; ring) (.nil (by omega))
  exact Or.inr ⟨2, 6*q+5, hw.ordinary, by omega, by omega, by omega⟩

/-- Every positive orbit meeting the minimum's orbit stays above this scale
at the meeting start. A smaller checkpoint reaching a later odd state gives
the comparison, including when `x` is not itself a checkpoint. -/
theorem LeastFailingReturn.component_floor {n x : ℕ} (h : LeastFailingReturn n)
    (hx : 0 < x) (hmeet : Meet n x) : n + 1 ≤ 16 * (x + 1) := by
  obtain hc | ⟨j, z, hj, ho, ht, hb⟩ := finds_two_mod_three x hx
  · obtain ⟨t, he⟩ := hmeet.reachesOne_iff.mpr hc
    exact False.elim (h.avoids_one t he)
  obtain ⟨p, s, hp5, hps, hsize⟩ := bounded_ancestor_of_two_mod_three ho ht
  have hxp : Meet x p := ⟨j, s, hj.trans hps.symm⟩
  have hnp : n ≤ p := by
    by_contra! hsmall
    have hc := h.smaller_finish p hsmall hp5
    obtain ⟨t, he⟩ := hmeet.reachesOne_iff.mpr (hxp.reachesOne_iff.mpr hc)
    exact h.avoids_one t he
  omega

/-- An odd state congruent to one modulo three shares its future with the
checkpoint `4m+1`. -/
private theorem meets_four_mul_add_one {m : ℕ} (hm : m % 2 = 1) : Meet m (4*m+1) := by
  refine ⟨1, 3, ?_⟩
  change collatzStep m = (collatzStep^[3]) (4*m+1)
  rw [three_steps_four_one]
  simp [collatzStep, Nat.even_iff, hm]

/-- At a least failing checkpoint the first exact mark can only be 2, 3
or 5. A mark at least six would violate the component floor. For mark four
the smaller checkpoint `4m+1` meets the odd endpoint `m`. -/
theorem LeastFailingReturn.first_cut_choices {n k m : ℕ} (h : LeastFailingReturn n)
    (hs : History 3 n [k] m) : k = 2 ∨ k = 3 ∨ k = 5 := by
  have h5 := h.at_five
  have hm := hs.end_odd
  have hc : 3*n+1 = 2^k*m := by
    cases hs with
    | cons _ _ eq tail => cases tail; exact eq
  have hmeet : Meet n m := ⟨_, 0, hs.ordinary⟩
  have hk2 : 2 ≤ k := by
    by_contra! hsmall
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · simp at hc; omega
    · change 3*n+1 = 2*m at hc; omega
  have hk6 : k < 6 := by
    by_contra! hlarge
    have h64 : 64 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) hlarge
    have h64dvd : 64 ∣ 3*n+1 := hc ▸ (pow_dvd_pow 2 hlarge).trans (dvd_mul_right _ _)
    obtain ⟨q, hq⟩ := h64dvd
    have hmin : 65 ≤ n := by omega
    have hbound := Nat.mul_le_mul_right m h64
    have hf := h.component_floor (by omega : 0 < m) hmeet
    omega
  by_cases hk4 : k = 4
  · subst k
    change 3*n+1 = 16*m at hc
    have hm1 : m ≠ 1 := fun he ↦ h.avoids_one _ (hs.ordinary.trans he)
    have hn : 4*m+1 < n := by omega
    have hp : (4*m+1) % 12 = 5 := by omega
    obtain ⟨t, he⟩ := hmeet.reachesOne_iff.mpr
      ((meets_four_mul_add_one hm).reachesOne_iff.mpr (h.smaller_finish _ hn hp))
    exact False.elim (h.avoids_one t he)
  · omega

/-- A smaller expanding word also excludes a family with only one factor of
three in the shifted endpoint: `89 + 96q` reaches `101 + 108q`. -/
theorem ancestors_at_101 (q : ℕ) :
    History 3 (89 + 96 * q) [2, 1] (101 + 108 * q) := by
  have h : History 3 89 [2, 1] 101 := replay_iff.mp (by decide)
  have ht := h.translate (by decide) (6 * q)
  change History 3 (89 + 16 * (6 * q)) [2, 1] (101 + 18 * (6 * q)) at ht
  convert ht using 1 <;> ring

theorem LeastFailingReturn.outside_101 {n : ℕ} (h : LeastFailingReturn n) : n % 108 ≠ 101 := by
  intro hn
  obtain ⟨q, hq⟩ : ∃ q, n = 101 + 108 * q := ⟨n / 108, by omega⟩
  have hm : Meet n (89 + 96 * q) := ⟨0, 5, by rw [hq]; exact (ancestors_at_101 q).ordinary.symm⟩
  exact h.no_smaller_meeting (by omega) (by omega) hm

/-- Two spent one-cuts after the first mark lead from a smaller checkpoint
at 137 modulo 192 to its partner at 233 modulo 324. -/
theorem ancestors_at_233 (q : ℕ) :
    History 3 (137 + 192 * q) [2, 1, 1] (233 + 324 * q) := by
  have h : History 3 137 [2, 1, 1] 233 := replay_iff.mp (by decide)
  have ht := h.translate (by decide) (6 * q)
  change History 3 (137 + 32 * (6 * q)) [2, 1, 1] (233 + 54 * (6 * q)) at ht
  convert ht using 1 <;> ring

theorem LeastFailingReturn.outside_233 {n : ℕ} (h : LeastFailingReturn n) : n % 324 ≠ 233 := by
  intro hn
  obtain ⟨q, hq⟩ : ∃ q, n = 233 + 324 * q := ⟨n / 324, by omega⟩
  have hm : Meet n (137 + 192 * q) := ⟨0, 7, by rw [hq]; exact (ancestors_at_233 q).ordinary.symm⟩
  exact h.no_smaller_meeting (by omega) (by omega) hm

/-- Every checkpoint at 593 modulo 972 has a strictly smaller checkpoint
ancestor. One exact two-cut and three one-cuts reach it in nine steps. -/
theorem ancestors_at_593 (q : ℕ) :
    History 3 (233 + 384 * q) [2, 1, 1, 1] (593 + 972 * q) := by
  have h : History 3 233 [2, 1, 1, 1] 593 := replay_iff.mp (by decide)
  have ht := h.translate (by decide) (6 * q)
  change History 3 (233 + 64 * (6 * q)) [2, 1, 1, 1] (593 + 162 * (6 * q)) at ht
  convert ht using 1 <;> ring

theorem LeastFailingReturn.outside_593 {n : ℕ} (h : LeastFailingReturn n) : n % 972 ≠ 593 := by
  intro hn
  obtain ⟨q, hq⟩ : ∃ q, n = 593 + 972 * q := ⟨n / 972, by omega⟩
  have hm : Meet n (233 + 384 * q) := ⟨0, 9, by rw [hq]; exact (ancestors_at_593 q).ordinary.symm⟩
  exact h.no_smaller_meeting (by omega) (by omega) hm

end CollatzMarks
