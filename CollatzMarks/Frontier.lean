import CollatzMarks.Descent
import CollatzMarks.Streams
import Mathlib.Data.Nat.Factorization.Basic

/-! The infinite-word formulation of the open problem. This file proves the equivalence
in both directions. It does not assume that a bounded stream has a constant tail. -/

namespace CollatzMarks

/-- An infinite sequence of positive cuts eventually consists entirely of two-cuts. -/
def EndsInTwos (c : ℕ → ℕ) : Prop := ∃ T, ∀ t ≥ T, c t = 2

/-- Open claim about a bounded sequence of least positive prefix representatives. -/
def BoundedStreamsEndInTwos : Prop :=
  ∀ (c : ℕ → ℕ) (hc : ∀ i, 0 < c i),
    (∃ B, ∀ t, prefixRepresentative (a := 3) (by decide) hc t ≤ B) → EndsInTwos c

private theorem orbit_one (t : ℕ) :
    (collatzStep^[t]) 1 = 1 ∨ (collatzStep^[t]) 1 = 2 ∨ (collatzStep^[t]) 1 = 4 := by
  induction t with
  | zero => exact Or.inl rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h | h <;> rw [h] <;> simp [one_cycle.1, one_cycle.2.1, one_cycle.2.2]

private theorem odd_after_one {n j m z : ℕ} (hr : (collatzStep^[m]) n = 1)
    (hj : m ≤ j) (hz : (collatzStep^[j]) n = z) (ho : z % 2 = 1) : z = 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_comm m d, Function.iterate_add_apply, hr] at hz
  have hf := orbit_one d
  rw [hz] at hf
  omega

private theorem ends_of_converges {n m : ℕ} {c : ℕ → ℕ} (hr : (collatzStep^[m]) n = 1)
    (hc : ∀ t, ∃ z, History 3 n (cutPrefix c t) z) : EndsInTwos c := by
  refine ⟨m, fun t ht ↦ ?_⟩
  have at_one {s z} (hs : m ≤ s) (h : History 3 n (cutPrefix c s) z) : z = 1 := by
    apply odd_after_one hr _ h.ordinary h.end_odd
    simpa [cutPrefix] using hs.trans (Nat.le_add_right s ((cutPrefix c s).sum))
  obtain ⟨z, hz⟩ := hc (t + 1)
  have ez := at_one (by omega : m ≤ t + 1) hz
  rw [cutPrefix_succ] at hz
  obtain ⟨y, hy, hyz⟩ := history_append_iff.mp hz
  have ey := at_one ht hy
  have hcEq := hyz.affine
  rw [ey, ez] at hcEq
  have hp : 2 ^ (c t) = 2 ^ 2 := by simpa [numerator, offset] using hcEq
  exact Nat.pow_right_injective (by decide : 1 < 2) hp

private theorem prefix_of_twos {c : ℕ → ℕ} {T : ℕ} (h : ∀ t ≥ T, c t = 2) (r : ℕ) :
    cutPrefix c (T + r) = cutPrefix c T ++ List.replicate r 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.add_succ, cutPrefix_succ, ih, h _ (by omega), List.append_assoc, List.replicate_succ']

private theorem copies_two_eq (r : ℕ) : copies [2] r = List.replicate r 2 := by
  induction r with
  | zero => rfl
  | succ r ih => simp [copies, ih, List.replicate_succ]

private theorem converges_of_ends {n : ℕ} {c : ℕ → ℕ} (h : EndsInTwos c)
    (hc : ∀ t, ∃ z, History 3 n (cutPrefix c t) z) : ∃ k, (collatzStep^[k]) n = 1 := by
  obtain ⟨T, hT⟩ := h
  obtain ⟨m, hm⟩ := hc T
  have hforever (r : ℕ) : ∃ z, History 3 m (copies [2] r) z := by
    obtain ⟨z, hz⟩ := hc (T + r)
    rw [prefix_of_twos hT, ← copies_two_eq] at hz
    obtain ⟨u, hu, huz⟩ := history_append_iff.mp hz
    have he : u = m := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _)
      (hu.affine.trans hm.affine.symm)
    exact ⟨z, he ▸ huz⟩
  have hfixed := (forever_copies_iff_returns (a := 3) (w := [2]) (by decide) hm.end_odd
    (by simp) (by decide)).mp hforever
  have heq : 4 * m = 3 * m + 1 := by simpa [numerator, offset] using hfixed.affine
  exact ⟨_, hm.ordinary.trans (by omega)⟩

private theorem stream_of_odd {n : ℕ} (hn : n % 2 = 1) :
    ∃ c : ℕ → ℕ, (∀ t, 0 < c t) ∧ ∀ t, ∃ z, History 3 n (cutPrefix c t) z := by
  let S := {m : ℕ // m % 2 = 1}
  have expansion (x : S) : ∃ (k : ℕ) (y : S), 0 < k ∧ 3 * x.val + 1 = 2 ^ k * y.val := by
    obtain ⟨k, y, hy, he⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : 3 * x.val + 1 ≠ 0)
    have hyo := Nat.odd_iff.mp hy
    refine ⟨k, ⟨y, hyo⟩, ?_, he⟩
    by_contra! hzero
    have : k = 0 := by omega
    rw [this, pow_zero, Nat.one_mul] at he
    have := x.property
    omega
  choose k y hk hy using expansion
  let state : ℕ → S := Nat.rec ⟨n, hn⟩ (fun _ x ↦ y x)
  let c : ℕ → ℕ := fun t ↦ k (state t)
  refine ⟨c, fun t ↦ hk (state t), fun t ↦ ⟨(state t).val, ?_⟩⟩
  induction t with
  | zero => exact .nil hn
  | succ t ih =>
    rw [cutPrefix_succ]
    exact ih.append (.cons (state t).property (hk _) (hy _) (.nil (state (t+1)).property))

/-- A convergent odd start admits a finite exact odd-to-odd history to one. -/
theorem history_to_one {n : ℕ} (ho : n%2=1) (h : ∃ t, (collatzStep^[t]) n = 1) :
    ∃ w, History 3 n w 1 := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨c,_,hc⟩ := stream_of_odd ho
  obtain ⟨z,hz⟩ := hc t
  have hl : t ≤ (cutPrefix c t).length + (cutPrefix c t).sum := by
    simpa only [cutPrefix,List.length_map,List.length_range] using Nat.le_add_right t (cutPrefix c t).sum
  exact ⟨_, (odd_after_one ht hl hz.ordinary hz.end_odd) ▸ hz⟩

/-- The original conjecture is equivalent to an assertion about infinite cut streams. An
unbounded representative sequence cannot be the history of an ordinary positive start. -/
theorem collatz_iff_bounded_streams : CollatzTarget ↔ BoundedStreamsEndInTwos := by
  constructor
  · intro h c hc hb
    obtain ⟨n, hn, hr⟩ := (bounded_representatives_iff (a := 3) (by decide) hc).mp hb
    obtain ⟨k, hk⟩ := h n hn
    exact ends_of_converges hk hr
  · intro h n hn
    obtain ⟨k, m, hm, he⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
    obtain ⟨c, hc, hr⟩ := stream_of_odd (Nat.odd_iff.mp hm)
    have hpos : 0 < m := by have := Nat.odd_iff.mp hm; omega
    have hb := (bounded_representatives_iff (a := 3) (by decide) hc).mpr ⟨m, hpos, hr⟩
    obtain ⟨t, ht⟩ := converges_of_ends (h c hc hb) hr
    exact ⟨t + k, by rw [Function.iterate_add_apply, he, halve_pow, ht]⟩

end CollatzMarks
