import CollatzMarks.Starts
import CollatzMarks.Repetition

/-! Finite starting residues along an infinite proposed history. Boundedness of their
integer representatives is exactly the condition for a single positive ordinary start. -/

namespace CollatzMarks

def cutPrefix (c : ℕ → ℕ) (t : ℕ) : List ℕ := (List.range t).map c

theorem cutPrefix_succ (c : ℕ → ℕ) (t : ℕ) :
    cutPrefix c (t + 1) = cutPrefix c t ++ [c t] := by simp [cutPrefix, List.range_succ]

private theorem prefix_pos {c : ℕ → ℕ} (hc : ∀ i, 0 < c i) (t : ℕ) :
    ∀ k ∈ cutPrefix c t, 0 < k := by
  intro k hk
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hk
  exact hc i

/-- The unique representative between zero (included) and `2^(K+1)` (excluded). Its
actual history makes it odd, hence positive. -/
noncomputable def prefixRepresentative {a : ℕ} (ha : a % 2 = 1) {c : ℕ → ℕ}
    (hc : ∀ i, 0 < c i) (t : ℕ) : ℕ :=
  (unique_start_residue ha (cutPrefix c t) (prefix_pos hc t)).exists.choose

private theorem representative_spec {a : ℕ} (ha : a % 2 = 1) {c : ℕ → ℕ}
    (hc : ∀ i, 0 < c i) (t : ℕ) :
    prefixRepresentative ha hc t < 2 ^ ((cutPrefix c t).sum + 1) ∧
      ∃ z, History a (prefixRepresentative ha hc t) (cutPrefix c t) z :=
  (unique_start_residue ha (cutPrefix c t) (prefix_pos hc t)).exists.choose_spec

theorem History.start_mod_prefix {a n z t : ℕ} {c : ℕ → ℕ} (h : History a n (cutPrefix c t) z)
    (ha : a % 2 = 1) (hc : ∀ i, 0 < c i) :
    n % 2 ^ ((cutPrefix c t).sum + 1) = prefixRepresentative ha hc t := by
  obtain ⟨hlt, _, hrep⟩ := representative_spec ha hc t
  have hmod := (hrep.same_start_iff ha).mp ⟨z, h⟩
  exact (show n % _ = prefixRepresentative ha hc t % _ from hmod).trans (Nat.mod_eq_of_lt hlt)

private theorem shorten_prefix {a n u v : ℕ} {c : ℕ → ℕ} (huv : u ≤ v)
    (h : ∃ z, History a n (cutPrefix c v) z) : ∃ z, History a n (cutPrefix c u) z := by
  induction v with
  | zero =>
    obtain rfl : u = 0 := by omega
    exact h
  | succ v ih =>
    by_cases he : u = v + 1
    · simpa [he] using h
    · obtain ⟨z, hz⟩ := h
      rw [cutPrefix_succ] at hz
      obtain ⟨m, hpre, _⟩ := history_append_iff.mp hz
      exact ih (by omega) ⟨m, hpre⟩

theorem representatives_monotone {a : ℕ} (ha : a % 2 = 1) {c : ℕ → ℕ}
    (hc : ∀ i, 0 < c i) : Monotone (prefixRepresentative ha hc) := by
  intro u v huv
  obtain ⟨z, hz⟩ := shorten_prefix huv (representative_spec ha hc v).2
  rw [← hz.start_mod_prefix ha hc]
  exact Nat.mod_le _ _

/-- Bounded prefix representatives stabilize at a positive integer that realizes every
prefix. Conversely a genuine start bounds all its representatives by itself. -/
theorem bounded_representatives_iff {a : ℕ} (ha : a % 2 = 1) {c : ℕ → ℕ} (hc : ∀ i, 0 < c i) :
    (∃ B, ∀ t, prefixRepresentative ha hc t ≤ B) ↔
      ∃ n : ℕ, 0 < n ∧ ∀ t, ∃ z, History a n (cutPrefix c t) z := by
  classical
  constructor
  · intro hB
    let B := Nat.find hB
    have hle : ∀ t, prefixRepresentative ha hc t ≤ B := Nat.find_spec hB
    obtain ⟨z, h0⟩ := (representative_spec ha hc 0).2
    have hp := h0.start_odd
    have hpB : 0 < B := by have := hle 0; omega
    have attained : ∃ t, prefixRepresentative ha hc t = B := by
      by_contra hn
      have hsmall (t : ℕ) : prefixRepresentative ha hc t ≤ B - 1 := by
        have ht := hle t
        have hne : prefixRepresentative ha hc t ≠ B := fun eq ↦ hn ⟨t, eq⟩
        omega
      exact Nat.find_min hB (show B - 1 < B by omega) hsmall
    obtain ⟨t₀, ht₀⟩ := attained
    refine ⟨B, hpB, fun t ↦ ?_⟩
    rcases le_total t t₀ with h | h
    · rw [← ht₀]
      exact shorten_prefix h (representative_spec ha hc t₀).2
    · have he : prefixRepresentative ha hc t = B :=
        le_antisymm (hle t) (ht₀ ▸ representatives_monotone ha hc h)
      rw [← he]
      exact (representative_spec ha hc t).2
  · rintro ⟨n, _, hn⟩
    refine ⟨n, fun t ↦ ?_⟩
    obtain ⟨z, hz⟩ := hn t
    rw [← hz.start_mod_prefix ha hc]
    exact Nat.mod_le _ _

end CollatzMarks
