import CollatzMarks.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic

/-! Exact finite histories of odd-to-odd steps for the map `n ↦ a * n + 1`. -/

namespace CollatzMarks

/-- Each transition lands on an odd integer after precisely the recorded positive number
of divisions by two. A history may stop at any odd endpoint. -/
inductive History (a : ℕ) : ℕ → List ℕ → ℕ → Prop where
  | nil {n : ℕ} (odd : n % 2 = 1) : History a n [] n
  | cons {n m z k : ℕ} {w : List ℕ} (odd : n % 2 = 1) (pos : 0 < k)
      (cut : a * n + 1 = 2 ^ k * m) (tail : History a m w z) :
      History a n (k :: w) z

theorem History.start_odd {a n z w} (h : History a n w z) : n % 2 = 1 := by
  cases h <;> assumption

theorem History.end_odd {a n z w} (h : History a n w z) : z % 2 = 1 := by
  induction h <;> assumption

theorem History.cuts_positive {a n z w} (h : History a n w z) : ∀ k ∈ w, 0 < k := by
  induction h with
  | nil => simp
  | cons _ hk _ _ ih => simpa using And.intro hk ih

/-- The constant term in the numerator after the ordered cuts. -/
def offset (a : ℕ) : List ℕ → ℕ
  | [] => 0
  | k :: w => a ^ w.length + 2 ^ k * offset a w

def numerator (a n : ℕ) (w : List ℕ) : ℕ := a ^ w.length * n + offset a w

theorem numerator_cons (a n k : ℕ) (w : List ℕ) :
    numerator a n (k :: w) = a ^ w.length * (a * n + 1) + 2 ^ k * offset a w := by
  simp only [numerator, List.length_cons, pow_succ, offset]
  ring

theorem History.affine {a n w z} (h : History a n w z) :
    2 ^ w.sum * z = numerator a n w := by
  induction h with
  | nil => simp [numerator, offset]
  | cons _ _ hcut _ ih =>
    rw [List.sum_cons, pow_add, Nat.mul_assoc, ih, numerator_cons, hcut]
    unfold numerator
    ring

/-- With an odd multiplier, the endpoint equation and an odd endpoint recover every
intermediate cut. Coprimality prevents a missing factor of two from hiding in the multiplier. -/
theorem history_of_affine {a n z : ℕ} {w : List ℕ} (ha : a % 2 = 1)
    (hw : ∀ k ∈ w, 0 < k) (hz : z % 2 = 1) (heq : 2 ^ w.sum * z = numerator a n w) :
    History a n w z := by
  induction w generalizing n with
  | nil =>
    have hn : z = n := by simpa [numerator, offset] using heq
    subst n
    exact .nil hz
  | cons k w ih =>
    obtain ⟨hk, htail⟩ := List.forall_mem_cons.mp hw
    rw [List.sum_cons, pow_add, Nat.mul_assoc, numerator_cons] at heq
    have hd : 2 ^ k ∣ a ^ w.length * (a * n + 1) := by
      have hsum : 2 ^ k ∣ a ^ w.length * (a * n + 1) + 2 ^ k * offset a w :=
        heq ▸ dvd_mul_right _ _
      exact (Nat.dvd_add_left (dvd_mul_right _ _)).mp hsum
    have hcop : Nat.Coprime (2 ^ k) (a ^ w.length) :=
      ((Nat.coprime_two_left.mpr (Nat.odd_iff.mpr ha)).pow_left k).pow_right _
    obtain ⟨m, hm⟩ := hcop.dvd_of_dvd_mul_left hd
    have htailEq : 2 ^ w.sum * z = numerator a m w := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos k)
      calc 2 ^ k * (2 ^ w.sum * z) = _ := heq
           _ = 2 ^ k * numerator a m w := by rw [hm]; unfold numerator; ring
    have heven : (a * n + 1) % 2 = 0 :=
      Nat.dvd_iff_mod_eq_zero.mp (hm ▸ (dvd_pow_self 2 (Nat.ne_of_gt hk)).trans (dvd_mul_right _ _))
    rw [Nat.add_mod, Nat.mul_mod, ha, Nat.one_mul] at heven
    exact .cons (by omega) hk hm (ih htail htailEq)

/-- A single endpoint residue decides whether the entire prescribed positive word occurs. -/
theorem exists_history_iff {a n : ℕ} {w : List ℕ} (ha : a % 2 = 1)
    (hw : ∀ k ∈ w, 0 < k) :
    (∃ z, History a n w z) ↔ numerator a n w ≡ 2 ^ w.sum [MOD 2 ^ (w.sum + 1)] := by
  constructor
  · rintro ⟨z, h⟩
    have hz : z ≡ 1 [MOD 2] := h.end_odd
    simpa only [pow_succ, Nat.mul_one, h.affine] using hz.mul_left' (2 ^ w.sum)
  · intro h
    let q := 2 ^ w.sum
    let p := numerator a n w
    have hq : 0 < q := Nat.two_pow_pos _
    have hrem : p % (q * 2) = q := by
      change p % (q * 2) = q % (q * 2) at h
      rwa [Nat.mod_eq_of_lt (by omega : q < q * 2)] at h
    refine ⟨1 + 2 * (p / (q * 2)), history_of_affine ha hw (by omega) ?_⟩
    change q * (1 + 2 * (p / (q * 2))) = p
    have hp := Nat.mod_add_div p (q * 2)
    rw [hrem] at hp
    calc _ = q + q * 2 * (p / (q * 2)) := by ring
         _ = p := hp

/-- An executable checker for an exact cut word. -/
def replay (a : ℕ) : List ℕ → ℕ → Option ℕ
  | [], n => if n % 2 = 1 then some n else none
  | k :: w, n =>
    if n % 2 = 1 ∧ 0 < k ∧ 2 ^ k ∣ a * n + 1 then
      replay a w ((a * n + 1) / 2 ^ k)
    else none

theorem replay_iff {a n z w} : replay a w n = some z ↔ History a n w z := by
  induction w generalizing n with
  | nil =>
    constructor
    · intro h
      simp only [replay] at h
      split at h
      · cases h; exact .nil ‹_›
      · contradiction
    · rintro ⟨h⟩
      simp [replay, h]
  | cons k w ih =>
    constructor
    · intro h
      simp only [replay] at h
      split at h
      · obtain ⟨hn, hk, hd⟩ := ‹_ ∧ _ ∧ _›
        exact .cons hn hk (Nat.mul_div_cancel' hd).symm (ih.mp h)
      · contradiction
    · intro h
      cases h with
      | cons hn hk hm tail =>
        have hd : 2 ^ k ∣ a * n + 1 := ⟨_, hm⟩
        simp only [replay, hn, hk, hd, and_self, if_true]
        rw [hm, Nat.mul_div_cancel_left _ (Nat.two_pow_pos k)]
        exact ih.mpr tail
end CollatzMarks
