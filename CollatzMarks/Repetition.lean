import CollatzMarks.Words

/-! A complete number of repetitions of a fixed cut word can be checked by divisibility
of one signed integer. A word that repeats forever must give an actual finite cycle. -/

namespace CollatzMarks

theorem History.append {a n m z : ℕ} {u v : List ℕ} (h : History a n u m)
    (g : History a m v z) : History a n (u ++ v) z := by
  induction h with
  | nil => exact g
  | cons hn hk hc _ ih => exact .cons hn hk hc (ih g)

theorem history_append_iff {a n z : ℕ} {u v : List ℕ} :
    History a n (u ++ v) z ↔ ∃ m, History a n u m ∧ History a m v z := by
  constructor
  · intro h
    induction u generalizing n with
    | nil => exact ⟨n, .nil h.start_odd, h⟩
    | cons k u ih =>
      cases h with
      | cons hn hk hc tail =>
        obtain ⟨m, hu, hv⟩ := ih tail
        exact ⟨m, .cons hn hk hc hu, hv⟩
  · rintro ⟨m, hu, hv⟩
    exact hu.append hv

def copies (w : List ℕ) : ℕ → List ℕ
  | 0 => []
  | r + 1 => w ++ copies w r

/-- For a block with denominator `Q`, multiplier `A` and offset `S`, the fixed-point
defect is `(Q - A) * n - S`. Keeping the sign permits expanding as well as contracting blocks. -/
def blockDefect (a : ℕ) (w : List ℕ) (n : ℕ) : ℤ :=
  ((2 : ℤ) ^ w.sum - (a : ℤ) ^ w.length) * n - offset a w

private theorem blockDefect_eq (a n : ℕ) (w : List ℕ) :
    blockDefect a w n = ((2 ^ w.sum * n : ℕ) : ℤ) - (numerator a n w : ℤ) := by
  simp only [blockDefect, numerator, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add]
  ring

/-- One actual copy transports the absolute defect by the ratio `A / Q`, without division. -/
theorem History.abs_defect_transport {a n z : ℕ} {w : List ℕ} (h : History a n w z) :
    2 ^ w.sum * (blockDefect a w z).natAbs =
      a ^ w.length * (blockDefect a w n).natAbs := by
  have hZ : (2 : ℤ) ^ w.sum * z = (a : ℤ) ^ w.length * n + offset a w := by
    exact_mod_cast h.affine
  have ht := defect_transport ((a : ℤ) ^ w.length) ((2 : ℤ) ^ w.sum) (offset a w) n z hZ
  simpa [blockDefect, Int.natAbs_mul, Int.natAbs_pow] using
    congrArg Int.natAbs ht

private theorem one_copy_iff {a n : ℕ} {w : List ℕ} (ha : a % 2 = 1) (hn : n % 2 = 1)
    (hw : ∀ k ∈ w, 0 < k) :
    (∃ z, History a n w z) ↔ 2 ^ (w.sum + 1) ∣ (blockDefect a w n).natAbs := by
  have hodd : n ≡ 1 [MOD 2] := hn
  have hQ : 2 ^ w.sum * n ≡ 2 ^ w.sum [MOD 2 ^ (w.sum + 1)] := by
    simpa only [pow_succ, Nat.mul_one] using hodd.mul_left' (2 ^ w.sum)
  rw [exists_history_iff ha hw, ← Int.natCast_dvd, blockDefect_eq, ← Nat.modEq_iff_dvd]
  exact ⟨fun h ↦ h.trans hQ.symm, fun h ↦ h.trans hQ⟩

private theorem charge_next_copy {a n m : ℕ} {w : List ℕ} (ha : a % 2 = 1)
    (h : History a n w m) (s : ℕ) :
    2 ^ (w.sum + s) ∣ (blockDefect a w n).natAbs ↔
      2 ^ s ∣ (blockDefect a w m).natAbs := by
  have hcop : (2 ^ (w.sum + s)).Coprime (a ^ w.length) :=
    ((Nat.coprime_two_left.mpr (Nat.odd_iff.mpr ha)).pow_left _).pow_right _
  calc
    _ ↔ 2 ^ (w.sum + s) ∣ a ^ w.length * (blockDefect a w n).natAbs :=
      ⟨fun hd ↦ hd.trans (dvd_mul_left _ _), hcop.dvd_of_dvd_mul_left⟩
    _ ↔ _ := by
      rw [← h.abs_defect_transport, pow_add, mul_dvd_mul_iff_left (Nat.ne_of_gt (Nat.two_pow_pos w.sum))]

/-- For positive `r + 1`, the budget needed for that many consecutive copies is exactly
`(r + 1) * w.sum + 1` factors of two in the defect. Zero is divisible by every power. -/
theorem copies_iff {a n : ℕ} {w : List ℕ} (ha : a % 2 = 1)
    (hn : n % 2 = 1) (hw : ∀ k ∈ w, 0 < k) (r : ℕ) :
    (∃ z, History a n (copies w (r + 1)) z) ↔
      2 ^ ((r + 1) * w.sum + 1) ∣ (blockDefect a w n).natAbs := by
  induction r generalizing n with
  | zero => simpa [copies] using one_copy_iff ha hn hw
  | succ r ih =>
    let s := (r + 1) * w.sum + 1
    have h_exp : (r + 1 + 1) * w.sum + 1 = w.sum + s := by dsimp [s]; ring
    rw [h_exp, copies]
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨m, hnm, hmz⟩ := history_append_iff.mp hz
      exact (charge_next_copy ha hnm s).mpr ((ih hnm.end_odd).mp ⟨z, hmz⟩)
    · intro hd
      have hfirst : 2 ^ (w.sum + 1) ∣ (blockDefect a w n).natAbs :=
        (pow_dvd_pow 2 (by dsimp [s]; omega : w.sum + 1 ≤ w.sum + s)).trans hd
      obtain ⟨m, hnm⟩ := (one_copy_iff ha hn hw).mpr hfirst
      obtain ⟨z, hmz⟩ := (ih hnm.end_odd).mpr ((charge_next_copy ha hnm s).mp hd)
      exact ⟨z, hnm.append hmz⟩

/-- Arbitrarily many copies from the same odd start force a return to that very start.
This leaves the existence of nontrivial cycles open. -/
theorem forever_copies_iff_returns {a n : ℕ} {w : List ℕ} (ha : a % 2 = 1)
    (hn : n % 2 = 1) (hw : ∀ k ∈ w, 0 < k) (hK : 0 < w.sum) :
    (∀ r, ∃ z, History a n (copies w r) z) ↔ History a n w n := by
  constructor
  · intro hall
    let d := (blockDefect a w n).natAbs
    have hzero : d = 0 := by
      by_contra h
      have hd : 2 ^ ((d + 1) * w.sum + 1) ∣ d :=
        (copies_iff ha hn hw d).mp (hall (d + 1))
      have h_le := Nat.le_of_dvd (Nat.pos_of_ne_zero h) hd
      have h_exp : d ≤ (d + 1) * w.sum + 1 := by
        have := Nat.le_mul_of_pos_right (d + 1) hK
        omega
      exact (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) h_exp)).not_ge h_le
    have hdZ : blockDefect a w n = 0 := Int.natAbs_eq_zero.mp hzero
    rw [blockDefect_eq, sub_eq_zero] at hdZ
    apply history_of_affine ha hw hn
    exact_mod_cast hdZ
  · intro h r
    refine ⟨n, ?_⟩
    induction r with
    | zero => exact .nil hn
    | succ r ih => exact h.append ih

end CollatzMarks
