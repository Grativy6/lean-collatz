import CollatzMarks.Words

/-! For a fixed odd start, a nonempty exact cut word preserves one residue class
of odd multipliers, even when their endpoints differ. -/

namespace CollatzMarks

private theorem pow_difference {a d : ℕ} (ha : a ≡ 1 [MOD 2]) (hc : a + d ≡ 1 [MOD 2]) (t : ℕ) :
    ∃ u, (a + d) ^ t = a ^ t + d * u ∧ u ≡ t [MOD 2] := by
  induction t with
  | zero => exact ⟨0, by simp, Nat.ModEq.rfl⟩
  | succ t ih =>
    obtain ⟨u, hu, hpar⟩ := ih
    refine ⟨(a + d) * u + a ^ t, ?_, ?_⟩
    · rw [pow_succ, pow_succ, hu]; ring
    · simpa using (hc.mul hpar).add (ha.pow t)

private theorem offset_difference {a d : ℕ} (ha : a ≡ 1 [MOD 2]) (hc : a + d ≡ 1 [MOD 2])
    (w : List ℕ) : ∃ u, offset (a + d) w = offset a w + d * u := by
  induction w with
  | nil => exact ⟨0, by simp [offset]⟩
  | cons k w ih =>
    obtain ⟨u, hu⟩ := ih
    obtain ⟨v, hv, _⟩ := pow_difference ha hc w.length
    refine ⟨v + 2 ^ k * u, ?_⟩
    simp only [offset, hv, hu]
    ring

/-- The divided difference is odd: the two highest powers contribute consecutive exponents
modulo two, and the first positive cut makes all lower terms even. -/
private theorem numerator_difference {a d n k : ℕ} (ha : a ≡ 1 [MOD 2])
    (hc : a + d ≡ 1 [MOD 2]) (hn : n ≡ 1 [MOD 2]) (hk : 0 < k) (w : List ℕ) :
    ∃ u, numerator (a + d) n (k :: w) = numerator a n (k :: w) + d * u ∧
      u ≡ 1 [MOD 2] := by
  obtain ⟨u, hu, hpu⟩ := pow_difference ha hc (w.length + 1)
  obtain ⟨v, hv, hpv⟩ := pow_difference ha hc w.length
  obtain ⟨t, ht⟩ := offset_difference ha hc w
  refine ⟨u * n + v + 2 ^ k * t, ?_, ?_⟩
  · simp only [numerator, offset, List.length_cons, hu, hv, ht]
    ring
  · have he : 2 ^ k ≡ 0 [MOD 2] := Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self 2 hk.ne')
    have hp : u * n + v + 2 ^ k * t ≡ w.length + 1 + w.length [MOD 2] := by
      simpa using ((hpu.mul hn).add hpv).add (he.mul (Nat.ModEq.refl t))
    apply hp.trans
    unfold Nat.ModEq
    omega

private theorem shift_modEq (x d M : ℕ) : x ≡ x + d [MOD M] ↔ M ∣ d := by
  rw [Nat.modEq_iff_dvd' (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

private theorem numerator_modEq_add {a d n k : ℕ} (ha : a ≡ 1 [MOD 2])
    (hc : a + d ≡ 1 [MOD 2]) (hn : n ≡ 1 [MOD 2]) (hk : 0 < k) (w : List ℕ) (r : ℕ) :
    numerator a n (k :: w) ≡ numerator (a + d) n (k :: w) [MOD 2 ^ r] ↔
      a ≡ a + d [MOD 2 ^ r] := by
  obtain ⟨u, hu, hodd⟩ := numerator_difference ha hc hn hk w
  have hcop : Nat.Coprime (2 ^ r) u := (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hodd)).pow_left _
  rw [hu, shift_modEq, shift_modEq]
  exact ⟨hcop.dvd_of_dvd_mul_right, fun h ↦ h.trans (dvd_mul_right _ _)⟩

theorem numerator_modEq_iff {a c n k : ℕ} (ha : a ≡ 1 [MOD 2]) (hc : c ≡ 1 [MOD 2])
    (hn : n ≡ 1 [MOD 2]) (hk : 0 < k) (w : List ℕ) (r : ℕ) :
    numerator a n (k :: w) ≡ numerator c n (k :: w) [MOD 2 ^ r] ↔ a ≡ c [MOD 2 ^ r] := by
  rcases le_total a c with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    exact numerator_modEq_add ha hc hn hk w r
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have he := numerator_modEq_add hc ha hn hk w r
    exact ⟨fun h ↦ (he.mp h.symm).symm, fun h ↦ (he.mpr h.symm).symm⟩

/-- A second positive odd multiplier makes the same nonempty list of exact cuts at the
same start precisely when it agrees modulo twice the accumulated power of two. -/
theorem History.same_word_iff {a c n z : ℕ} {w : List ℕ} (h : History a n w z)
    (hne : w ≠ []) (ha : a % 2 = 1) (hc : c % 2 = 1) :
    (∃ y, History c n w y) ↔ c ≡ a [MOD 2 ^ (w.sum + 1)] := by
  cases w with
  | nil => contradiction
  | cons k w =>
    have pos := h.cuts_positive
    have hres := (exists_history_iff ha pos).mp ⟨_, h⟩
    have he := numerator_modEq_iff (a := c) (c := a) hc ha h.start_odd
      (pos k (by simp)) w ((k :: w).sum + 1)
    rw [exists_history_iff hc pos]
    exact ⟨fun h' ↦ he.mp (h'.trans hres.symm), fun h' ↦ (he.mpr h').trans hres⟩

end CollatzMarks
