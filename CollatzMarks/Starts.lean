import CollatzMarks.Words
import Mathlib.Data.ZMod.Basic

/-! A finite positive cut word at an odd multiplier specifies exactly one starting
residue modulo twice its accumulated power of two. -/

namespace CollatzMarks

/-- Starting values for the same word form one residue class, including the empty word
(which just specifies an odd starting value). -/
theorem History.same_start_iff {a n m z : ℕ} {w : List ℕ} (h : History a n w z)
    (ha : a % 2 = 1) :
    (∃ y, History a m w y) ↔ m ≡ n [MOD 2 ^ (w.sum + 1)] := by
  have hw := h.cuts_positive
  have hx := (exists_history_iff ha hw).mp ⟨z, h⟩
  have hc : (2 ^ (w.sum + 1)).Coprime (a ^ w.length) :=
    ((Nat.coprime_two_left.mpr (Nat.odd_iff.mpr ha)).pow_left _).pow_right _
  rw [exists_history_iff ha hw]
  constructor
  · intro hm
    have he := hm.trans hx.symm
    exact Nat.ModEq.cancel_left_of_coprime hc (he.add_right_cancel' (offset a w))
  · intro hm
    exact ((hm.mul_left (a ^ w.length)).add_right (offset a w)).trans hx

/-- Each word of positive cuts has exactly one representative in its full residue window.
Hence testing any finite forbidden word cannot by itself rule out an infinite orbit. -/
theorem unique_start_residue {a : ℕ} (ha : a % 2 = 1) (w : List ℕ)
    (hw : ∀ k ∈ w, 0 < k) :
    ∃! n : ℕ, n < 2 ^ (w.sum + 1) ∧ ∃ z, History a n w z := by
  let M := 2 ^ (w.sum + 1)
  have : NeZero M := ⟨(Nat.two_pow_pos _).ne'⟩
  have hc : (a ^ w.length).Coprime M :=
    ((Nat.coprime_two_right.mpr (Nat.odd_iff.mpr ha)).pow_left _).pow_right _
  let u := ZMod.unitOfCoprime (a ^ w.length) hc
  let y : ZMod M := (↑u⁻¹ : ZMod M) * (((2 ^ w.sum : ℕ) : ZMod M) - offset a w)
  have hres : numerator a y.val w ≡ 2 ^ w.sum [MOD M] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simp only [numerator, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
    rw [← ZMod.coe_unitOfCoprime _ hc]
    change (u : ZMod M) * ((↑u⁻¹ : ZMod M) * _) + _ = _
    rw [← mul_assoc, Units.mul_inv, one_mul, sub_add_cancel]
  obtain ⟨z, hz⟩ := (exists_history_iff ha hw).mpr hres
  refine ⟨y.val, ⟨y.val_lt, z, hz⟩, ?_⟩
  rintro n ⟨hlen, hvalid⟩
  have hmod := (hz.same_start_iff ha).mp hvalid
  change n < M at hlen
  change n % M = y.val % M at hmod
  simpa only [Nat.mod_eq_of_lt hlen, Nat.mod_eq_of_lt y.val_lt] using hmod

end CollatzMarks
