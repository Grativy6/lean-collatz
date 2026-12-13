import CollatzMarks.Allowance.Three
import CollatzMarks.Side.Modulus

/-! Two different questions about the same start require different
prime factors in a remainder. Each domain is explicit. -/
namespace CollatzMarks.Allowance
open private remove_threes from CollatzMarks.Side.Modulus
variable {m t u : ℕ}

def EarlyDecides (m : ℕ) := ∀ t u, Side.home t ≡ Side.home u [MOD m] →
  ∀ d ≤ 11, ∀ h ≤ 20, (Side.By t d h ↔ Side.By u d h)

theorem enough_trits (same : Side.home t ≡ Side.home u [MOD 3^12]) :
    t%243=u%243 := by
  have raw := same.add_left_cancel' 852989
  change 8957952*t ≡ 8957952*u [MOD 3^12] at raw
  have co : Nat.Coprime (3^5) 4096 := by decide
  rw [show (8957952:ℕ)=3^7*4096 by decide,Nat.mul_assoc,Nat.mul_assoc,
    show 12=7+5 by decide,pow_add] at raw
  exact (Nat.ModEq.mul_left_cancel' (by decide : 3^7≠0) raw).cancel_left_of_coprime co

theorem early_modulus (m : ℕ) : EarlyDecides m ↔ 3^12 ∣ m := by
  constructor
  · intro ok
    by_contra miss
    obtain ⟨w,co,share⟩ := remove_threes (k:=11) miss
    have unit : ¬3 ∣ w := Nat.prime_three.coprime_iff_not_dvd.mp co.symm
    have eq : Side.home (53+81*w) ≡ Side.home 53 [MOD m] := by
      rw [show Side.home (53+81*w)=Side.home 53 + (3^11*w)*4096 by unfold Side.home; ring]
      exact Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left share _)
    have hit := (ok _ _ eq 11 le_rfl 20 le_rfl).mpr (through_twenty.mpr (by decide))
    have := through_twenty.mp hit
    omega
  intro div t u same d cost h time
  rw [early cost time,early cost time,enough_trits (same.of_dvd div)]

theorem both (k m : ℕ) :
    EarlyDecides m ∧ Decides k m ↔ 3^12*2^250 ∣ m := by
  rw [early_modulus,exact_modulus]
  have co : Nat.Coprime (3^12) (2^250) := ((by decide : Nat.Coprime 3 2).pow_left 12).pow_right 250
  exact ⟨fun h => co.mul_dvd_of_dvd_of_dvd h.1 h.2,
    fun h => ⟨(dvd_mul_right ..).trans h,(dvd_mul_left ..).trans h⟩⟩

end CollatzMarks.Allowance
