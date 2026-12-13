import CollatzMarks.Full158.Address

/-! Determine exactly which of the 1458 cells are reachable from a
remainder. Any compatible cell has arbitrarily large actual starts. -/
namespace CollatzMarks.Full158
variable {m z t r a b : ℕ} {bit : Bool}

theorem six_trits (t u : ℕ) :
    Side.home t ≡ Side.home u [MOD 3^13] ↔ t ≡ u [MOD 729] := by
  have co : Nat.Coprime (3^6) 4096 := by decide
  unfold Side.home
  rw [show (8957952:ℕ)=3^7*4096 by decide,Nat.mul_assoc,Nat.mul_assoc,
    show 13=7+6 by decide,pow_add]
  exact ⟨fun h => (Nat.ModEq.mul_left_cancel' (by decide : 3^7≠0)
    (h.add_left_cancel' 852989)).cancel_left_of_coprime co,
    fun h => ((h.mul_left 4096).mul_left' (3^7)).add_left _⟩

def Fits (m z : ℕ) (bit : Bool) (r : ℕ) :=
  z ≡ Side.home (arm bit) [MOD m.gcd (2^250)] ∧
  z ≡ Side.home r [MOD m.gcd (3^13)]

theorem match_all (pos : 0 < m)
    (two : z ≡ a [MOD m.gcd (2^250)]) (three : z ≡ b [MOD m.gcd (3^13)]) (floor : ℕ) :
    ∃ x, floor ≤ x ∧ x ≡ z [MOD m] ∧ x ≡ a [MOD 2^250] ∧ x ≡ b [MOD 3^13] := by
  let u := Nat.chineseRemainder' two
  have next : u.val ≡ b [MOD (m*2^250).gcd (3^13)] := by
    have co := ((by decide : Nat.Coprime 2 3).pow_left 250).pow_right 13
    rw [co.gcd_mul_right_cancel m]
    exact (u.property.1.of_dvd (Nat.gcd_dvd_left ..)).trans three
  let w := Nat.chineseRemainder' next
  let span := m*2^250*3^13
  let x := w.val+span*floor
  have step : x ≡ w.val [MOD span] := Nat.add_modEq_left_iff.mpr (dvd_mul_right ..)
  have before := (step.of_dvd (dvd_mul_right (m*2^250) (3^13))).trans w.property.1
  have large : floor ≤ span*floor := Nat.le_mul_of_pos_left _ (by unfold span; positivity)
  exact ⟨x,large.trans (Nat.le_add_left ..),
    (before.of_dvd (dvd_mul_right ..)).trans u.property.1,
    (before.of_dvd (dvd_mul_left ..)).trans u.property.2,
    (step.of_dvd (dvd_mul_left ..)).trans w.property.2⟩

theorem feasible (eq : Side.home t % m=z) (bin : t%2^238=arm bit) (tri : t%729=r) :
    Fits m z bit r := by
  have actual : z ≡ Side.home t [MOD m] := by rw [←eq]; exact Nat.mod_mod ..
  have left := (home_binary t (arm bit)).mpr
    (bin.trans (Nat.mod_eq_of_lt (arm_small bit)).symm)
  have right := (six_trits t r).mpr (by rw [←tri]; exact (Nat.mod_mod ..).symm)
  exact ⟨(actual.of_dvd (Nat.gcd_dvd_left ..)).trans (left.of_dvd (Nat.gcd_dvd_right ..)),
    (actual.of_dvd (Nat.gcd_dvd_left ..)).trans (right.of_dvd (Nat.gcd_dvd_right ..))⟩

theorem realize (pos : 0 < m) (small : z < m) (lo : r < 729)
    (fits : Fits m z bit r) (floor : ℕ) :
    ∃ t, floor ≤ Side.home t ∧ Side.home t % m=z ∧ t%2^238=arm bit ∧ t%729=r := by
  obtain ⟨x,big,read,bin,tri⟩ := match_all pos fits.1 fits.2 (max floor 852989)
  obtain ⟨t,rfl⟩ := recover ((le_max_right ..).trans big) bin (tri.of_dvd (pow_dvd_pow 3 (by decide)))
  exact ⟨t,(le_max_left ..).trans big,(show Side.home t % m=z%m from read).trans (Nat.mod_eq_of_lt small),
    (show t%2^238=arm bit%2^238 from (home_binary ..).mp bin).trans (Nat.mod_eq_of_lt (arm_small bit)),
    (show t%729=r%729 from (six_trits ..).mp tri).trans (Nat.mod_eq_of_lt lo)⟩

end CollatzMarks.Full158
