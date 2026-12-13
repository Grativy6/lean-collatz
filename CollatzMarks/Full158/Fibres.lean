import CollatzMarks.Full158.Address

/-! Determine exactly which of the 486 cells are reachable from a
remainder. Any compatible cell has arbitrarily large actual starts. -/
namespace CollatzMarks.Full158
variable {m z t r a b : ℕ} {bit : Bool}

def Fits (m z : ℕ) (bit : Bool) (r : ℕ) :=
  z ≡ Side.home (arm bit) [MOD m.gcd (2^250)] ∧
  z ≡ Side.home r [MOD m.gcd (3^12)]

theorem match_all (pos : 0 < m)
    (two : z ≡ a [MOD m.gcd (2^250)]) (three : z ≡ b [MOD m.gcd (3^12)]) (floor : ℕ) :
    ∃ x, floor ≤ x ∧ x ≡ z [MOD m] ∧ x ≡ a [MOD 2^250] ∧ x ≡ b [MOD 3^12] := by
  let u := Nat.chineseRemainder' two
  have next : u.val ≡ b [MOD (m*2^250).gcd (3^12)] := by
    have co := ((by decide : Nat.Coprime 2 3).pow_left 250).pow_right 12
    rw [co.gcd_mul_right_cancel m]
    exact (u.property.1.of_dvd (Nat.gcd_dvd_left ..)).trans three
  let w := Nat.chineseRemainder' next
  let span := m*2^250*3^12
  let x := w.val+span*floor
  have step : x ≡ w.val [MOD span] := Nat.add_modEq_left_iff.mpr (dvd_mul_right ..)
  have before := (step.of_dvd (dvd_mul_right (m*2^250) (3^12))).trans w.property.1
  have large : floor ≤ span*floor := Nat.le_mul_of_pos_left _ (by unfold span; positivity)
  exact ⟨x,large.trans (Nat.le_add_left ..),
    (before.of_dvd (dvd_mul_right ..)).trans u.property.1,
    (before.of_dvd (dvd_mul_left ..)).trans u.property.2,
    (step.of_dvd (dvd_mul_left ..)).trans w.property.2⟩

theorem feasible (eq : Side.home t % m=z) (bin : t%2^238=arm bit) (tri : t%243=r) :
    Fits m z bit r := by
  have actual : z ≡ Side.home t [MOD m] := by rw [←eq]; exact Nat.mod_mod ..
  have left := (home_binary t (arm bit)).mpr
    (bin.trans (Nat.mod_eq_of_lt (arm_small bit)).symm)
  have right := (home_ternary t r).mpr (by rw [←tri]; exact (Nat.mod_mod ..).symm)
  exact ⟨(actual.of_dvd (Nat.gcd_dvd_left ..)).trans (left.of_dvd (Nat.gcd_dvd_right ..)),
    (actual.of_dvd (Nat.gcd_dvd_left ..)).trans (right.of_dvd (Nat.gcd_dvd_right ..))⟩

theorem realize (pos : 0 < m) (small : z < m) (lo : r < 243)
    (fits : Fits m z bit r) (floor : ℕ) :
    ∃ t, floor ≤ Side.home t ∧ Side.home t % m=z ∧ t%2^238=arm bit ∧ t%243=r := by
  obtain ⟨x,big,read,bin,tri⟩ := match_all pos fits.1 fits.2 (max floor 852989)
  obtain ⟨t,rfl⟩ := recover ((le_max_right ..).trans big) bin tri
  exact ⟨t,(le_max_left ..).trans big,(show Side.home t % m=z%m from read).trans (Nat.mod_eq_of_lt small),
    (show t%2^238=arm bit%2^238 from (home_binary ..).mp bin).trans (Nat.mod_eq_of_lt (arm_small bit)),
    (show t%243=r%243 from (home_ternary ..).mp tri).trans (Nat.mod_eq_of_lt lo)⟩

end CollatzMarks.Full158
