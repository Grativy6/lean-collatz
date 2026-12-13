import CollatzMarks.MovingCut.TwoBits

/-! Exact information in an ordinary remainder, even after
restricting the problem to the surviving parent addresses. -/
namespace CollatzMarks.MovingCut
open LocalFloor Across
open private remove_twos from CollatzMarks.Allowance.Modulus
open private remove_threes from CollatzMarks.Side.Modulus
open private affine from CollatzMarks.Beyond.Label
variable {m n r k w a : ℕ}

def Determines (d m : ℕ) :=
  ∀ x y, key x ∈ live → key y ∈ live → x ≡ y [MOD m] → (By x d ↔ By y d)

private theorem bridge (mBound : m ∣ r*w) (co : Nat.Coprime k w)
    (wk : 0 < w) (pos : 0 < k) (a : ℕ) :
    ∃ y, y ≡ a [MOD m] ∧ y ≡ a+r [MOD r*k] := by
  obtain ⟨j,eq⟩ := affine co pos wk 0 1
  rw [Nat.add_zero] at eq
  refine ⟨a+r*w*j,Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left mBound _),?_⟩
  have h := (eq.mul_left' r).add_left a
  rwa [Nat.mul_one,←Nat.mul_assoc] at h

theorem binary_split (miss : ¬8 ∣ m) :
    ∃ y, key y ∈ live ∧ y ≡ 6653 [MOD m] ∧ ¬By y 3 := by
  obtain ⟨v,odd,dv⟩ := remove_twos (r:=2) miss
  have pos : 0 < v := by rw [Nat.odd_iff] at odd; omega
  have mul : m ∣ (4*3^14)*v := by
    rw [Nat.mul_right_comm]; exact dvd_mul_of_dvd_left dv _
  obtain ⟨y,same,other⟩ := bridge mul
    ((Nat.coprime_two_right.mpr odd).pow_right 9).symm pos (by decide) 6653
  have bin : y ≡ 19138529 [MOD 2048] := other.of_dvd (by decide +kernel)
  have tri : y ≡ 19138529 [MOD 3^13] := other.of_dvd (by decide +kernel)
  have alive : key y ∈ live := by
    rw [show key y=key 19138529 from Prod.ext bin (tri.of_dvd (by decide))]
    exact witnesses.2.1
  exact ⟨y,alive,same,(same_three (marked alive) (by decide) tri
    (bin.of_dvd (by decide))).not.mpr witnesses.2.2.2.2⟩

theorem trit_split (miss : ¬3^13 ∣ m) :
    ∃ y, key y ∈ live ∧ y ≡ 210512009 [MOD m] ∧ By y 1 := by
  obtain ⟨v,co,dv⟩ := remove_threes (k:=12) miss
  have pos : 0 < v := by by_contra! no; rw [show v=0 by omega] at co; revert co; decide
  have mul : m ∣ (2048*3^12)*v := by
    rw [Nat.mul_assoc]; exact dvd_mul_of_dvd_right dv _
  obtain ⟨y,same,other⟩ := bridge mul co.symm pos (by decide) 210512009
  have bin : y ≡ 1298903177 [MOD 2048] := other.of_dvd (by decide +kernel)
  have tri : y ≡ 1298903177 [MOD 3^13] := other.of_dvd (by decide +kernel)
  have alive : key y ∈ live := by
    rw [show key y=key 1298903177 from Prod.ext bin (tri.of_dvd (by decide))]
    exact stems.2.1
  exact ⟨y,alive,same,(same_one (marked alive) (by decide) tri).mpr stems.2.2.2⟩

theorem one_modulus (m : ℕ) : Determines 1 m ↔ 3^13 ∣ m := by
  constructor
  · intro know
    by_contra miss
    obtain ⟨y,ok,eq,hit⟩ := trit_split miss
    exact stems.2.2.1 ((know y _ ok stems.1 eq).mp hit)
  exact fun dv _ _ a b eq => same_one (marked a) (marked b) (eq.of_dvd dv)

theorem three_modulus (m : ℕ) : Determines 3 m ↔ 8*3^13 ∣ m := by
  constructor
  · intro know
    have trit : 3^13 ∣ m := by
      by_contra miss
      obtain ⟨y,ok,eq,hit⟩ := trit_split miss
      have start := (know y _ ok stems.1 eq).mp (monotone (by decide) hit)
      exact stems.2.2.1 ((on_odd (by decide) (by decide)).mp start)
    have bit : 8 ∣ m := by
      by_contra miss
      obtain ⟨y,ok,eq,no⟩ := binary_split miss
      exact no ((know y _ ok witnesses.1 eq).mpr witnesses.2.2.2.1)
    exact ((by decide : Nat.Coprime 8 3).pow_right 13).mul_dvd_of_dvd_of_dvd bit trit
  intro dv _ _ a b eq
  exact same_three (marked a) (marked b) (eq.of_dvd ((dvd_mul_left ..).trans dv))
    (eq.of_dvd ((dvd_mul_right ..).trans dv))

theorem any_trits (L : ℕ) :
    ∃ y, key y ∈ live ∧ y ≡ 6653 [MOD 3^L] ∧ ¬By y 3 :=
  binary_split (fun dv => Nat.prime_two.coprime_iff_not_dvd.mp
    ((by decide : Nat.Coprime 2 3).pow_right L) ((by decide : 2 ∣ 8).trans dv))

end CollatzMarks.MovingCut
