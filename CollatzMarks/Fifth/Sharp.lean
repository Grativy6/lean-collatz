import CollatzMarks.Fifth.Precision

/-! A uniform remainder reader on the live checkpoint grid
needs a fourth binary digit exactly at tick five. -/
namespace CollatzMarks.Fifth
open LocalFloor MovingCut Across
variable {m i : ℕ}

private theorem answer6 {n : ℕ} (ok : key n ∈ live) :
    By n 6 ↔ By n 4 ∨ (n%128=125 ∧ Fifth.code n ∈ fifthCodes) ∨
      (n%16=9 ∧ Fifth.code n=182913) := by
  rw [←first5 ok,←first6 ok]
  have a := monotone (n:=n) (by decide : 4≤5)
  have b := monotone (n:=n) (by decide : 5≤6)
  tauto

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem twins :
    key 395457149∈live ∧ key 1071450101∈live ∧ By 395457149 5 ∧
    ¬By 1071450101 6 ∧ ¬By 19138529 4 ∧ ¬By 210512009 6 := by
  have a : key 395457149∈live := (LocalFloor.read _).mpr
    (by unfold Refined.Candidate;decide +kernel)
  have b : key 1071450101∈live := (LocalFloor.read _).mpr
    (by unfold Refined.Candidate;decide +kernel)
  refine ⟨a,b,((first5 a).mpr (by decide +kernel)).1,?_,?_,?_⟩
  · rw [answer6 b,←Fourth.correct b]
    decide +kernel
  · rw [←Fourth.correct witnesses.2.1]
    decide +kernel
  rw [answer6 stems.1,←Fourth.correct stems.1]
  decide +kernel

private theorem ternary (step : 4 ≤ i ∧ i≤6) (know : Determines i m) :
    3^13 ∣ m := by
  by_contra miss
  obtain ⟨y,ok,eq,hit⟩ := trit_split miss
  have atI := (know y _ ok stems.1 eq).mp (monotone (by omega) hit)
  exact twins.2.2.2.2.2 (monotone step.2 atI)

theorem four_modulus (m : ℕ) : Determines 4 m ↔ 8*3^13 ∣ m := by
  constructor
  · intro know
    have step : 4 ≤ (4:ℕ) ∧ (4:ℕ)≤6 := by decide
    have bit := binary (k:=2) (t:=3) step know witnesses.1 witnesses.2.1 (by decide +kernel)
      (monotone (by decide) witnesses.2.2.2.1) twins.2.2.2.2.1
    exact ((by decide : Nat.Coprime 8 3).pow_right 13).mul_dvd_of_dvd_of_dvd bit (ternary step know)
  intro dv _ _ a b eq
  exact same4 a b (eq.of_dvd ((dvd_mul_left ..).trans dv))
    (eq.of_dvd ((dvd_mul_right ..).trans dv))

theorem last_modulus (step : 5 ≤ i ∧ i≤6) (m : ℕ) : Determines i m ↔ 16*3^13 ∣ m := by
  have atLeast : 4 ≤ i ∧ i≤6 := by omega
  constructor
  · intro know
    have bit := binary (k:=3) (t:=53) atLeast know twins.1 twins.2.1 (by decide +kernel)
      (monotone step.1 twins.2.2.1) (fun h => twins.2.2.2.1 (monotone step.2 h))
    exact ((by decide : Nat.Coprime 16 3).pow_right 13).mul_dvd_of_dvd_of_dvd bit (ternary atLeast know)
  intro dv _ _ a b eq
  exact known atLeast a b (eq.of_dvd ((dvd_mul_left ..).trans dv))
    (eq.of_dvd ((dvd_mul_right ..).trans dv))

end CollatzMarks.Fifth
