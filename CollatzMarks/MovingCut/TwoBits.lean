import CollatzMarks.MovingCut.Census

/-! The first cut uses only the ternary reading. The third
also tests whether the original is 5 modulo 8. -/
namespace CollatzMarks.MovingCut
open LocalFloor Across
variable {n m : ℕ}

theorem index_same (x : n%12=5) (y : m%12=5) (same : n ≡ m [MOD 3^13]) :
    n/12 ≡ m/12 [MOD 3^12] := by
  have h : 5+3*(4*(n/12)) ≡ 5+3*(4*(m/12)) [MOD 3^12*3] := by
    rwa [show 5+3*(4*(n/12))=n by omega, show 5+3*(4*(m/12))=m by omega,←pow_succ]
  rw [Nat.mul_comm (3^12)] at h
  exact (Nat.ModEq.mul_left_cancel' (by decide : 3≠0) (h.add_left_cancel' 5)).cancel_left_of_coprime
    ((by decide : Nat.Coprime 3 4).pow_left _)

theorem same_one (x : n%12=5) (y : m%12=5) (same : n ≡ m [MOD 3^13]) :
    By n 1 ↔ By m 1 := by
  have a := start_iff (n/12)
  have b := start_iff (m/12)
  rw [show 5+12*(n/12)=n by omega] at a
  rw [show 5+12*(m/12)=m by omega] at b
  rw [←a,←b,first_period (index_same x y same)]

theorem on_odd (x : n%12=5) (old : n%8=1) : By n 3 ↔ By n 1 := by
  have a := stop_iff (n/12)
  rw [show 5+12*(n/12)=n by omega,if_neg (by omega)] at a
  have b := start_iff (n/12)
  rw [show 5+12*(n/12)=n by omega] at b
  exact a.symm.trans b

theorem same_three (x : n%12=5) (y : m%12=5) (same : n ≡ m [MOD 3^13])
    (bit : n ≡ m [MOD 8]) : By n 3 ↔ By m 3 := by
  have a := stop_iff (n/12)
  have b := stop_iff (m/12)
  rw [show 5+12*(n/12)=n by omega] at a
  rw [show 5+12*(m/12)=m by omega] at b
  rw [←a,←b,show n%8=m%8 from bit]
  split
  · rw [both_period (index_same x y same)]
  rw [first_period (index_same x y same)]

theorem outside (x : n%12=5) (blocked : ¬By n 1) (hit : By n 3) : n%8=5 := by
  by_contra! no
  exact blocked ((on_odd x (by omega)).mp hit)

theorem witnesses :
    key 6653 ∈ live ∧ key 19138529 ∈ live ∧
    ¬By 6653 1 ∧ By 6653 3 ∧ ¬By 19138529 3 := by
  have a : key 6653 ∈ live := (LocalFloor.read _).mpr (by unfold Refined.Candidate; decide +kernel)
  have b : key 19138529 ∈ live := (LocalFloor.read _).mpr (by unfold Refined.Candidate; decide +kernel)
  have no : ¬By 6653 1 := fun h => (by decide +kernel : ¬firstTree.read 554=true)
    ((start_iff 554).mpr h)
  have special : By 6653 3 := (stop_iff 554).mp (by decide +kernel)
  have blocked := (same_one (by decide : 6653%12=5) (by decide : 19138529%12=5) (by decide +kernel)).not.mp no
  exact ⟨a,b,no,special,(on_odd (by decide) (by decide)).not.mpr blocked⟩

theorem stems :
    key 210512009 ∈ live ∧ key 1298903177 ∈ live ∧
    ¬By 210512009 1 ∧ By 1298903177 1 := by
  have ok : key 137 ∈ live := (LocalFloor.read _).mpr (by unfold Refined.Candidate; decide +kernel)
  refine ⟨ok,ok,?_,?_⟩
  · exact fun h => (by decide +kernel : ¬firstTree.read 17542667=true)
      ((start_iff 17542667).mpr h)
  exact (start_iff 108241931).mp (by decide +kernel)

end CollatzMarks.MovingCut
