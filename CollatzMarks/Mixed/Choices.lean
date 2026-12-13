import CollatzMarks.Mixed.Clocks

/-! Choose the run length and the selected route independently,
keeping the trajectory component fixed. -/
namespace CollatzMarks.Mixed
open AfterTurn IntervalMap ExitBudget Reverse PairArrival

/-- Information for the time formula. The odd quotient is the quotient
left after removing the *full* power of two from the intermediate value plus one. -/
structure TurnData where
  q : ℕ
  r : ℕ
  u : ℕ
  run : entry q+1=2^r*u
  odd : u%2=1

def TurnData.choice (s : TurnData) := branch s.r s.u

/-- The new partner is strictly smaller, with the supplied exact clocks. -/
theorem TurnData.check (s : TurnData) :
    0 < picked s.q s.choice ∧ picked s.q s.choice < source s.q ∧
    (collatzStep^[clock s.r s.choice]) (source s.q) =
    (collatzStep^[other s.r s.choice]) (picked s.q s.choice) :=
  timed s.run s.odd

theorem pick_turn {z : ℕ} (pos : 0<z) (r d floor : ℕ) (right : Bool) :
    ∃ s : TurnData, floor<s.q ∧ 3^d∣s.q ∧ Meet (source s.q) z ∧
      s.r=r ∧ s.choice=right := by
  let side := if right then 3 else 1
  obtain ⟨q,big,tri,phase,meet⟩ := AfterTurn.prescribe pos 26367 47516 15 10
    (r+2) d (2^r*(3^r*side)) floor
  change entry q+1 ≡ 2^r*(3^r*side) [MOD 2^(r+2)] at phase
  have div : 2^r∣entry q+1 := Nat.modEq_zero_iff_dvd.mp
    ((phase.of_dvd (pow_dvd_pow 2 (by omega : r≤r+2))).trans (dvd_mul_right ..).modEq_zero_nat)
  obtain ⟨u,eq⟩ := div
  rw [eq,pow_add 2 r] at phase
  have read : u ≡ 3^r*side [MOD 4] :=
    Nat.ModEq.mul_left_cancel' (Nat.two_pow_pos r).ne' phase
  have code : 3^r*u ≡ side [MOD 4] := by
    apply (read.mul_left _).trans
    rw [←Nat.mul_assoc,←mul_pow]
    simpa using ((show 3*3 ≡ 1 [MOD 4] by decide).pow r).mul_right side
  have value : (3^r*u)%4=side := Eq.trans (show (3^r*u)%4=side%4 from code) (by cases right <;> rfl)
  have odd : u%2=1 := by
    have rem : (3^r*u)%2=1 := by unfold side at value;split at value <;> omega
    rw [Nat.mul_mod,Nat.odd_iff.mp ((show Odd (3:ℕ) by decide).pow),one_mul,Nat.mod_mod] at rem
    exact rem
  refine ⟨⟨q,r,u,eq,odd⟩,big,tri,meet,rfl,?_⟩
  change branch r u=right
  rw [branch,value]
  cases right <;> rfl

theorem same_bits {s t : TurnData} {b : ℕ} (l : b≤s.r) (h : b≤t.r) :
    source s.q ≡ source t.q [MOD 2^b] := by
  have a := (pow_dvd_pow 2 l).trans (show 2^s.r∣entry s.q+1 from ⟨s.u,s.run⟩)
  have c := (pow_dvd_pow 2 h).trans (show 2^t.r∣entry t.q+1 from ⟨t.u,t.run⟩)
  have eq := (Nat.modEq_zero_iff_dvd.mpr a).trans (Nat.modEq_zero_iff_dvd.mpr c).symm
  unfold entry at eq
  have cancel := Nat.ModEq.add_right_cancel' 47516 (Nat.ModEq.add_right_cancel' 1 eq)
  have low : s.q ≡ t.q [MOD 2^b] :=
    cancel.cancel_left_of_coprime ((by decide : Nat.Coprime 2 59049).pow_left b)
  exact (low.mul_left 32768).add_right 26367

theorem empty_search (s : TurnData) {H J : ℕ} (long : H<s.r) (tri : 3^J∣s.q) :
    Clear (source s.q) H J := by
  have shield := wait (show 2^s.r∣entry s.q+1 from ⟨s.u,s.run⟩) (by omega) tri
  intro p small i le j cap hit
  have fee := Mirror.moves_le p j
  exact small.not_ge (shield i (by omega) p j hit (by omega))

end CollatzMarks.Mixed
