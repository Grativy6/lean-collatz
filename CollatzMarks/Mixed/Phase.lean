import CollatzMarks.Mixed.Relay

/-! Only two facts about a state are needed to follow a switch
through a string of inverse shortcuts. One records parity. The other
records the first even value's residue modulo four. -/
namespace CollatzMarks.Phase
open IntervalMap ExitBudget AfterTurn

/-- The first even value after the run of odd shortcuts is 2 modulo 4.
For an even starting value the run length is zero. -/
def Single (x : ℕ) := ∃ r, Turn x r
def Live (x : ℕ) := x%2=1 ∧ Single x

variable {x y k p r u : ℕ}

private theorem largest (run : x+1=2^r*u) (odd : u%2=1) {j : ℕ} (div : 2^j∣x+1) :
    j≤r := by
  by_contra! later
  have high := (pow_dvd_pow 2 (show r+1≤j from later)).trans div
  rw [run,pow_succ] at high
  have := (Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos r)).mp high
  omega

theorem read (run : x+1=2^r*u) (odd : u%2=1) :
    Single x ↔ (3^r*u)%4=3 := by
  have endpt := end_eq run
  constructor
  · rintro ⟨j,v,link,par,side⟩
    have equal := le_antisymm (largest link par ⟨u,run⟩) (largest run odd ⟨v,link⟩)
    subst j
    omega
  exact fun h => ⟨r,u,run,odd,by omega⟩

theorem single_even : Single (2*x) ↔ x%2=1 := by
  rw [read (r:=0) (u:=2*x+1) (by simp) (by omega)]
  norm_num
  omega

theorem single_inverse (edge : 3*y+1=2*x) : Single y ↔ Single x := by
  obtain ⟨r,u,odd,h⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : y+1≠0)
  rw [Nat.odd_iff] at odd
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r≠0 by
    rintro rfl;rw [pow_zero,one_mul] at h;omega)
  have next : x+1=2^s*(3*u) := by rw [pow_succ',Nat.mul_assoc] at h;rw [Nat.mul_left_comm];omega
  rw [read h odd,read next (by omega),pow_succ,Nat.mul_assoc]

theorem switch_flips (x : ℕ) : Single (3*x+2) ↔ ¬Single x := by
  obtain ⟨r,u,odd,h⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : x+1≠0)
  rw [Nat.odd_iff] at odd
  have next : 3*x+2+1=2^r*(3*u) := by rw [Nat.mul_left_comm,←h];omega
  have := Nat.odd_iff.mp (((by decide : Odd (3:ℕ)).pow (n:=r)).mul (Nat.odd_iff.mpr odd))
  rw [read next (by omega),read h odd,Nat.mul_left_comm]
  omega

/-- A failed live test is productive at every state in the switch's range. -/
theorem half (cold : ¬Live x) : Meet x (x/2) := by
  by_cases even : x%2=0
  · exact ⟨1,0,by simp [collatzStep,Nat.even_iff,even]⟩
  obtain ⟨r,u,odd,h⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : x+1≠0)
  rw [Nat.odd_iff] at odd
  have pos : 0<r := by
    by_contra! no
    rw [show r=0 by omega,pow_zero,one_mul] at h
    omega
  have par := Nat.odd_iff.mp (((by decide : Odd (3:ℕ)).pow (n:=r)).mul (Nat.odd_iff.mpr odd))
  have fail : (3^r*u)%4≠3 := fun eq => cold ⟨by omega,(read h odd).mpr eq⟩
  exact DoubleExit.parent ⟨r,pos,⟨u,h⟩,by have := end_eq h;omega⟩

theorem lower (hit : Meet k x) (low : 2≤x) (near : x<2*k) (cold : ¬Live x) :
    Mixed.Lower k := ⟨x/2,by omega,by omega,hit.trans (half cold)⟩

end CollatzMarks.Phase
