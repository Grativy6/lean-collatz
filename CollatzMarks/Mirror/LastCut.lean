import CollatzMarks.Mirror.FourRoots

/-! A forced final two-cut in a prefix with at most one spare halving. -/
namespace CollatzMarks.Mirror.Seventeen
open Reverse
open private budget_growth weight_le from CollatzMarks.MovingWindow

private theorem last_half {p i x : ℕ} (visit : (collatzStep^[i+1]) p=x)
    (no : x%2=1 ∨ x%3=2) :
    (collatzStep^[i]) p=2*x ∧ oddMoves p (i+1)=oddMoves p i := by
  rw [Function.iterate_succ_apply',collatzStep] at visit
  split at visit
  · rename_i e
    rw [Nat.even_iff] at e
    exact ⟨by omega,by rw [oddMoves,oddUpdate,if_pos e,add_zero]⟩
  rename_i ne
  rw [Nat.even_iff] at ne
  omega

/-- The endpoint forces the last two halvings. Every earlier
halving has to be the one immediately after an odd operation. -/
theorem one_spare {p i x k : ℕ} (odd : x%2=1) (res : x%3=1)
    (visit : (collatzStep^[i]) p=x) (paid : oddMoves p i=k)
    (pos : 0<k) (cap : i≤2*k+1) :
    i=2*k+1 ∧ 2^k*(2*x+1)=3^k*(p+1) := by
  obtain _|i := i
  · rw [oddMoves] at paid;omega
  obtain ⟨hit,ct⟩ := last_half visit (.inl odd)
  rw [ct] at paid
  obtain _|i := i
  · rw [oddMoves] at paid;omega
  obtain ⟨hit2,ct2⟩ := last_half hit (.inr (by omega))
  rw [ct2] at paid
  obtain _|i := i
  · rw [oddMoves] at paid;omega
  let z := (collatzStep^[i]) p
  have earlier : z%2=1 := by
    by_contra! no
    have zero : oddUpdate z=0 := if_pos (by omega)
    have place := spacing p i
    rw [oddMoves,zero] at paid
    omega
  have step : 3*z+1=2*(2*x) := by
    rw [Function.iterate_succ_apply',collatzStep,if_neg (by rw [Nat.even_iff];exact (by omega : z%2≠0))] at hit2
    exact hit2
  obtain _|s := k
  · omega
  rw [oddMoves,show oddUpdate z=1 from if_neg (by omega)] at paid
  have before : oddMoves p i=s := by omega
  have low := Alternates.spacing_end earlier before
  have time : i=2*s := by omega
  have tight := Alternates.tight (k:=s) earlier
    (show (collatzStep^[2*s]) p=z by rw [←time]) (by rwa [←time])
  refine ⟨by omega,?_⟩
  calc
    _ = 2^s*(2*(2*x+1)) := by rw [pow_succ,Nat.mul_assoc]
    _ = 2^s*(3*(z+1)) := by rw [show 2*(2*x+1)=3*(z+1) by omega]
    _ = _ := by rw [Nat.mul_left_comm,tight,pow_succ',Nat.mul_assoc]

def UnitRoute (j p b : ℕ) : Prop :=
  p<source j ∧ p%3≠0 ∧ fresh (source j) p 33 b ∧ oddMoves p b≤52

/-- In particular no unit can enter the gap at prices 49, 50 or 51. -/
theorem forced52 {j p b : ℕ} (gap : j%3=0) (ok : UnitRoute j p b) :
    b=123 ∧ oddMoves p b=52 ∧ 81*(p+1)=16*(4*partner j+3) := by
  obtain ⟨small,unit,first,cap⟩ := ok
  obtain ⟨i,x,go,bill,odd,options⟩ := separate gap unit small first cap
  have mult : partner j%3=0 := by unfold partner;norm_num;omega
  have big : 9*source j < 10*partner j := by rw [line];unfold partner;norm_num;omega
  have above : p<x := by rcases options with h|h <;> omega
  have pos : 0<oddMoves p i := by
    by_contra! zero
    have low := budget_growth zero
    rw [go,weight,if_neg (by omega),pow_zero,pow_zero,one_mul,one_mul] at low
    have := low.trans (weight_le p)
    omega
  have res : x%3=1 := by rcases options with h|h <;> omega
  obtain ⟨time,eq⟩ := one_spare odd res go rfl pos (by rcases options with h|h <;> omega)
  have hx : x=2*partner j+1 ∧ b=i+114 := by rcases options with h|h <;> omega
  rw [hx.1,show 2*(2*partner j+1)+1=4*partner j+3 by omega] at eq
  have full : oddMoves p i=4 := by
    have lo : oddMoves p i≤4 := by omega
    clear * - small eq pos lo big
    generalize oddMoves p i=k at *
    interval_cases k <;> norm_num at eq <;> omega
  rw [full] at eq
  exact ⟨by omega,by omega,eq.symm⟩

end CollatzMarks.Mirror.Seventeen
