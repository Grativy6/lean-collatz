import CollatzMarks.SievePath.Screen
import CollatzMarks.ExitBudget.Turn

/-! An entry to w−1 also gives one to the orbit of 3w−1
when w reads three modulo four. One of two adjacent lengths
then puts the smaller start in the required checkpoint class. -/
namespace CollatzMarks.LocalFloor
open ExitBudget
variable {n w r u : ℕ}

def Return (n : ℕ) := ∃ p<n, p%12=5 ∧ Meet n p

theorem neighbours (par : w%4=3) : Meet (w-1) (3*w-1) := by
  refine ⟨2,1,?_⟩
  change collatzStep (collatzStep (w-1))=collatzStep (3*w-1)
  have low : collatzStep (w-1)=(w-1)/2 := by
    rw [collatzStep,if_pos (by rw [Nat.even_iff];omega)]
  rw [low,collatzStep,if_neg (by rw [Nat.even_iff];omega),collatzStep,
    if_pos (by rw [Nat.even_iff];omega)]
  omega

theorem transfer (src : w=3^(r+1)*u) (tag : 2^r*u%3=1) :
    (8*(2^r*u)-3)%12=5 ∧
    (collatzStep^[4+2*r]) (8*(2^r*u)-3)=w-1 := by
  let z := 2^r*u
  have tall : 0<z := by unfold z;omega
  have hop : (collatzStep^[4]) (8*z-3)=3*z-1 := by
    rw [show 8*z-3=4*(2*z-1)+1 by omega,show 4=3+1 by decide,Function.iterate_succ_apply',
      three_steps_four_one,show 3*(2*z-1)+1=2*(3*z-1) by omega]
    simp [collatzStep]
  have endpt := end_eq (show 3*z-1+1=2^r*(3*u) by rw [Nat.mul_left_comm _ 3];omega)
  rw [pow_succ,Nat.mul_assoc] at src
  unfold endValue at endpt
  refine ⟨by omega,?_⟩
  rw [Nat.add_comm 4,Function.iterate_add_apply,hop]
  omega

theorem paired (src : w=3^(r+1)*u) (par : w%4=3) (unit : ¬3∣u)
    (short : 16*2^r*u≤n+2) (hit : Meet n (w-1)) : Return n := by
  have nonzero : (2^r*u)%3≠0 := fun zero =>
    unit (((by decide : Nat.Coprime 3 2).pow_right r).dvd_of_dvd_mul_left
      (Nat.dvd_of_mod_eq_zero zero))
  by_cases good : 2^r*u%3=1
  · obtain ⟨rem,go⟩ := transfer src good
    rw [Nat.mul_assoc] at short
    exact ⟨_,by omega,rem,hit.trans ⟨0,_,go.symm⟩⟩
  have tag : 2^(r+1)*u%3=1 := by rw [pow_succ',Nat.mul_assoc];omega
  have other : 3*w=3^(r+1+1)*u := by rw [pow_succ' 3,Nat.mul_assoc,←src]
  obtain ⟨rem,go⟩ := transfer other tag
  rw [Nat.mul_assoc] at short
  exact ⟨_,by rw [pow_succ',Nat.mul_assoc];omega,rem,(hit.trans (neighbours par)).trans ⟨0,_,go.symm⟩⟩

/-- Each further factor of three shrinks the upper bound by 2/3.
No fixed precision is needed to reach the last nonzero trit. -/
theorem reduce (src : w=3^(r+1)*u) (par : w%4=3)
    (short : 16*2^r*u≤n+2) (hit : Meet n (w-1)) : Return n := by
  induction u using Nat.strong_induction_on generalizing r with
  | h u ih =>
    by_cases div : 3∣u
    · obtain ⟨v,eq⟩ := div
      have live : 0<u := by
        by_contra! no;rw [show u=0 by omega,Nat.mul_zero] at src;omega
      apply ih v (by omega) (r:=r+1)
      · rw [pow_succ,Nat.mul_assoc,←eq,←src]
      rw [eq,Nat.mul_left_comm _ 3] at short
      rw [show 16*2^(r+1)*v=2*(16*2^r*v) by ring]
      omega
    exact paired src par div short hit

end CollatzMarks.LocalFloor
