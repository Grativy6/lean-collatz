import CollatzMarks.MinusFive.Gate

/-! One tick after the full blocks the incoming edge is unique.
At the next tick one exit pulls back to the shadow ending at 26.
The other exit has a candidate parent divisible by three. -/
namespace CollatzMarks.MinusFive
open Beyond Reverse Entrance
variable {n k u d y : ℕ}

def turn (n k : ℕ) := (collatzStep^[5*k]) n

theorem turn_line (pos : 0<k) (src : n+5=2^(3*k)*u) :
    turn n k+5=9^k*u ∧ (turn n k+5)%8=u%8 := by
  have go := (endpt pos src).1
  rw [pow_mul,show 3^2=9 by decide] at go
  have rem := (by decide : 9 ≡ 1 [MOD 8]).pow k
  rw [one_pow] at rem
  refine ⟨go,?_⟩
  rw [turn,go]
  exact (rem.mul_right u).trans (by rw [one_mul])

theorem after_one (src : n+5=2^(3*k)*u) (big : 10≤k) (odd : u%2=1)
    (tag : n%3^d≤1) :
    (collatzStep^[5*k+1]) n=turn n k/2 ∧ oddMoves n (5*k+1)=2*k ∧
    n≤turn n k/2 ∧ Clear n d (5*k+1) := by
  obtain ⟨p,par,line,hit⟩ := parent (by omega) src odd
  have tall := late src big line
  have half : turn n k=2*(turn n k/2) := by unfold turn;omega
  have floor : n≤turn n k/2 := by unfold turn;omega
  have shape : turn n k/2%3=2 := by unfold turn;omega
  have cost := (endpt (by omega) src).2.1
  refine ⟨?_,?_,floor,(even_next half floor (.inr shape)).mpr (closed src big tag)⟩
  · rw [Function.iterate_succ_apply',collatzStep,if_pos (by rw [Nat.even_iff];omega)]
    rfl
  rw [oddMoves,cost,oddUpdate,if_pos (by omega),add_zero]

theorem odd_side (src : n+5=2^(3*k)*u) (big : 10≤k) (odd : u%4=3)
    (tag : n%3^d≤1) : Clear n d (5*k+2) := by
  obtain ⟨go,fee,floor,prior⟩ := after_one src big (by omega) tag
  have bound := (turn_line (by omega) src).2
  let z := turn n k/2
  let w := 3*z+1
  have par : z%2=1 := by unfold z;omega
  have eq : 4*w+26=3^(2*k+1)*(2*u) := by
    have line := (endpt (by omega) src).1
    change turn n k+5=_ at line
    rw [pow_succ,show 3^(2*k)*3*(2*u)=6*(3^(2*k)*u) by ring]
    unfold w z;omega
  have no : ¬Sender n (4*w) (2*k+1+d) :=
    guarded (.inl ⟨by decide,by simp [allowed],sideRate k⟩) (by omega) src
      (startOdd (by omega) src) tag eq
  have no2 : ¬Sender n (2*w) (2*k+1+d) :=
    (direct_half (by omega : 4*w=2*(2*w)) (by unfold w z;omega)
      (.inr (by unfold w;omega))).not.mpr no
  rw [clear_iff,show 5*k+2=5*k+1+1 by omega,oddMoves,fee,go,oddUpdate,if_neg (by omega),
    Function.iterate_succ_apply',go,collatzStep,if_neg (by rw [Nat.even_iff];omega)]
  change ¬Sender n w (2*k+1+d)
  rw [clear_iff,go,fee] at prior
  rintro ⟨p,pos,low,t,h,price⟩
  cases t with
  | zero => rw [Function.iterate_zero_apply] at h;unfold w z at h;omega
  | succ j =>
    rw [Function.iterate_succ_apply',collatzStep] at h
    rw [oddMoves,oddUpdate] at price
    split at h
    · rename_i ev
      rw [Nat.even_iff] at ev
      exact no2 ⟨p,pos,low,j,by omega,by omega⟩
    rename_i ne
    rw [Nat.even_iff] at ne
    rw [if_neg ne] at price
    unfold w z at h
    exact prior ⟨p,pos,low,j,by omega,by omega⟩

end CollatzMarks.MinusFive
