import CollatzMarks.Mirror.Sharp

/-! A price bound fixes the ordinary time when the intermediate
state has nearly the largest height possible for that odd count. -/
namespace CollatzMarks.Alternates
open Reverse Mirror
open private rough bonus from CollatzMarks.Mirror.HeightTest

theorem bill {x y t k : ℕ} (visit : (collatzStep^[t]) x=y) (cost : oddMoves x t=k) :
    2^t*(y-2*2^k) ≤ 6^k*x := by
  have h := rough x t
  dsimp only at h
  rw [cost,visit] at h
  have b : bonus k y≤2*2^k := by unfold bonus;split <;> omega
  have := Nat.mul_le_mul_left (2^t) b
  rw [Nat.mul_sub];omega

theorem early {x y t k cap : ℕ} (visit : (collatzStep^[t]) x=y) (cost : oddMoves x t=k)
    (high : 6^k*x<2^(cap+1)*(y-2*2^k)) : t≤cap := by
  by_contra! late
  exact high.not_ge ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) late)).trans
    (bill visit cost))

theorem spacing_end {x t k : ℕ} (odd : ((collatzStep^[t]) x)%2=1)
    (ct : oddMoves x t=k) : 2*k≤t := by
  have c := spacing x t
  rw [ct,oddUpdate,if_neg (by omega)] at c
  omega

/-- Equality at the spacing bound forces every halving to be
the compulsory one following an odd step. -/
theorem tight {k x y : ℕ} (odd : y%2=1)
    (visit : (collatzStep^[2*k]) x=y) (cost : oddMoves x (2*k)=k) :
    2^k*(y+1)=3^k*(x+1) := by
  induction k generalizing x with
  | zero => simpa using visit.symm
  | succ k ih =>
    have first : x%2≠0 := by
      intro h
      rw [show 2*(k+1)=1+(2*k+1) by omega,oddMoves_add] at cost
      have ct : oddMoves (collatzStep x) (2*k+1)=k+1 := by
        simpa [oddMoves,oddUpdate,h] using cost
      rw [show 2*(k+1)=2*k+1+1 by omega,Function.iterate_succ_apply] at visit
      have := spacing_end (by rw [visit];exact odd) ct
      omega
    have one : collatzStep x=3*x+1 := by rw [collatzStep,if_neg (mt Nat.even_iff.mp first)]
    have two : (collatzStep^[2]) x=(3*x+1)/2 := by
      change collatzStep (collatzStep x)=_
      rw [one,collatzStep,if_pos (by rw [Nat.even_iff];omega)]
    have paid : oddMoves x 2=1 := by
      have a : oddUpdate x=1 := if_neg first
      have b : oddUpdate (3*x+1)=0 := if_pos (by omega : (3*x+1)%2=0)
      simp [oddMoves,one,a,b]
    rw [Nat.mul_succ,Function.iterate_add_apply] at visit
    rw [Nat.mul_succ,Nat.add_comm,oddMoves_add,paid] at cost
    have e := ih visit (by omega)
    rw [pow_succ',Nat.mul_assoc,e,pow_succ 3]
    rw [Nat.mul_left_comm 2,Nat.mul_assoc]
    have u : 2*((collatzStep^[2]) x+1)=3*(x+1) := by rw [two];omega
    rw [u]

end CollatzMarks.Alternates
