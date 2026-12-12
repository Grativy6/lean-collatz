import CollatzMarks.Mirror.Product
import CollatzMarks.MovingWindow

/-! The exact return data and the size constraint for the portion
of the path that accounts for the last r odd updates. -/
namespace CollatzMarks.Mirror
open Reverse

/-- Given a positive suffix with r odd updates, the matching path
on the negative side is indexed by its starting magnitude a. -/
theorem opposite {x y t r u : ℕ} (rise : y+1=3^r*u) :
    ((collatzStep^[t]) x=4*y ∧ oddMoves x t=r) ↔
    ∃ a, 3≤a ∧ (minusStep^[t]) a=4 ∧ count a t=r ∧ x+a=2^(t-r)*(4*u) := by
  constructor
  · rintro ⟨hit,rfl⟩
    apply lift (by decide) (by exact dvd_mul_of_dvd_left (by decide : 2∣4) u)
    rw [hit,show 4*y+4=4*(y+1) by ring,rise]
    ring
  · rintro ⟨a,_,hit,rfl,eq⟩
    obtain ⟨sum,ct⟩ := realize (dvd_mul_of_dvd_left (by decide : 2∣4) u) eq
    rw [hit,Nat.mul_left_comm,←rise] at sum
    exact ⟨by omega,ct⟩

private theorem pay {x a : ℕ} (ha : 3≤a) : x+a ≤ weight x*a := by
  have low : x≤2*(weight x-1) := by unfold weight;split <;> omega
  have pos : 1≤weight x := by unfold weight;split <;> omega
  have h := Nat.mul_le_mul_right (weight x-1) (show 2≤a by omega)
  have eq : a*(weight x-1)+a=weight x*a := by
    rw [Nat.mul_comm a,←Nat.succ_mul, Nat.succ_eq_add_one,Nat.sub_add_cancel pos]
  omega

theorem suffix_bound {x y t r u : ℕ} (rise : y+1=3^r*u)
    (hit : (collatzStep^[t]) x=4*y) (cost : oddMoves x t=r) :
    (y+1)^6 ≤ (2*r+1)*(weight x)^6 := by
  obtain ⟨a,big,go,ct,add⟩ := (opposite rise).mp ⟨hit,cost⟩
  have bound := distortion go
  rw [ct] at bound
  have scale : (2^(t-r)*4)*(y+1) ≤ (3^r*a)*weight x := by
    rw [rise,show 2^(t-r)*4*(3^r*u)=3^r*(2^(t-r)*(4*u)) by ring,←add]
    rw [Nat.mul_assoc (3^r) a,Nat.mul_comm a]
    exact Nat.mul_le_mul_left _ (pay big)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (2^(t-r)*4)^6 by positivity)
  rw [←mul_pow]
  calc
    _ ≤ ((3^r*a)*weight x)^6 := Nat.pow_le_pow_left scale _
    _ = (3^r*a)^6*(weight x)^6 := mul_pow ..
    _ ≤ (2*r+1)*(2^(t-r)*4)^6*(weight x)^6 := Nat.mul_le_mul_right _ bound
    _ = _ := by ring

/-- Split immediately before a suffix containing exactly r odd steps.
No parity or first-arrival assumption is made on the prefix. -/
theorem split {p t r : ℕ} (enough : r≤oddMoves p t) :
    ∃ l j, t=l+j ∧ oddMoves ((collatzStep^[l]) p) j=r := by
  induction t generalizing r with
  | zero =>
    rw [oddMoves] at enough
    exact ⟨0,0,rfl,by simp [oddMoves,show r=0 by omega]⟩
  | succ t ih =>
    by_cases empty : r=0
    · exact ⟨t+1,0,rfl,empty.symm⟩
    let b := oddUpdate ((collatzStep^[t]) p)
    have small : b≤1 := by unfold b oddUpdate;split <;> decide
    rw [oddMoves] at enough
    obtain ⟨l,j,e,ct⟩ := ih (r:=r-b) (by unfold b at *;omega)
    refine ⟨l,j+1,by omega,?_⟩
    rw [oddMoves,ct,←Function.iterate_add_apply,Nat.add_comm j,←e]
    exact Nat.sub_add_cancel (by omega : b≤r)

end CollatzMarks.Mirror
