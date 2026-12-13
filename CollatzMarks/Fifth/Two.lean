import CollatzMarks.Fifth.Back

/-! At tick five only a target with its second odd update
on this tick can add a new visitor on the surviving grid. -/
namespace CollatzMarks.Fifth
open Across
variable {n x y r s : ℕ}

def Door (n r s y : ℕ) :=
  y%2=1 ∧ ∃ x, x%2=1 ∧ 3*x+1=2^r*(9*n+11) ∧ 3*y+1=2^s*x

theorem offset (door : Door n r s y) : Offset n (r+s) y := by
  obtain ⟨odd,x,par,prior,last⟩ := door
  have le : 1≤s := by by_contra! h;rw [show s=0 by omega,pow_zero,one_mul] at last;omega
  have eq := congrArg (fun z => 2^s*z) prior
  change 2^s*(3*x+1)=2^s*(2^r*(9*n+11)) at eq
  rw [Nat.mul_add,Nat.mul_left_comm,←last,Nat.mul_one,←Nat.mul_assoc (2^s),
    ←pow_add,Nat.add_comm s r,Nat.mul_add (2^_),Nat.mul_left_comm (2^_) 9,
    Nat.mul_comm (2^_) 11] at eq
  have ge := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_add_left s r)
  have pos : 2 ≤ 2^s := Nat.pow_le_pow_right (by decide : 0<2) le
  unfold Offset
  rw [Nat.mul_succ,Nat.mul_add (2^_) (2*n),Nat.mul_left_comm (2^_) 2]
  omega

def FifthTest (n : ℕ) :=
  Reach 3 0 (8*n+9) ∨ Reach 5 0 (32*n+37) ∨ Reach 6 0 (64*n+77)

set_option maxHeartbeats 900000 in
theorem entrances (mark : n%12=5) :
    (∃ r s y, Door n r s y ∧ Reach (r+s) 0 y) ↔ FifthTest n := by
  constructor
  · rintro ⟨r,s,y,⟨odd,x,par,eq,last⟩,ok⟩
    obtain ⟨unit,_,lim⟩ := bounds ok
    have what : (r+s=3 ∧ y=8*n+9) ∨ (r+s=5 ∧ y=32*n+37) ∨
        (r+s=6 ∧ y=64*n+77) := by
      clear ok
      have low : 1≤s := by by_contra! h;rw [show s=0 by omega,pow_zero,one_mul] at last;omega
      have rs : r≤6 := by omega
      have ss : s≤7 := by omega
      interval_cases r <;> interval_cases s <;> norm_num at eq last ⊢ <;> omega
    unfold FifthTest
    rcases what with ⟨h,k⟩|⟨h,k⟩|⟨h,k⟩ <;> rw [h,k] at ok <;> tauto
  rintro (a|a|a)
  · exact ⟨1,2,_,⟨by omega,6*n+7,by omega,by norm_num;omega,by norm_num;omega⟩,a⟩
  · exact ⟨1,4,_,⟨by omega,6*n+7,by omega,by norm_num;omega,by norm_num;omega⟩,a⟩
  exact ⟨3,3,_,⟨by omega,24*n+29,by omega,by norm_num;omega,by norm_num;omega⟩,a⟩

theorem two_odd (mark : n%12=5) (high : 37≤n) :
    (∃ r x, x%2=1 ∧ 3*x+1=2^r*(9*n+11) ∧ Comes n 13 x) ↔ FifthTest n := by
  rw [←entrances mark]
  constructor
  · rintro ⟨r,x,par,eq,early⟩
    have big : n≤x := by have := Nat.le_mul_of_pos_left (9*n+11) (Nat.two_pow_pos r);omega
    obtain ⟨s,y,odd,last,yes⟩ := (cut (d:=12) big).mp early
    have door : Door n r s y := ⟨odd,x,par,eq,last⟩
    exact ⟨r,s,y,door,(fits mark high odd (offset door)).mp yes⟩
  rintro ⟨r,s,y,door,ok⟩
  have yes := (fits mark high door.1 (offset door)).mpr ok
  obtain ⟨odd,x,par,eq,last⟩ := door
  have big : n≤x := by have := Nat.le_mul_of_pos_left (9*n+11) (Nat.two_pow_pos r);omega
  exact ⟨r,x,par,eq,(cut big).mpr ⟨s,y,odd,last,yes⟩⟩

end CollatzMarks.Fifth
