import CollatzMarks.Fifth.Two

/-! At tick six the target may have spent three odd updates.
Undo the same number on the visiting path. -/
namespace CollatzMarks.Fifth
open Across
variable {n x y z r s t : ℕ}

def Third (n r s t z : ℕ) :=
  z%2=1 ∧ ∃ x y, x%2=1 ∧ y%2=1 ∧ 3*x+1=2^r*(27*n+29) ∧
    3*y+1=2^s*x ∧ 3*z+1=2^t*y

private theorem positive (first : 3*x+1=2^r*(27*n+29)) : 1≤r := by
  by_contra! h;rw [show r=0 by omega,pow_zero,one_mul] at first;omega

private theorem trailing (odd : x%2=1) (par : y%2=1) (eq : 3*y+1=2^s*x) : 1≤s := by
  by_contra! h;rw [show s=0 by omega,pow_zero,one_mul] at eq;omega

theorem offset3 (door : Third n r s t z) : Offset n (r+s+t) z := by
  obtain ⟨odd,x,y,xo,yo,prior,mid,last⟩ := door
  have lo := positive prior
  have first : 9*y+3+2^s=2^(r+s)*(27*n+29) := by
    calc
      _ = 3*(3*y+1)+2^s := by ring
      _ = 2^s*(3*x+1) := by rw [mid];ring
      _ = _ := by rw [prior,pow_add];ring
  have eq : 27*z+9+3*2^t+2^(s+t)=2^(r+s+t)*(27*n+29) := by
    calc
      _ = 9*(3*z+1)+3*2^t+2^(s+t) := by ring
      _ = 2^t*(9*y+3+2^s) := by rw [last,pow_add];ring
      _ = _ := by rw [first,pow_add (2:ℕ) (r+s)];ring
  have small := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_add_left t s)
  have twice := Nat.pow_le_pow_right (by decide : 0<2) (show s+t+1≤r+s+t by omega)
  rw [pow_succ] at twice
  rw [Nat.mul_add (2^_) (27*n),Nat.mul_left_comm (2^_) 27,Nat.mul_comm (2^_) 29] at eq
  have := Nat.two_pow_pos t
  unfold Offset
  rw [Nat.mul_succ,Nat.mul_add (2^_) (2*n),Nat.mul_left_comm (2^_) 2]
  omega

def SixthTest (n : ℕ) := Reach 5 0 (32*n+33) ∨ Reach 7 0 (128*n+133)

set_option maxHeartbeats 2600000 in
theorem entrances3 (mark : n%12=5) :
    (∃ r s t z, Third n r s t z ∧ Reach (r+s+t) 0 z) ↔ SixthTest n := by
  constructor
  · rintro ⟨r,s,t,z,⟨odd,x,y,xo,yo,eq,mid,last⟩,ok⟩
    obtain ⟨unit,_,lim⟩ := bounds ok
    have what : (r+s+t=5 ∧ z=32*n+33) ∨ (r+s+t=7 ∧ z=128*n+133) := by
      clear ok
      have a := positive eq
      have b := trailing xo yo mid
      have c := trailing yo odd last
      have hr : r≤5 := by omega
      have hs : s≤5 := by omega
      have ht : t≤5 := by omega
      interval_cases r <;> interval_cases s <;> interval_cases t <;>
        norm_num at eq mid last ⊢ <;> omega
    unfold SixthTest
    rcases what with ⟨h,k⟩|⟨h,k⟩ <;> rw [h,k] at ok <;> tauto
  rintro (a|a)
  · exact ⟨1,2,2,_,⟨by omega,18*n+19,24*n+25,by omega,by omega,
      by norm_num;omega,by norm_num;omega,by norm_num;omega⟩,a⟩
  exact ⟨1,2,4,_,⟨by omega,18*n+19,24*n+25,by omega,by omega,
      by norm_num;omega,by norm_num;omega,by norm_num;omega⟩,a⟩

theorem three_odd (mark : n%12=5) (high : 37≤n) :
    (∃ r x, x%2=1 ∧ 3*x+1=2^r*(27*n+29) ∧ Comes n 14 x) ↔ SixthTest n := by
  have large {r x : ℕ} (eq : 3*x+1=2^r*(27*n+29)) : 9*n+9≤x := by
    have := Nat.le_mul_of_pos_left (27*n+29) (Nat.two_pow_pos r);omega
  have second {s x y : ℕ} (h : 9*n+9≤x) (eq : 3*y+1=2^s*x) : n≤y := by
    have := Nat.le_mul_of_pos_left x (Nat.two_pow_pos s);omega
  rw [←entrances3 mark]
  constructor
  · rintro ⟨r,x,xo,eq,h⟩
    have big := large eq
    obtain ⟨s,y,yo,mid,h'⟩ := (cut (d:=13) (by omega : n≤x)).mp h
    obtain ⟨t,z,odd,last,yes⟩ := (cut (d:=12) (second big mid)).mp h'
    have door : Third n r s t z := ⟨odd,x,y,xo,yo,eq,mid,last⟩
    exact ⟨r,s,t,z,door,(fits mark high odd (offset3 door)).mp yes⟩
  rintro ⟨r,s,t,z,door,ok⟩
  have yes := (fits mark high door.1 (offset3 door)).mpr ok
  obtain ⟨odd,x,y,xo,yo,eq,mid,last⟩ := door
  have big := large eq
  have h := (cut (second big mid)).mpr ⟨t,z,odd,last,yes⟩
  exact ⟨r,x,xo,eq,(cut (by omega : n≤x)).mpr ⟨s,y,yo,mid,h⟩⟩

end CollatzMarks.Fifth
