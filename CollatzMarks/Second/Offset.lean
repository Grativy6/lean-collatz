import CollatzMarks.Mixed.OnlySplit
import CollatzMarks.OrdinaryPeriod

/-! Split an incoming path at its last s odd moves. After the
first even shortcut on the main path, a strictly positive offset
survives on the incoming side. It is small enough to run separately. -/
namespace CollatzMarks.Second
open Thin Incoming Reverse AfterTurn Entrance
open Mirror hiding count_le
open private count_le from CollatzMarks.Window

variable {s b r x y A t z : ℕ}

private theorem first_odd (odd : x%2=1) (ct : odds (s+1+b) x=s+1) :
    2^(s+1+b)*((shortcut^[s+1+b]) x+1) ≤ 3^s*(3*x+1+2*2^b) := by
  have next : 2*shortcut x=3*x+1 := by simp [shortcut,odd];omega
  rw [show s+1+b=s+b+1 by omega] at ct ⊢
  change odds (s+b) (shortcut x)+oddUpdate x=s+1 at ct
  rw [oddUpdate,if_neg (by omega)] at ct
  have h := rearrange (s+b) (shortcut x)
  rw [Nat.add_right_cancel ct,Nat.add_sub_cancel_left] at h
  rw [Function.iterate_succ_apply,pow_succ',Nat.mul_assoc]
  apply (Nat.mul_le_mul_left 2 h).trans
  rw [Nat.mul_left_comm,Nat.mul_add,next]

private theorem growth (s : ℕ) : 3*2^(s+2)≤4*3^(s+1) := by
  induction s with
  | zero => decide
  | succ i ih =>
    rw [show i+1+2=i+2+1 by omega,pow_succ 2 (i+2),pow_succ 3 (i+1)]
    omega

private theorem above (high : 2≤s) (odd : x%2=1) (ct : odds (s+b) x=s)
    (go : (shortcut^[s+b]) x=4*y)
    (rise : 2^(s+1)*(y+1)=3^s*(A+1)) :
    2^(b+1)*A<x := by
  obtain ⟨j,rfl⟩ : ∃ j, s=j+2 := ⟨s-2,by omega⟩
  have bound := first_odd (s:=j+1) odd ct
  rw [go] at bound
  let D := 2^(b+1)*A
  have scale : 2^(j+2+b)*(4*y+1)+3*2^(j+2+b)=
      3^(j+1)*(3*D+6*2^b) := by
    calc
      _ = 2^(b+1)*(2^(j+2+1)*(y+1)) := by rw [pow_add];ring
      _ = _ := by rw [rise];unfold D;ring
  have close : 3*2^(j+2+b)≤3^(j+1)*(4*2^b) := by
    rw [pow_add,←Nat.mul_assoc,Nat.mul_left_comm (3^(j+1)),←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (growth j)
  have h : 3*D+6*2^b ≤ 3*x+1+2*2^b+4*2^b := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<3^(j+1))
    rw [←scale,Nat.mul_add (3^(j+1))];exact Nat.add_le_add bound close
  have even : 2∣D := dvd_mul_of_dvd_left (dvd_pow_self _ (Nat.succ_ne_zero _)) _
  change D<x
  omega

/-- a follows the negative (3x−1) orbit to four. The complement B
and the starting magnitude a add up to one power of two. -/
theorem terminal (high : 2≤s) (odd : x%2=1)
    (rise : y+1=3^s*z) (base : 2^(s+1)*z=A+1)
    (go : (collatzStep^[t]) x=4*y) (ct : oddMoves x t=s) :
    ∃ b a B, t=2*s+b ∧ x=2^(b+1)*A+B ∧ 0<B ∧ B+a=2^(b+1) ∧
      Seed s (s+b) a := by
  have mult : 3∣y+1 := by rw [rise];exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  obtain ⟨q,dur,path⟩ := finish (by omega : (4*y)%3≠1) go
  have cost := (profile_bill q x).1
  unfold odds at cost
  rw [dur,ct] at cost
  have room := count_le q x
  obtain ⟨b,eq⟩ := Nat.exists_eq_add_of_le (show s≤q by omega)
  subst q
  have len : t=2*s+b := by omega
  have top : 2^(s+1)*(y+1)=3^s*(A+1) := by rw [rise,Nat.mul_left_comm,base]
  have price : odds (s+b) x=s := cost.symm
  have gt := above high odd price path top
  obtain ⟨a,lo,arrive,bill,add⟩ := (opposite rise).mp ⟨go,ct⟩
  have total : x+a=2^(b+1)*(A+1) := by
    rw [add,←base,show t-s=b+s by omega]
    ring
  rw [Nat.mul_succ] at total
  let B := x-2^(b+1)*A
  have e : 2∣2^(b+1) := dvd_pow_self _ (Nat.succ_ne_zero _)
  have ap : a%2=1 := by have := dvd_mul_of_dvd_left e (A+1);rw [Nat.mul_succ] at this;omega
  have duration : t=s+(s+b) := by omega
  refine ⟨b,a,B,len,by unfold B;omega,by unfold B;omega,by unfold B;omega,lo,ap,?_,?_⟩
  · rwa [←duration]
  rwa [←duration]

end CollatzMarks.Second
