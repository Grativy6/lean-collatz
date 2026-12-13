import CollatzMarks.Seventh.Base

/-! Invert the last two or three odd updates. The powers r,s,t
count halvings in reverse order, with the first two compulsory
halvings already removed. -/
namespace CollatzMarks.Seventh
open Fifth
variable {n x y z r s t c w : ℕ}

def Pair (n r s y : ℕ) :=
  y%2=1 ∧ ∃ x, x%2=1 ∧ 8*(3*x+1)=2^r*(9*n+35) ∧ 3*y+1=2^s*x

def Triple (n c r s t z : ℕ) :=
  z%2=1 ∧ ∃ x y, x%2=1 ∧ y%2=1 ∧ 4*(3*x+1)=2^r*(27*n+c) ∧
    3*y+1=2^s*x ∧ 3*z+1=2^t*y

theorem trailing (odd : x%2=1) (par : y%2=1) (e : 3*y+1=2^s*x) : 1≤s := by
  by_contra! h
  rw [show s=0 by omega,pow_zero,one_mul] at e;omega

theorem pair_first (e : 8*(3*x+1)=2^r*(9*n+35)) (nz : x%3≠0) : 2≤r := by
  by_contra! lt
  interval_cases r <;> norm_num at e <;> omega

private theorem large2 (e : 8*(3*x+1)=2^r*(9*n+35)) (nz : x%3≠0) : n≤x := by
  have h := Nat.mul_le_mul_right (9*n+35)
    (Nat.pow_le_pow_right (by decide : 0<2) (pair_first e nz))
  rw [show (2:ℕ)^2=4 by decide] at h
  omega

theorem pair_route (phase : 8*w=9*n+35) :
    Comes n 14 w ↔ ∃ r s y, Pair n r s y ∧ Comes n 12 y := by
  rw [cut (d:=13) (by omega : n≤w)]
  constructor
  · rintro ⟨r,x,odd,eq,yes⟩
    have e : 8*(3*x+1)=2^r*(9*n+35) := by rw [eq,←phase,Nat.mul_left_comm]
    obtain ⟨s,y,par,last,hit⟩ := (cut (d:=12) (large2 e (unit yes))).mp yes
    exact ⟨r,s,y,⟨par,x,odd,e,last⟩,hit⟩
  rintro ⟨r,s,y,⟨par,x,odd,e,last⟩,hit⟩
  have nz : x%3≠0 := by
    intro bad
    have := dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero bad) (2^s)
    omega
  refine ⟨r,x,odd,?_,(cut (large2 e nz)).mpr ⟨s,y,par,last,hit⟩⟩
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0<8)
  rw [e,Nat.mul_left_comm 8,phase]

theorem triple_route (phase : 4*w=27*n+c) (lo : 37≤c) :
    Comes n 15 w ↔ ∃ r s t z, Triple n c r s t z ∧ Comes n 12 z := by
  have high {r x : ℕ} (e : 4*(3*x+1)=2^r*(27*n+c)) : 3*n+1≤2*x := by
    have := Nat.le_mul_of_pos_left (27*n+c) (Nat.two_pow_pos r)
    omega
  have next {r x s y : ℕ} (e : 4*(3*x+1)=2^r*(27*n+c))
      (xo : x%2=1) (yo : y%2=1) (eq : 3*y+1=2^s*x) : n≤y := by
    have := Nat.mul_le_mul_right x (Nat.pow_le_pow_right (by decide : 0<2) (trailing xo yo eq))
    rw [pow_one] at this
    have := high e
    omega
  rw [cut (d:=14) (by omega : n≤w)]
  constructor
  · rintro ⟨r,x,xo,eq,yes⟩
    have e : 4*(3*x+1)=2^r*(27*n+c) := by rw [eq,←phase,Nat.mul_left_comm]
    obtain ⟨s,y,yo,mid,h⟩ := (cut (d:=13) (by have := high e;omega : n≤x)).mp yes
    obtain ⟨t,z,zo,last,hit⟩ := (cut (d:=12) (next e xo yo mid)).mp h
    exact ⟨r,s,t,z,⟨zo,x,y,xo,yo,e,mid,last⟩,hit⟩
  rintro ⟨r,s,t,z,⟨zo,x,y,xo,yo,e,mid,last⟩,hit⟩
  have h := (cut (next e xo yo mid)).mpr ⟨t,z,zo,last,hit⟩
  have highX : n≤x := by have := high e;omega
  refine ⟨r,x,xo,?_,(cut highX).mpr ⟨s,y,yo,mid,h⟩⟩
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0<4)
  rw [e,Nat.mul_left_comm 4,phase]

end CollatzMarks.Seventh
