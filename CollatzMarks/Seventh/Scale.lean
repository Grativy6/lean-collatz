import CollatzMarks.Seventh.Stems

/-! Cancel the common denominator of the two paths. The comparison
only needs the number of excess halvings and a congruence modulo
six times the odd multiplier. -/
namespace CollatzMarks.Seventh
open Across Fifth
variable {n z c r s t : ℕ}

theorem pair_scale (door : Pair n r s z) :
    2≤r ∧ 1≤s ∧ 9*z+3+2^s=2^(r+s-3)*(9*n+35) := by
  obtain ⟨zo,x,xo,e,last⟩ := door
  have nz : x%3≠0 := by
    intro bad
    have := dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero bad) (2^s)
    omega
  have h := pair_first e nz
  have a := trailing xo zo last
  refine ⟨h,a,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0<8)
  calc
    _ = 8*(3*(3*z+1)+2^s) := by ring
    _ = 2^s*(8*(3*x+1)) := by rw [last];ring
    _ = 2^(r+s)*(9*n+35) := by rw [e,pow_add];ring
    _ = _ := by rw [←Nat.mul_assoc,show (8:ℕ)=2^3 by decide,←pow_add,Nat.add_sub_of_le (by omega)]

theorem triple_scale (door : Triple n c r s t z) :
    1≤s ∧ 1≤t ∧ 27*z+9+3*2^t+2^(s+t)=2^(r+s+t-2)*(27*n+c) := by
  obtain ⟨zo,x,y,xo,yo,e,mid,last⟩ := door
  have h := trailing xo yo mid
  have a := trailing yo zo last
  refine ⟨h,a,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0<4)
  calc
    _ = 4*(9*(3*z+1)+3*2^t+2^(s+t)) := by ring
    _ = 2^t*(4*(3*(3*y+1)+2^s)) := by rw [last,pow_add];ring
    _ = 2^(s+t)*(4*(3*x+1)) := by rw [mid,pow_add];ring
    _ = 2^(r+s+t)*(27*n+c) := by rw [e,pow_add,pow_add];ring
    _ = _ := by rw [←Nat.mul_assoc,show (4:ℕ)=2^2 by decide,←pow_add,Nat.add_sub_of_le (by omega)]

theorem pair_gain (mark : n%12=5) (door : Pair n r s z) (yes : Comes n 12 z) :
    Reach (r+s-3) 0 z := by
  obtain ⟨h,a,eq⟩ := pair_scale door
  apply lower mark door.1 _ yes
  have pos := Nat.two_pow_pos (r+s-3)
  have sub := Nat.pow_le_pow_right (by decide : 0<2) (show s≤r+s-3+1 by omega)
  rw [pow_succ] at sub
  rw [Nat.mul_add (2^_),Nat.mul_left_comm (2^_) 9,Nat.mul_comm (2^_) 35] at eq
  omega

theorem triple_gain (mark : n%12=5) (lo : 37≤c) (door : Triple n c r s t z)
    (yes : Comes n 12 z) : Reach (r+s+t-2) 0 z := by
  obtain ⟨a,b,eq⟩ := triple_scale door
  apply lower mark door.1 _ yes
  have sub := Nat.pow_le_pow_right (by decide : 0<2) (show s+t≤r+s+t-2+2 by omega)
  have part := Nat.pow_le_pow_right (by decide : 0<2) (show t≤s+t by omega)
  have L := Nat.mul_le_mul_left (2^(r+s+t-2)) lo
  rw [pow_add 2 (r+s+t-2),show (2:ℕ)^2=4 by decide] at sub
  rw [Nat.mul_add (2^_),Nat.mul_left_comm (2^_) 27] at eq
  omega

/-- Keep the two possible odd nonmultiples of three. -/
def accepts (a b c d : ℕ) :=
  let v := 2^b*(a*5+c)%(a*6)
  decide (v=(a+d)%(a*6) ∨ v=(5*a+d)%(a*6))

theorem test {a b d : ℕ} (mark : n%12=5) (odd : z%2=1) (nz : z%3≠0)
    (eq : a*z+d=2^b*(a*n+c)) : accepts a b c d=true := by
  have congr : n ≡ 5 [MOD 6] := by change n%6=5%6;omega
  have m : a*z+d ≡ 2^b*(a*5+c) [MOD a*6] := by
    rw [eq]
    exact ((congr.mul_left' a).add_right c).mul_left _
  unfold accepts
  dsimp only
  rw [decide_eq_true_eq]
  rcases (show z%6=1 ∨ z%6=5 by omega) with u|u
  · left
    have k := ((show z ≡ 1 [MOD 6] from u).mul_left' a).add_right d
    rw [mul_one] at k
    exact m.symm.trans k
  right
  have k := ((show z ≡ 5 [MOD 6] from u).mul_left' a).add_right d
  rw [Nat.mul_comm a 5] at k
  exact m.symm.trans k

end CollatzMarks.Seventh
