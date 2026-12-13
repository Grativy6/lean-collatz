import CollatzMarks.Beyond.Quarter

/-! Protect an odd target just below a scaled power of three.
These targets occur after several halvings of a tall peak.
The last r odd moves can be lifted to the negative orbit. -/
namespace CollatzMarks.Beyond
open Entrance ExitBudget Reverse
variable {n r b d x y u W m : ℕ}

theorem sufficient (src : n+1=2^r*u) (high : 7≤r) (eq : x+W=2^b*(3^r*u))
    (small : W≤8*2^b) : 3^r*n<2^r*(x+1) := by
  have near : 3^r*u≤x+8 := by
    by_contra! bad
    have strict := Nat.mul_lt_mul_of_pos_left bad (Nat.two_pow_pos b)
    rw [Nat.mul_add,Nat.mul_comm _ 8] at strict
    have := Nat.le_mul_of_pos_left x (Nat.two_pow_pos b)
    omega
  have limit := Nat.mul_le_mul_left (2^r) near
  rw [Nat.mul_left_comm,←src,Nat.mul_succ,show x+8=x+1+7 by omega,Nat.mul_add] at limit
  have gt : 2^r*7<3^r := by
    have := grown (by decide : 2^7*8≤3^7*1) high
    have := Nat.two_pow_pos r
    omega
  omega

theorem deep (src : n+1=2^r*u) (high : 7≤r) (low : n%3^d≤1)
    (odd : x%2=1) (eq : x+W=2^b*(3^r*u)) (good : 2≤W)
    (small : W≤8*2^b) (tight : 3^r*W<4^r*2^b) :
    ¬Sender n x (d+r) := by
  rintro ⟨p,pos,lt,t,go,fee⟩
  have enough : r<oddMoves p t := by
    by_contra! bad
    exact (sufficient src high eq small).not_ge (Second.paid lt go odd bad)
  obtain ⟨l,j,dur,par,bill⟩ := Mirror.odd_suffix (by omega : 0<r) enough.le
  rw [dur,Nat.add_comm,Function.iterate_add_apply] at go
  rw [dur,oddMoves_add,bill] at fee
  obtain ⟨c,w,_,lo,hit,first⟩ := Spare.inverse src (by omega) odd good eq go bill
  have short : w<2^(b+c) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=4^r)
    calc
      _ ≤ _ := hit.limit (by omega) good
      _ = 3^r*W*2^c := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right tight (Nat.two_pow_pos _)
      _ = _ := by ring
  rw [Nat.mul_succ] at first
  have stop := Spare.barrier (show (2^(b+c)*n+(2^(b+c)-w))%2=1 by omega)
    (by omega) (by omega) (by omega) low
  exact stop ⟨p,pos,lt,l,by omega,by omega⟩

theorem rate {j : ℕ} (base : 3^j*m<4^j) (hi : j≤r) : 3^r*m<4^r := by
  induction r,hi using Nat.le_induction with
  | base => exact base
  | succ i _ ih => rw [pow_succ,pow_succ,Nat.mul_right_comm];omega

/-- When the extra halving count reaches the binary denominator,
no longer suffix of this sign can evade the guard. -/
theorem far (src : n+1=2^(r+1)*u) (high : 7≤r) (tag : n%3^d≤1)
    {k a : ℕ} (step : 3*y+1=2^(a+1)*x) (base : 2^k*x+W=3^(r+1)*u)
    (large : k≤a) (odd : y%2=1) (width : 3≤W)
    (eight : 2*W+1≤3*m) (upper : m≤8) (ratio : 3^r*m<4^r) :
    ¬Sender n y (d+r) := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le large
  let A := 2^b*(3^r*(2*u))
  have exactSum : 3*A=3*y+1+2^b*(2*W) := by
    rw [step,show 2^(k+b+1)*x=2^b*(2*(2^k*x)) by ring,←Nat.mul_add,←Nat.mul_add,base]
    unfold A;ring
  let w := A-y
  have big := Nat.two_pow_pos b
  have bound : 3*w=1+2^b*(2*W) := by unfold w;omega
  have lo : 2≤w := by
    have := Nat.le_mul_of_pos_left (2*W) big
    omega
  have cap : w≤m*2^b := by
    have := Nat.mul_le_mul_left (2^b) eight
    rw [Nat.mul_succ,show 2^b*(3*m)=3*(m*2^b) by ring] at this
    omega
  rw [pow_succ,Nat.mul_assoc] at src
  apply deep src high tag odd (show y+w=A by unfold w;omega) lo
    (cap.trans (Nat.mul_le_mul_right _ upper))
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ cap)
    (by rw [←Nat.mul_assoc];exact Nat.mul_lt_mul_of_pos_right ratio big)

end CollatzMarks.Beyond
