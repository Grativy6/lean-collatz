import CollatzMarks.Spare.Cut
import CollatzMarks.Spare.Inverse

/-! Separate a short positive correction from a negative one.
The incoming path must first reach a point of known scale,
with the sign determined by the mirror seed. -/
namespace CollatzMarks.Spare
open Mirror Reverse ExitBudget Entrance
variable {n r i p t u b c d a x w W : ℕ}

def Shape (r i b c a w : ℕ) :=
  Seed i (i+b) a ∧ w%2=1 ∧
    ((a<2^b ∧ shortcutProfile (r+c) w=(r,2^b-a)) ∨
     (2^b+2≤a ∧ 3≤w ∧ Shadow r c w (a-2^b)))

def Pays (d b c : ℕ) := 2^d*2^(b+c)<3^d

def gate (n b c a w : ℕ) :=
  if a<2^b then 2^(b+c)*(n+1)+w else 2^(b+c)*(n+1)-w

theorem above (src : n+1=2^r*u) (high : 4≤r) (small : p<n) (odd : x%2=1)
    (hit : (collatzStep^[t]) p=x) (sum : x+W=2^b*(3^r*u)) (cap : W≤3*2^b) :
    r<oddMoves p t := by
  have near : 3^r*u≤x+3 := by
    by_contra! bad
    have := Nat.mul_lt_mul_of_pos_left bad (Nat.two_pow_pos b)
    rw [Nat.mul_add,Nat.mul_comm _ 3] at this
    have := Nat.le_mul_of_pos_left x (Nat.two_pow_pos b)
    omega
  by_contra! low
  have bound := Second.paid small hit odd low
  have big := Nat.mul_le_mul_left (2^r) near
  rw [Nat.mul_left_comm,←src,Nat.mul_succ,show x+3=x+1+2 by omega,Nat.mul_add] at big
  have := thirds high
  omega

theorem negative (src : n+1=2^r*u) (high : 4≤r) (small : p<n)
    (odd : x%2=1) (seed : Seed i (i+b) a)
    (sum : x+a=2^b*(3^r*u+1)) (neg : 2^b+2≤a)
    (hit : (collatzStep^[t]) p=x) (ct : oddMoves p t≤r+d) :
    ∃ c w, Shape r i b c a w ∧ Pays d b c ∧ AtCost p (gate n b c a w) d := by
  rw [Nat.mul_succ] at sum
  have narrow := seed_bound seed
  have cap : a-2^b≤3*2^b := by omega
  have eq : x+(a-2^b)=2^b*(3^r*u) := by omega
  have enough := above src high small odd hit eq cap
  obtain ⟨l,j,dur,par,bill⟩ := odd_suffix (by omega : 0<r) enough.le
  rw [dur,Nat.add_comm,Function.iterate_add_apply] at hit
  rw [dur,oddMoves_add,bill] at ct
  obtain ⟨c,w,_,lo,go,first⟩ := inverse src high odd (by omega : 2≤a-2^b) eq hit bill
  have width := go.small high (by omega) cap
  have even : 2∣n+1 := by rw [src];exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have := dvd_mul_of_dvd_right even (2^(b+c))
  have bound := Second.paid (j:=l) small rfl par (by omega : oddMoves p l≤d)
  refine ⟨c,w,⟨seed,by omega,.inr ⟨neg,lo,go⟩⟩,?_,l,?_,by omega⟩
  · apply Nat.lt_of_mul_lt_mul_right (a:=n)
    rw [Nat.mul_assoc]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (by rw [Nat.mul_succ] at first;omega)
      (Nat.two_pow_pos d)) bound
  rw [gate,if_neg (by omega),←first,Nat.add_sub_cancel]

theorem offset (src : n+1=2^r*u) (high : 4≤r) (small : p<n)
    (odd : x%2=1) (seed : Seed i (i+b) a)
    (sum : x+a=2^b*(3^r*u+1)) (either : a<2^b ∨ 2^b+2≤a)
    (hit : (collatzStep^[t]) p=x) (ct : oddMoves p t≤r+d) :
    ∃ c w, Shape r i b c a w ∧ Pays d b c ∧ AtCost p (gate n b c a w) d := by
  rcases either with pos|neg
  · have lo := seed.1
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b≠0 by rintro rfl;omega)
    rw [Nat.mul_succ] at sum
    have step : x=2^(k+1)*(3^r*u)+(2^(k+1)-a) := by
      exact Nat.add_right_cancel (show x+a=2^(k+1)*(3^r*u)+(2^(k+1)-a)+a by
        rw [Nat.add_assoc,Nat.sub_add_cancel pos.le,sum])
    obtain ⟨l,_,c,w,_,_,_,par,prof,go,fee,paid⟩ :=
      Second.inside src small (by omega) odd step hit ct (by omega)
    refine ⟨c,w,⟨seed,par,.inl ⟨pos,prof⟩⟩,?_,l,?_,fee⟩
    · rwa [Pays,show k+1+c=k+c+1 by omega]
    rwa [gate,if_pos pos,show k+1+c=k+c+1 by omega]
  exact negative src high small odd seed sum neg hit ct

end CollatzMarks.Spare
