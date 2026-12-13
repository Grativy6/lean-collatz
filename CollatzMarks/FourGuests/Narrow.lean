import CollatzMarks.MinusFive.Powers

/-! At shadow 14 a sharp square still leaves two possible
starting magnitudes. The extra-odd case cuts at its first
odd step and has a slightly higher starting bound. -/
namespace CollatzMarks.FourGuests
open MinusFive Mirror Reverse
variable {n k u w a j p : ℕ}

structure Row (n k u v : ℕ) : Prop where
  big : 10≤k
  source : n+5=2^(3*k)*u
  phase : 8*v+7=3^(2*k)*u
  par : v%2=1

variable {v : ℕ}

theorem Row.large (c : Row n k u v) : 1000<n ∧ 3*n<8*v := by
  have high := c.big
  have rate : 3*2^(3*k)≤3^(2*k) := by
    clear * - high
    induction k,high using Nat.le_induction with
    | base => decide +kernel
    | succ k _ ih =>
      rw [show 3*(k+1)=3*k+3 by omega,show 2*(k+1)=2*k+2 by omega,
        pow_add 2,pow_add 3,←Nat.mul_assoc]
      exact Nat.mul_le_mul ih (by decide)
  have enough := Nat.mul_le_mul_right u rate
  rw [Nat.mul_assoc,←c.source,←c.phase] at enough
  have live : 0<u := by
    have eq := c.source
    by_contra! no;rw [show u=0 by omega,Nat.mul_zero] at eq;omega
  have hi := Nat.le_mul_of_pos_right (2^(3*k)) live
  rw [←c.source] at hi
  have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 10≤3*k)
  omega

private theorem rate (hit : (minusStep^[j]) w=14) (bill : count w j=a) (cap : a≤2*k) :
    2*2^(3*k)*w≤15*mult (2*k) j a := by
  have pow := (power (b:=14) (by simp [allowed]) hit).2
  rw [bill] at pow
  change 32^a*energy 14 w≤4^j*200 at pow
  have len := count_le w j
  rw [bill] at len
  have limit : 8^a*w^2≤4^(j-a)*200 := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<4^a)
    rw [←Nat.mul_assoc,←mul_pow,←Nat.mul_assoc (4^a),←pow_add,Nat.add_sub_of_le len]
    exact (Nat.mul_le_mul_left _ (square 14 w)).trans pow
  have main : 8^(2*k)*w^2≤4^(j-a)*200*9^(2*k-a) := by
    have use := Nat.mul_le_mul limit (Nat.pow_le_pow_left (by decide : 8≤9) (2*k-a))
    rw [Nat.mul_right_comm,←pow_add,Nat.add_sub_of_le cap] at use
    exact use
  by_contra! bad
  have strict := Nat.pow_lt_pow_left bad (by decide : (2:ℕ)≠0)
  have eq : (2*2^(3*k)*w)^2=4*(8^(2*k)*w^2) := by
    rw [mul_pow,mul_pow,←pow_mul,show 8=2^3 by decide,←pow_mul];ring_nf
  have val : (15*mult (2*k) j a)^2=900*(4^(j-a)*9^(2*k-a)) := by
    rw [mult,pow_succ 2,mul_pow,mul_pow,mul_pow,←pow_mul,←pow_mul,
      show 4=2^2 by decide,show 9=3^2 by decide,←pow_mul,←pow_mul]
    ring
  rw [eq,val] at strict
  rw [Nat.mul_right_comm _ 200] at main
  omega

theorem Row.narrow (c : Row n k u v) (hit : (minusStep^[j]) w=14)
    (paid : count w j=a) (cap : a≤2*k) (eq : p+w=mult (2*k) j a*u)
    (size : p<n ∨ (a=2*k ∧ 2*p≤3*n)) : w=5 ∨ w=7 := by
  have floor := c.large.1
  have cost := rate hit paid cap
  have rel := Nat.mul_le_mul_right u cost
  rw [Nat.mul_right_comm _ w,Nat.mul_assoc 2 _ u,←c.source,Nat.mul_assoc 15,←eq] at rel
  have ok := (power (by simp [allowed]) hit).1
  clear cost paid
  have small : w<8 := by
    by_contra! large
    have lo := Nat.mul_le_mul_left (2*n-5) large
    rw [show 2*(n+5)=2*n-5+15 by omega,Nat.add_mul] at rel
    rcases size with lt|⟨rfl,bd⟩
    · omega
    have upper : w≤12 := by
      by_contra! big
      have := Nat.mul_le_mul_left (2*n-5) big
      omega
    rw [mult,Nat.sub_self,pow_zero,mul_one] at eq
    have short : j-2*k+1≤3*k := by
      by_contra! more
      have h := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0<2) more)
      rw [pow_succ,Nat.mul_right_comm,←c.source,←eq] at h
      omega
    have h := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0<2) short)
    rw [←eq,←c.source] at h
    omega
  rw [allowed,if_pos (by decide)] at ok
  have ne : w≠6 := by
    clear * - hit
    rintro rfl
    cases j with
    | zero => contradiction
    | succ t =>
      rw [Function.iterate_succ_apply] at hit
      have h := (power (by simp [allowed]) hit).1
      simp [allowed,minusStep] at h
  omega

end CollatzMarks.FourGuests
