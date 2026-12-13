import CollatzMarks.MinusFive.Rate

/-! For a shadow of size at least five, the quadratic estimate
also forces the leading multiple to be large enough. Only 3 and
4 need separate attention on the second route. -/
namespace CollatzMarks.MinusFive
open Mirror Reverse
variable {k r w a j n p u b : ℕ}

private theorem little (hit : (minusStep^[j]) w=4) (small : 3≤w ∧ w≤4) :
    (j=0 ∧ count w j=0) ∨ (j=2 ∧ count w j=1) := by
  have two (t : ℕ) : (minusStep^[t]) 2≤2 := by
    induction t with
    | zero => decide
    | succ t ih => rw [Function.iterate_succ_apply',minusStep];split <;> omega
  have no (t : ℕ) : (minusStep^[t+1]) 4≠4 := by
    rw [Function.iterate_succ_apply]
    change (minusStep^[t]) 2≠4
    have := two t
    omega
  rcases show w=3 ∨ w=4 by omega with rfl|rfl
  · match j with
    | 0 => contradiction
    | 1 => contradiction
    | 2 => decide
    | i+3 =>
      rw [show i+3=(i+1)+2 by omega,Function.iterate_add_apply] at hit
      exact (no i hit).elim
  cases j with
  | zero => decide
  | succ j => exact (no j hit).elim

private theorem growth (hi : 10≤k) : 8^k*9≤4*3^(2*k) := by
  induction k,hi using Nat.le_induction with
  | base => decide +kernel
  | succ k _ ih =>
    rw [show 2*(k+1)=2*k+2 by omega,pow_add 3,pow_succ 8,Nat.mul_right_comm,←Nat.mul_assoc 4]
    exact Nat.mul_le_mul ih (by decide)

def Mode (k r b : ℕ) :=
  (b≠4 ∧ allowed b b ∧ Scale k r b) ∨ (b=4 ∧ r+1=2*k ∧ 10≤k)

theorem Mode.size (mode : Mode k r b) : 3≤b := by
  rcases mode with ⟨ne,valid,_⟩|⟨rfl,_⟩
  · rw [allowed,if_pos ne] at valid;omega
  decide

theorem balance (mode : Mode k r b) (hit : (minusStep^[j]) w=b)
    (paid : count w j=a) (cap : a≤r) :
    2^(3*k)≤mult r j a ∧ 2^(3*k)*w≤5*mult r j a ∧ (a=r → 5≤w) := by
  have dest : allowed b b := by
    rcases mode with ⟨_,yes,_⟩|⟨rfl,_⟩
    · exact yes
    simp [allowed]
  have rate : Scale k r b := by
    rcases mode with ⟨_,_,yes⟩|⟨rfl,eq,hi⟩
    · exact yes
    exact otherRate hi eq
  have upper := estimate dest hit paid cap rate
  have ok := (power dest hit).1
  unfold allowed at ok
  refine ⟨?_,upper,?_⟩
  case refine_2 =>
    intro close
    rcases mode with ⟨ne,_⟩|⟨rfl,eq,hi⟩
    · rw [if_pos ne] at ok;omega
    rw [if_neg (by decide)] at ok
    by_contra! small
    have := little hit ⟨ok.1,by omega⟩
    omega
  by_cases big : 5≤w
  · have := Nat.mul_le_mul_left (2^(3*k)) big
    omega
  rcases mode with ⟨ne,_⟩|⟨rfl,eq,hi⟩
  · rw [if_pos ne] at ok;omega
  rw [if_neg (by decide)] at ok
  have g := growth hi
  rw [pow_mul,show 2^3=8 by decide,mult]
  rcases little hit ⟨ok.1,by omega⟩ with ⟨rfl,zero⟩|⟨rfl,one⟩
  · have : a=0 := by omega
    rw [this,Nat.sub_zero,Nat.sub_zero]
    rw [←eq,pow_succ] at g
    omega
  have : a=1 := by omega
  rw [this]
  rw [show 2*k=(r-1)+2 by omega,pow_add] at g
  omega

theorem compare (mode : Mode k r b) (base : n+5=2^(3*k)*u)
    (sum : (collatzStep^[j]) p+b=3^r*(2*u)) (limit : oddMoves p j≤r) :
    n≤p ∧ (oddMoves p j=r → ∃ i w, 5≤w ∧ w≤5*2^i ∧ p+w=2^i*(n+5)) := by
  have eq : (collatzStep^[j]) p+b=3^(oddMoves p j)*(2*(3^(r-oddMoves p j)*u)) := by
    rw [sum,Nat.mul_left_comm _ 2,Nat.mul_left_comm _ 2,←Nat.mul_assoc (3^_),
      ←pow_add,Nat.add_sub_of_le limit]
  obtain ⟨w,_,hit,paid,val⟩ := lift mode.size (dvd_mul_right 2 _) eq
  obtain ⟨lo,hi,size⟩ := balance mode hit paid limit
  rw [←Nat.mul_assoc,←Nat.mul_assoc,←pow_succ] at val
  change p+w=mult r j (oddMoves p j)*u at val
  have full : 2^(3*k)*(p+w)=mult r j (oddMoves p j)*(n+5) := by
    rw [val,base,Nat.mul_left_comm]
  constructor
  · have hold := Nat.mul_le_mul_right n lo
    rw [Nat.mul_add,Nat.mul_add (mult _ _ _)] at full
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (3*k))
    omega
  intro same
  rw [same,mult,Nat.sub_self,pow_zero,mul_one] at lo hi val
  obtain ⟨i,le⟩ := Nat.exists_eq_add_of_le (show 3*k≤j-r+1 from
    le_of_not_gt fun lt => lo.not_gt (Nat.pow_lt_pow_right (by decide) lt))
  rw [le,pow_add,Nat.mul_left_comm 5] at hi
  refine ⟨i,w,size same,Nat.le_of_mul_le_mul_left hi (Nat.two_pow_pos _),?_⟩
  rw [val,le,pow_add,base,Nat.mul_comm (2^(3*k)),Nat.mul_assoc]

end CollatzMarks.MinusFive
