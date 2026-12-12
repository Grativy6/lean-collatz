import CollatzMarks.Mirror.Plan

/-! Recover the route of an arbitrary partner at the family price.
The original w and its quotient u stay fixed throughout. -/
namespace CollatzMarks.Mirror
open Reverse
open private scale prefix_price from CollatzMarks.Mirror.Required

/-- Arithmetic record for the supplied w with w+1=2^r 3^d u.
No path search on positive starts is part of this predicate. -/
def Passage (b : Bool) (r d s h u p : ℕ) : Prop :=
  ∃ a x v, Seed (r+d) h a ∧ x+a=2^h*(4*u) ∧
    x+1=3^(s-b.toNat)*v ∧ Origin b s v p

/-- Ordinary time from the partner to the meeting, including the last halving. -/
def partnerClock (b : Bool) (r d s h : ℕ) := 2*s+b.toNat+(r+d+h)+1

namespace Price
variable {b : Bool} {r d s h p w u x i a t : ℕ}

/-- Each extra halving in the suffix doubles the height the prefix must
deliver. Even with none, it must achieve more than two thirds of capacity. -/
private theorem pressure (P : Price b r d s h) (start : w+1=2^r*3^d*u)
    (cnt : count a t=r+d) (go : (minusStep^[t]) a=4)
    (eq : x+a=2^(t-(r+d))*(4*u)) :
    2^(t-(r+d+h))*(2*3^s*w) < 3*(fee b*2^s*(x+1)) := by
  let C := 2^r*3^d
  let k := t-(r+d+h)
  have late := P.shortest a t go cnt
  have cmp := scale P.cover cnt go start eq
  have factor : 2^(t-(r+d))=2^k*2^h := by
    rw [←pow_add,show t-(r+d)=k+h by unfold k;omega]
  rw [factor] at cmp
  have f : 0<fee b := by cases b <;> decide
  apply Nat.lt_of_mul_lt_mul_left (a:=C)
  calc
    _ = 2^k*w*(2*(3^s*(2^r*3^d))) := by unfold C k;ring
    _ ≤ 2^k*w*(3*(fee b*2^s*(2^h*4))) := Nat.mul_le_mul_left _ P.stop
    _ = 3*(fee b*2^s)*(2^k*2^h*4*w) := by ring
    _ < 3*(fee b*2^s)*(C*(x+1)) := Nat.mul_lt_mul_of_pos_left cmp (by positivity)
    _ = _ := by ring

private theorem saturated (small : p<w) (wo : w%2=1) (mark : b=true → p%12=5)
    (ends : ((collatzStep^[i]) p)%2=1) (paid : 0<oddMoves p i)
    (cap : oddMoves p i≤s)
    (high : 2*3^s*w < 3*(fee b*2^s*((collatzStep^[i]) p+1))) :
    oddMoves p i=s := by
  obtain _|s := s
  · omega
  by_contra ne
  have le := prefix_price small wo mark ends paid (by omega : oddMoves p i≤s)
  have bad : 2*3^(s+1)*w < 2*3^(s+1)*w := calc
    _ < _ := high
    _ = 6*(fee b*2^s*((collatzStep^[i]) p+1)) := by rw [pow_succ];ring
    _ ≤ 6*(3^s*w) := Nat.mul_le_mul_left _ le
    _ = _ := by rw [pow_succ];ring
  exact bad.false

theorem extract (P : Price b r d s h) (start : w+1=2^r*3^d*u)
    {j : ℕ} (small : p<w) (mark : b=true → p%12=5)
    (first : fresh w p (2*r-1) j) (budget : oddMoves p j ≤ r+d+s) :
    j=partnerClock b r d s h ∧ oddMoves p j=r+d+s ∧ Passage b r d s h u p := by
  have deep := (retained_required P.cover (show Retained b r d (oddMoves p j) from
    ⟨P.rise,w,p,j,small,mark,⟨u,start⟩,first,le_rfl⟩)).1
  have run : 2^r∣w+1 := ⟨3^d*u,by rw [start,Nat.mul_assoc]⟩
  have pos := P.rise
  have wo : w%2=1 := by have := (dvd_pow_self 2 pos.ne').trans run;omega
  have entry : ∃ l, j=l+1 ∧ (collatzStep^[l]) p=4*(collatzStep^[2*r]) w ∧
      oddMoves p l=oddMoves p j := by
    cases r with
    | zero => omega
    | succ k =>
      rw [show 2*(k+1)-1=2*k+1 by omega] at first
      exact (enter le_rfl small run first).2
  obtain ⟨l,atEnd,arrive,cost⟩ := entry
  obtain ⟨i,t,parts,odd,ct⟩ := odd_suffix (by omega : 0<r+d) (by omega : r+d≤oddMoves p l)
  rw [parts,Nat.add_comm,Function.iterate_add_apply] at arrive
  rw [parts,oddMoves_add,ct] at cost
  have rise : (collatzStep^[2*r]) w+1=3^(r+d)*u := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos r)
    rw [row run,start,pow_add];ring
  obtain ⟨a,large,go,cnt,eq⟩ := (opposite rise).mp ⟨arrive,ct⟩
  have high := P.pressure start cnt go eq
  have paid : 0<oddMoves p i := by omega
  have cap : oddMoves p i≤s := by omega
  have time : t=r+d+h := by
    have late := P.shortest a t go cnt
    by_contra miss
    have fact : 2≤2^(t-(r+d+h)) :=
      le_self_pow₀ (by decide) (by omega)
    have low := (Nat.mul_le_mul_right (2*3^s*w) fact).trans_lt high
    have bill := prefix_price small wo mark odd paid cap
    rw [Nat.mul_assoc 2 (3^s) w] at low
    omega
  rw [time,Nat.sub_self,pow_zero,one_mul] at high
  have full := saturated small wo mark odd paid cap high
  obtain ⟨len,v,reading,origin⟩ := forced_prefix small wo mark rfl odd full P.paid high
  have ao : a%2=1 := by
    have div := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (by decide : 2∣4) u) (2^(t-(r+d)))
    omega
  rw [time,Nat.add_sub_cancel_left] at eq
  exact ⟨by unfold partnerClock;omega,by omega,a,_,v,⟨large,ao,time ▸ go,time ▸ cnt⟩,eq,reading,origin⟩

end Price
end CollatzMarks.Mirror
