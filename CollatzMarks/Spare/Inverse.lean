import CollatzMarks.Spare.Growth

/-! The last step into an odd value is a halving. Moving the
cut back by that single step makes the scaling factor even,
including at binary width zero. -/
namespace CollatzMarks.Spare
open Mirror hiding count_le
open Reverse Thin
open Incoming hiding count
open private count_le from CollatzMarks.Window
variable {v j r x c u b w W n : ℕ}

theorem previous (odd : x%2=1) (go : (collatzStep^[j+1]) v=x) :
    (collatzStep^[j]) v=2*x ∧ oddMoves v j=oddMoves v (j+1) := by
  rw [Function.iterate_succ_apply',collatzStep] at go
  split at go
  · rename_i even
    rw [Nat.even_iff] at even
    rw [oddMoves,oddUpdate,if_pos even]
    omega
  rename_i away
  rw [Nat.even_iff] at away
  omega

theorem inverse (src : n+1=2^r*u) (high : 4≤r) (odd : x%2=1)
    (good : 2≤W) (sum : x+W=2^b*(3^r*u))
    (go : (collatzStep^[j]) v=x) (ct : oddMoves v j=r) :
    ∃ c w, j=2*r+c ∧ 3≤w ∧ Shadow r c w W ∧ v+w=2^(b+c)*(n+1) := by
  obtain ⟨t,_,dur⟩ := Cycle.ordinary_to_short odd go
  have bill := (profile_bill t v).1
  rw [dur,ct] at bill
  unfold odds at dur bill
  have room := count_le t v
  obtain ⟨c,len⟩ := Nat.exists_eq_add_of_le (show r≤t by omega)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
  obtain ⟨twice,pay⟩ := previous odd go
  have eq : (collatzStep^[k]) v+2*W=3^(oddMoves v k)*(2^(b+1)*u) := by
    rw [pay,ct,twice,←Nat.mul_add,sum];ring
  obtain ⟨w,lo,hit,fee,first⟩ := Mirror.lift (by omega)
    (dvd_mul_of_dvd_left (dvd_pow_self 2 (Nat.succ_ne_zero _)) _) eq
  rw [pay,ct] at fee first
  have last : k=2*r+c-1 := by omega
  refine ⟨c,w,by omega,lo,⟨by rwa [←last],by rwa [←last]⟩,?_⟩
  rw [first,←Nat.mul_assoc,←pow_add,show k-r+(b+1)=b+c+r by omega,pow_add 2 (b+c),
    Nat.mul_assoc,←src]

theorem project (src : n+1=2^r*u) (high : 4≤r) (hit : Shadow r c w W)
    (same : v+w=2^(b+c)*(n+1)) :
    (collatzStep^[2*r+c]) v+W=2^b*(3^r*u) ∧ oddMoves v (2*r+c)=r := by
  have start : v+w=2^(2*r+c-1-count w (2*r+c-1))*(2^(b+1)*u) := by
    rw [hit.2,same,src,←Nat.mul_assoc,←Nat.mul_assoc,←pow_add,←pow_add,
      show 2*r+c-1-r+(b+1)=b+c+r by omega]
  obtain ⟨top,fee⟩ := Mirror.realize (dvd_mul_of_dvd_left
    (dvd_pow_self 2 (Nat.succ_ne_zero _)) _) start
  rw [hit.1,hit.2,show 3^r*(2^(b+1)*u)=2*(2^b*(3^r*u)) by ring] at top
  rw [hit.2] at fee
  have even : (collatzStep^[2*r+c-1]) v%2=0 := by omega
  rw [show 2*r+c=2*r+c-1+1 by omega,Function.iterate_succ_apply',
    collatzStep,if_pos (Nat.even_iff.mpr even),oddMoves,oddUpdate,if_pos even,fee]
  constructor <;> omega

end CollatzMarks.Spare
