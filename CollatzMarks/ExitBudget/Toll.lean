import CollatzMarks.ExitBudget.Plateau

/-! The surplus over the original odd count cannot decrease as the
initial rise lengthens. One finite calculation then covers every later rise. -/
namespace CollatzMarks.ExitBudget
open Reverse Mirror
open private strip from CollatzMarks.Mirror.Decision
open private suffix_rate from CollatzMarks.Mirror.Required

private theorem previous {r s : ℕ} {b : Bool} (pos : 0<r)
    (ok : Possible b (r+1) s) : Possible b r s := by
  obtain ⟨hs,a,t,_,odd,hit,cnt,ineq⟩ := required ok
  have le : r+1≤t := cnt.symm.le.trans (count_le a t)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2≤t)
  rw [show 2+j=j+2 by omega,Function.iterate_add_apply] at hit
  have odd1 : oddUpdate a=1 := if_neg (by omega)
  have odd2 : oddUpdate (minusStep a)=0 := by
    unfold minusStep oddUpdate
    split_ifs <;> omega
  rw [show 2+j=j+1+1 by omega,count,odd1,count,odd2] at cnt
  have left : count ((minusStep^[2]) a) j=r := by
    change count (minusStep (minusStep a)) j=r
    omega
  obtain ⟨p,i,large,po,go,ct,dur⟩ := strip pos hit left
  have enough : r ≤ i := ct.symm.le.trans (count_le p i)
  refine (price_iff ..).mpr ⟨pos,hs,p,i,large,po,go,ct,?_⟩
  apply Nat.lt_of_mul_lt_mul_right (a:=2)
  calc
    _ = fee b * 2^s * (2^(i-r+1)*4) := by rw [pow_succ];ring
    _ ≤ fee b * 2^s * (2^(2+j-(r+1))*4) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))
    _ < _ := ineq
    _ = _ := by rw [pow_succ 2 r,Nat.mul_assoc]

/-- Any fixed surplus that works at a longer rise already works
somewhere at each shorter positive rise. This can change the original. -/
theorem shorten {b : Bool} {r R s : ℕ} (pos : 0<r) (le : r≤R)
    (ok : Possible b R s) : Possible b r s := by
  induction R,le using Nat.le_induction with
  | base => exact ok
  | succ R le ih => exact ih (previous (pos.trans_le le) ok)

set_option maxRecDepth 7000 in
set_option maxHeartbeats 2600000 in
private theorem depth : noMirror 21 40 786=true := by decide +kernel

theorem clock21 (b : Bool) (s : ℕ) :
    Possible b 21 s ↔ 0<s ∧ fee b*2^s*(2^41*4)<3^s*2^21 := by
  have no := (noMirror_complete (r:=21) (h:=40) (n:=786) (by decide +kernel)).mp depth
  exact first_clock (r:=21) (h:=41) (a:=857) (by decide) (by decide +kernel)
    (by decide +kernel) (fun a t hit ct => no a t hit ct) b s

theorem toll21 : LeastPrice false 21 59 ∧ LeastPrice true 21 61 := by
  constructor
  · apply least_of_adjacent (s:=37)
    · rw [clock21];decide +kernel
    · rw [clock21];decide +kernel
  · apply least_of_adjacent (s:=39)
    · rw [clock21];decide +kernel
    · rw [clock21];decide +kernel

/-- Reaching the unused even predecessor already incurs the family
cost, regardless of earlier coincidences or the length of the trajectory. -/
theorem charges {r w p t s : ℕ} (pos : 0<r) (long : 2^r∣w+1)
    (small : p<w) (hit : (collatzStep^[t]) p=4*(collatzStep^[2*r]) w)
    (budget : oddMoves p t≤r+s) : Possible false r s := by
  have enough := (Mirror.cost le_rfl small (row long) hit).1
  have paid := suffix_rate (marked:=false) (d:=0) (s:=s) pos
    ((first_trit pos).mono (Nat.zero_le _)) (by simpa using long)
    small (by simp) hit enough.le budget
  exact (price_iff ..).mpr ⟨pos,by omega,paid.2⟩

theorem later {r w p t : ℕ} (far : 21≤r) (long : 2^r∣w+1) (small : p<w)
    (hit : (collatzStep^[t]) p=4*(collatzStep^[2*r]) w) :
    r+38 ≤ oddMoves p t := by
  by_contra! cheap
  have one := charges (s:=37) (by omega) long small hit (by omega)
  have best := toll21.1.2.2 37 (shorten (by decide) far one)
  omega

end CollatzMarks.ExitBudget
