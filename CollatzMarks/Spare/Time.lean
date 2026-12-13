import CollatzMarks.Spare.Quotient

/-! Retain the visitor and both clocks when passing through
the alternate route. The prefix proof gives a total of 23
additional ordinary steps, whichever side edge was used. -/
namespace CollatzMarks.Spare
open Reverse Entrance Halving ExitBudget
open Second (peak)
open private no_odd from CollatzMarks.Alternates.Roots
variable {n p r s i d j : ℕ}

private theorem quarters (z : ℕ) :
    (collatzStep^[2]) (4*z)=z ∧ oddMoves (4*z) 2=0 := by
  exact ⟨Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos 2) (no_odd (oddMoves_halves 2 z)),
    oddMoves_halves 2 z⟩

theorem Lane.finish (h : Lane n r s i) (both : Double n r s) :
    let x := 4*endValue (base n r) i
    (collatzStep^[2*(s-i)+2]) x=peak n r s/2 ∧ oddMoves x (2*(s-i)+2)=s-i := by
  let w := base n r
  let z := endValue w 1
  have pos := h.live
  have large := h.le
  obtain ⟨_,v,_,_,_,_,_,b,_⟩ := h.stage.param
  have go : 2^i∣w+1 :=
    (pow_dvd_pow 2 (by omega : i ≤ s-1)).trans (show 2^(s-1)∣w+1 from ⟨v,b⟩)
  have init := rise_count ((pow_dvd_pow 2 pos).trans go)
  have atI := rise_count go
  have align : (collatzStep^[2*i]) (4*z)=endValue w i ∧ oddMoves (4*z) (2*i)=i-1 := by
    have split : 2*i=2+2*(i-1) := by omega
    norm_num only [Nat.reduceMul] at init
    rw [split,oddMoves_add,init] at atI
    unfold endValue
    rw [split,oddMoves_add,(quarters z).1,(quarters z).2,zero_add,
      Nat.add_comm 2,Function.iterate_add_apply,(quarters z).1,Function.iterate_add_apply]
    change 1+oddMoves z (2*(i-1))=i at atI
    exact ⟨rfl,by omega⟩
  have prev := h.stage.finish (by omega) both
  change (collatzStep^[2*s]) (4*z)=_ ∧ oddMoves (4*z) (2*s)=_ at prev
  rw [show 2*s=2*i+2*(s-i) by omega,oddMoves_add,align.1,align.2,
    Nat.add_comm (2*i),Function.iterate_add_apply,align.1] at prev
  change (collatzStep^[2*(s-i)+2]) (4*endValue w i)=_ ∧
    oddMoves (4*endValue w i) (2*(s-i)+2)=_
  rw [Function.iterate_add_apply,(quarters _).1,Nat.add_comm _ 2,oddMoves_add,
    (quarters _).1,(quarters _).2,zero_add]
  exact ⟨prev.1,by omega⟩

theorem Lane.timed (h : Lane n r s i) (tag : n%19683∈tags)
    (both : Double n r s) (low : p<n) (side : Side p n r i 9) :
    p=source n ∧
    (collatzStep^[time r s+1+23]) p=peak n r s/2 ∧
    oddMoves p (time r s+1+23)=r+s+9 := by
  obtain ⟨b,c,a,w,ok,pay,j,hit,fee⟩ := h.extract low side
  obtain ⟨same,dur,price⟩ := prefix_price tag (ok.listed h.high h.live pay (by decide))
    (floor h.stage h.high) low hit fee
  obtain ⟨go,bill⟩ := h.suffix ok
  obtain ⟨last,cost⟩ := h.finish both
  have lt := h.le
  rw [show time r s+1+23=j+((2*r+c+(2*i+b))+(2*(s-i)+2)) by unfold time;omega,
    oddMoves_add,hit,price,oddMoves_add,go,bill,cost,Nat.add_comm j,Function.iterate_add_apply,
    hit,Nat.add_comm (2*r+c+(2*i+b)),Function.iterate_add_apply,go,last]
  exact ⟨same,rfl,by omega⟩

end CollatzMarks.Spare
