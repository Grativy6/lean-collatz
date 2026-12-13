import CollatzMarks.Halving.Branch
import CollatzMarks.LongReturn.Attach

/-! Use the negative cycle through −5 as a template. All witnesses
and both clocks in the resulting meeting are ordinary positive paths. -/
namespace CollatzMarks.Halving
open IntervalMap PairArrival Second Entrance ExitBudget Reverse
variable {n r s h d p : ℕ}

theorem cycle (h : ℕ) :
    (Mirror.minusStep^[5*h+2]) 5=7 ∧ Mirror.count 5 (5*h+2)=2*h+1 := by
  induction h with
  | zero => decide +kernel
  | succ h ih =>
    rw [show 5*(h+1)+2=5+(5*h+2) by ring,Function.iterate_add_apply,ih.1]
    have recur (j : ℕ) : Mirror.count 5 (5+j)=2+Mirror.count 5 j := by
      rw [Nat.add_comm 5]
      change 1+(0+(1+(0+(0+Mirror.count 5 j))))=_
      omega
    rw [recur,ih.2]
    exact ⟨by decide,by omega⟩

def seed (n h : ℕ) := 2^(h+2)*(n+1)-5

theorem Stage.lift_cycle (q : Stage n r s) (length : r=2*h+1) :
    (collatzStep^[5*h+2]) (seed n h)=16*base n r+5 ∧
    oddMoves (seed n h) (5*h+2)=r := by
  obtain ⟨u,init,_,_⟩ := q.turn
  have bound := q.pos
  have lower := Nat.le_mul_of_pos_left (n+1) (Nat.two_pow_pos (h+2))
  have input : seed n h+5=2^(5*h+2-Mirror.count 5 (5*h+2))*(4*u) := by
    rw [seed,Nat.sub_add_cancel (by omega),init,←Nat.mul_assoc,←pow_add,(cycle h).2,
      show h+2+r=5*h+2-(2*h+1)+2 by omega,pow_add]
    ring
  obtain ⟨out,count⟩ := Mirror.realize (by omega : 2∣4*u) input
  rw [(cycle h).1,(cycle h).2,←length,Nat.mul_left_comm (3^r) 4] at out
  have := q.base_eq init
  rw [(cycle h).2] at count
  exact ⟨by omega,by omega⟩

theorem Stage.spare (q : Stage n r s) (length : r=2*h+1) (live : 2≤s) :
    (collatzStep^[5*h+6]) (seed n h)=4*endValue (base n r) 1 ∧
    oddMoves (seed n h) (5*h+6)=r+1 := by
  obtain ⟨_,v,_,_,_,_,_,b,_⟩ := q.param
  have div : 2^1∣base n r+1 :=
    (pow_dvd_pow 2 (by omega : 1≤s-1)).trans (show 2^(s-1)∣base n r+1 from ⟨v,b⟩)
  obtain ⟨u,eq⟩ := div
  have finish := end_eq eq
  obtain ⟨go,paid⟩ := q.lift_cycle length
  have part := Entrance.path (s:=3) (x:=5) (a:=1) (y:=2) (by decide +kernel) (2*base n r)
  rw [show 2^3*(2*base n r)=16*base n r by ring] at part
  norm_num only [Nat.reduceAdd,Nat.reducePow] at part finish eq
  rw [show 5*h+6=5*h+2+4 by omega,oddMoves_add,paid,Nat.add_comm (5*h+2),
    Function.iterate_add_apply,go,part.1,part.2]
  exact ⟨by omega,rfl⟩

end CollatzMarks.Halving
