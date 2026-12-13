import CollatzMarks.Beyond.Height

/-! In the ten-rung exception the first odd predecessor is too
high, but its immediate odd shortcut predecessor is small enough.
This route is available at zero extra price. -/
namespace CollatzMarks.Beyond
open IntervalMap PairArrival Entrance ExitBudget Reverse Halving
open Second (peak)
variable {n r s d : ℕ}

theorem first_only (q : Stage n r 1) (exit : peak n r 1%16=0)
    {u : ℕ} (src : n+1=2^r*u) :
    2^5*parent n r 1+11=3^r*u := by
  obtain ⟨v,eq⟩ := q.run
  have a := q.base_eq src
  have half := (sizes q.turn q.long).2.1
  have b : peak n r 1+1=3^1*v := end_eq eq
  have := (facts q exit).1
  unfold Halving.base at a;omega

def secondParent (n : ℕ) := (2*parent n 9 1-1)/3

private theorem price {x u : ℕ} (pos : 7≤n) (src : n+1=512*u)
    (eq : 32*x+11=19683*u) : 3*((2*x-1)/3)+1=2*x ∧ (2*x-1)/3<n := by
  have mult : 3∣32*x+11 := ⟨6561*u,by rw [eq];ring⟩
  refine ⟨?_,?_⟩
  · have : 0<x := by omega
    clear * - this mult;omega
  omega

private theorem moves {p x y : ℕ} (one : 3*p+1=2*x) (par : x%2=1) (eq : y=24*x+8) :
    0<p ∧ (collatzStep^[2]) p=x ∧ oddMoves p 2=1 ∧
    (collatzStep^[3]) p=y/8 ∧ oddMoves p 3=2 := by
  have odd : p%2=1 := by omega
  have step : collatzStep p=2*x := by rw [collatzStep,if_neg (by rw [Nat.even_iff];omega),one]
  have two : (collatzStep^[2]) p=x := by
    change collatzStep (collatzStep p)=_
    rw [step];simp [collatzStep]
  have fee : oddMoves p 2=1 := by simp [oddMoves,oddUpdate,step,odd]
  refine ⟨by omega,two,fee,?_,?_⟩
  · rw [show 3=2+1 by decide,Function.iterate_succ_apply',two,collatzStep,
      if_neg (by rw [Nat.even_iff];omega)]
    omega
  rw [show 3=2+1 by decide,oddMoves,two,fee,oddUpdate,if_neg (by omega)]

theorem bypass (q : Stage n 9 1) (exit : peak n 9 1%16=0) :
    n≤parent n 9 1 ∧ 0<secondParent n ∧ secondParent n<n ∧
    (collatzStep^[2]) (secondParent n)=parent n 9 1 ∧
    oddMoves (secondParent n) 2=1 ∧
    (collatzStep^[3]) (secondParent n)=(collatzStep^[24]) n ∧
    oddMoves (secondParent n) 3=2 := by
  obtain ⟨u,src,_,_⟩ := q.turn
  have eq := first_only q exit src
  obtain ⟨top,par⟩ := facts q exit
  have lt := le_of_not_gt ((crosses q (by decide) exit).not.mpr (by decide))
  have pos := q.pos
  have both := price pos src eq
  have one : 3*secondParent n+1=2*parent n 9 1 := both.1
  obtain ⟨low,two,fee,three,bill⟩ := moves one par top
  have target : (collatzStep^[24]) n=peak n 9 1/8 :=
    (eighth q (by decide) (by clear * - exit;omega)).1
  exact ⟨lt,low,both.2,two,fee,three.trans target.symm,bill⟩

theorem parent_test (q : Stage n r s) (tag : n%3^d≤1)
    (high : 4≤r) (exit : peak n r s%16=0) :
    Sender n (parent n r s) (d+(r+s-1)) ↔ r+s≤9 ∨ r=9 ∧ s=1 := by
  obtain ⟨eq,odd⟩ := facts q exit
  by_cases cheap : parent n r s<n
  · exact iff_of_true (direct cheap (by omega)) (.inl ((crosses q high exit).mp cheap))
  have long := mt (crosses q high exit).mpr cheap
  have live := q.live
  by_cases many : 2≤s
  · obtain ⟨_,v,_,_,_,_,_,_,top,_⟩ := q.param
    have div := dvd_mul_of_dvd_left (pow_dvd_pow 3 many) v
    have stop := no_three (by omega : 3∣parent n r s) (le_of_not_gt cheap) (d:=d+(r+s-1))
    exact iff_of_false stop (by omega)
  obtain rfl : s=1 := by omega
  rw [Nat.add_sub_cancel]
  by_cases nine : r=9
  · subst r
    obtain ⟨_,lo,lt,hit,fee,_⟩ := bypass q exit
    exact iff_of_true ⟨_,lo,lt,2,hit,by omega⟩ (.inr ⟨rfl,rfl⟩)
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r≠0 by omega)
  obtain ⟨u,src,_,_⟩ := q.turn
  exact iff_of_false (eleven src (by omega) tag odd (first_only q exit src)) (by omega)

end CollatzMarks.Beyond
