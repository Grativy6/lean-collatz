import CollatzMarks.Beyond.Eleven

/-! On a long pair of climbs, even the eighth of the peak
is still high. Its odd parent crosses the starting height
precisely between nine and ten total rungs. -/
namespace CollatzMarks.Beyond
open IntervalMap PairArrival Entrance ExitBudget Reverse Halving
open Second (peak)
open private power from CollatzMarks.Halving.Sizes
variable {n r s d : ℕ}

theorem upper (q : Stage n r s) (high : 4≤r) (short : r+s≤9) :
    peak n r s+1≤20*(n+1) := by
  obtain ⟨u,v,src,odd,rel,_,_,_,top,_⟩ := q.param
  have big : 81≤3^r*u := (Nat.pow_le_pow_right (by decide : 0<3) high).trans
    (Nat.le_mul_of_pos_right _ (by omega : 0<u))
  have rate : 82*3^(r+s)≤40*2^(r+s)*81 := by
    generalize r+s=i at short ⊢
    interval_cases i <;> decide
  rw [top,src]
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<81*2^(s+1))
  calc
    _ = 3^s*(81*(2^(s+1)*v)) := by ring
    _ ≤ 3^s*(82*(3^r*u)) := Nat.mul_le_mul_left _ (by omega)
    _ = 82*3^(r+s)*u := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ rate
    _ = _ := by ring

def parent (n r s : ℕ) := peak n r s/24

theorem facts (q : Stage n r s) (exit : peak n r s%16=0) :
    peak n r s=24*parent n r s+8 ∧ parent n r s%2=1 := by
  have rel := q.pair.1
  unfold parent;omega

theorem crosses (q : Stage n r s) (high : 4≤r) (exit : peak n r s%16=0) :
    parent n r s<n ↔ r+s≤9 := by
  have eq := (facts q exit).1
  constructor
  · intro lt
    by_contra! wrong
    have := q.tall (M:=24) (power (d:=10) (by decide) wrong)
    omega
  intro short
  have := upper q high short
  have := q.pos
  omega

theorem eighth (q : Stage n r s) (long : 7≤r+s) (exit : peak n r s%8=0) :
    (collatzStep^[H r s+2]) n=peak n r s/8 ∧
    oddMoves n (H r s+2)=r+s ∧ n≤peak n r s/8 := by
  obtain ⟨go,pay,_,_⟩ := quarter q (by unfold Double;omega) (by omega)
  have top := q.tall (M:=8) (power (d:=7) (by decide) long)
  rw [show H r s+2=H r s+1+1 by omega,Function.iterate_succ_apply',oddMoves,pay,go,
    oddUpdate,if_pos (by omega),collatzStep,if_pos (by rw [Nat.even_iff];omega)]
  exact ⟨by omega,by omega,by omega⟩

theorem sole_entry (q : Stage n r s) (long : 7≤r+s)
    (exit : peak n r s%16=0) (miss : Clear n d (H r s+1)) :
    ¬Clear n d (H r s+2) ↔ Sender n (parent n r s) (d+(r+s-1)) := by
  obtain ⟨top,odd⟩ := facts q exit
  obtain ⟨go,pay,large⟩ := eighth q long (by omega)
  obtain ⟨first,prior,_⟩ := quarter q (by unfold Double;omega) (by omega)
  rw [clear_iff,first,prior] at miss
  rw [clear_iff,go,pay,not_not,show peak n r s/8=3*parent n r s+1 by omega,
    show r+s+d=d+(r+s-1)+1 by omega]
  constructor
  · rintro ⟨p,pos,lt,t,hit,cost⟩
    obtain _|j := t
    · rw [Function.iterate_zero_apply] at hit;omega
    rw [Function.iterate_succ_apply',collatzStep] at hit
    rw [oddMoves,oddUpdate] at cost
    split at hit
    · rename_i even;rw [Nat.even_iff] at even
      exact (miss ⟨p,pos,lt,j,by omega,by omega⟩).elim
    rename_i away;rw [Nat.even_iff] at away
    rw [if_neg away] at cost
    exact ⟨p,pos,lt,j,by omega,by omega⟩
  rintro ⟨p,pos,lt,hit⟩
  exact ⟨p,pos,lt,triple hit odd⟩

end CollatzMarks.Beyond
