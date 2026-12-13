import CollatzMarks.Spare.Time

/-! At the five gains every qualifying visitor at the ninth
move has one specified source and one specified clock. -/
namespace CollatzMarks.Spare
open Reverse Halving Entrance ExitBudget
open Second (peak)
open private no_odd from CollatzMarks.Alternates.Roots
variable {n y p r s d j k : ℕ}

theorem entry (q : Stage n r s) (high : 4≤r) (long : 7≤r+s)
    (miss : ¬Second.Later n r d) (both : Double n r s)
    (pos : 0<p) (lt : p<n) (hit : AtCost p (peak n r s/2) (r+s+d)) :
    ∃ i, Lane n r s i ∧ Side p n r i d := by
  obtain ⟨odd,eq,origin⟩ := q.odd_parent both
  have live := q.live
  have lower := le_of_not_gt (mt (q.goal_lt both).mp (by omega))
  have ev := q.pair.2.1
  have previous : ¬AtCost p (peak n r s) (r+s+d) :=
    fun e => miss (q.before.mpr ⟨p,pos,lt,e⟩)
  have access : AtCost p (branch n r s) (r+(s-1)+d) := by
    have scale : peak n r s=2*(3*goal n r s+1) := by omega
    rw [eq,show r+s+d=r+(s-1)+d+1 by omega] at hit
    rw [scale,show r+s+d=r+(s-1)+d+1 by omega] at previous
    rw [origin]
    by_contra no
    have stop := ((blocks lt).mpr no).halve lower (.inl odd)
    exact (blocks lt).mp (stop.join ((blocks lt).mpr previous) lower) hit
  have tall := le_of_not_gt (mt q.base_lt.mp (by omega))
  obtain ⟨_,v,_,_,_,_,_,b,_⟩ := q.param
  have run : 2^(s-1)∣base n r+1 := ⟨v,b⟩
  have seen : Seen p (base n r) (r+d) (2*(s-1)) := by
    rw [at_last,rise_count run,show s-1+(r+d)=r+(s-1)+d by omega]
    exact access
  obtain ⟨i,above,le,go⟩ := (inspect_rise tall q.three run lt).mp seen
  exact ⟨i,⟨q,high,above,by omega⟩,by rw [Side,show r+i+d=i+(r+d) by omega];exact go⟩

private theorem ordered (pos : 0<y) (go : (collatzStep^[j]) p=y)
    (hit : (collatzStep^[k]) p=y) (same : oddMoves p j=oddMoves p k)
    (le : j≤k) : j=k := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [oddMoves_add,go] at same
  rw [Nat.add_comm,Function.iterate_add_apply,go] at hit
  have eq := no_odd (show oddMoves y t=0 by omega)
  rw [hit] at eq
  by_contra no
  have big := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤t)
  have := Nat.mul_le_mul_right y big
  omega

def Arrives (n r s p j : ℕ) :=
  0<p ∧ p<n ∧ (collatzStep^[j]) p=peak n r s/2 ∧ oddMoves p j≤r+s+9

theorem forced (q : Stage n r s) (high : 4≤r) (long : 7≤r+s)
    (gain : Gain n r s) (both : Double n r s) (arr : Arrives n r s p j) :
    p=source n ∧ j=time r s+1+23 ∧ oddMoves p j=r+s+9 := by
  obtain ⟨pos,lt,go,cost⟩ := arr
  have miss := absent q gain.member (by decide : 9≤10)
  obtain ⟨i,h,side⟩ := entry q high long miss both pos lt ⟨j,go,cost⟩
  obtain ⟨src,last,pay⟩ := h.timed gain.member both lt side
  have exactFee : oddMoves p j=r+s+9 := by
    by_contra no
    exact (by decide : ¬9≤8) ((minimum q high long gain both 8).mp
      (q.after.mpr ⟨p,pos,lt,j,go,by omega⟩))
  have live : 0<peak n r s/2 := by have := q.pair.1;omega
  have eq := exactFee.trans pay.symm
  refine ⟨src,?_,exactFee⟩
  rcases le_total j (time r s+1+23) with h|h
  · exact ordered live go last eq h
  exact (ordered live last go eq.symm h).symm

theorem unique (q : Stage n r s) (high : 4≤r) (long : 7≤r+s)
    (gain : Gain n r s) (both : Double n r s) (p j : ℕ) :
    Arrives n r s p j ↔ p=source n ∧ j=time r s+1+23 := by
  refine ⟨fun arr => (forced q high long gain both arr).imp_right And.left,?_⟩
  rintro ⟨hs,hj⟩
  subst p j
  obtain ⟨v,lo,lt,t,go,pay⟩ := q.after.mp ((minimum q high long gain both 9).mpr le_rfl)
  have found : Arrives n r s v t := ⟨lo,lt,go,pay⟩
  obtain ⟨same,clock,_⟩ := forced q high long gain both found
  rwa [same,clock] at found

end CollatzMarks.Spare
