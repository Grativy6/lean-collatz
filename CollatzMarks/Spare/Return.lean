import CollatzMarks.Spare.Unique

/-! One extra odd move cannot take a visitor around the same
meeting point twice. The only positive cycle of that price
lies below the long-climb meeting. -/
namespace CollatzMarks.Spare
open Reverse Halving Entrance ExitBudget
open private no_odd from CollatzMarks.Alternates.Roots
variable {n p y r s t j k : ℕ}

private theorem one_move (hit : (collatzStep^[t]) p=y) (cost : oddMoves p t=1) :
    ∃ v w u, p=2^v*u ∧ 2^w*y=3*u+1 ∧ u%2=1 := by
  induction t generalizing p with
  | zero => rw [oddMoves] at cost;omega
  | succ t ih =>
    rw [Nat.add_comm t 1,oddMoves_add,Function.iterate_one,oddMoves,oddMoves,
      Function.iterate_zero_apply] at cost
    rw [Function.iterate_succ_apply] at hit
    by_cases even : p%2=0
    · rw [oddUpdate,if_pos even,zero_add,zero_add] at cost
      obtain ⟨v,w,u,a,b,c⟩ := ih hit cost
      rw [collatzStep,if_pos (Nat.even_iff.mpr even)] at a
      exact ⟨v+1,w,u,by rw [pow_succ',Nat.mul_assoc,←a];omega,b,c⟩
    rw [oddUpdate,if_neg even] at cost
    have eq := no_odd (show oddMoves (collatzStep p) t=0 by omega)
    rw [hit,collatzStep,if_neg (mt Nat.even_iff.mp even)] at eq
    exact ⟨0,t,p,by simp,eq,by omega⟩

theorem tiny_loop (hit : (collatzStep^[t]) p=p) (cost : oddMoves p t=1) : p≤4 := by
  obtain ⟨v,w,u,base,out,odd⟩ := one_move hit cost
  have div : u∣1 := by
    have left : u∣3*u+1 := by rw [←out,base];exact dvd_mul_of_dvd_right (dvd_mul_left ..) _
    exact (Nat.dvd_add_right (dvd_mul_left u 3)).mp left
  have := Nat.eq_one_of_dvd_one div
  have le : p≤2^w*p := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  omega

theorem same_return (big : 4<y) (hit : (collatzStep^[j]) p=y)
    (again : (collatzStep^[k]) p=y) (fee : oddMoves p j=oddMoves p k+1) : False := by
  have le : k≤j := by
    by_contra! before
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le before.le
    rw [oddMoves_add] at fee;omega
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_comm,Function.iterate_add_apply,again] at hit
  rw [oddMoves_add,again] at fee
  exact big.not_ge (tiny_loop hit (by omega))

theorem tenth_gate (q : Stage n r s) (high : 4≤r) (long : 7≤r+s)
    (gain : Gain n r s) (both : Double n r s) (pos : 0<p) (lt : p<n)
    (hit : (collatzStep^[j]) p=Second.peak n r s/2)
    (cost : oddMoves p j=r+s+10) :
    ∃ i b c a w t, Listed r i b c a w ∧
      (collatzStep^[t]) p=gate n b c a w ∧ oddMoves p t=10 := by
  have miss := absent q gain.member (by decide : 10≤10)
  obtain ⟨i,lane,path⟩ := entry q high long miss both pos lt ⟨j,hit,cost.le⟩
  obtain ⟨b,c,a,w,shape,fee,t,go,budget⟩ := lane.extract lt path
  by_cases low : oddMoves p t≤9
  · obtain ⟨g,f⟩ := lane.suffix shape
    have cheap : Side p n r i 9 := by
      rw [Side,Nat.add_comm (r+i)]
      exact Second.append ⟨t,go,low⟩ ⟨_,g,f.le⟩
    obtain ⟨_,back,price⟩ := lane.timed gain.member both lt cheap
    have large := le_of_not_gt (mt q.drop.mp (by omega))
    have := q.pos
    exact (same_return (by omega) hit back (by omega)).elim
  exact ⟨_,_,_,_,_,_,shape.listed high lane.live fee (by decide),go,by omega⟩

end CollatzMarks.Spare
