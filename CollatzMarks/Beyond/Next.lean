import CollatzMarks.Beyond.Run

/-! Keep the clock from the two-climb experiment. H is the
instant just after the second peak's first halving. -/
namespace CollatzMarks.Beyond
open IntervalMap PairArrival Entrance ExitBudget Reverse Halving
open Second (peak)
open private power from CollatzMarks.Halving.Sizes
variable {n r s d p j k a m b : ℕ}

def H (r s : ℕ) := time r s+1

theorem previous (_q : Stage n r s) :
    Clear n d (H r s) ↔ ¬Extra n r s d := by
  simp only [H,Extra,Clear,not_exists,not_and]

theorem even_next (eq : (collatzStep^[j]) n=2*k) (high : n≤k)
    (only : k%2=1 ∨ k%3=2) : Clear n d (j+1) ↔ Clear n d j := by
  rw [clear_iff,clear_iff,oddMoves,Function.iterate_succ_apply',eq,
    oddUpdate,if_pos (by omega),add_zero,show collatzStep (2*k)=k by simp [collatzStep]]
  exact (direct_half rfl high only).not

theorem Band.next_pair (ok : Band n k (d+a) m b)
    (eq : (collatzStep^[j]) n=k) (paid : oddMoves n j=a)
    (odd : k%2=1) : Clear n d (j+2) := by
  have first : collatzStep k=3*k+1 := by
    rw [collatzStep,if_neg (by rw [Nat.even_iff];omega)]
  have next : (collatzStep^[2]) k=(3*k+1)/2 := by
    change collatzStep (collatzStep k)=_
    rw [first,collatzStep,if_pos (by rw [Nat.even_iff];omega)]
  have bill : oddMoves k 2=1 := by
    simp [oddMoves,oddUpdate,first,odd,show (3*k+1)%2=0 by omega]
  have step : 2*((3*k+1)/2)=3*k+1 := by omega
  have go := (ok.rise step (show 2*0≤3*b by omega)).here
  rw [clear_iff,oddMoves_add,paid,eq,bill,Nat.add_comm j,Function.iterate_add_apply,
    eq,next,show a+1+d=d+a+1 by omega]
  exact go

theorem first (q : Stage n r s) (tag : n%3^d≤1) : Band n n d 8 8 :=
  initial (by have := phase q.turn q.long;omega) tag (by decide)

theorem at_single (q : Stage n r s) (tag : n%3^d≤1) (keep : ¬Extra n r s d)
    (one : ¬Double n r s) : Band n (peak n r s/2) (d+(r+s)) 8 1 := by
  have old := first q tag
  have enough := q.long
  have retain : r+s≠3 := fun h => keep (q.decision.mpr (.inr (.inl h)))
  have top : Band n (peak n r s) (d+r+s) 8 (8+2*1) := by
    by_cases long : 3≤r
    · exact (old.reset q.turn long).climb q.run
        (grown (by decide : 2^1*(8+2*1)≤3^1*8) q.live)
    have low := old.cross q.turn q.long (by decide : 5<4*8)
      (grown (by decide : 2^2*(8+2*5)≤3^2*8) q.long)
    exact low.climb q.run (grown (by decide : 2^2*(8+2*1)≤3^2*5)
      (by have := q.live;omega : 2≤s))
  have bound := le_of_not_gt (mt q.drop.mp retain)
  have even := q.pair.2.1
  unfold Double at one
  rw [←Nat.add_assoc]
  exact top.free (by omega) bound (.inl (by omega)) (.inl (by decide)) le_rfl

theorem single (q : Stage n r s) (tag : n%3^d≤1) (one : ¬Double n r s) :
    Clear n d (H r s+2) ↔ ¬Extra n r s d := by
  refine ⟨fun e => (previous q).mp (e.earlier (by omega)),?_⟩
  intro keep
  have even := q.pair.2.1
  have odd : peak n r s/2%2=1 := by unfold Double at one;omega
  exact (at_single q tag keep one).next_pair q.height.2.2.1 q.height.2.2.2 odd

theorem quarter (q : Stage n r s) (both : Double n r s) (long : 6≤r+s) :
    (collatzStep^[H r s+1]) n=peak n r s/4 ∧ oddMoves n (H r s+1)=r+s ∧
    n≤peak n r s/4 ∧ peak n r s/4%3=2 := by
  have above := q.tall (M:=4) (power (d:=6) (by decide) long)
  have rel := q.pair.1
  unfold Double at both
  rw [H,oddMoves,Function.iterate_succ_apply',q.height.2.2.2,q.height.2.2.1,
    collatzStep,if_pos (by rw [Nat.even_iff];omega),oddUpdate,if_pos (by omega)]
  exact ⟨by omega,by omega,by omega,by omega⟩

theorem one_more (q : Stage n r s) (tag : n%3^d≤1) :
    Clear n d (H r s+1) ↔ ¬Extra n r s d := by
  refine ⟨fun e => (previous q).mp (e.earlier (by omega)),?_⟩
  intro keep
  by_cases both : Double n r s
  · have long : 6≤r+s := by
      by_contra! low
      exact keep (q.decision.mpr (.inr (.inr ⟨both,.inl (by omega)⟩)))
    obtain ⟨_,_,large,mod⟩ := quarter q both long
    have eq : (collatzStep^[H r s]) n=2*(peak n r s/4) := by
      rw [H,q.height.2.2.1];unfold Double at both;omega
    exact (even_next eq large (.inr mod)).mpr ((previous q).mpr keep)
  exact ((single q tag both).mpr keep).earlier (by omega)

end CollatzMarks.Beyond
