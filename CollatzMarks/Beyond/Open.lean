import CollatzMarks.Beyond.Ninth

/-! The first reopening of the zero and one labels two ticks
later is decided by four low peak bits and the two lengths.
Every positive case has a witness costing at most two odd moves. -/
namespace CollatzMarks.Beyond
open IntervalMap PairArrival Entrance ExitBudget Reverse Halving
open Second (peak)
variable {n r s d : ℕ}

def Opens (n r s : ℕ) :=
  peak n r s%16=0 ∧ (r+s≤9 ∨ r=9 ∧ s=1)

theorem through_one (q : Stage n r s) (high : 4≤r) (long : 7≤r+s)
    (tag : n%3^d≤1) : Clear n d (H r s+1) := by
  rw [one_more q tag,Spare.silent q tag];omega

theorem classify (q : Stage n r s) (high : 4≤r) (long : 7≤r+s)
    (tag : n%3^d≤1) : ¬Clear n d (H r s+2) ↔ Opens n r s := by
  have prior := through_one q high long tag
  by_cases exit : peak n r s%16=0
  · rw [sole_entry q long exit prior,parent_test q tag high exit,Opens,and_iff_right exit]
  have guard : Clear n d (H r s+2) := by
    by_cases both : Double n r s
    · unfold Double at both
      by_cases e : peak n r s%8=4
      · exact (four q tag high long e).earlier (by omega)
      obtain ⟨go,_,_⟩ := quarter q (by exact both) (by omega)
      obtain ⟨_,_,hi⟩ := eighth q long (by omega)
      have rel : (collatzStep^[H r s+1]) n=2*(peak n r s/8) := by rw [go];omega
      exact (even_next rel hi (.inl (by omega))).mpr prior
    exact (single q tag both).mpr ((previous q).mp (prior.earlier (by omega)))
  exact iff_of_false (not_not.mpr guard) (fun e => exit e.1)

def Short (n r s : ℕ) := ∃ p>0, p<n ∧ ∃ j≤3,
  (collatzStep^[j]) p=(collatzStep^[H r s+2]) n ∧ oddMoves p j≤2

theorem short (q : Stage n r s) (high : 4≤r) (long : 7≤r+s)
    (yes : Opens n r s) : Short n r s := by
  rcases yes with ⟨exit,cheap|⟨rfl,rfl⟩⟩
  · obtain ⟨eq,odd⟩ := facts q exit
    obtain ⟨go,_,_⟩ := eighth q long (by omega)
    refine ⟨parent n r s,by omega,(crosses q high exit).mpr cheap,1,by decide,?_,?_⟩
    · rw [go,Function.iterate_one,collatzStep,if_neg (by rw [Nat.even_iff];omega)]
      omega
    exact (Mirror.moves_le _ _).trans (by decide)
  obtain ⟨_,pos,low,_,_,go,bill⟩ := bypass q exit
  exact ⟨_,pos,low,3,le_rfl,go,bill.le⟩

theorem first_contact (q : Stage n r s) (high : 4≤r) (long : 7≤r+s)
    (tag : n%3^d≤1) :
    Clear n d (H r s+1) ∧ (¬Clear n d (H r s+2) ↔ Short n r s) := by
  refine ⟨through_one q high long tag,fun h => short q high long ((classify q high long tag).mp h),?_⟩
  rintro ⟨p,pos,lt,j,_,go,fee⟩ no
  have le : oddMoves n (H r s)≤oddMoves n (H r s+2) := by rw [oddMoves_add];omega
  have price : oddMoves n (H r s)=r+s := q.height.2.2.2
  exact no p pos lt (at_last.mpr ⟨j,go,by omega⟩)

theorem minimum_cost (q : Stage n r s) (high : 4≤r) (long : 7≤r+s) :
    ¬Clear n 0 (H r s+2) ↔ Opens n r s :=
  classify q high long (Nat.mod_lt n (by decide : 0<1)).le

theorem excluded (q : Stage n r s) (high : 4≤r) (long : 7≤r+s)
    (yes : Opens n r s) : ¬Minimum n := by
  obtain ⟨p,pos,lt,j,_,go,_⟩ := short q high long yes
  exact fun bad => lt.not_ge (bad.floor pos ⟨_,_,go.symm⟩)

end CollatzMarks.Beyond
