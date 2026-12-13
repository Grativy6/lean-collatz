import CollatzMarks.Beyond.Neighbour

/-! Two halvings divide the available scale by four.
The missing first two scales correspond to the quarter
itself and the neighbour just beyond the peak. -/
namespace CollatzMarks.Beyond
open IntervalMap PairArrival Entrance ExitBudget Reverse Halving
open Second (peak)
variable {n r s d k z : ℕ}

theorem Band.quarter (ok : Band n k d 8 36) (eq : k=4*z)
    (large : n≤z) (no : ¬Sender n z d) (next : ¬Sender n (k+2) d) :
    Band n z d 8 3 := by
  subst k
  refine ⟨ok.unit,large,?_⟩
  intro h y low high shape
  rcases shape with odd|rfl
  · match h with
    | 0 =>
      norm_num at low high
      rwa [show y=z by omega]
    | 1 =>
      norm_num at low high
      have rel : 4*z+2=2*y := by omega
      exact (direct_half rel (by omega) (.inl odd)).not.mpr next
    | h+2 =>
      rw [pow_add,show (2:ℕ)^2=4 by decide,Nat.mul_assoc] at low high
      rw [show 4*(8*(z+1)+3)=8*(4*z+1)+36 by ring] at high
      exact ok.block h y low high (.inl odd)
  exact no

theorem at_quarter (q : Stage n r s) (tag : n%3^d≤1) (high : 4≤r)
    (long : 7≤r+s) (both : Double n r s) :
    Band n (peak n r s/4) (d+(r+s)) 8 3 := by
  have clear : ¬Extra n r s d := by rw [Spare.silent q tag];omega
  have no := (one_more q tag).mpr clear
  obtain ⟨exactY,fee,large,_⟩ := quarter q both (by omega)
  rw [clear_iff,exactY,fee,Nat.add_comm (r+s)] at no
  have top : Band n (peak n r s) (d+(r+s)) 8 36 := by
    rw [←Nat.add_assoc]
    by_cases far : 5≤r
    · exact ((first q tag).double_room q.turn far).climb q.run
        (grown (by decide : 2^1*36≤3^1*(3*8)) q.live)
    have prior := (first q tag).cross q.turn q.long (by decide : 16<4*8)
      (grown (by decide : 2^4*(8+2*16)≤3^4*8) high)
    exact prior.climb q.run (grown (by decide : 2^3*36≤3^3*16) (by omega : 3≤s))
  exact top.quarter (by unfold Double at both;omega) large no
    (second_neighbour q tag high long)

theorem four (q : Stage n r s) (tag : n%3^d≤1) (high : 4≤r)
    (long : 7≤r+s) (exit : peak n r s%8=4) : Clear n d (H r s+3) := by
  have both : Double n r s := by unfold Double;omega
  obtain ⟨go,pay,_,_⟩ := quarter q both (by omega)
  exact (at_quarter q tag high long both).next_pair go pay (by omega)

end CollatzMarks.Beyond
