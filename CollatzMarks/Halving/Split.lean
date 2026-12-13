import CollatzMarks.Halving.Sizes

/-! At the extra halving, the other incoming edge is available
exactly on a double exit. The branch can start from a smaller
number outright or can require an incoming path of its own. -/
namespace CollatzMarks.Halving
open IntervalMap PairArrival Second Entrance ExitBudget Reverse
variable {n r s p d y k : ℕ}

theorem halve (hit : AtCost p (2*y) d) : AtCost p y d := by
  obtain ⟨t,h,price⟩ := hit
  refine ⟨t+1,?_,?_⟩
  · rw [Function.iterate_succ_apply',h];simp [collatzStep]
  rw [oddMoves,h,oddUpdate,if_pos (by omega),add_zero];exact price

theorem triple (hit : AtCost p y d) (odd : y%2=1) : AtCost p (3*y+1) (d+1) := by
  obtain ⟨t,h,price⟩ := hit
  refine ⟨t+1,?_,?_⟩
  · rw [Function.iterate_succ_apply',h,collatzStep,if_neg (by rw [Nat.even_iff];omega)]
  rw [oddMoves,h,oddUpdate,if_neg (by omega)];omega

theorem direct (lt : y<n) (live : 0<y) : Sender n y d :=
  ⟨y,live,lt,0,rfl,Nat.zero_le _⟩

theorem Stage.via (h : Stage n r s) (both : Double n r s)
    (hit : Sender n (branch n r s) (r+(s-1)+d)) : Extra n r s d := by
  obtain ⟨odd,eq,origin⟩ := h.odd_parent both
  obtain ⟨p,pos,lt,seen⟩ := hit
  have live := h.live
  rw [origin] at seen
  rw [h.after,eq,show r+s+d=r+(s-1)+d+1 by omega]
  exact ⟨p,pos,lt,triple (halve seen) odd⟩

theorem Stage.small_base (h : Stage n r s) (short : r≤3) :
    Sender n (branch n r s) (r+(s-1)+d) := by
  have ge := h.pos
  have high := (sizes h.turn h.long).1
  obtain ⟨_,v,_,_,_,_,_,b,_⟩ := h.param
  exact ⟨base n r,by unfold base;omega,h.base_lt.mpr short,2*(s-1),rfl,
    by rw [rise_count (show 2^(s-1)∣base n r+1 from ⟨v,b⟩)];omega⟩

def Rescue (n r s d : ℕ) :=
  r+s=3 ∨ (Double n r s ∧
    (r+s≤6 ∨ r≤3 ∨ Sender n (branch n r s) (r+(s-1)+d)))

theorem Stage.decision (h : Stage n r s) :
    Extra n r s d ↔ Later n r d ∨ Rescue n r s d := by
  constructor
  · intro yes
    by_cases short : r+s=3
    · exact .inr (.inl short)
    have tall : n≤peak n r s/2 := le_of_not_gt (mt h.drop.mp short)
    by_cases both : Double n r s
    · by_cases cheap : r+s≤6
      · exact .inr (.inr ⟨both,.inl cheap⟩)
      by_cases near : r≤3
      · exact .inr (.inr ⟨both,.inr (.inl near)⟩)
      by_cases old : Later n r d
      · exact .inl old
      obtain ⟨p,pos,lt,hit⟩ := h.after.mp yes
      refine .inr (.inr ⟨both,.inr (.inr ⟨p,pos,lt,?_⟩)⟩)
      obtain ⟨odd,eq,origin⟩ := h.odd_parent both
      have live := h.live
      have lower := le_of_not_gt (mt (h.goal_lt both).mp cheap)
      have ev := h.pair.2.1
      have scale : peak n r s=2*(3*goal n r s+1) := by omega
      rw [eq,show r+s+d=r+(s-1)+d+1 by omega] at hit
      by_contra miss
      have previous : ¬AtCost p (peak n r s) (r+s+d) :=
        fun e => old (h.before.mpr ⟨p,pos,lt,e⟩)
      rw [scale,show r+s+d=r+(s-1)+d+1 by omega] at previous
      rw [origin] at miss
      have stop := ((blocks lt).mpr miss).halve lower (.inl odd)
      exact (blocks lt).mp (stop.join ((blocks lt).mpr previous) lower) hit
    left
    obtain ⟨p,pos,lt,hit⟩ := h.after.mp yes
    have even := h.pair.2.1
    unfold Double at both
    refine h.before.mpr ⟨p,pos,lt,?_⟩
    by_contra miss
    have stop := (blocks lt).mpr miss
    rw [show peak n r s=2*(peak n r s/2) by omega] at stop
    exact (blocks lt).mp (stop.halve tall (.inl (by omega))) hit
  rintro (old|short|⟨both,cheap|near|hit⟩)
  · exact h.extend old
  · have eq := h.pair.1
    exact h.after.mpr (direct (h.drop.mpr short) (by omega))
  · obtain ⟨odd,eq,_⟩ := h.odd_parent both
    have live := h.live
    rw [h.after,eq,show r+s+d=r+(s-1)+d+1 by omega]
    exact ⟨goal n r s,by omega,(h.goal_lt both).mpr cheap,
      triple ⟨0,rfl,Nat.zero_le _⟩ odd⟩
  · exact h.via both (h.small_base near)
  exact h.via both hit

end CollatzMarks.Halving
