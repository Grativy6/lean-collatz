import CollatzMarks.Spare.Short
import CollatzMarks.Spare.Bill

/-! Join the small and large regimes. A bounded reverse test now
has an unrestricted incoming clock on the entire stated domain. -/
namespace CollatzMarks.Spare
open Incoming Entrance Thin IntervalMap PairArrival Halving
variable {n k p c t d r s : ℕ}

theorem compressed (odd : n%2=1) (le : k≤n)
    (scale : 2*(shortcut n+1)=c*(k+1)) (shape : c=3 ∨ c=6)
    (cap : d≤10) (hit : Before k n d) :
    Wins (shortcut n) (d+1) c 2 16 := by
  have path : ∃ p>0, ∃ t, (shortcut^[t]) p=shortcut n ∧ odds t p≤d+1 ∧
      c*2^t<2*3^(odds t p) := by
    by_cases high : 564≤k
    · obtain ⟨v,pos,j,_,go,fee,win⟩ := before_wins odd le scale shape high cap hit
      exact ⟨v,pos,j,go,fee,win⟩
    obtain ⟨v,pos,small,j,go,fee⟩ := (compress_before odd le).mp hit
    have bound : c*(v+2)≤2*((shortcut^[j]) v+1) := by
      rw [go,scale];exact Nat.mul_le_mul_left _ (by omega)
    exact ⟨v,pos,j,go,fee,low_price pos (by omega) shape (by omega) bound⟩
  obtain ⟨v,pos,j,go,fee,win⟩ := path
  have length : j≤16 := by
    by_contra! far
    have bound := Nat.mul_le_mul (by omega : 3≤c)
      (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 17≤j))
    have top := Nat.pow_le_pow_right (by decide : 0<3) (by omega : odds j v≤11)
    norm_num at bound top;omega
  exact ⟨v,pos,j,length,go,fee,win⟩

theorem quick (odd : k%2=1) (cap : d≤10) :
    Quick k d ↔ flags d 16 k=true := by
  rw [quick_iff odd,flags,Bool.or_eq_true,first_label odd,PairArrival.price]
  have one : 2*(shortcut k+1)=3*(k+1) := by have := (turn odd).1;omega
  have two : 2*(shortcut (2*k+1)+1)=6*(k+1) := by rw [head];omega
  exact or_congr ⟨compressed odd le_rfl one (.inl rfl) cap,wins_before odd le_rfl one⟩
    ⟨compressed (by omega) (by omega) two (.inr rfl) cap,wins_before (by omega) (by omega) two⟩

theorem all_sizes (q : Stage n r s) (cap : d≤10) :
    Second.Later n r d ↔ flags d 16 n=true := by
  rw [earlier q cap,substitute q.turn q.long q.pos cap]
  exact quick (by have := phase q.turn q.long;omega) cap

theorem decision (q : Stage n r s) (cap : d≤10) :
    Extra n r s d ↔ flags d 16 n=true ∨ r+s=3 ∨
      Double n r s ∧ (r+s≤6 ∨ r≤3 ∨ 9≤d ∧ Gain n r s) := by
  rw [change q cap,all_sizes q cap]

end CollatzMarks.Spare
