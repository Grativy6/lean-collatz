import CollatzMarks.Mixed.Ninth

/-! The third observation comes from two consecutive odd steps and
one halving. A shorter search cannot always see this visit. -/
namespace CollatzMarks.Entrance
open Reverse IntervalMap
variable {k r q : ℕ}

theorem third_step (side : k%4=3) :
    2*(collatzStep^[3]) k=9*k+5 ∧ oddMoves k 3=2 := by
  have a : collatzStep k=3*k+1 := by rw [collatzStep,if_neg (by rw [Nat.even_iff];omega)]
  have b : collatzStep (3*k+1)=(3*k+1)/2 := by
    rw [collatzStep,if_pos (by rw [Nat.even_iff];omega)]
  have c : collatzStep ((3*k+1)/2)=3*((3*k+1)/2)+1 := by
    rw [collatzStep,if_neg (by rw [Nat.even_iff];omega)]
  change 2*collatzStep (collatzStep (collatzStep k))=9*k+5 ∧
    0+oddUpdate k+oddUpdate (collatzStep k)+oddUpdate (collatzStep (collatzStep k))=2
  rw [a,b,c]
  simp only [oddUpdate];split_ifs <;> omega

/-- The two short views see every visitor through the second
ordinary step on the main side, regardless of the allowance. -/
theorem second_elim {d p : ℕ} (pos : 0<p) (small : p<k) (side : k%4=3)
    (miss : ¬Quick k d) : ¬Seen p k d 2 := by
  intro h
  have e := (last_even small (r:=0) (by omega)).mp h
  exact miss ⟨p,pos,small,.inl e⟩

end CollatzMarks.Entrance
