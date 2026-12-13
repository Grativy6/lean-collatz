import CollatzMarks.Mixed.ReadTurn

/-! A concrete partner whose visit the short view loses. A different
sender preserves the yes/no answer about existence on the same turn. -/
namespace CollatzMarks.Entrance
open Reverse IntervalMap

def Fixed (p k d : ℕ) := Seen p k d 1 ∨ Seen p (2*k+1) d 1

theorem ninth_turn : Turn 220203 2 := ⟨55051,by decide,by decide,by decide +kernel⟩

private theorem late {j : ℕ} (paid : oddMoves 183295 j≤10) : j<26 := by
  by_contra! high
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le high
  rw [oddMoves_add,show oddMoves 183295 26=11 by decide +kernel] at paid
  omega

private theorem never :
    (List.range 26).all (fun j =>
      let v := (collatzStep^[j]) 183295
      v != 660610 && v != 1321222)=true := by decide +kernel

theorem lost : ¬Fixed 183295 220203 9 := by
  have reject (j : ℕ) (bill : oddMoves 183295 j≤10) :
      (collatzStep^[j]) 183295 ≠ 660610 ∧ (collatzStep^[j]) 183295 ≠ 1321222 := by
    have h := List.all_eq_true.mp never j (List.mem_range.mpr (late bill))
    simpa using h
  rw [Fixed,at_last,at_last]
  rintro (⟨j,hit,paid⟩|⟨j,hit,paid⟩)
  · exact (reject j paid).1 hit
  exact (reject j paid).2 hit

theorem gained : Seen 183295 220203 9 7 :=
  ⟨3,by decide,26,by decide +kernel,by decide +kernel⟩

theorem alternate : Fixed 154655 220203 9 :=
  .inr ⟨0,by decide,14,by decide +kernel,by decide +kernel⟩

theorem nine_changes_sender :
    0<183295 ∧ 183295<220203 ∧ Seen 183295 220203 9 (2*2+3) ∧
    ¬Fixed 183295 220203 9 ∧ 0<154655 ∧ 154655<220203 ∧ Fixed 154655 220203 9 :=
  ⟨by decide,by decide,gained,lost,by decide,by decide,alternate⟩

end CollatzMarks.Entrance
