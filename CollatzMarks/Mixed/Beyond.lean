import CollatzMarks.Mixed.Five

/-! Even an unlimited incoming allowance cannot fix a window
that stops too early on the original trajectory. -/
namespace CollatzMarks.Entrance
open PairArrival IntervalMap

private def earlier : List ℕ := [1,2,3,4,5,6,8,10,16]

private theorem stays {p : ℕ} (pos : 0<p) (low : p<7) (j : ℕ) :
    (collatzStep^[j]) p ∈ earlier := by
  induction j with
  | zero =>
    rw [Function.iterate_zero_apply]
    interval_cases p <;> decide
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (show ∀ x ∈ earlier, collatzStep x ∈ earlier by decide +kernel) _ ih

theorem seven (d : ℕ) : Turn 7 3 ∧ ¬Has 7 3 d ∧ Seen 3 7 d 10 ∧ ReachesOne 7 := by
  refine ⟨⟨1,by decide,by decide,by decide +kernel⟩,?_,?_,⟨16,by decide +kernel⟩⟩
  · rintro ⟨p,pos,small,i,h,j,go,_⟩
    have clear : ∀ a∈List.range 10, (collatzStep^[a]) 7 ∉ earlier := by decide +kernel
    have m := stays pos small j
    rw [go] at m
    exact clear i (List.mem_range.mpr (by omega)) m
  · exact ⟨10,le_rfl,1,by decide +kernel,
      (by decide +kernel : Reverse.oddMoves 3 1≤Reverse.oddMoves 7 10).trans (Nat.le_add_right ..)⟩

end CollatzMarks.Entrance
