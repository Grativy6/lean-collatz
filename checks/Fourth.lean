import CollatzMarks.ReverseTwins

/-! A check for the fourth input from the APCI room. The search is only
used for a negative result. Every actual marked visit must be admitted. -/
namespace CollatzMarks.Reverse

private def reverseTest : ℕ → ℕ → ℕ → Bool
  | 0, _, y => y%12 == 5
  | r+1, cap, y =>
    (List.range (cap-r)).any fun i ↦
      let a := i+1
      let x := 2^a*y
      x%3 == 1 && reverseTest r (cap-a) ((x-1)/3)

private theorem test_complete {p y cap : ℕ} {w : List ℕ}
    (h : History 3 p w y) (hp : p%12=5) (hc : w.sum ≤ cap) :
    reverseTest w.length cap y = true := by
  induction w using List.reverseRecOn generalizing y cap with
  | nil => cases h; simp [reverseTest,hp]
  | append_singleton u a ih =>
    obtain ⟨x,prev,last⟩ := history_append_iff.mp h
    have cut : 3*x+1=2^a*y := by cases last with | cons _ _ eq t => cases t; exact eq
    have ha := last.cuts_positive a (by simp)
    have le := List.length_le_sum_of_one_le _ prev.cuts_positive
    rw [List.sum_append, List.sum_singleton] at hc
    rw [List.length_append,List.length_singleton,reverseTest,List.any_eq_true]
    refine ⟨a-1,List.mem_range.mpr (by omega),?_⟩
    have xv : (3*x+1-1)/3=x := by omega
    simp only [Nat.sub_add_cancel ha,← cut,xv,Bool.and_eq_true,beq_iff_eq]
    exact ⟨by omega,ih prev (by omega)⟩

/-- A fifteen-odd route cannot have 24 halvings. Project off 200 copies of
3^15 at the endpoint. The same word would lift its source by 200 times
two to the number of halvings, already too large at 24. -/
theorem fourth_lower {p j : ℕ} (hp : p < home 645) (hf : p%12=5)
    (he : (collatzStep^[j]) p=home 645) : 16 ≤ oddMoves p j := by
  by_contra! bad
  have exact15 : oddMoves p j=15 := by
    by_contra ne
    have res := (direct_at_most_fourteen (k:=645) hf hp he (by omega)).2.2
    exact (by decide : 645%6561 ≠ 3160) res
  obtain ⟨w,h,len,_⟩ := history_of_visit (by omega) (by decide : home 645%2=1) he
  rw [exact15] at len
  obtain ⟨x,_,eq⟩ := lower_endpoint h (by decide : 19394321%2=1)
    (show home 645=19394321+3^w.length*200 by rw [len];decide)
  have short : w.sum≤23 := by
    by_contra! long
    have pow := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 24 ≤ w.sum)
    have e : home 645=2889175721 := by decide
    omega
  have matchTest := test_complete h hf short
  rw [len] at matchTest
  exact (by decide +kernel : reverseTest 15 23 (home 645) ≠ true) matchTest

theorem fourth_minimum :
    (∃ p < home 645, p%12=5 ∧ ∃ j, (collatzStep^[j]) p = home 645 ∧ oddMoves p j=16) ∧
    ∀ p < home 645, p%12=5 → ∀ j, (collatzStep^[j]) p = home 645 → 16 ≤ oddMoves p j :=
  ⟨⟨2252079785,by decide,by decide,41,by decide +kernel,by decide +kernel⟩,
    fun _ hp hf _ he ↦ fourth_lower hp hf he⟩

#print axioms fourth_minimum

end CollatzMarks.Reverse
