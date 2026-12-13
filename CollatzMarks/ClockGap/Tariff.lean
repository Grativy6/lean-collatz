import CollatzMarks.ClockGap.Charge
import CollatzMarks.ClockGap.Five

/-! Classify the minimum nonnegative allowance at the deadline
that first works at allowance six. -/
namespace CollatzMarks.ClockGap
open Side
variable {r s k t d : ℕ}

def reserve (r : ℕ) : ℕ := match r with
  | 11 | 15 | 17 | 26 | 27 => 6
  | _ => 0

theorem need_six (yes : By t 6 d) (no : ¬By t 5 d) (a : ℕ) :
    By t a d ↔ 6≤a := by
  refine ⟨fun hit => ?_,fun le => earlier_price le yes⟩
  by_contra! small
  exact no (earlier_price (by omega) hit)

theorem cost_five (pick : selected r k t) (ok : fifth r) :
    By t d (whenAt r 5) ↔ reserve r≤d := by
  by_cases le : r≤10
  · have eq : reserve r=0 := by unfold reserve;split <;> first | rfl | omega
    rw [eq]
    exact iff_of_true (earlier_price (Nat.zero_le _) (free_direct pick ok.1 le)) (Nat.zero_le _)
  have h : r=11 := by unfold fifth at ok;omega
  subst r
  exact budget_at_47 pick

theorem cost_seven (pick : selected r k t) (ok : seventh r) :
    By t d (whenAt r 7) ↔ reserve r≤d := by
  have yes := (at_seven pick ok).mpr le_rfl
  rcases ok with rfl|rfl|rfl
  · exact iff_of_true (earlier_price (Nat.zero_le _) (free12 pick)) (Nat.zero_le _)
  · exact need_six yes (five_test five15 (forget pick)) d
  exact need_six yes (five_test five17 (forget pick)) d

theorem cost_eleven (pick : selected r k t) (ok : eleventh r) :
    By t d (whenAt r 11) ↔ reserve r≤d := by
  have yes := (at_eleven_steps pick ok).mpr le_rfl
  by_cases le : r≤20
  · have low : 11≤r := by unfold eleventh at ok;omega
    have free := earlier_price (Nat.zero_le d) (free_late pick low le)
    have eq : reserve r=0 := by unfold eleventh at ok;unfold reserve;split <;> first | rfl | omega
    rw [eq]
    exact iff_of_true free (Nat.zero_le _)
  have high : r=26 ∨ r=27 := by unfold eleventh at ok;omega
  rcases high with rfl|rfl
  · exact need_six yes (five_test five26 (forget pick)) d
  exact need_six yes (five_test five27 (forget pick)) d

end CollatzMarks.ClockGap
