import CollatzMarks.ClockGap.Six
import CollatzMarks.ClockGap.Block18
import CollatzMarks.ClockGap.Block26

/-! The first eligible entry at the fifth, seventh or eleventh
halving. Here the allowance is six even if the index was chosen
to protect the beginning of the path at a higher allowance. -/
namespace CollatzMarks.ClockGap
open Side Side.Table Entrance
variable {r t k h : ℕ}

def fifth (r : ℕ) := 3≤r ∧ r≤11
def seventh (r : ℕ) := r=12 ∨ r=15 ∨ r=17
def eleventh (r : ℕ) := r=13 ∨ r=14 ∨ r=16 ∨ r=18 ∨ r=19 ∨ r=20 ∨ r=26 ∨ r=27

theorem forget (pick : selected r k t) : selected r 0 t := ⟨pick.1,one_dvd _⟩

theorem by_later (le : r≤h) (early : By t k r) : By t k h := by
  obtain ⟨p,lt,mark,go⟩ := early
  exact ⟨_,lt,mark,go.extend le⟩

theorem at_five (pick : selected r k t) (ok : fifth r) :
    By t 6 h ↔ whenAt r 5≤h := by
  by_cases small : r≤10
  · exact Side.first ok.1 small (forget pick)
  have eq : r=11 := by unfold fifth at ok;omega
  subst r
  exact at_eleven pick le_rfl (by omega)

theorem at_seven (pick : selected r k t) (ok : seventh r) :
    By t 6 h ↔ whenAt r 7≤h := by
  have sel := forget pick
  rcases ok with rfl|rfl|rfl
  · exact Row.first checked12 sel
  · exact Row.first checked15 sel
  exact Row.first checked17 sel

private theorem direct11 (pick : selected r k t) (lo : 18≤r) (hi : r≤20) :
    By t 6 (whenAt r 11) := by
  have eq : upper r=11 := by unfold upper;omega
  have yes := included pick (by omega)
  rw [eq] at yes
  obtain ⟨p,lt,mark,i,le,j,go,cost⟩ := yes
  exact ⟨p,lt,mark,i,le,j,go,by omega⟩

private theorem bridge (r t h : ℕ) (no : ¬By t 6 (whenAt r 10))
    (yes : By t 6 (whenAt r 11)) : By t 6 h ↔ whenAt r 11≤h := by
  refine ⟨?_,fun le => by_later le yes⟩
  intro paid
  by_contra! early
  exact no (by_later (by unfold whenAt at *;omega) paid)

theorem at_eleven_steps (pick : selected r k t) (ok : eleventh r) :
    By t 6 h ↔ whenAt r 11≤h := by
  have sel := forget pick
  rcases ok with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Row.first checked13 sel
  · exact Row.first checked14 sel
  · exact Row.first checked16 sel
  · exact bridge _ _ _ (line_test blocked18 sel) (direct11 pick le_rfl (by decide))
  · exact bridge _ _ _ (line_test blocked19 sel) (direct11 pick (by decide) (by decide))
  · exact bridge _ _ _ (line_test blocked20 sel) (direct11 pick (by decide) le_rfl)
  · exact bridge _ _ _ (line_test blocked26 sel)
      (accepted pick (by decide) (by decide) (by decide) (by rw [six (by decide) (by decide)];decide))
  exact bridge _ _ _ (line_test blocked27 sel)
    (accepted pick (by decide) (by decide) (by decide) (by rw [six (by decide) (by decide)];decide))

end CollatzMarks.ClockGap
