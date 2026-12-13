import CollatzMarks.ClockGap.Quote
import CollatzMarks.ClockGap.Block21
import CollatzMarks.ClockGap.Block28
import CollatzMarks.ClockGap.Block32
import CollatzMarks.ClockGap.Block36
import CollatzMarks.ClockGap.Block40

/-! Complete classification through the first twelve halvings.
Beyond rise 43 the growing bound takes over for every input.
Only the finite interval before that needs the inverse trees. -/
namespace CollatzMarks.ClockGap
open Side
variable {r k t s d : ℕ}

theorem rest (long : 3≤r) :
    quoteRow r=none ↔ (21≤r ∧ r≤25) ∨ 28≤r := by
  unfold quoteRow
  split
  · next h => unfold fifth at h;simp;omega
  split
  · next h => unfold seventh at h;simp;omega
  split
  · next h => unfold eleventh at h;simp;omega
  · next a b c => unfold fifth at a;unfold seventh at b;unfold eleventh at c;simp;omega

private theorem middle (pick : selected r 0 t)
    (row : (21≤r ∧ r≤25) ∨ (28≤r ∧ r≤43)) : ¬By t 6 (whenAt r 12) := by
  have ord : r=21 ∨ r=22 ∨ r=23 ∨ r=24 ∨ r=25 ∨ r=28 ∨ r=29 ∨ r=30 ∨ r=31 ∨ r=32 ∨ r=33 ∨ r=34 ∨ r=35 ∨ r=36 ∨ r=37 ∨ r=38 ∨ r=39 ∨ r=40 ∨ r=41 ∨ r=42 ∨ r=43 := by omega
  rcases ord with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact line_test blocked21 pick
  · exact line_test blocked22 pick
  · exact line_test blocked23 pick
  · exact line_test blocked24 pick
  · exact line_test blocked25 pick
  · exact line_test blocked28 pick
  · exact line_test blocked29 pick
  · exact line_test blocked30 pick
  · exact line_test blocked31 pick
  · exact line_test blocked32 pick
  · exact line_test blocked33 pick
  · exact line_test blocked34 pick
  · exact line_test blocked35 pick
  · exact line_test blocked36 pick
  · exact line_test blocked37 pick
  · exact line_test blocked38 pick
  · exact line_test blocked39 pick
  · exact line_test blocked40 pick
  · exact line_test blocked41 pick
  · exact line_test blocked42 pick
  · exact line_test blocked43 pick

theorem later (pick : selected r k t) (long : 3≤r)
    (openRow : quoteRow r=none) : ¬By t 6 (whenAt r 12) := by
  have row := (rest long).mp openRow
  rcases lt_or_ge r 44 with mid|high
  · exact middle (forget pick) (by omega)
  rintro ⟨p,lt,mark,hit⟩
  exact delay (forget pick) (s:=12) (by omega) (by decide) lt mark hit

theorem window (pick : selected r k t) (long : 3≤r) :
    By t 6 (whenAt r 12) ↔ r≤20 ∨ r=26 ∨ r=27 := by
  cases eq : quoteRow r with
  | none =>
    have := (rest long).mp eq
    exact iff_of_false (later pick long eq) (by omega)
  | some pair =>
    obtain ⟨s,d⟩ := pair
    have yes := (quoted pick eq).1 (whenAt r 12)
    have present : quoteRow r≠none := by rw [eq];simp
    have no := mt (rest long).mpr present
    have h := scope eq
    rw [yes]
    unfold whenAt;omega

theorem silence (pick : selected r k t) (long : 3≤r) (noneYet : quoteRow r=none)
    (tag : locate r=some (r+s)) (pos : 0<s) : 12<s := by
  by_contra! small
  have far := (rest long).mp noneYet
  have le : s<width r := by unfold width;omega
  exact later pick long noneYet (by_later (by unfold whenAt;omega) (accepted pick long pos le tag))

end CollatzMarks.ClockGap
