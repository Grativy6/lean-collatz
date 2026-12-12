import CollatzMarks.Alternates.OneMore
import CollatzMarks.Alternates.Overlap

/-! A fixed historical input. The check determines both clocks
without searching through smaller starts. -/
namespace AlternateClient
open CollatzMarks CollatzMarks.Alternates

def old := 925990602161621824651
def q := indexAt .one 16

theorem known :
    original old=271809883885237192208694825323623 ∧
    fits false old ∧ fits true old ∧ saves old ∧
    quoteFor false old=257468847472176626125625509281791 ∧
    quoteFor true old=228861197753045889889444897139369 := by decide +kernel

theorem answer :
    (∀ p j, Can old p j ↔ p=257468847472176626125625509281791 ∧ j=175) ∧
    (∀ p j, Marked old p j ↔ p=228861197753045889889444897139369 ∧ j=180) := by
  obtain ⟨_,any,marked,_,a,b⟩ := known
  constructor
  · intro p j;rw [plain_iff,and_iff_right any,a]
  intro p j;rw [marked_iff,and_iff_right marked,b]

theorem neighbor :
    q%3^43=old%3^43 ∧ saves q ∧ ¬fits true q ∧
    (collatzStep^[175]) (quoteFor false q)=(collatzStep^[51]) (original q) := by
  have ok : saves q := by decide +kernel
  have visit := (admits ok.1).1.2.1
  exact ⟨by decide +kernel,ok,by decide +kernel,visit.symm⟩

theorem control :
    fits false (code .one) ∧ ¬saves (code .one) ∧ ¬fits true (code .one) ∧
    ¬fits false 0 ∧ ¬fits true 0 := by decide +kernel

theorem count : added 16 ∧ ¬added 25 ∧ ¬added 0 := by decide +kernel

theorem no_extra (q : ℕ) :
    (∃ p j, reaches q p j ∧ p%3≠0 ∧ Reverse.oddMoves p j≤74) ↔
      ∃ p j, Can q p j ∧ p%3≠0 :=
  (within74 q).trans (save_iff q)

#print axioms no_extra
#print axioms known
#print axioms answer
#print axioms neighbor
#print axioms control
#print axioms count
#print axioms Alternates.useful
#print axioms Alternates.remaining
#print axioms Alternates.Overlap.tie

end AlternateClient
