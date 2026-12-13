import CollatzMarks.FiveExit.Example

/-! Concrete instances of the change at nine blocks.
No numerical bound on the visitor's clock enters the proofs. -/
namespace FiveExitClient
open CollatzMarks Beyond FiveExit

theorem probe {n k : ℕ} (large : 9≤k) {x : ℕ}
    (tag : Label k 11 x n) (left : x=453 ∨ x=1477) :
    ¬Clear n 0 (FiveExit.cut k) ↔ if k=9 then x=453 else x=1477 := by
  obtain ⟨z,c,h⟩ :=
    (label_iff (by rcases left with rfl|rfl <;> decide : x%2=1) (by decide : 0<11)).mp tag
  have rem : z%2048=x := (show z%2048=x%2048 from h).trans (Nat.mod_eq_of_lt (by omega))
  have band := initial c.head (by omega : n%3^0≤1) (by decide : 0<8)
  rw [FiveExit.cut,FiveExit.reverse c large (by omega) band,rem]

theorem ninth :
    14286923081852944641583%2^73=4842190116113654214191 ∧
    ¬Clear 14286923081852944641583 0 120 ∧ Clear 4842190116113654214191 0 120 := by
  have a := probe (by decide : 9≤9)
    (by unfold Label;decide +kernel : Label 9 11 453 14286923081852944641583) (.inl rfl)
  have b := probe (by decide : 9≤9)
    (by unfold Label;decide +kernel : Label 9 11 1477 4842190116113654214191) (.inr rfl)
  exact ⟨by decide +kernel,a.mpr (by decide),of_not_not (b.not.mpr (by decide))⟩

theorem tenth :
    2171652089246258715684399%2^80=962726269631629540978223 ∧
    Clear 962726269631629540978223 0 133 ∧ ¬Clear 2171652089246258715684399 0 133 := by
  have a := probe (by decide : 9≤10)
    (by unfold Label;decide +kernel : Label 10 11 453 962726269631629540978223) (.inl rfl)
  have b := probe (by decide : 9≤10)
    (by unfold Label;decide +kernel : Label 10 11 1477 2171652089246258715684399) (.inr rfl)
  exact ⟨by decide +kernel,of_not_not (a.not.mpr (by decide)),b.mpr (by decide)⟩

theorem witness :
    30448957<35122735 ∧ (collatzStep^[1]) 30448957=91346872 ∧
    (collatzStep^[71]) 35122735=91346872 ∧ Clear 35122735 5 70 :=
  ⟨by decide,by decide,by decide +kernel,(first71 le_rfl _).mpr (by decide)⟩

#print axioms CollatzMarks.FiveExit.later
#print axioms CollatzMarks.FiveExit.first71
#print axioms CollatzMarks.FiveExit.survivor
#print axioms CollatzMarks.FiveExit.Card.opposite
#print axioms CollatzMarks.FiveExit.partner171

end FiveExitClient
