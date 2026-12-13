import CollatzMarks.Spare.Trit

/-! Two records agree through nine trits, even with the same
exit flag. Exactly one has a second visitor at surplus ten. -/
namespace SpareClient
open CollatzMarks Halving Spare Reverse

theorem matching :
    42330751%(2^12*3^9)=122952319%(2^12*3^9) ∧
    42330751%59049=51667 ∧ 122952319%59049=12301 := by decide

theorem left : Stage 42330751 7 2 := by
  refine ⟨⟨330709,?_,?_,?_⟩,?_,?_,?_,?_⟩ <;> decide +kernel

theorem right : Stage 122952319 7 2 := by
  refine ⟨⟨960565,?_,?_,?_⟩,?_,?_,?_,?_⟩ <;> decide +kernel

theorem cutoff (d : ℕ) :
    (Extra 42330751 7 2 d ↔ 9≤d) ∧ (Extra 122952319 7 2 d ↔ 9≤d) :=
  ⟨Spare.seven left le_rfl (by decide) (by unfold Double;decide +kernel) d,
    Spare.seven right le_rfl (by decide) (by unfold Double;decide +kernel) d⟩

theorem two (p j : ℕ) :
    (0<p ∧ p<42330751 ∧ (collatzStep^[j]) p=406834078 ∧ oddMoves p j≤19) ↔
      (p=35235839 ∧ j=43) ∨ (p=23490559 ∧ j=45) := by
  have cert := through_ten left (by decide) (by decide) (labels.mpr (by decide +kernel))
    (by unfold Double;decide +kernel) p j
  rw [and_iff_right (by decide : 42330751%59049∈doubleTags)] at cert
  exact cert

theorem one (p j : ℕ) :
    (0<p ∧ p<122952319 ∧ (collatzStep^[j]) p=1181675056 ∧ oddMoves p j≤19) ↔
      p=102344703 ∧ j=43 := by
  have cert := through_ten right (by decide) (by decide) (labels.mpr (by decide +kernel))
    (by unfold Double;decide +kernel) p j
  rw [or_iff_left (fun h => (by decide : 122952319%59049∉doubleTags) h.1)] at cert
  exact cert

theorem two_steps :
    (collatzStep^[2]) 23490559=35235839 ∧
    (collatzStep^[20]) 42330751=406834078 ∧
    (collatzStep^[43]) 35235839=406834078 ∧
    (collatzStep^[45]) 23490559=406834078 ∧
    (collatzStep^[20]) 122952319=1181675056 ∧
    (collatzStep^[43]) 102344703=1181675056 := by decide +kernel

theorem below_old_floor :
    (Extra 8948383 5 3 9 ∧ ¬Extra 8948383 5 3 8) ∧
    (collatzStep^[18]) 8948383=(collatzStep^[41]) 7448575 := by
  have q : Stage 8948383 5 3 := by
    refine ⟨⟨279637,?_,?_,?_⟩,?_,?_,?_,?_⟩ <;> decide +kernel
  have exactFee := minimum q (by decide) (by decide) (labels.mpr (by decide +kernel))
    (by unfold Double;decide +kernel)
  exact ⟨⟨(exactFee 9).mpr le_rfl,(exactFee 8).not.mpr (by decide)⟩,by decide +kernel⟩

end SpareClient
