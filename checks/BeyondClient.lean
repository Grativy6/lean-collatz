import CollatzMarks.Beyond.Logarithm

/-! The two starts agree through 25 low bits. Their first
meeting status at step 41 changes with the next one. -/
namespace BeyondClient
open CollatzMarks Beyond Halving Reverse

theorem left : Beyond.Window 1568303 3 0 := by
  rw [entry_iff]
  decide +kernel

theorem right : Beyond.Window 35122735 3 0 := by
  rw [entry_iff]
  decide +kernel

theorem pair :
    1568303%2^25=35122735%2^25 ∧
    Clear 1568303 0 40 ∧ ¬Clear 1568303 0 41 ∧ Clear 35122735 0 41 ∧
    (collatzStep^[41]) 1568303=2011966 ∧ (collatzStep^[12]) 1059799=2011966 ∧
    oddMoves 1568303 41=16 ∧ oddMoves 1059799 12=5 := by
  obtain ⟨x,c,h,_⟩ := Beyond.Window.spec (t:=0) left
  have prior := through_four c left.2 h
  have yes := (dial_read (t:=0) left).mpr (by decide +kernel)
  have no : Clear 35122735 0 (firstTime (0+3)) := by
    by_contra hit
    exact (by decide +kernel : dial 35122735 3≠9) ((dial_read (t:=0) right).mp hit)
  exact ⟨by decide,prior,yes,no,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel⟩

theorem short_detour :
    Clear 12799 0 23 ∧ ¬Clear 12799 0 24 ∧
    (collatzStep^[1]) 15377=46132 ∧ 12799<15377 ∧
    (collatzStep^[3]) 10251=46132 ∧ (collatzStep^[24]) 12799=46132 := by
  have q : Stage 12799 9 1 := by
    refine ⟨⟨25,?_,?_,?_⟩,?_,?_,?_,?_⟩ <;> decide +kernel
  exact ⟨through_one q (by decide) (by decide) (by decide : 12799%3^0≤1),
    (minimum_cost q (by decide) (by decide)).mpr (by unfold Opens;decide +kernel),
    by decide +kernel,by decide,by decide +kernel,by decide +kernel⟩

theorem broader : Paid [4,1,2,4,3,5,1] :=
  .pair le_rfl (by decide) (.low le_rfl (.tall le_rfl (.pair (by decide) (by decide) .nil)))

theorem arbitrary (d B : ℕ) :
    ∃ n>B, 3^d∣n ∧ Clear n d 47 ∧ ReachesOne n := by
  obtain ⟨n,big,⟨x,chain⟩,same,join⟩ :=
    realize broader.live (by decide : 0<1) d 0 B
  have div := Nat.modEq_zero_iff_dvd.mp same
  exact ⟨n,big,div,guarded broader chain (by rw [Nat.mod_eq_zero_of_dvd div];omega),
    join.reachesOne_iff.mpr ⟨0,rfl⟩⟩

#print axioms CollatzMarks.Beyond.late
#print axioms CollatzMarks.Beyond.eliminates
#print axioms CollatzMarks.Beyond.first_contact

end BeyondClient
