import CollatzMarks.Mixed.OnlySplit

namespace DepthClient
open CollatzMarks Entrance IntervalMap

theorem short_turn : Turn 2182603275 2 :=
  ⟨545650819,by decide,by decide,by decide +kernel⟩

theorem longer_turn : Turn 2180477511 3 :=
  ⟨272559689,by decide,by decide,by decide +kernel⟩

theorem hidden :
    2182603275%531441=2180477511%531441 ∧
    ¬Has 2182603275 2 12 ∧ Has 2180477511 3 12 := by
  rw [split_twelve short_turn le_rfl (by decide) (by decide),
    split_twelve longer_turn (by decide) (by decide) (by decide)]
  decide

theorem contact :
    (collatzStep^[5]) 2180477511=14718223204 ∧
    (collatzStep^[36]) 2151129087=14718223204 ∧
    (∀ p, 0<p → p<2180477511 → ¬Seen p 2180477511 12 4) ∧
    ¬Has 2180477511 3 11 := by
  rw [fee_twelve longer_turn (by decide) (by decide) (by decide) (by decide : 11≤12)]
  exact ⟨by decide +kernel,by decide +kernel,
    fun _ pos low => no_four (by decide) (by decide) (by decide) pos low,by decide⟩

theorem exclusion {k : ℕ} (bad : Minimum k) : k%4251528≠3695175 := by
  intro eq
  have h : k ≡ 3695175 [MOD 4251528] := eq
  exact fifth_excludes bad (h.of_dvd (by decide : 8∣4251528))
    (h.of_dvd (by decide : 531441∣4251528))

theorem exceptional {p j : ℕ} (pos : 0<p) (small : p<2180477511)
    (go : (collatzStep^[j]) p=14718223204) (fee : Reverse.oddMoves p j≤15) :
    p=2151129087 ∧ j=36 ∧ Reverse.oddMoves p j=15 := by
  have visit := go.trans contact.1.symm
  exact (forced_fifth (by decide : 2180477511%8=7) small
    (contact.2.2.1 p pos small) visit fee).2

#print axioms unique_split
#print axioms exceptional
#print axioms hidden
#print axioms contact
#print axioms exclusion
#print axioms exact_twelve_modulus
#print axioms all_budgets

end DepthClient
