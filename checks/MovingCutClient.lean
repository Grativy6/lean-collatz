import CollatzMarks.MovingCut.Exit

/-! Independent client of the ordinary deadline statement. -/
namespace MovingCutClient
open CollatzMarks MovingCut

theorem changes :
    (hits false \ Across.removed).card=1184 ∧
    (hits true \ hits false).card=94488 ∧ left.card=31244791 := gains

theorem examples :
    LocalFloor.key 802697 ∈ LocalFloor.live ∧ ¬By 802697 0 ∧
    By 802697 1 ∧ (collatzStep^[31]) 395945 = (collatzStep^[1]) 802697 ∧
    (collatzStep^[20]) 3113 = (collatzStep^[3]) 6653 := by
  refine ⟨(LocalFloor.read _).mpr (by unfold Refined.Candidate; decide +kernel),?_,?_,
    by decide +kernel,by decide +kernel⟩
  · rw [zero,show 802697=5+12*66891 by decide,←Across.answer 66891]; decide +kernel
  exact ⟨395945,by decide,by decide,1,le_rfl,31,by decide +kernel,by decide +kernel⟩

theorem twins :
    ¬By 6653 2 ∧ By 6653 3 ∧ ¬By 19138529 3 ∧ 19138529%3^14=6653 :=
  ⟨(two (by decide)).not.mpr witnesses.2.2.1,witnesses.2.2.2.1,witnesses.2.2.2.2,by decide⟩

theorem arbitrary (k : ℕ) :
    ∃ y, LocalFloor.key y ∈ LocalFloor.live ∧ y ≡ 6653 [MOD 3^k] ∧ ¬By y 3 :=
  any_trits k

theorem keep (n : ℕ) (bad : LeastFailingReturn n) :
    Across.label n ∈ MovingCut.left := least bad

theorem remainder (m : ℕ) : Determines 1 m ↔ 3^13 ∣ m := one_modulus m

theorem bit (m : ℕ) : Determines 3 m ↔ 8*3^13 ∣ m := three_modulus m

theorem fixed : CollatzTarget ↔ ∀ a < 4478976, LocalFloor.key a ∈ LocalFloor.live →
    ∀ t, ∃ d, ¬remains a d t := coverage

theorem finite (a d : ℕ) (lo : a<4478976) (ok : LocalFloor.key a ∈ LocalFloor.live) :
    ∃ t < 729*2^d, remains a d t := any_depth lo ok d

#print axioms MovingCutClient.changes
#print axioms MovingCutClient.examples
#print axioms MovingCutClient.twins
#print axioms MovingCutClient.arbitrary
#print axioms MovingCutClient.keep
#print axioms MovingCutClient.bit
#print axioms MovingCutClient.fixed
end MovingCutClient
