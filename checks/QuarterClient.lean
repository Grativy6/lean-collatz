import CollatzMarks.Mixed.Return
import CollatzMarks.IntervalCertificate

/-! A worked return above the verified interval. -/
namespace QuarterClient
open CollatzMarks CollatzMarks.Quarter

theorem worked :
    Return.start 8 = 4532223 ∧ origin 9 2213=4532223 ∧
    4532223 / 4=1133055 ∧ passes (3^9*2213)=true ∧
    (collatzStep^[34]) 4532223=20673263 ∧
    (collatzStep^[32]) 1133055=20673263 := by decide +kernel

theorem reaches : ReachesOne 4532223 := by
  obtain ⟨_,_,_,_,a,b⟩ := worked
  have join : Meet 4532223 1133055 := ⟨34,32,a.trans b.symm⟩
  exact join.reachesOne_iff.mpr (reaches_one_through_period _ (by decide) (by decide))

theorem recurrent (k start : ℕ) :
    ∃ d, start≤d ∧ d<start+128 ∧ Mixed.Lower (origin d (2*k+1)) := by
  obtain ⟨d,lo,hi,h⟩ := repeated (by omega : (2*k+1)%2=1) start
  exact ⟨d,lo,hi,lower (by omega) h⟩

theorem late_example :
    (∀ j<127, passes (3^j*237)=false) ∧ Mixed.Lower (origin 127 237) :=
  ⟨last_slot.2,lower (by decide) last_slot.1⟩

#print axioms reaches
#print axioms recurrent
#print axioms late_example
#print axioms Return.lower
#print axioms Return.no_word
end QuarterClient
