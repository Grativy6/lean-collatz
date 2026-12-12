import CollatzMarks.ShortReturn.Control

/-! Named checks on the original all-depth control and on both
progressions. The census over all smaller starts is separate. -/
namespace ShortClock
open CollatzMarks CollatzMarks.Cluster CollatzMarks.Cluster.Repeated
open CollatzMarks.ShortReturn

set_option maxRecDepth 8000
set_option maxHeartbeats 1500000

theorem stop (d : ℕ) : Receiver.read 703017 0 d=7498855 := by
  have src : Origin.Source 703017 7498855 1 := (Origin.exact_source ..).mp (by decide +kernel)
  exact APath.ends src (by decide +kernel) d

theorem witnesses :
    (collatzStep^[27]) 7498855=collatzStep 6756591 ∧ 6756591%3=0 ∧
    (collatzStep^[53]) 7498855=collatzStep 6087799 ∧ 6087799%3≠0 ∧
    (collatzStep^[59]) 7498855=(collatzStep^[4]) 4565849 ∧ 4565849%12=5 ∧
    arrival 8 7498855=9131699 ∧ 16+delay 8 7498855=54 ∧
    pick (arrival 8 7498855)=8117065 ∧ pick (arrival 9 7498855)=4565849 ∧
    (collatzStep^[60]) 7498855=5136581 ∧ (collatzStep^[279]) 7498855=1 := by
  decide +kernel

theorem signal : signals 7498855 (arrival 8 7498855) := by
  unfold signals optionTwo optionThree
  decide +kernel

theorem examples :
    (collatzStep^[40]) 63605863=163198942 ∧ (collatzStep^[6]) 48355241=163198942 ∧
    (collatzStep^[50]) 197164135=640255246 ∧ (collatzStep^[6]) 189705257=640255246 ∧
    189705257%12=5 ∧ 213418415>197164135 ∧ collatzStep 213418415=640255246 := by
  decide +kernel

theorem no_single : ¬∃ p<197164135, collatzStep p=640255246 := by
  change ¬∃ p<start .large 0, collatzStep p=2*sample .large 0
  rw [immediate]
  intro e
  cases e

#print axioms stop
#print axioms witnesses
#print axioms signal
#print axioms examples
#print axioms no_single
#print axioms arbitrary_wait
#print axioms outlast
#print axioms reduced

end ShortClock
